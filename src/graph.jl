"""
Derived graph views. The DAG of a Bayesian network is not stored; it is read off the
mechanisms and their inputs. Graphs are Graphs.jl's `SimpleDiGraph` and `SimpleGraph`,
the lightweight and idiomatic representation of a plain graph, and the vertex ids
coincide with variable part ids: vertex `i` is variable `i`.
"""

"""
    variable_graph(bn) -> Graphs.SimpleDiGraph{Int}

The directed graph with one vertex per variable (vertex `i` is variable `i`) and one
edge per `Input`, from the input variable to the target of the input's mechanism.
Parallel inputs from the same variable to the same mechanism collapse to one edge, as
`SimpleDiGraph` holds no multiple edges.
"""
function variable_graph(bn::AbstractBayesNet)
    g = SimpleDiGraph{Int}(nparts(bn, :Variable))
    for i in parts(bn, :Input)
        add_edge!(
            g, subpart(bn, i, :input_variable),
            subpart(bn, subpart(bn, i, :input_mechanism), :target)
        )
    end
    return g
end

# Kahn's algorithm with the smallest available variable id taken first, so the order is
# deterministic. Returns the order found and the ids that could not be placed.
function _kahn(bn::AbstractBayesNet)
    n = nparts(bn, :Variable)
    indegree = zeros(Int, n)
    succ = [Int[] for _ in 1:n]
    for i in parts(bn, :Input)
        s = subpart(bn, i, :input_variable)
        t = subpart(bn, subpart(bn, i, :input_mechanism), :target)
        push!(succ[s], t)
        indegree[t] += 1
    end
    ready = sort!(findall(==(0), indegree); rev = true)
    order = Int[]
    while !isempty(ready)
        v = pop!(ready)
        push!(order, v)
        for t in succ[v]
            indegree[t] -= 1
            if indegree[t] == 0
                push!(ready, t)
                sort!(ready; rev = true)
            end
        end
    end
    remaining = findall(>(0), indegree)
    return order, remaining
end

"""
    is_acyclic(bn) -> Bool

Whether the derived variable graph has no directed cycle.
"""
is_acyclic(bn::AbstractBayesNet) = isempty(last(_kahn(bn)))

"""
    topological_order(bn) -> Vector{Int}

Variable part ids in an order where every parent precedes its children (ties broken by
the smallest id). Throws [`CyclicBayesNetError`](@ref) if the graph has a cycle.
"""
function topological_order(bn::AbstractBayesNet)
    order, remaining = _kahn(bn)
    isempty(remaining) ||
        throw(CyclicBayesNetError(variable_name.(Ref(bn), remaining), remaining))
    return order
end

"""
    moral_graph(bn) -> Graphs.SimpleGraph{Int}

The moral graph: an undirected graph on the variables in which each variable is joined
to every parent and the parents of each mechanism are joined pairwise ("married").
Each undirected edge is stored once. Moralisation is the
first step from a directed network to the undirected representation used by junction
trees [KollerFriedman2009](@cite); [LorenzinZanasi2025](@cite) give the categorical
account.
"""
function moral_graph(bn::AbstractBayesNet)
    g = SimpleGraph{Int}(nparts(bn, :Variable))
    seen = Set{Tuple{Int, Int}}()
    link! = (a, b) -> begin
        a == b && return
        key = minmax(a, b)
        key in seen && return
        push!(seen, key)
        add_edge!(g, key...)
    end
    for m in parts(bn, :Mechanism)
        t = subpart(bn, m, :target)
        ps = inputs(bn, m)
        for (i, p) in enumerate(ps)
            link!(p, t)
            for q in ps[(i + 1):end]
                link!(p, q)
            end
        end
    end
    return g
end

# Adjacency views and reachability (ancestors, descendants, Markov blanket, d-separation)
#########################################################################################

# Build deduplicated parent and child adjacency lists in part-id order (O(|V| + |E|)).
function _dag_adjacency(bn::AbstractBayesNet)
    n = nparts(bn, :Variable)
    pa = [Int[] for _ in 1:n]
    ch = [Int[] for _ in 1:n]
    seen = Set{Tuple{Int, Int}}()
    for i in parts(bn, :Input)
        u = subpart(bn, i, :input_variable)
        v = subpart(bn, subpart(bn, i, :input_mechanism), :target)
        key = (u, v)
        key in seen && continue
        push!(seen, key)
        push!(pa[v], u)
        push!(ch[u], v)
    end
    for v in 1:n
        sort!(pa[v])
        sort!(ch[v])
    end
    return pa, ch
end

function _resolve_single_var_id(bn::AbstractBayesNet, x::Symbol)
    return variable_id(bn, x)
end

function _resolve_single_var_id(bn::AbstractBayesNet, x::Integer)
    v = Int(x)
    (1 <= v <= nparts(bn, :Variable)) ||
        throw(ArgumentError("variable id $v out of bounds 1:$(nparts(bn, :Variable))"))
    return v
end

function _resolve_var_ids(bn::AbstractBayesNet, x::Union{Symbol, Integer})
    return Int[_resolve_single_var_id(bn, x)]
end

function _resolve_var_ids(
        bn::AbstractBayesNet,
        xs::Union{AbstractVector, AbstractSet, Tuple}
    )
    out = Int[]
    seen = Set{Int}()
    for x in xs
        v = _resolve_single_var_id(bn, x)
        if !(v in seen)
            push!(seen, v)
            push!(out, v)
        end
    end
    return out
end

function _traverse_ids(
        adj::Vector{Vector{Int}}, starts::Vector{Int};
        include_self::Bool = false
    )
    n = length(adj)
    visited = falses(n)
    stack = Int[]
    if include_self
        for s in starts
            if !visited[s]
                visited[s] = true
                push!(stack, s)
            end
        end
    else
        for s in starts
            for nb in adj[s]
                if !visited[nb]
                    visited[nb] = true
                    push!(stack, nb)
                end
            end
        end
    end
    while !isempty(stack)
        cur = pop!(stack)
        for nb in adj[cur]
            if !visited[nb]
                visited[nb] = true
                push!(stack, nb)
            end
        end
    end
    return findall(visited)
end

"""
    ancestors(bn, nodes; include_self = false) -> Vector{Symbol}

Return the names of all ancestors of `nodes` (a single variable name/id or a collection of
names/ids) in the derived variable graph of `bn` (a [`BayesNet`](@ref) or
[`BayesModel`](@ref)), in variable part-id order.

By default (`include_self = false`), returns proper ancestors reachable via a directed path
of length at least 1 into some node in `nodes`. Pass `include_self = true` to include
`nodes` themselves. Throws [`UnknownVariableError`](@ref) for an unknown variable name.
"""
function ancestors(bn::AbstractBayesNet, nodes; include_self::Bool = false)
    pa, _ = _dag_adjacency(bn)
    starts = _resolve_var_ids(bn, nodes)
    ids = _traverse_ids(pa, starts; include_self = include_self)
    return Symbol[variable_name(bn, v) for v in ids]
end

"""
    descendants(bn, nodes; include_self = false) -> Vector{Symbol}

Return the names of all descendants of `nodes` (a single variable name/id or a collection
of names/ids) in the derived variable graph of `bn` (a [`BayesNet`](@ref) or
[`BayesModel`](@ref)), in variable part-id order.

By default (`include_self = false`), returns proper descendants reachable via a directed
path of length at least 1 from some node in `nodes`. Pass `include_self = true` to include
`nodes` themselves. Throws [`UnknownVariableError`](@ref) for an unknown variable name.
"""
function descendants(bn::AbstractBayesNet, nodes; include_self::Bool = false)
    _, ch = _dag_adjacency(bn)
    starts = _resolve_var_ids(bn, nodes)
    ids = _traverse_ids(ch, starts; include_self = include_self)
    return Symbol[variable_name(bn, v) for v in ids]
end

"""
    markov_blanket(bn, node) -> Vector{Symbol}

Return the Markov blanket of `node` (name or part id) in `bn` (a [`BayesNet`](@ref) or
[`BayesModel`](@ref)): the names of its parents, its children, and the other parents
(spouses) of its children, excluding `node` itself, in variable part-id order.

In any DAG, `node` is d-separated from all variables outside `markov_blanket(bn, node)`
given `markov_blanket(bn, node)` [KollerFriedman2009](@cite). Throws
[`UnknownVariableError`](@ref) for an unknown variable name.
"""
function markov_blanket(bn::AbstractBayesNet, node)
    pa, ch = _dag_adjacency(bn)
    v = _resolve_single_var_id(bn, node)
    n = length(pa)
    in_mb = falses(n)
    for p in pa[v]
        in_mb[p] = true
    end
    for c in ch[v]
        in_mb[c] = true
        for sp in pa[c]
            in_mb[sp] = true
        end
    end
    in_mb[v] = false
    return Symbol[variable_name(bn, i) for i in 1:n if in_mb[i]]
end

# Exact Bayes-Ball / Koller-Friedman Algorithm 3.1 (Reachable) on adjacency lists `pa`, `ch`.
function _d_separated_adj(
        pa::Vector{Vector{Int}}, ch::Vector{Vector{Int}},
        xs::Vector{Int}, ys::Vector{Int}, zs::Vector{Int}
    )
    (isempty(xs) || isempty(ys)) && return true
    n = length(pa)
    in_z = falses(n)
    for z in zs
        in_z[z] = true
    end
    in_y = falses(n)
    has_unblocked_y = false
    for y in ys
        if !in_z[y]
            in_y[y] = true
            has_unblocked_y = true
        end
    end
    has_unblocked_y || return true

    # Phase I: mark Z and all ancestors of Z (nodes that can activate a collider).
    anc_z = falses(n)
    for v in _traverse_ids(pa, zs; include_self = true)
        anc_z[v] = true
    end

    # Phase II: BFS over (node, direction) states.
    # dir == true  => :up   (arrived from child, or start of trail)
    # dir == false => :down (arrived from parent)
    visited_up = falses(n)
    visited_down = falses(n)
    queue = Tuple{Int, Bool}[]
    for x in xs
        in_z[x] && continue
        in_y[x] && return false
        if !visited_up[x]
            visited_up[x] = true
            push!(queue, (x, true))
        end
    end

    head = 1
    while head <= length(queue)
        v, going_up = queue[head]
        head += 1
        if !in_z[v] && in_y[v]
            return false
        end
        if going_up
            # Arrived from a child (or starting at X): unblocked if v ∉ Z.
            if !in_z[v]
                for p in pa[v]
                    if !visited_up[p]
                        visited_up[p] = true
                        push!(queue, (p, true))
                    end
                end
                for c in ch[v]
                    if !visited_down[c]
                        visited_down[c] = true
                        push!(queue, (c, false))
                    end
                end
            end
        else
            # Arrived from a parent: chain continues downward if v ∉ Z;
            # collider opens upward if v ∈ Z or a descendant of v is in Z (v ∈ anc_z).
            if !in_z[v]
                for c in ch[v]
                    if !visited_down[c]
                        visited_down[c] = true
                        push!(queue, (c, false))
                    end
                end
            end
            if anc_z[v]
                for p in pa[v]
                    if !visited_up[p]
                        visited_up[p] = true
                        push!(queue, (p, true))
                    end
                end
            end
        end
    end
    return true
end

"""
    d_separated(bn, X, Y, Z = Symbol[]) -> Bool

Test exact d-separation ``X \\perp_G Y \\mid Z`` in the DAG of `bn` (a [`BayesNet`](@ref)
or [`BayesModel`](@ref)) using the exact Bayes-Ball / Koller–Friedman reachability
algorithm [KollerFriedman2009](@cite) [Pearl2009](@cite).

`X`, `Y`, and `Z` may each be a single variable (`Symbol` or part id) or a collection
(`AbstractVector`, `AbstractSet`, or `Tuple`). Returns `true` if every path between `X`
and `Y` is blocked by `Z`, and `false` if an active trail connects `X` and `Y` given `Z`.
Throws [`CyclicBayesNetError`](@ref) if the graph is cyclic and
[`UnknownVariableError`](@ref) for an unknown variable name.

# Example

```jldoctest
julia> bn = reference_habitat_bn();

julia> d_separated(bn, :Climate, :Irrigation)
true

julia> d_separated(bn, :Climate, :Irrigation, :SoilMoisture)
false

julia> d_separated(bn, :Climate, :Occupancy, :Vegetation)
true
```
"""
function d_separated(bn::AbstractBayesNet, X, Y, Z = Symbol[])
    topological_order(bn)  # checks acyclicity (throws CyclicBayesNetError if cyclic)
    pa, ch = _dag_adjacency(bn)
    xs = _resolve_var_ids(bn, X)
    ys = _resolve_var_ids(bn, Y)
    zs = _resolve_var_ids(bn, Z)
    return _d_separated_adj(pa, ch, xs, ys, zs)
end
