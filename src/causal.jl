"""
Causal identification and adjustment criteria (Pearl 2009, Chapter 3): the back-door and
front-door criteria for identifying interventional distributions ``P(Y \\mid \\mathrm{do}(X))``
from observational distributions, verified against mutilated-graph hard interventions
([`do_intervention`](@ref)).
"""

# Mutilated adjacency lists obtained by deleting all outgoing edges from every node in `xs`.
function _delete_outgoing(pa::Vector{Vector{Int}}, ch::Vector{Vector{Int}}, xs::Vector{Int})
    n = length(pa)
    in_x = falses(n)
    for x in xs
        in_x[x] = true
    end
    pa_mut = [Int[p for p in pa[v] if !in_x[p]] for v in 1:n]
    ch_mut = [in_x[v] ? Int[] : copy(ch[v]) for v in 1:n]
    return pa_mut, ch_mut
end

# Check whether any directed path exists from `xs` to `ys` avoiding all nodes in `blocked`.
function _has_directed_path_avoiding(
        ch::Vector{Vector{Int}}, xs::Vector{Int},
        ys::Vector{Int}, blocked::Vector{Int}
    )
    n = length(ch)
    is_blocked = falses(n)
    for b in blocked
        is_blocked[b] = true
    end
    is_target = falses(n)
    for y in ys
        is_target[y] = true
    end
    visited = falses(n)
    stack = Int[]
    for x in xs
        is_blocked[x] && continue
        if !visited[x]
            visited[x] = true
            push!(stack, x)
        end
    end
    while !isempty(stack)
        cur = pop!(stack)
        for c in ch[cur]
            is_blocked[c] && continue
            is_target[c] && return true
            if !visited[c]
                visited[c] = true
                push!(stack, c)
            end
        end
    end
    return false
end

function _satisfies_backdoor_adj(
        pa::Vector{Vector{Int}}, ch::Vector{Vector{Int}},
        xs::Vector{Int}, ys::Vector{Int}, zs::Vector{Int}
    )
    (isempty(xs) || isempty(ys)) && return false
    xset = Set(xs)
    yset = Set(ys)
    zset = Set(zs)
    isempty(intersect(xset, yset)) || return false
    isempty(intersect(xset, zset)) || return false
    isempty(intersect(yset, zset)) || return false
    # Condition 1: no node in Z is a descendant of any node in X.
    desc_x = _traverse_ids(ch, xs; include_self = false)
    for d in desc_x
        d in zset && return false
    end
    # Condition 2: Z blocks all paths between X and Y that contain an arrow into X
    # (equivalently, X and Y are d-separated by Z in G with outgoing edges of X removed).
    pa_mut, ch_mut = _delete_outgoing(pa, ch, xs)
    return _d_separated_adj(pa_mut, ch_mut, xs, ys, zs)
end

"""
    satisfies_backdoor(bn, X, Y, Z) -> Bool

Test Pearl's back-door criterion for adjustment set `Z` relative to treatment `X` and
outcome `Y` in `bn` (a [`BayesNet`](@ref) or [`BayesModel`](@ref)) [Pearl2009](@cite).

`X`, `Y`, and `Z` may each be a single variable (`Symbol` or part id) or a collection
(`AbstractVector`, `AbstractSet`, or `Tuple`). Returns `true` if and only if:

1. `X`, `Y`, and `Z` are pairwise disjoint (with `X` and `Y` non-empty);
2. no node in `Z` is a descendant of any node in `X`; and
3. `Z` d-separates `X` from `Y` in the mutilated graph ``G_{\\underline{X}}`` obtained by
   deleting all outgoing edges from `X`.

Throws [`CyclicBayesNetError`](@ref) if the graph is cyclic and
[`UnknownVariableError`](@ref) for an unknown variable name.
"""
function satisfies_backdoor(bn::AbstractBayesNet, X, Y, Z)
    topological_order(bn)
    pa, ch = _dag_adjacency(bn)
    xs = _resolve_var_ids(bn, X)
    ys = _resolve_var_ids(bn, Y)
    zs = _resolve_var_ids(bn, Z)
    return _satisfies_backdoor_adj(pa, ch, xs, ys, zs)
end

satisfies_backdoor(m::BayesModel, X, Y, Z) = satisfies_backdoor(syntax(m), X, Y, Z)

function _minimize_backdoor(
        pa::Vector{Vector{Int}}, ch::Vector{Vector{Int}},
        xs::Vector{Int}, ys::Vector{Int}, zs::Vector{Int}
    )
    cur = sort!(copy(zs))
    i = 1
    while i <= length(cur)
        trial = vcat(cur[1:(i - 1)], cur[(i + 1):end])
        if _satisfies_backdoor_adj(pa, ch, xs, ys, trial)
            cur = trial
        else
            i += 1
        end
    end
    return cur
end

"""
    find_backdoor_set(bn, X, Y; minimal = false) -> Union{Vector{Symbol}, Nothing}

Find a valid back-door adjustment set `Z` for identifying the causal effect of `X` on `Y`
in `bn` (a [`BayesNet`](@ref) or [`BayesModel`](@ref)), or return `nothing` if no
back-door set exists [Pearl2009](@cite).

Prefers the empty set `Symbol[]` when there is no unblocked confounding, then the
non-descendant parent set ``\\mathrm{Pa}(X) \\setminus (X \\cup Y \\cup \\mathrm{De}(X))``,
and falls back to the complete constructive adjustment set
``\\mathrm{Anc}(X \\cup Y) \\setminus (X \\cup Y \\cup \\mathrm{De}(X))`` (which is
guaranteed to succeed whenever any back-door set exists). Pass `minimal = true` to prune
redundant adjustment variables.
"""
function find_backdoor_set(bn::AbstractBayesNet, X, Y; minimal::Bool = false)
    topological_order(bn)
    pa, ch = _dag_adjacency(bn)
    xs = _resolve_var_ids(bn, X)
    ys = _resolve_var_ids(bn, Y)
    (isempty(xs) || isempty(ys) || !isempty(intersect(xs, ys))) && return nothing

    # 1. Empty adjustment set (no confounding).
    _satisfies_backdoor_adj(pa, ch, xs, ys, Int[]) && return Symbol[]

    desc_x = Set(_traverse_ids(ch, xs; include_self = false))
    forbidden = union(Set(xs), Set(ys), desc_x)

    # 2. Parent adjustment set Pa(X) \ (X ∪ Y ∪ De(X)).
    pa_x = Int[]
    seen = Set{Int}()
    for x in xs, p in pa[x]
        if !(p in forbidden) && !(p in seen)
            push!(seen, p)
            push!(pa_x, p)
        end
    end
    sort!(pa_x)
    if _satisfies_backdoor_adj(pa, ch, xs, ys, pa_x)
        chosen = minimal ? _minimize_backdoor(pa, ch, xs, ys, pa_x) : pa_x
        return Symbol[variable_name(bn, v) for v in chosen]
    end

    # 3. Complete constructive set Anc(X ∪ Y) \ (X ∪ Y ∪ De(X)).
    anc_xy = _traverse_ids(pa, vcat(xs, ys); include_self = true)
    cand = sort!(Int[v for v in anc_xy if !(v in forbidden)])
    _satisfies_backdoor_adj(pa, ch, xs, ys, cand) || return nothing
    chosen = minimal ? _minimize_backdoor(pa, ch, xs, ys, cand) : cand
    return Symbol[variable_name(bn, v) for v in chosen]
end

find_backdoor_set(m::BayesModel, X, Y; kw...) = find_backdoor_set(syntax(m), X, Y; kw...)

function _satisfies_frontdoor_adj(
        pa::Vector{Vector{Int}}, ch::Vector{Vector{Int}},
        xs::Vector{Int}, ys::Vector{Int}, ms::Vector{Int}
    )
    (isempty(xs) || isempty(ys) || isempty(ms)) && return false
    xset = Set(xs)
    yset = Set(ys)
    mset = Set(ms)
    isempty(intersect(xset, yset)) || return false
    isempty(intersect(xset, mset)) || return false
    isempty(intersect(yset, mset)) || return false
    # Condition 1: M intercepts all directed paths from X to Y.
    _has_directed_path_avoiding(ch, xs, ys, ms) && return false
    # Condition 2: no unblocked back-door path from X to M.
    _satisfies_backdoor_adj(pa, ch, xs, ms, Int[]) || return false
    # Condition 3: all back-door paths from M to Y are blocked by X.
    return _satisfies_backdoor_adj(pa, ch, ms, ys, xs)
end

"""
    satisfies_frontdoor(bn, X, Y, M) -> Bool

Test Pearl's three front-door conditions for mediator set `M` relative to treatment `X` and
outcome `Y` in `bn` (a [`BayesNet`](@ref) or [`BayesModel`](@ref)) [Pearl2009](@cite):

1. `M` intercepts every directed path from `X` to `Y`;
2. there is no unblocked back-door path from `X` to `M` (i.e. `satisfies_backdoor(bn, X, M, Symbol[])`); and
3. every back-door path from `M` to `Y` is blocked by `X` (i.e. `satisfies_backdoor(bn, M, Y, X)`).

`X`, `Y`, and `M` may each be a single variable (`Symbol` or part id) or a collection.
Throws [`CyclicBayesNetError`](@ref) if the graph is cyclic and
[`UnknownVariableError`](@ref) for an unknown variable name.
"""
function satisfies_frontdoor(bn::AbstractBayesNet, X, Y, M)
    topological_order(bn)
    pa, ch = _dag_adjacency(bn)
    xs = _resolve_var_ids(bn, X)
    ys = _resolve_var_ids(bn, Y)
    ms = _resolve_var_ids(bn, M)
    return _satisfies_frontdoor_adj(pa, ch, xs, ys, ms)
end

satisfies_frontdoor(m::BayesModel, X, Y, M) = satisfies_frontdoor(syntax(m), X, Y, M)

function _minimize_frontdoor(
        pa::Vector{Vector{Int}}, ch::Vector{Vector{Int}},
        xs::Vector{Int}, ys::Vector{Int}, ms::Vector{Int}
    )
    cur = sort!(copy(ms))
    i = 1
    while i <= length(cur)
        length(cur) == 1 && break
        trial = vcat(cur[1:(i - 1)], cur[(i + 1):end])
        if _satisfies_frontdoor_adj(pa, ch, xs, ys, trial)
            cur = trial
        else
            i += 1
        end
    end
    return cur
end

"""
    find_frontdoor_set(bn, X, Y) -> Union{Vector{Symbol}, Nothing}

Find a valid front-door mediator set `M` for identifying the causal effect of `X` on `Y`
in `bn` (a [`BayesNet`](@ref) or [`BayesModel`](@ref)), or return `nothing` if no
front-door set exists [Pearl2009](@cite).
"""
function find_frontdoor_set(bn::AbstractBayesNet, X, Y)
    topological_order(bn)
    pa, ch = _dag_adjacency(bn)
    xs = _resolve_var_ids(bn, X)
    ys = _resolve_var_ids(bn, Y)
    (isempty(xs) || isempty(ys) || !isempty(intersect(xs, ys))) && return nothing
    # Direct edge X -> Y cannot be intercepted by any mediator disjoint from X and Y.
    yset = Set(ys)
    for x in xs, c in ch[x]
        c in yset && return nothing
    end
    desc_x = _traverse_ids(ch, xs; include_self = false)
    anc_y = _traverse_ids(pa, ys; include_self = false)
    forbidden = union(Set(xs), yset)
    on_directed = sort!(Int[v for v in intersect(desc_x, anc_y) if !(v in forbidden)])
    isempty(on_directed) && return nothing

    # Candidates that have no unblocked back-door path from X.
    no_bd = Int[w for w in on_directed if _satisfies_backdoor_adj(pa, ch, xs, [w], Int[])]
    isempty(no_bd) && return nothing

    # Try singletons first for compact mediator sets.
    for w in no_bd
        if _satisfies_frontdoor_adj(pa, ch, xs, ys, [w])
            return Symbol[variable_name(bn, w)]
        end
    end

    # Try the full candidate set and prune minimally.
    if _satisfies_frontdoor_adj(pa, ch, xs, ys, no_bd)
        chosen = _minimize_frontdoor(pa, ch, xs, ys, no_bd)
        return Symbol[variable_name(bn, v) for v in chosen]
    end

    # Try restricting further to nodes that individually satisfy condition 3.
    both = Int[w for w in no_bd if _satisfies_backdoor_adj(pa, ch, [w], ys, xs)]
    if !isempty(both) && _satisfies_frontdoor_adj(pa, ch, xs, ys, both)
        chosen = _minimize_frontdoor(pa, ch, xs, ys, both)
        return Symbol[variable_name(bn, v) for v in chosen]
    end
    return nothing
end

find_frontdoor_set(m::BayesModel, X, Y) = find_frontdoor_set(syntax(m), X, Y)

# Parse treatment specification: either variable(s) (returns full kernel X -> Y) or
# fixed state pair(s) (returns interventional state I -> Y).
function _parse_treatment(m::BayesModel, X::Symbol)
    return [X], nothing
end
function _parse_treatment(m::BayesModel, X::Pair{Symbol, Symbol})
    bn = syntax(m)
    _check_state(bn, X.first, X.second)
    return [X.first], [X]
end
function _parse_treatment(m::BayesModel, X::AbstractVector{Symbol})
    return collect(Symbol, X), nothing
end
function _parse_treatment(m::BayesModel, X::AbstractVector{<:Pair{Symbol, Symbol}})
    bn = syntax(m)
    ps = Pair{Symbol, Symbol}[]
    vars = Symbol[]
    for (k, s) in X
        _check_state(bn, k, s)
        push!(vars, k)
        push!(ps, k => s)
    end
    return vars, ps
end
function _parse_treatment(m::BayesModel, X::Union{AbstractSet{Symbol}, Tuple})
    return collect(Symbol, X), nothing
end

_as_symbol_vec(x::Symbol) = Symbol[x]
_as_symbol_vec(x::AbstractVector{Symbol}) = collect(Symbol, x)
_as_symbol_vec(x::Union{AbstractSet{Symbol}, Tuple}) = collect(Symbol, x)

"""
    backdoor_adjustment(m::BayesModel, X, Y, Z = nothing; max_states = DEFAULT_MAX_STATES, atol = DEFAULT_ATOL) -> FiniteKernel

Compute the interventional distribution ``P(Y \\mid \\mathrm{do}(X = x))`` from the
observational distribution of `m` via Pearl's back-door adjustment formula [Pearl2009](@cite):

```math
P(Y = y \\mid \\mathrm{do}(X = x)) = \\sum_z P(Y = y \\mid X = x, Z = z)\\, P(Z = z).
```

- When `X` is a variable name (`Symbol`) or collection of variable names, returns a
  `FiniteKernel` ``\\bigotimes X \\to \\bigotimes Y`` whose column at `x` is
  ``P(Y \\mid \\mathrm{do}(X = x))``.
- When `X` is a pair `:X => :x` (or vector of pairs), returns a state `FiniteKernel`
  ``I \\to \\bigotimes Y`` directly comparable to `marginal(do_intervention(m, X), Y)`.
- When `Z === nothing`, automatically locates an adjustment set with
  [`find_backdoor_set`](@ref).

Throws [`CausalIdentificationError`](@ref) if `Z` does not satisfy the back-door criterion
(or none exists) or if positivity fails (``P(Z = z) > 0`` with ``P(X = x, Z = z) = 0``).
"""
function backdoor_adjustment(
        m::BayesModel, X, Y, Z = nothing;
        max_states::Integer = DEFAULT_MAX_STATES,
        atol::Real = DEFAULT_ATOL
    )
    x_vars, fixed_x = _parse_treatment(m, X)
    y_vars = _as_symbol_vec(Y)
    z_vars = if Z === nothing
        found = find_backdoor_set(m, x_vars, y_vars)
        found === nothing &&
            throw(
            CausalIdentificationError(
                :backdoor, x_vars, y_vars,
                "no valid back-door adjustment set exists"
            )
        )
        found
    else
        _as_symbol_vec(Z)
    end
    satisfies_backdoor(m, x_vars, y_vars, z_vars) ||
        throw(
        CausalIdentificationError(
            :backdoor, x_vars, y_vars,
            "set $(z_vars) does not satisfy the back-door criterion"
        )
    )

    bn = syntax(m)
    nx = length(x_vars)
    ny = length(y_vars)
    nz = length(z_vars)

    obs_vars = vcat(y_vars, x_vars, z_vars)
    joint = marginal(
        m, obs_vars; evidence = Dict{Symbol, Symbol}(), max_states = max_states,
        atol = atol
    )
    J = joint.table
    y_dims = Tuple(nstates(bn, v) for v in y_vars)
    x_dims = Tuple(nstates(bn, v) for v in x_vars)
    z_dims = Tuple(nstates(bn, v) for v in z_vars)
    Y_space = FiniteSpace(FiniteAxis[axis(bn, v) for v in y_vars])
    X_space = FiniteSpace(FiniteAxis[axis(bn, v) for v in x_vars])

    target_x_indices = if fixed_x === nothing
        collect(CartesianIndices(x_dims))
    else
        ci = CartesianIndex(Tuple(findfirst(==(s), states(bn, v)) for (v, s) in fixed_x))
        [ci]
    end

    out_dims = fixed_x === nothing ? (y_dims..., x_dims...) : y_dims
    out = zeros(Float64, out_dims)

    if nz == 0
        for xci in target_x_indices
            px = 0.0
            for yci in CartesianIndices(y_dims)
                px += J[yci, xci]
            end
            px > 0.0 ||
                throw(
                CausalIdentificationError(
                    :positivity, x_vars, y_vars,
                    "positivity violated: P(X = x) = 0 for treatment index $(Tuple(xci))"
                )
            )
            for yci in CartesianIndices(y_dims)
                val = J[yci, xci] / px
                if fixed_x === nothing
                    out[yci, xci] = val
                else
                    out[yci] = val
                end
            end
        end
    else
        for zci in CartesianIndices(z_dims)
            pz = 0.0
            for xci in CartesianIndices(x_dims), yci in CartesianIndices(y_dims)
                pz += J[yci, xci, zci]
            end
            pz == 0.0 && continue
            for xci in target_x_indices
                pxz = 0.0
                for yci in CartesianIndices(y_dims)
                    pxz += J[yci, xci, zci]
                end
                pxz > 0.0 ||
                    throw(
                    CausalIdentificationError(
                        :positivity, x_vars, y_vars,
                        "positivity violated: P(Z = z) > 0 but P(X = x, Z = z) = 0 at X=$(Tuple(xci)), Z=$(Tuple(zci))"
                    )
                )
                weight = pz / pxz
                for yci in CartesianIndices(y_dims)
                    contrib = J[yci, xci, zci] * weight
                    if fixed_x === nothing
                        out[yci, xci] += contrib
                    else
                        out[yci] += contrib
                    end
                end
            end
        end
    end

    ker_atol = _joint_atol(atol, nparts(bn, :Mechanism))
    if fixed_x === nothing
        return FiniteKernel(X_space, Y_space, out; atol = ker_atol)
    end
    return FiniteKernel(FiniteSpace(), Y_space, out; atol = ker_atol)
end

"""
    frontdoor_adjustment(m::BayesModel, X, Y, M = nothing; max_states = DEFAULT_MAX_STATES, atol = DEFAULT_ATOL) -> FiniteKernel

Compute the interventional distribution ``P(Y \\mid \\mathrm{do}(X = x))`` from the
observational distribution of `m` via Pearl's front-door adjustment formula [Pearl2009](@cite):

```math
P(Y = y \\mid \\mathrm{do}(X = x)) = \\sum_m P(M = m \\mid X = x)
\\sum_{x'} P(Y = y \\mid X = x', M = m)\\, P(X = x').
```

- When `X` is a variable name (`Symbol`) or collection of variable names, returns a
  `FiniteKernel` ``\\bigotimes X \\to \\bigotimes Y``.
- When `X` is a pair `:X => :x` (or vector of pairs), returns a state `FiniteKernel`
  ``I \\to \\bigotimes Y`` directly comparable to `marginal(do_intervention(m, X), Y)`.
- When `M === nothing`, automatically locates a mediator set with
  [`find_frontdoor_set`](@ref).

Throws [`CausalIdentificationError`](@ref) if `M` does not satisfy the front-door criterion
(or none exists) or if positivity fails.
"""
function frontdoor_adjustment(
        m::BayesModel, X, Y, M = nothing;
        max_states::Integer = DEFAULT_MAX_STATES,
        atol::Real = DEFAULT_ATOL
    )
    x_vars, fixed_x = _parse_treatment(m, X)
    y_vars = _as_symbol_vec(Y)
    m_vars = if M === nothing
        found = find_frontdoor_set(m, x_vars, y_vars)
        found === nothing &&
            throw(
            CausalIdentificationError(
                :frontdoor, x_vars, y_vars,
                "no valid front-door mediator set exists"
            )
        )
        found
    else
        _as_symbol_vec(M)
    end
    satisfies_frontdoor(m, x_vars, y_vars, m_vars) ||
        throw(
        CausalIdentificationError(
            :frontdoor, x_vars, y_vars,
            "set $(m_vars) does not satisfy the front-door criterion"
        )
    )

    bn = syntax(m)
    obs_vars = vcat(y_vars, x_vars, m_vars)
    joint = marginal(
        m, obs_vars; evidence = Dict{Symbol, Symbol}(), max_states = max_states,
        atol = atol
    )
    J = joint.table
    y_dims = Tuple(nstates(bn, v) for v in y_vars)
    x_dims = Tuple(nstates(bn, v) for v in x_vars)
    m_dims = Tuple(nstates(bn, v) for v in m_vars)
    Y_space = FiniteSpace(FiniteAxis[axis(bn, v) for v in y_vars])
    X_space = FiniteSpace(FiniteAxis[axis(bn, v) for v in x_vars])

    # Precompute P(X = x) and P(X = x, M = m).
    px = zeros(Float64, x_dims)
    pxm = zeros(Float64, (x_dims..., m_dims...))
    for mci in CartesianIndices(m_dims), xci in CartesianIndices(x_dims)
        s = 0.0
        for yci in CartesianIndices(y_dims)
            s += J[yci, xci, mci]
        end
        pxm[xci, mci] = s
        px[xci] += s
    end

    target_x_indices = if fixed_x === nothing
        collect(CartesianIndices(x_dims))
    else
        ci = CartesianIndex(Tuple(findfirst(==(s), states(bn, v)) for (v, s) in fixed_x))
        [ci]
    end

    out_dims = fixed_x === nothing ? (y_dims..., x_dims...) : y_dims
    out = zeros(Float64, out_dims)

    for xci in target_x_indices
        px[xci] > 0.0 ||
            throw(
            CausalIdentificationError(
                :positivity, x_vars, y_vars,
                "positivity violated: P(X = x) = 0 for treatment index $(Tuple(xci))"
            )
        )
        for mci in CartesianIndices(m_dims)
            pm_given_x = pxm[xci, mci] / px[xci]
            pm_given_x == 0.0 && continue
            for xp_ci in CartesianIndices(x_dims)
                px[xp_ci] == 0.0 && continue
                pxm[xp_ci, mci] > 0.0 ||
                    throw(
                    CausalIdentificationError(
                        :positivity, x_vars, y_vars,
                        "positivity violated: P(X = x') > 0 and P(M = m | X = x) > 0, but P(X = x', M = m) = 0"
                    )
                )
                weight = pm_given_x * (px[xp_ci] / pxm[xp_ci, mci])
                for yci in CartesianIndices(y_dims)
                    contrib = J[yci, xp_ci, mci] * weight
                    if fixed_x === nothing
                        out[yci, xci] += contrib
                    else
                        out[yci] += contrib
                    end
                end
            end
        end
    end

    ker_atol = _joint_atol(atol, nparts(bn, :Mechanism))
    if fixed_x === nothing
        return FiniteKernel(X_space, Y_space, out; atol = ker_atol)
    end
    return FiniteKernel(FiniteSpace(), Y_space, out; atol = ker_atol)
end
