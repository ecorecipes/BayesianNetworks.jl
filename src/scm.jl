"""
Structural Causal Models (SCMs) and Pearl's Rung-3 counterfactual inference (Abduction –
Action – Prediction; [Pearl2009](@cite), Chapters 7 and 9).

An SCM ``\\mathcal{M} = \\langle U, V, F, P(U) \\rangle`` pairs an acyclic endogenous
[`BayesNet`](@ref) ``V`` with discrete exogenous noise variables ``U`` having prior
distributions ``P(U)`` and deterministic structural equations
``V_i = f_i(\\mathrm{Pa}(V_i), U_{V_i})``. Both explicit SCMs (including semi-Markovian
models with shared latent confounders) and discrete [`BayesModel`](@ref)s lifted via exact
inverse-CDF quantile coupling, independent response functions, or Gumbel–Max sampling are
supported.
"""

"""
    StructuralCausalModel

A finite-state Structural Causal Model ``\\mathcal{M} = \\langle U, V, F, P(U) \\rangle``:

- `syntax::BayesNet`: the acyclic endogenous DAG and state spaces;
- `exogenous_order::Vector{Symbol}`: ordered exogenous noise variable names ``U``;
- `exogenous_priors::Dict{Symbol,FiniteKernel}`: prior distribution ``I \\to U_k`` for each
  exogenous variable;
- `exogenous_parents::Dict{Symbol,Vector{Symbol}}`: for each endogenous variable ``V_i``,
  the ordered exogenous variables entering its structural equation;
- `equations::Dict{Symbol,Any}`: deterministic structural equations
  ``f_i(\\mathrm{Pa}(V_i), U_{V_i}) \\to \\mathrm{states}(V_i)``;
- `tables::Dict{Symbol,Array{Int}}`: pre-tabulated state indices for fast exact evaluation.

Construct explicitly from a [`BayesNet`](@ref), exogenous priors, and structural equations,
or convert a discrete [`BayesModel`](@ref) with `StructuralCausalModel(m; mechanism = :inverse_cdf)`.
"""
struct StructuralCausalModel
    syntax::BayesNet
    exogenous_order::Vector{Symbol}
    exogenous_priors::Dict{Symbol,FiniteKernel}
    exogenous_parents::Dict{Symbol,Vector{Symbol}}
    equations::Dict{Symbol,Any}
    tables::Dict{Symbol,Array{Int}}
end

function _normalize_exog_prior(u::Symbol, val::FiniteKernel, atol::Real)
    isempty(val.dom) ||
        throw(ArgumentError("exogenous prior for :$u must be a state kernel with empty domain"))
    ndims(val.codom) == 1 ||
        throw(ArgumentError("exogenous prior for :$u must have exactly one codomain axis"))
    ax = only(factors(val.codom))
    ax.name == u ||
        throw(ArgumentError("exogenous prior axis name :$(ax.name) does not match :$u"))
    is_stochastic(val; atol=atol) ||
        throw(UnnormalizedKernelError(u, maximum(abs.(sum(val.table) .- 1.0)),
                                      Float64(atol)))
    return val
end

function _normalize_exog_prior(u::Symbol, val::Pair, atol::Real)
    st, probs = val
    ax = FiniteAxis(u, collect(Symbol, st))
    return state(FiniteSpace(ax), collect(Float64, probs); atol=atol)
end

function _tabulate_equation(bn::BayesNet, v::Symbol, pa_v::Vector{Symbol},
                            pa_u::Vector{Symbol}, exog_states::Dict{Symbol,Vector{Symbol}},
                            eq)
    v_states = states(bn, v)
    v_idx = Dict{Symbol,Int}(s => i for (i, s) in enumerate(v_states))
    arg_states = Vector{Vector{Symbol}}()
    for p in pa_v
        push!(arg_states, states(bn, p))
    end
    for u in pa_u
        push!(arg_states, exog_states[u])
    end
    dims = Tuple(length(s) for s in arg_states)
    table = Array{Int}(undef, dims)

    if eq isa Symbol
        haskey(v_idx, eq) || throw(UnknownStateError(v, eq))
        fill!(table, v_idx[eq])
        return table
    elseif eq isa AbstractArray{Symbol}
        size(eq) == dims ||
            throw(ArgumentError("structural equation table for :$v has size $(size(eq)), expected $dims"))
        for ci in CartesianIndices(dims)
            s = eq[ci]
            haskey(v_idx, s) || throw(UnknownStateError(v, s))
            table[ci] = v_idx[s]
        end
        return table
    elseif eq isa AbstractDict
        for ci in CartesianIndices(dims)
            key = ntuple(i -> arg_states[i][ci[i]], length(arg_states))
            val = if haskey(eq, key)
                eq[key]
            elseif length(key) == 1 && haskey(eq, key[1])
                eq[key[1]]
            else
                throw(ArgumentError("structural equation Dict for :$v is missing entry for $key"))
            end
            val isa Symbol ||
                throw(ArgumentError("structural equation for :$v must return a Symbol state, got $(typeof(val))"))
            haskey(v_idx, val) || throw(UnknownStateError(v, val))
            table[ci] = v_idx[val]
        end
        return table
    else
        for ci in CartesianIndices(dims)
            args = ntuple(i -> arg_states[i][ci[i]], length(arg_states))
            val = eq(args...)
            val isa Symbol ||
                throw(ArgumentError("structural equation for :$v must return a Symbol state, got $(typeof(val))"))
            haskey(v_idx, val) || throw(UnknownStateError(v, val))
            table[ci] = v_idx[val]
        end
        return table
    end
end

"""
    StructuralCausalModel(bn::BayesNet, exogenous_priors, equations;
                          exogenous_parents = Dict(), atol = DEFAULT_ATOL) -> StructuralCausalModel

Construct a [`StructuralCausalModel`](@ref) directly from an acyclic closed
[`BayesNet`](@ref), a dictionary of exogenous noise priors `exogenous_priors` (mapping each
exogenous name `:U` to a `FiniteKernel` state `I -> U` or a `states => probs` pair), and a
dictionary of deterministic `equations` mapping each endogenous variable `:V` to:

- a callable `f(pa_V..., pa_U...) -> state::Symbol` (endogenous parents in `input_position`
  order followed by exogenous parents in `exogenous_parents[:V]` order);
- an `Array{Symbol}` of shape `(nstates(Pa_V)..., nstates(Pa_U)...)`;
- a `Dict` keyed by tuples of parent/exogenous state symbols; or
- a constant `Symbol` state.

If `exogenous_parents` omits an endogenous variable `:V`, it defaults to `[Symbol(:U_, V)]`
when that exogenous variable exists in `exogenous_priors`, or `Symbol[]` otherwise.
"""
function StructuralCausalModel(bn::BayesNet,
                               exogenous_priors::AbstractDict{Symbol},
                               equations::AbstractDict{Symbol};
                               exogenous_parents::AbstractDict{Symbol}=Dict{Symbol,
                                                                            Vector{Symbol}}(),
                               atol::Real=DEFAULT_ATOL)
    validate(bn; closed=true, unique_names=true)
    bn_copy = deepcopy(bn)
    endo_names = variable_names(bn_copy)
    endo_set = Set(endo_names)

    exog_order = sort!(collect(Symbol, keys(exogenous_priors)))
    priors = Dict{Symbol,FiniteKernel}()
    exog_states = Dict{Symbol,Vector{Symbol}}()
    for u in exog_order
        u in endo_set &&
            throw(ArgumentError("exogenous variable :$u clashes with an endogenous variable"))
        k = _normalize_exog_prior(u, exogenous_priors[u], atol)
        priors[u] = k
        exog_states[u] = collect(Symbol, labels(only(factors(k.codom))))
    end

    exog_pa = Dict{Symbol,Vector{Symbol}}()
    eqs = Dict{Symbol,Any}()
    tables = Dict{Symbol,Array{Int}}()
    for v in endo_names
        haskey(equations, v) ||
            throw(ArgumentError("missing structural equation for endogenous variable :$v"))
        u_list = if haskey(exogenous_parents, v)
            raw = exogenous_parents[v]
            raw isa Symbol ? Symbol[raw] : collect(Symbol, raw)
        else
            default_u = Symbol(:U_, v)
            haskey(priors, default_u) ? Symbol[default_u] : Symbol[]
        end
        allunique(u_list) ||
            throw(ArgumentError("exogenous parents for :$v repeat: $u_list"))
        for u in u_list
            haskey(priors, u) ||
                throw(UnknownVariableError(u))
        end
        pa_v = Symbol[variable_name(bn_copy, p) for p in parents(bn_copy, v)]
        exog_pa[v] = u_list
        eqs[v] = equations[v]
        tables[v] = _tabulate_equation(bn_copy, v, pa_v, u_list, exog_states, equations[v])
    end
    return StructuralCausalModel(bn_copy, exog_order, priors, exog_pa, eqs, tables)
end

# Exact finite-partition inverse-CDF (comonotonic / quantile coupling) lift of a CPT.
function _inverse_cdf_lift(v::Symbol, v_states::Vector{Symbol},
                           pa_dims::Tuple, cpt_arr::Array{Float64})
    K = length(v_states)
    u_name = Symbol(:U_, v)
    # Gather cumulative probabilities F[c, k] for every parent configuration c.
    breaks = Float64[0.0, 1.0]
    cdf_slices = Dict{CartesianIndex,Vector{Float64}}()
    for c in CartesianIndices(pa_dims)
        cdf = Vector{Float64}(undef, K)
        acc = 0.0
        for k in 1:K
            acc += max(0.0, cpt_arr[c, k])
            cdf[k] = min(1.0, acc)
        end
        if acc > 0.0
            cdf ./= acc
            cdf[K] = 1.0
        else
            for k in 1:K
                cdf[k] = k / K
            end
        end
        cdf_slices[c] = cdf
        for k in 1:(K - 1)
            push!(breaks, cdf[k])
        end
    end
    sort!(breaks)
    uniq = Float64[breaks[1]]
    for b in breaks[2:end]
        if b - uniq[end] > 1e-14
            push!(uniq, b)
        end
    end
    uniq[end] = 1.0
    if length(uniq) < 2
        uniq = Float64[0.0, 1.0]
    end
    R = length(uniq) - 1
    u_states = Symbol[Symbol(:u, r) for r in 1:R]
    u_probs = Float64[uniq[r + 1] - uniq[r] for r in 1:R]
    u_probs ./= sum(u_probs)
    u_prior = state(FiniteSpace(FiniteAxis(u_name, u_states)), u_probs)

    tab_sym = Array{Symbol}(undef, (pa_dims..., R))
    tab_idx = Array{Int}(undef, (pa_dims..., R))
    for r in 1:R
        mid = 0.5 * (uniq[r] + uniq[r + 1])
        for c in CartesianIndices(pa_dims)
            cdf = cdf_slices[c]
            chosen = K
            for k in 1:K
                if mid < cdf[k]
                    chosen = k
                    break
                end
            end
            tab_idx[c, r] = chosen
            tab_sym[c, r] = v_states[chosen]
        end
    end
    return u_name, u_prior, tab_sym, tab_idx
end

# Exact independent response-function lift of a CPT (non-zero probability responses only).
function _independent_response_lift(v::Symbol, v_states::Vector{Symbol},
                                    pa_dims::Tuple, cpt_arr::Array{Float64},
                                    max_states::Integer)
    K = length(v_states)
    u_name = Symbol(:U_, v)
    configs = collect(CartesianIndices(pa_dims))
    M = length(configs)
    # Collect positive-probability states per parent configuration to avoid blowing up
    # on deterministic rows.
    pos_states = Vector{Vector{Tuple{Int,Float64}}}(undef, M)
    n_resp = big(1)
    for (i, c) in enumerate(configs)
        row = Tuple{Int,Float64}[]
        for k in 1:K
            p = cpt_arr[c, k]
            p > 0.0 && push!(row, (k, p))
        end
        isempty(row) && push!(row, (1, 1.0))
        pos_states[i] = row
        n_resp *= length(row)
    end
    n_resp <= max_states ||
        throw(ModelTooLargeError(Int(min(n_resp, typemax(Int))), Int(max_states)))
    R = Int(n_resp)
    u_states = Symbol[Symbol(:r, r) for r in 1:R]
    u_probs = Vector{Float64}(undef, R)
    tab_sym = Array{Symbol}(undef, (pa_dims..., R))
    tab_idx = Array{Int}(undef, (pa_dims..., R))
    r = 0
    for choice in Iterators.product(pos_states...)
        r += 1
        prob = 1.0
        for (i, (k, pk)) in enumerate(choice)
            prob *= pk
            c = configs[i]
            tab_idx[c, r] = k
            tab_sym[c, r] = v_states[k]
        end
        u_probs[r] = prob
    end
    u_probs ./= sum(u_probs)
    u_prior = state(FiniteSpace(FiniteAxis(u_name, u_states)), u_probs)
    return u_name, u_prior, tab_sym, tab_idx
end

# Gumbel-Max Monte Carlo discretization lift of a CPT (Oberst & Sontag 2019).
function _gumbel_max_lift(v::Symbol, v_states::Vector{Symbol},
                          pa_dims::Tuple, cpt_arr::Array{Float64},
                          n_samples::Integer, rng::AbstractRNG)
    K = length(v_states)
    R = Int(n_samples)
    R >= 1 || throw(ArgumentError("n_samples must be at least 1, got $n_samples"))
    u_name = Symbol(:U_, v)
    u_states = Symbol[Symbol(:g, r) for r in 1:R]
    u_probs = fill(1.0 / R, R)
    u_prior = state(FiniteSpace(FiniteAxis(u_name, u_states)), u_probs)
    tab_sym = Array{Symbol}(undef, (pa_dims..., R))
    tab_idx = Array{Int}(undef, (pa_dims..., R))
    gumbel = Vector{Float64}(undef, K)
    for r in 1:R
        for k in 1:K
            u = clamp(rand(rng), floatmin(Float64), 1.0 - eps(Float64))
            gumbel[k] = -log(-log(u))
        end
        for c in CartesianIndices(pa_dims)
            best_k = 1
            best_score = -Inf
            for k in 1:K
                p = cpt_arr[c, k]
                score = p > 0.0 ? log(p) + gumbel[k] : -Inf
                if score > best_score
                    best_score = score
                    best_k = k
                end
            end
            tab_idx[c, r] = best_k
            tab_sym[c, r] = v_states[best_k]
        end
    end
    return u_name, u_prior, tab_sym, tab_idx
end

"""
    StructuralCausalModel(m::BayesModel; mechanism = :inverse_cdf, n_samples = 1000,
                          rng = default_rng(), max_states = DEFAULT_MAX_STATES,
                          atol = DEFAULT_ATOL) -> StructuralCausalModel

Lift a closed discrete [`BayesModel`](@ref) into a [`StructuralCausalModel`](@ref) by
associating an independent exogenous noise variable ``U_V`` with each endogenous variable
``V``.

Because observational/interventional CPTs do not uniquely identify Rung-3 counterfactuals,
`mechanism` selects the functional coupling across parent configurations:

- `:inverse_cdf` (default): exact finite-partition inverse-CDF (comonotonic / quantile)
  coupling, partitioning ``[0, 1]`` at all cumulative CPT breakpoints. Reproduces every
  CPT entry exactly with zero sampling noise and yields monotonic counterfactuals for
  stochastically ordered CPTs;
- `:independent`: exact discrete response-function distribution with independent outcomes
  across parent configurations (guarded by `max_states`);
- `:gumbel_max`: Gumbel–Max structural equations discretised over `n_samples` i.i.d. Gumbel
  draws from `rng`.
"""
function StructuralCausalModel(m::BayesModel;
                               mechanism::Symbol=:inverse_cdf,
                               n_samples::Integer=1000,
                               rng::AbstractRNG=default_rng(),
                               max_states::Integer=DEFAULT_MAX_STATES,
                               atol::Real=DEFAULT_ATOL)
    mechanism in (:inverse_cdf, :independent, :gumbel_max) ||
        throw(ArgumentError("mechanism must be :inverse_cdf, :independent, or :gumbel_max, got :$mechanism"))
    validate(m; closed=true, unique_names=true, semantics=true, atol=atol)
    bn = deepcopy(syntax(m))
    order = topological_order(bn)

    exog_order = Symbol[]
    priors = Dict{Symbol,FiniteKernel}()
    exog_pa = Dict{Symbol,Vector{Symbol}}()
    eqs = Dict{Symbol,Any}()
    tables = Dict{Symbol,Array{Int}}()

    for vid in order
        v = variable_name(bn, vid)
        v_states = states(bn, vid)
        pa_ids = parents(bn, vid)
        pa_dims = Tuple(nstates(bn, p) for p in pa_ids)
        k = kernel(m, v)
        cpt_arr = convert(Array{Float64}, isempty(pa_ids) ? k.table : cpt(k))

        u_name, u_prior, tab_sym, tab_idx = if mechanism === :inverse_cdf
            _inverse_cdf_lift(v, v_states, pa_dims, cpt_arr)
        elseif mechanism === :independent
            _independent_response_lift(v, v_states, pa_dims, cpt_arr, max_states)
        else
            _gumbel_max_lift(v, v_states, pa_dims, cpt_arr, n_samples, rng)
        end

        push!(exog_order, u_name)
        priors[u_name] = u_prior
        exog_pa[v] = Symbol[u_name]
        eqs[v] = tab_sym
        tables[v] = tab_idx
    end
    return StructuralCausalModel(bn, exog_order, priors, exog_pa, eqs, tables)
end

syntax(scm::StructuralCausalModel) = scm.syntax

"""
    exogenous_priors(scm::StructuralCausalModel) -> Dict{Symbol, FiniteKernel}

The prior distributions ``P(U_k)`` over the exogenous noise variables of `scm`.
"""
exogenous_priors(scm::StructuralCausalModel) = scm.exogenous_priors

"""
    exogenous_parents(scm::StructuralCausalModel) -> Dict{Symbol, Vector{Symbol}}
    exogenous_parents(scm::StructuralCausalModel, v::Symbol) -> Vector{Symbol}

The exogenous variables entering the structural equation of each endogenous variable (or
of `v`).
"""
exogenous_parents(scm::StructuralCausalModel) = scm.exogenous_parents
function exogenous_parents(scm::StructuralCausalModel, v::Symbol)
    has_variable(scm.syntax, v) || throw(UnknownVariableError(v))
    return scm.exogenous_parents[v]
end

"""
    structural_equations(scm::StructuralCausalModel) -> Dict{Symbol, Any}

The deterministic structural equations ``f_i`` of `scm`, keyed by endogenous variable name.
"""
structural_equations(scm::StructuralCausalModel) = scm.equations

function Base.show(io::IO, scm::StructuralCausalModel)
    return print(io, "StructuralCausalModel(", nparts(scm.syntax, :Variable),
                 " endogenous, ", length(scm.exogenous_order), " exogenous)")
end

# Step 2 (Action): replace structural equations of intervened variables with constants.
function _normalize_iv_dict(bn::BayesNet, iv::Pair{Symbol,Symbol})
    _check_state(bn, iv.first, iv.second)
    return Dict{Symbol,Symbol}(iv.first => iv.second)
end
function _normalize_iv_dict(bn::BayesNet, ivs::AbstractVector{<:Pair{Symbol,Symbol}})
    d = Dict{Symbol,Symbol}()
    for (x, s) in ivs
        _check_state(bn, x, s)
        d[x] = s
    end
    return d
end
function _normalize_iv_dict(bn::BayesNet, ivs::AbstractDict{Symbol,Symbol})
    d = Dict{Symbol,Symbol}()
    for (x, s) in ivs
        _check_state(bn, x, s)
        d[x] = s
    end
    return d
end

function do_intervention(scm::StructuralCausalModel, iv::Pair{Symbol,Symbol})
    return do_intervention(scm, [iv])
end

function do_intervention(scm::StructuralCausalModel,
                         ivs::Union{AbstractVector{<:Pair{Symbol,Symbol}},
                                    AbstractDict{Symbol,Symbol}})
    iv_dict = _normalize_iv_dict(scm.syntax, ivs)
    isempty(iv_dict) && return scm
    new_syn = do_intervention(scm.syntax, collect(pairs(iv_dict)))
    new_exog_pa = Dict{Symbol,Vector{Symbol}}(k => copy(v)
                                              for (k, v) in scm.exogenous_parents)
    new_eqs = copy(scm.equations)
    new_tables = copy(scm.tables)
    for (x, s) in iv_dict
        idx = findfirst(==(s), states(new_syn, x))
        new_exog_pa[x] = Symbol[]
        new_eqs[x] = s
        new_tables[x] = fill(idx)
    end
    return StructuralCausalModel(new_syn, copy(scm.exogenous_order),
                                 copy(scm.exogenous_priors), new_exog_pa,
                                 new_eqs, new_tables)
end

# Fast deterministic evaluation plan for an SCM restricted to a topological variable list.
struct _SCMEvalPlan
    order::Vector{Int}          # endogenous variable part ids in topological order
    v_pa_pos::Vector{Vector{Int}}  # indices into `endo_vals` for each step
    u_pa_pos::Vector{Vector{Int}}  # indices into `u_vals` for each step
    tables::Vector{Array{Int}}
    strides::Vector{Vector{Int}}
end

function _build_eval_plan(scm::StructuralCausalModel, active_endo::Vector{Int},
                          u_pos::Dict{Symbol,Int})
    bn = scm.syntax
    n_endo = nparts(bn, :Variable)
    order_all = topological_order(bn)
    keep = Set(active_endo)
    order = Int[v for v in order_all if v in keep]
    v_pa_pos = Vector{Vector{Int}}(undef, length(order))
    u_pa_pos = Vector{Vector{Int}}(undef, length(order))
    tables = Vector{Array{Int}}(undef, length(order))
    strides = Vector{Vector{Int}}(undef, length(order))
    for (k, vid) in enumerate(order)
        vname = variable_name(bn, vid)
        v_pa_pos[k] = parents(bn, vid)
        u_pa_pos[k] = Int[u_pos[u] for u in scm.exogenous_parents[vname]]
        t = scm.tables[vname]
        tables[k] = t
        st = Vector{Int}(undef, ndims(t))
        acc = 1
        for d in 1:ndims(t)
            st[d] = acc
            acc *= size(t, d)
        end
        strides[k] = st
    end
    return _SCMEvalPlan(order, v_pa_pos, u_pa_pos, tables, strides)
end

@inline function _eval_plan!(endo_vals::Vector{Int}, plan::_SCMEvalPlan,
                             u_ci::CartesianIndex)
    @inbounds for k in eachindex(plan.order)
        idx = 1
        st = plan.strides[k]
        vpa = plan.v_pa_pos[k]
        upa = plan.u_pa_pos[k]
        nv = length(vpa)
        for j in 1:nv
            idx += st[j] * (endo_vals[vpa[j]] - 1)
        end
        for j in eachindex(upa)
            idx += st[nv + j] * (u_ci[upa[j]] - 1)
        end
        endo_vals[plan.order[k]] = plan.tables[k][idx]
    end
    return endo_vals
end

function _active_ancestors(bn::BayesNet, vars::Vector{Symbol})
    isempty(vars) && return Int[]
    pa, _ = _dag_adjacency(bn)
    starts = _resolve_var_ids(bn, vars)
    return _traverse_ids(pa, starts; include_self=true)
end

function _exog_info(scm::StructuralCausalModel, u_list::Vector{Symbol},
                    max_states::Integer)
    dims = Int[length(only(factors(scm.exogenous_priors[u].codom))) for u in u_list]
    total = prod(BigInt.(dims); init=big(1))
    total <= max_states ||
        throw(ModelTooLargeError(Int(min(total, typemax(Int))), Int(max_states)))
    probs = Vector{Vector{Float64}}(undef, length(u_list))
    axes = FiniteAxis[only(factors(scm.exogenous_priors[u].codom)) for u in u_list]
    for (i, u) in enumerate(u_list)
        probs[i] = vec(convert(Array{Float64}, scm.exogenous_priors[u].table))
    end
    return Tuple(dims), probs, axes
end

@inline function _u_prior_weight(u_probs::Vector{Vector{Float64}}, u_ci::CartesianIndex)
    w = 1.0
    @inbounds for i in eachindex(u_probs)
        w *= u_probs[i][u_ci[i]]
        w == 0.0 && return 0.0
    end
    return w
end

"""
    abduct(scm::StructuralCausalModel, evidence; active_only = false, max_states = DEFAULT_MAX_STATES) -> FiniteKernel

Execute Step 1 (Abduction) of Pearl's counterfactual algorithm: compute the exact posterior
distribution ``P(U \\mid E = e)`` over the exogenous noise variables of `scm` consistent
with factual `evidence` [Pearl2009](@cite).

`evidence` may be a `Dict{Symbol,Symbol}`, a vector of `:X => :x` pairs, or a single pair.
With `active_only = true`, restricts the returned exogenous space to the exogenous parents
of `ancestors(scm, keys(evidence); include_self = true)`. Throws
[`ImpossibleEvidenceError`](@ref) if the evidence has probability zero under `scm`, and
[`ModelTooLargeError`](@ref) if the exogenous state space exceeds `max_states`.
"""
function abduct(scm::StructuralCausalModel, evidence;
                active_only::Bool=false,
                max_states::Integer=DEFAULT_MAX_STATES)
    ev = _evidence_dict(evidence)
    bn = scm.syntax
    ev_pairs = Tuple{Int,Int}[]
    for (x, s) in ev
        vid = _check_state(bn, x, s)
        sid = findfirst(==(s), states(bn, vid))
        push!(ev_pairs, (vid, sid))
    end
    ev_vars = collect(Symbol, keys(ev))
    active_endo = _active_ancestors(bn, ev_vars)
    u_list = if active_only
        needed = Set{Symbol}()
        for vid in active_endo
            for u in scm.exogenous_parents[variable_name(bn, vid)]
                push!(needed, u)
            end
        end
        Symbol[u for u in scm.exogenous_order if u in needed]
    else
        copy(scm.exogenous_order)
    end

    u_dims, u_probs, u_axes = _exog_info(scm, u_list, max_states)
    u_pos = Dict{Symbol,Int}(u => i for (i, u) in enumerate(u_list))
    plan = _build_eval_plan(scm, active_endo, u_pos)

    out = zeros(Float64, u_dims)
    endo_vals = zeros(Int, nparts(bn, :Variable))
    Z = 0.0
    for u_ci in CartesianIndices(u_dims)
        w = _u_prior_weight(u_probs, u_ci)
        w == 0.0 && continue
        _eval_plan!(endo_vals, plan, u_ci)
        ok = true
        @inbounds for (vid, sid) in ev_pairs
            if endo_vals[vid] != sid
                ok = false
                break
            end
        end
        if ok
            out[u_ci] = w
            Z += w
        end
    end
    Z > 0.0 || throw(ImpossibleEvidenceError(ev))
    out ./= Z
    return FiniteKernel(FiniteSpace(), FiniteSpace(u_axes), out)
end

"""
    counterfactual(scm::StructuralCausalModel, query, intervention, evidence = Dict{Symbol,Symbol}();
                   max_states = DEFAULT_MAX_STATES) -> FiniteKernel

Evaluate a Rung-3 counterfactual query ``P(Q_{\\mathrm{do}(X = x)} \\mid E = e)`` via Pearl's
three-step Abduction – Action – Prediction algorithm [Pearl2009](@cite):

1. **Abduction**: condition the exogenous noise priors ``P(U)`` on the factual `evidence`
   ``E = e`` to obtain ``P(U \\mid E = e)``;
2. **Action**: construct the mutilated SCM ``\\mathcal{M}_{\\mathrm{do}(X = x)}`` by
   replacing the structural equations of the intervened variables with constants;
3. **Prediction**: push ``P(U \\mid E = e)`` forward through the mutilated structural
   equations to compute the posterior state kernel ``I \\to \\bigotimes Q``.

`query` is a variable name (`Symbol`) or vector of variable names; `intervention` and
`evidence` may each be a `:X => :x` pair, vector of pairs, or `Dict{Symbol,Symbol}`.
Irrelevant exogenous variables outside the causal ancestry of `evidence` and `query` are
pruned automatically. Throws [`ImpossibleEvidenceError`](@ref) when ``P(E = e) = 0``.
"""
function counterfactual(scm::StructuralCausalModel, query, intervention,
                        evidence=Dict{Symbol,Symbol}();
                        max_states::Integer=DEFAULT_MAX_STATES)
    q_vars = _as_symbol_vec(query)
    isempty(q_vars) && throw(ArgumentError("query must contain at least one variable"))
    allunique(q_vars) || throw(ArgumentError("query variables repeat: $q_vars"))
    bn = scm.syntax
    q_ids = Int[variable_id(bn, q) for q in q_vars]

    ev = _evidence_dict(evidence)
    ev_pairs = Tuple{Int,Int}[]
    for (x, s) in ev
        vid = _check_state(bn, x, s)
        sid = findfirst(==(s), states(bn, vid))
        push!(ev_pairs, (vid, sid))
    end

    # Step 2 (Action): mutilated SCM.
    scm_do = do_intervention(scm, intervention)

    # Prune exogenous variables to ancestors of evidence (factual) ∪ query (mutilated).
    ev_endo = _active_ancestors(bn, collect(Symbol, keys(ev)))
    q_endo = _active_ancestors(scm_do.syntax, q_vars)
    needed_u = Set{Symbol}()
    for vid in ev_endo
        for u in scm.exogenous_parents[variable_name(bn, vid)]
            push!(needed_u, u)
        end
    end
    for vid in q_endo
        for u in scm_do.exogenous_parents[variable_name(scm_do.syntax, vid)]
            push!(needed_u, u)
        end
    end
    u_list = Symbol[u for u in scm.exogenous_order if u in needed_u]
    u_dims, u_probs, _ = _exog_info(scm, u_list, max_states)
    u_pos = Dict{Symbol,Int}(u => i for (i, u) in enumerate(u_list))

    fact_plan = _build_eval_plan(scm, ev_endo, u_pos)
    cf_plan = _build_eval_plan(scm_do, q_endo, u_pos)

    q_dims = Tuple(nstates(bn, v) for v in q_ids)
    q_mass = zeros(Float64, q_dims)
    q_strides = Vector{Int}(undef, length(q_ids))
    let acc = 1
        for i in eachindex(q_ids)
            q_strides[i] = acc
            acc *= q_dims[i]
        end
    end

    n_endo = nparts(bn, :Variable)
    fact_vals = zeros(Int, n_endo)
    cf_vals = zeros(Int, n_endo)
    Z = 0.0

    # Steps 1 (Abduction) + 3 (Prediction).
    for u_ci in CartesianIndices(u_dims)
        w = _u_prior_weight(u_probs, u_ci)
        w == 0.0 && continue
        if !isempty(ev_pairs)
            _eval_plan!(fact_vals, fact_plan, u_ci)
            ok = true
            @inbounds for (vid, sid) in ev_pairs
                if fact_vals[vid] != sid
                    ok = false
                    break
                end
            end
            ok || continue
        end
        Z += w
        _eval_plan!(cf_vals, cf_plan, u_ci)
        q_lin = 1
        @inbounds for i in eachindex(q_ids)
            q_lin += q_strides[i] * (cf_vals[q_ids[i]] - 1)
        end
        q_mass[q_lin] += w
    end

    Z > 0.0 || throw(ImpossibleEvidenceError(ev))
    q_mass ./= Z
    Q_space = FiniteSpace(FiniteAxis[axis(bn, v) for v in q_ids])
    return FiniteKernel(FiniteSpace(), Q_space, q_mass)
end

function _resolve_alt_state(bn::BayesNet, var::Symbol, state::Symbol,
                            alt::Union{Nothing,Symbol})
    _check_state(bn, var, state)
    sts = states(bn, var)
    if alt !== nothing
        _check_state(bn, var, alt)
        alt == state &&
            throw(ArgumentError("alternative state for :$var must differ from :$state"))
        return alt
    end
    length(sts) == 2 ||
        throw(ArgumentError("variable :$var has $(length(sts)) states; supply an explicit alternative state"))
    return sts[1] == state ? sts[2] : sts[1]
end

"""
    probability_of_necessity(scm::StructuralCausalModel, cause::Pair{Symbol,Symbol},
                             effect::Pair{Symbol,Symbol}; cause_alt = nothing,
                             max_states = DEFAULT_MAX_STATES) -> Float64

Pearl's Probability of Necessity (PN; [Pearl2009](@cite), Definition 9.2.1):

```math
\\mathrm{PN} = P(Y_{x'} \\neq y \\mid X = x, Y = y),
```

the probability that `effect` (`Y = y`) would not have occurred had `cause` taken the
counterfactual value `cause_alt` (`X = x'`), given that both `X = x` and `Y = y` actually
occurred. For binary `X`, `cause_alt` defaults to the other state of `X`.
"""
function probability_of_necessity(scm::StructuralCausalModel,
                                  cause::Pair{Symbol,Symbol},
                                  effect::Pair{Symbol,Symbol};
                                  cause_alt::Union{Nothing,Symbol}=nothing,
                                  max_states::Integer=DEFAULT_MAX_STATES)
    x_var, x_val = cause
    y_var, y_val = effect
    x_alt = _resolve_alt_state(scm.syntax, x_var, x_val, cause_alt)
    _check_state(scm.syntax, y_var, y_val)
    cf = counterfactual(scm, y_var, x_var => x_alt, Dict(x_var => x_val, y_var => y_val);
                        max_states=max_states)
    return 1.0 - probability(cf, y_val)
end

"""
    probability_of_sufficiency(scm::StructuralCausalModel, cause::Pair{Symbol,Symbol},
                               effect::Pair{Symbol,Symbol}; cause_alt = nothing,
                               effect_alt = nothing,
                               max_states = DEFAULT_MAX_STATES) -> Float64

Pearl's Probability of Sufficiency (PS; [Pearl2009](@cite), Definition 9.2.2):

```math
\\mathrm{PS} = P(Y_{x} = y \\mid X = x', Y = y'),
```

the probability that intervening to set `X = x` would produce `Y = y` in a situation where
actually `X = x'` and `Y = y'`. For binary `X` and `Y`, `cause_alt` and `effect_alt`
default to the complementary states.
"""
function probability_of_sufficiency(scm::StructuralCausalModel,
                                    cause::Pair{Symbol,Symbol},
                                    effect::Pair{Symbol,Symbol};
                                    cause_alt::Union{Nothing,Symbol}=nothing,
                                    effect_alt::Union{Nothing,Symbol}=nothing,
                                    max_states::Integer=DEFAULT_MAX_STATES)
    x_var, x_val = cause
    y_var, y_val = effect
    x_alt = _resolve_alt_state(scm.syntax, x_var, x_val, cause_alt)
    y_alt = _resolve_alt_state(scm.syntax, y_var, y_val, effect_alt)
    cf = counterfactual(scm, y_var, x_var => x_val, Dict(x_var => x_alt, y_var => y_alt);
                        max_states=max_states)
    return probability(cf, y_val)
end

"""
    probability_of_necessity_and_sufficiency(scm::StructuralCausalModel,
                                             cause::Pair{Symbol,Symbol},
                                             effect::Pair{Symbol,Symbol};
                                             cause_alt = nothing,
                                             max_states = DEFAULT_MAX_STATES) -> Float64

Pearl's Probability of Necessity and Sufficiency (PNS; [Pearl2009](@cite), Definition 9.2.3):

```math
\\mathrm{PNS} = P(Y_{x} = y,\\, Y_{x'} \\neq y),
```

evaluated jointly across both counterfactual worlds ``\\mathrm{do}(X = x)`` and
``\\mathrm{do}(X = x')`` sharing the same exogenous noise ``U``. For binary `X` and `Y`,
satisfies ``\\mathrm{PNS} = P(X=x, Y=y)\\,\\mathrm{PN} + P(X=x', Y=y')\\,\\mathrm{PS}``.
"""
function probability_of_necessity_and_sufficiency(scm::StructuralCausalModel,
                                                  cause::Pair{Symbol,Symbol},
                                                  effect::Pair{Symbol,Symbol};
                                                  cause_alt::Union{Nothing,Symbol}=nothing,
                                                  max_states::Integer=DEFAULT_MAX_STATES)
    x_var, x_val = cause
    y_var, y_val = effect
    bn = scm.syntax
    x_alt = _resolve_alt_state(bn, x_var, x_val, cause_alt)
    y_id = _check_state(bn, y_var, y_val)
    y_target = findfirst(==(y_val), states(bn, y_id))

    scm_x = do_intervention(scm, x_var => x_val)
    scm_xp = do_intervention(scm, x_var => x_alt)

    q_endo = _active_ancestors(scm_x.syntax, [y_var])
    needed_u = Set{Symbol}()
    for vid in q_endo
        vname = variable_name(scm_x.syntax, vid)
        for u in scm_x.exogenous_parents[vname]
            push!(needed_u, u)
        end
    end
    u_list = Symbol[u for u in scm.exogenous_order if u in needed_u]
    u_dims, u_probs, _ = _exog_info(scm, u_list, max_states)
    u_pos = Dict{Symbol,Int}(u => i for (i, u) in enumerate(u_list))

    plan_x = _build_eval_plan(scm_x, q_endo, u_pos)
    plan_xp = _build_eval_plan(scm_xp, q_endo, u_pos)

    n_endo = nparts(bn, :Variable)
    vals_x = zeros(Int, n_endo)
    vals_xp = zeros(Int, n_endo)
    pns = 0.0
    for u_ci in CartesianIndices(u_dims)
        w = _u_prior_weight(u_probs, u_ci)
        w == 0.0 && continue
        _eval_plan!(vals_x, plan_x, u_ci)
        vals_x[y_id] == y_target || continue
        _eval_plan!(vals_xp, plan_xp, u_ci)
        vals_xp[y_id] != y_target && (pns += w)
    end
    return pns
end
