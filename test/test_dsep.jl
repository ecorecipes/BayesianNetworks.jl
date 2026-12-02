using Random: MersenneTwister

# Independent reference implementation of Lauritzen's moralised ancestral graph criterion
# to cross-check the Bayes-Ball / Koller-Friedman reachability algorithm on random DAGs.
function _lauritzen_d_separated(
        bn::BayesNet, xs::Vector{Symbol}, ys::Vector{Symbol},
        zs::Vector{Symbol}
    )
    (isempty(xs) || isempty(ys)) && return true
    zset = Set(zs)
    for x in xs
        (x in ys && !(x in zset)) && return false
    end
    anc = Set(ancestors(bn, vcat(xs, ys, zs); include_self = true))
    n = nparts(bn, :Variable)
    id_of = Dict(variable_name(bn, v) => v for v in 1:n)
    anc_ids = Set(id_of[a] for a in anc)
    adj = [Int[] for _ in 1:n]
    link!(u, v) = (u == v && return; push!(adj[u], v); push!(adj[v], u))
    for v in anc_ids
        ps = [p for p in parents(bn, v) if p in anc_ids]
        for p in ps
            link!(p, v)
        end
        for i in 1:(length(ps) - 1), j in (i + 1):length(ps)
            link!(ps[i], ps[j])
        end
    end
    blocked = Set(id_of[z] for z in zs)
    targets = Set(id_of[y] for y in ys if !(id_of[y] in blocked))
    visited = falses(n)
    queue = Int[]
    for x in xs
        xi = id_of[x]
        if !(xi in blocked) && !visited[xi]
            visited[xi] = true
            push!(queue, xi)
        end
    end
    head = 1
    while head <= length(queue)
        cur = queue[head]
        head += 1
        cur in targets && return false
        for nb in adj[cur]
            if !(nb in blocked) && !visited[nb]
                visited[nb] = true
                push!(queue, nb)
            end
        end
    end
    return true
end

@testset "d-separation, ancestors, descendants, and Markov blanket" begin
    @testset "reference habitat network" begin
        bn = reference_habitat_bn()
        m = reference_habitat_model()

        # Ancestors and descendants (proper vs include_self).
        @test Set(ancestors(bn, :Occupancy)) ==
            Set(
            [
                :Climate, :Irrigation, :SoilMoisture, :GrazingPressure, :Vegetation,
                :HabitatQuality,
            ]
        )
        @test Set(ancestors(bn, :Occupancy; include_self = true)) ==
            Set(variable_names(bn))
        @test isempty(ancestors(bn, :Climate))
        @test Set(descendants(bn, :Climate)) ==
            Set([:SoilMoisture, :Vegetation, :HabitatQuality, :Occupancy])
        @test Set(descendants(bn, [:Climate, :GrazingPressure])) ==
            Set([:SoilMoisture, :Vegetation, :HabitatQuality, :Occupancy])
        @test isempty(descendants(bn, :Occupancy))

        # Markov blanket: parents, children, and spouses of children.
        @test Set(markov_blanket(bn, :Climate)) == Set([:SoilMoisture, :Irrigation])
        @test Set(markov_blanket(bn, :SoilMoisture)) ==
            Set([:Climate, :Irrigation, :Vegetation, :GrazingPressure])
        @test Set(markov_blanket(bn, :Occupancy)) == Set([:HabitatQuality])

        # Every node is d-separated from all non-blanket nodes given its Markov blanket.
        all_vars = variable_names(bn)
        for v in all_vars
            mb = markov_blanket(bn, v)
            outside = setdiff(all_vars, vcat([v], mb))
            @test d_separated(bn, v, outside, mb)
            @test d_separated(m, v, outside, mb)
        end

        # Colliders, chains, and collider descendants.
        @test d_separated(bn, :Climate, :Irrigation)
        @test d_separated(bn, :Climate, :Irrigation, Symbol[])
        @test !d_separated(bn, :Climate, :Irrigation, :SoilMoisture)
        @test !d_separated(bn, :Climate, :Irrigation, :Occupancy)  # collider descendant!
        @test !d_separated(bn, :Climate, :GrazingPressure, :Vegetation)
        @test d_separated(bn, :Climate, :GrazingPressure)
        @test d_separated(bn, :Climate, :Occupancy, :Vegetation)
        @test d_separated(bn, :Climate, :Occupancy, Set([:SoilMoisture]))
        @test d_separated(
            bn, [:Climate, :Irrigation], [:HabitatQuality, :Occupancy],
            [:Vegetation]
        )

        # BayesModel forwarding.
        @test ancestors(m, :SoilMoisture) == ancestors(bn, :SoilMoisture)
        @test descendants(m, :SoilMoisture) == descendants(bn, :SoilMoisture)
        @test markov_blanket(m, :SoilMoisture) == markov_blanket(bn, :SoilMoisture)
    end

    @testset "canonical triples and M-bias" begin
        # Chain X -> Y -> Z
        chain = bayesnet(
            :X => [:a, :b], :Y => [:a, :b], :Z => [:a, :b];
            mechanisms = [:Y => :X, :Z => :Y]
        )
        @test !d_separated(chain, :X, :Z)
        @test d_separated(chain, :X, :Z, :Y)

        # Fork X <- Y -> Z
        fork = bayesnet(
            :X => [:a, :b], :Y => [:a, :b], :Z => [:a, :b];
            mechanisms = [:X => :Y, :Z => :Y]
        )
        @test !d_separated(fork, :X, :Z)
        @test d_separated(fork, :X, :Z, :Y)

        # Collider X -> Y <- Z with descendant Y -> D
        col = bayesnet(
            :X => [:a, :b], :Y => [:a, :b], :Z => [:a, :b], :D => [:a, :b];
            mechanisms = [:Y => (:X, :Z), :D => :Y]
        )
        @test d_separated(col, :X, :Z)
        @test !d_separated(col, :X, :Z, :Y)
        @test !d_separated(col, :X, :Z, :D)

        # M-bias: U1 -> X, U1 -> M, U2 -> M, U2 -> Y
        mbias = bayesnet(
            :U1 => [:a, :b], :U2 => [:a, :b], :X => [:a, :b], :M => [:a, :b],
            :Y => [:a, :b];
            mechanisms = [:X => :U1, :M => (:U1, :U2), :Y => :U2]
        )
        @test d_separated(mbias, :X, :Y)
        @test !d_separated(mbias, :X, :Y, :M)
        @test d_separated(mbias, :X, :Y, [:M, :U1])
        @test d_separated(mbias, :X, :Y, [:M, :U2])

        # Edge cases: empty sets, self-conditioning.
        @test d_separated(chain, Symbol[], [:Z], Symbol[])
        @test d_separated(chain, [:X], Symbol[], Symbol[])
        @test !d_separated(chain, :X, :X, Symbol[])
        @test d_separated(chain, :X, :X, :X)
        @test d_separated(chain, :X, :Z, :X)
    end

    @testset "error handling" begin
        bn = reference_habitat_bn()
        @test_throws UnknownVariableError ancestors(bn, :NoSuch)
        @test_throws UnknownVariableError descendants(bn, :NoSuch)
        @test_throws UnknownVariableError markov_blanket(bn, :NoSuch)
        @test_throws UnknownVariableError d_separated(bn, :NoSuch, :Occupancy)
        @test_throws UnknownVariableError d_separated(bn, :Climate, :Occupancy, :NoSuch)

        cyc = bayesnet(:A => [:a], :B => [:b]; mechanisms = [:A => :B, :B => :A])
        @test_throws CyclicBayesNetError d_separated(cyc, :A, :B)
    end

    @testset "agreement with Lauritzen moralised ancestral oracle on random DAGs" begin
        rng = MersenneTwister(2026)
        for trial in 1:25
            nv_ = rand(rng, 5:8)
            nms = Symbol[Symbol(:V, i) for i in 1:nv_]
            mechs = Pair{Symbol, Any}[]
            for i in 1:nv_
                pa = Symbol[nms[j] for j in 1:(i - 1) if rand(rng) < 0.35]
                isempty(pa) || push!(mechs, nms[i] => pa)
            end
            bn = bayesnet((nm => [:s0, :s1] for nm in nms)...; mechanisms = mechs)
            for _ in 1:15
                perm = nms[sortperm(rand(rng, nv_))]
                nx = rand(rng, 1:2)
                ny = rand(rng, 1:2)
                nz = rand(rng, 0:min(3, nv_ - nx - ny))
                xs = perm[1:nx]
                ys = perm[(nx + 1):(nx + ny)]
                zs = nz == 0 ? Symbol[] : perm[(nx + ny + 1):(nx + ny + nz)]
                @test d_separated(bn, xs, ys, zs) == _lauritzen_d_separated(bn, xs, ys, zs)
            end
        end
    end
end
