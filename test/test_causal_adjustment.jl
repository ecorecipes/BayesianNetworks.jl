using Random: MersenneTwister

@testset "Causal adjustment: back-door and front-door criteria" begin
    @testset "confounded back-door benchmark" begin
        # U -> X, U -> Y, X -> Y (classic confounder U)
        bn = bayesnet(
            :U => [:u0, :u1], :X => [:x0, :x1], :Y => [:y0, :y1];
            mechanisms = [:X => :U, :Y => (:X, :U)]
        )
        m = bind_cpt(
            BayesModel(bn),
            [
                :U => [0.4, 0.6],
                :X => [0.8 0.2; 0.25 0.75],
                :Y => reshape([0.9, 0.4, 0.6, 0.1, 0.1, 0.6, 0.4, 0.9], 2, 2, 2),
            ]
        )

        @test !satisfies_backdoor(bn, :X, :Y, Symbol[])
        @test satisfies_backdoor(bn, :X, :Y, :U)
        @test satisfies_backdoor(m, :X, :Y, [:U])
        @test !satisfies_backdoor(bn, :X, :Y, :X)
        @test !satisfies_backdoor(bn, :X, :Y, :Y)
        @test find_backdoor_set(bn, :X, :Y) == [:U]

        # Interventional distribution via back-door must equal exact mutilated-graph do!
        k_bd = backdoor_adjustment(m, :X, :Y, :U)
        k_auto = backdoor_adjustment(m, :X, :Y)
        @test k_bd ≈ k_auto
        for x in [:x0, :x1]
            p_do = marginal(do_intervention(m, :X => x), :Y)
            p_bd_single = backdoor_adjustment(m, :X => x, :Y, [:U])
            @test p_bd_single ≈ p_do
            for y in [:y0, :y1]
                @test isapprox(probability(k_bd, y, x), probability(p_do, y); atol = 1.0e-12)
            end
        end
        # Association differs from causation under confounding.
        @test !(conditional(m, :Y, :X) ≈ k_bd)

        # Invalid adjustment set raises CausalIdentificationError.
        @test_throws CausalIdentificationError backdoor_adjustment(m, :X, :Y, Symbol[])
    end

    @testset "M-bias and post-treatment descendant traps" begin
        # M-bias: U1 -> X, U1 -> M, U2 -> M, U2 -> Y, X -> Y
        mbias = bayesnet(
            :U1 => [:a, :b], :U2 => [:a, :b], :M => [:a, :b],
            :X => [:a, :b], :Y => [:a, :b];
            mechanisms = [:X => :U1, :M => (:U1, :U2), :Y => (:X, :U2)]
        )
        @test satisfies_backdoor(mbias, :X, :Y, Symbol[])
        @test !satisfies_backdoor(mbias, :X, :Y, :M)
        @test satisfies_backdoor(mbias, :X, :Y, [:M, :U1])
        @test satisfies_backdoor(mbias, :X, :Y, [:M, :U2])
        @test find_backdoor_set(mbias, :X, :Y) == Symbol[]

        # Post-treatment mediator: X -> W -> Y (W is descendant of X!)
        med = bayesnet(
            :X => [:a, :b], :W => [:a, :b], :Y => [:a, :b];
            mechanisms = [:W => :X, :Y => :W]
        )
        @test satisfies_backdoor(med, :X, :Y, Symbol[])
        @test !satisfies_backdoor(med, :X, :Y, :W)

        # Reverse causal edge Y -> X: no back-door set exists.
        rev = bayesnet(:X => [:a, :b], :Y => [:a, :b]; mechanisms = [:X => :Y])
        @test !satisfies_backdoor(rev, :X, :Y, Symbol[])
        @test find_backdoor_set(rev, :X, :Y) === nothing
    end

    @testset "front-door benchmark (Pearl Smoking -> Tar -> Cancer with latent U)" begin
        # U -> Smoking, U -> Cancer, Smoking -> Tar -> Cancer
        fd_bn = bayesnet(
            :U => [:g0, :g1],
            :Smoking => [:no, :yes],
            :Tar => [:low, :high],
            :Cancer => [:absent, :present];
            mechanisms = [
                :Smoking => :U,
                :Tar => :Smoking,
                :Cancer => (:Tar, :U),
            ]
        )
        cancer_cpt = zeros(2, 2, 2)  # (Tar, U, Cancer)
        cancer_cpt[1, 1, :] = [0.95, 0.05]
        cancer_cpt[1, 2, :] = [0.75, 0.25]
        cancer_cpt[2, 1, :] = [0.6, 0.4]
        cancer_cpt[2, 2, :] = [0.2, 0.8]
        fd_m = bind_cpt(
            BayesModel(fd_bn),
            [
                :U => [0.55, 0.45],
                :Smoking => [0.85 0.15; 0.2 0.8],
                :Tar => [0.9 0.1; 0.15 0.85],
                :Cancer => cancer_cpt,
            ]
        )

        @test satisfies_frontdoor(fd_bn, :Smoking, :Cancer, :Tar)
        @test satisfies_frontdoor(fd_m, :Smoking, :Cancer, [:Tar])
        @test !satisfies_frontdoor(fd_bn, :Smoking, :Cancer, :U)
        @test !satisfies_frontdoor(fd_bn, :Smoking, :Cancer, Symbol[])
        @test find_frontdoor_set(fd_bn, :Smoking, :Cancer) == [:Tar]

        # Exact equality between front-door adjustment, back-door adjustment (using U),
        # and mutilated-graph do intervention!
        k_fd = frontdoor_adjustment(fd_m, :Smoking, :Cancer, :Tar)
        k_fd_auto = frontdoor_adjustment(fd_m, :Smoking, :Cancer)
        k_bd = backdoor_adjustment(fd_m, :Smoking, :Cancer, :U)
        @test k_fd ≈ k_fd_auto
        @test k_fd ≈ k_bd
        for s in [:no, :yes]
            p_do = marginal(do_intervention(fd_m, :Smoking => s), :Cancer)
            p_fd = frontdoor_adjustment(fd_m, :Smoking => s, :Cancer, :Tar)
            @test p_fd ≈ p_do
            for c in [:absent, :present]
                @test isapprox(probability(k_fd, c, s), probability(p_do, c); atol = 1.0e-12)
            end
        end

        # Adding a direct edge Smoking -> Cancer breaks front-door Condition 1.
        fd_direct = bayesnet(
            :U => [:g0, :g1], :Smoking => [:no, :yes],
            :Tar => [:low, :high], :Cancer => [:absent, :present];
            mechanisms = [
                :Smoking => :U, :Tar => :Smoking,
                :Cancer => (:Tar, :U, :Smoking),
            ]
        )
        @test !satisfies_frontdoor(fd_direct, :Smoking, :Cancer, :Tar)
        @test find_frontdoor_set(fd_direct, :Smoking, :Cancer) === nothing

        # Confounding Tar by U breaks front-door Condition 2.
        fd_conf_m = bayesnet(
            :U => [:g0, :g1], :Smoking => [:no, :yes],
            :Tar => [:low, :high], :Cancer => [:absent, :present];
            mechanisms = [
                :Smoking => :U, :Tar => (:Smoking, :U),
                :Cancer => (:Tar, :U),
            ]
        )
        @test !satisfies_frontdoor(fd_conf_m, :Smoking, :Cancer, :Tar)
        @test find_frontdoor_set(fd_conf_m, :Smoking, :Cancer) === nothing

        # Invalid front-door set raises CausalIdentificationError.
        @test_throws CausalIdentificationError frontdoor_adjustment(
            fd_m, :Smoking,
            :Cancer, :U
        )
    end

    @testset "multi-mediator front-door and randomised back-door/front-door parity" begin
        # Parallel mediators X -> M1 -> Y, X -> M2 -> Y with U -> X, U -> Y
        par_bn = bayesnet(
            :U => [:u0, :u1], :X => [:x0, :x1],
            :M1 => [:a, :b], :M2 => [:a, :b], :Y => [:y0, :y1];
            mechanisms = [
                :X => :U, :M1 => :X, :M2 => :X,
                :Y => (:M1, :M2, :U),
            ]
        )
        @test !satisfies_frontdoor(par_bn, :X, :Y, :M1)
        @test !satisfies_frontdoor(par_bn, :X, :Y, :M2)
        @test satisfies_frontdoor(par_bn, :X, :Y, [:M1, :M2])
        @test Set(find_frontdoor_set(par_bn, :X, :Y)) == Set([:M1, :M2])

        rng = MersenneTwister(19)
        m = BayesModel(par_bn)
        for v in variable_names(par_bn)
            m = bind_kernel(m, v => random_kernel(rng, parent_space(m, v), space(m, v)))
        end
        k_fd = frontdoor_adjustment(m, :X, :Y)
        k_bd = backdoor_adjustment(m, :X, :Y)
        @test k_fd ≈ k_bd
        for x in [:x0, :x1]
            p_do = marginal(do_intervention(m, :X => x), :Y)
            for y in [:y0, :y1]
                @test isapprox(probability(k_fd, y, x), probability(p_do, y); atol = 1.0e-12)
            end
        end

        # Reference habitat model: back-door adjustment matches do_intervention.
        hab = reference_habitat_model()
        z_hab = find_backdoor_set(hab, :Vegetation, :Occupancy; minimal = true)
        @test z_hab == Symbol[]
        @test backdoor_adjustment(hab, :Vegetation => :dense, :Occupancy) ≈
            marginal(do_intervention(hab, :Vegetation => :dense), :Occupancy)
    end

    @testset "positivity violation" begin
        bn = bayesnet(
            :U => [:u0, :u1], :X => [:x0, :x1], :Y => [:y0, :y1];
            mechanisms = [:X => :U, :Y => (:X, :U)]
        )
        # Deterministic X = U violates positivity P(X = x1, U = u0) = 0 while P(U = u0) > 0.
        m = bind_cpt(
            BayesModel(bn),
            [
                :U => [0.5, 0.5],
                :X => [1.0 0.0; 0.0 1.0],
                :Y => reshape([0.8, 0.3, 0.5, 0.2, 0.2, 0.7, 0.5, 0.8], 2, 2, 2),
            ]
        )
        @test_throws CausalIdentificationError backdoor_adjustment(m, :X, :Y, :U)
    end
end
