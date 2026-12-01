using Random: MersenneTwister

@testset "Structural Causal Models and Rung-3 Counterfactuals" begin
    @testset "Pearl Firing Squad benchmark (deterministic and noisy Rifleman A)" begin
        # Court (U_C) -> Captain (C) -> Rifleman A (A), Rifleman B (B) -> Prisoner Dead (D)
        # Noisy variant: Rifleman A also has exogenous nervousness U_A that makes A shoot
        # independently with probability q = 0.05.
        bn = bayesnet(:Captain => [:wait, :fire],
                      :A => [:hold, :shoot],
                      :B => [:hold, :shoot],
                      :Dead => [:alive, :dead];
                      mechanisms=[:A => :Captain, :B => :Captain, :Dead => (:A, :B)])

        # 1. Classic deterministic firing squad (U_C = court order with p = 0.2).
        scm_det = StructuralCausalModel(bn,
                                        Dict(:U_Court => ([:no_order, :order] => [0.8, 0.2])),
                                        Dict(:Captain => (u -> u == :order ? :fire : :wait),
                                             :A => (c -> c == :fire ? :shoot : :hold),
                                             :B => (c -> c == :fire ? :shoot : :hold),
                                             :Dead => ((a, b) -> (a == :shoot ||
                                                                  b == :shoot) ?
                                                                 :dead : :alive));
                                        exogenous_parents=Dict(:Captain => [:U_Court],
                                                               :A => Symbol[],
                                                               :B => Symbol[],
                                                               :Dead => Symbol[]))

        # Abduction: given Dead = dead, Court must have ordered execution with prob 1.
        u_post = abduct(scm_det, :Dead => :dead)
        @test isapprox(probability(u_post, :order), 1.0; atol=1e-12)

        # Counterfactual 1: Given Prisoner is dead, if Rifleman A had held fire, Prisoner
        # would STILL be dead with probability 1 (because Rifleman B also shot!).
        cf_A = counterfactual(scm_det, :Dead, :A => :hold, :Dead => :dead)
        @test isapprox(probability(cf_A, :dead), 1.0; atol=1e-12)
        @test isapprox(probability(cf_A, :alive), 0.0; atol=1e-12)

        # Counterfactual 2: Given Prisoner is dead, if Captain had waited, Prisoner would
        # be ALIVE with probability 1!
        cf_C = counterfactual(scm_det, :Dead, :Captain => :wait, :Dead => :dead)
        @test isapprox(probability(cf_C, :alive), 1.0; atol=1e-12)
        @test isapprox(probability_of_necessity(scm_det, :Captain => :fire, :Dead => :dead),
                       1.0; atol=1e-12)
        @test isapprox(probability_of_sufficiency(scm_det, :Captain => :fire,
                                                  :Dead => :dead), 1.0; atol=1e-12)
        @test isapprox(probability_of_necessity_and_sufficiency(scm_det, :Captain => :fire,
                                                                :Dead => :dead), 1.0;
                       atol=1e-12)
        # Rifleman A was sufficient (if A shoots, prisoner dies), but NOT necessary!
        @test isapprox(probability_of_necessity(scm_det, :A => :shoot, :Dead => :dead), 0.0;
                       atol=1e-12)
        @test isapprox(probability_of_sufficiency(scm_det, :A => :shoot, :Dead => :dead),
                       1.0; atol=1e-12)

        # 2. Noisy Rifleman A variant: Court orders with p = 0.2, A shoots nervously with q = 0.05.
        p_court = 0.2
        q_nervous = 0.05
        scm_noisy = StructuralCausalModel(bn,
                                          Dict(:U_Court => ([:no_order, :order] => [1 -
                                                                                    p_court,
                                                                                    p_court]),
                                               :U_A => ([:calm, :nervous] => [1 - q_nervous,
                                                                              q_nervous])),
                                          Dict(:Captain => (u -> u == :order ? :fire : :wait),
                                               :A => ((c, ua) -> (c == :fire ||
                                                                  ua == :nervous) ?
                                                                 :shoot : :hold),
                                               :B => (c -> c == :fire ? :shoot : :hold),
                                               :Dead => ((a, b) -> (a == :shoot ||
                                                                    b == :shoot) ?
                                                                   :dead : :alive));
                                          exogenous_parents=Dict(:Captain => [:U_Court],
                                                                 :A => [:U_A],
                                                                 :B => Symbol[],
                                                                 :Dead => Symbol[]))
        # Analytical formula:
        # P(Dead = dead) = p_court + (1 - p_court) * q_nervous
        # Prisoner survives under do(A = hold) iff U_Court = no_order & U_A = nervous
        # => P(Dead_{A=hold} = alive | Dead = dead) = ((1 - p_court) * q_nervous) / (p_court + (1 - p_court) * q_nervous)
        expected_alive = ((1 - p_court) * q_nervous) /
                         (p_court + (1 - p_court) * q_nervous)
        cf_noisy = counterfactual(scm_noisy, :Dead, :A => :hold, :Dead => :dead)
        @test isapprox(probability(cf_noisy, :alive), expected_alive; atol=1e-12)
        @test isapprox(probability_of_necessity(scm_noisy, :A => :shoot, :Dead => :dead),
                       expected_alive; atol=1e-12)
    end

    @testset "BayesModel lift (:inverse_cdf), monotonicity PN/PS/PNS, and Pearl's Lemma 9.2.6" begin
        # Binary treatment X -> binary recovery Y with P(Y=recovered | X=control) = 0.2,
        # P(Y=recovered | X=treated) = 0.7 (monotone: p1 > p0).
        p0, p1 = 0.2, 0.7
        px = 0.4
        bn = bayesnet(:X => [:control, :treated], :Y => [:unrecovered, :recovered];
                      mechanisms=[:Y => :X])
        m = bind_cpt(BayesModel(bn),
                     [:X => [1 - px, px], :Y => [1-p0 p0; 1-p1 p1]])
        scm = StructuralCausalModel(m; mechanism=:inverse_cdf)

        # Observational and interventional distributions match BayesModel exactly.
        @test counterfactual(scm, :Y, Pair{Symbol,Symbol}[]) ≈ marginal(m, :Y)
        for x in [:control, :treated]
            @test counterfactual(scm, :Y, :X => x) ≈
                  marginal(do_intervention(m, :X => x), :Y)
        end

        # Exact Pearl Theorem 9.2.15 monotonicity formulas for PN, PS, PNS.
        pn = probability_of_necessity(scm, :X => :treated, :Y => :recovered)
        ps = probability_of_sufficiency(scm, :X => :treated, :Y => :recovered)
        pns = probability_of_necessity_and_sufficiency(scm, :X => :treated,
                                                       :Y => :recovered)
        @test isapprox(pns, p1 - p0; atol=1e-12)
        @test isapprox(pn, (p1 - p0) / p1; atol=1e-12)
        @test isapprox(ps, (p1 - p0) / (1 - p0); atol=1e-12)

        # Pearl Lemma 9.2.6: PNS = P(X=1, Y=1) * PN + P(X=0, Y=0) * PS.
        jt = joint_table(m)
        @test isapprox(pns,
                       jt[:X => :treated, :Y => :recovered] * pn +
                       jt[:X => :control, :Y => :unrecovered] * ps; atol=1e-12)
    end

    @testset "semi-Markovian confounded SCM and Pearl Lemma 9.2.6" begin
        # Shared latent confounder U with 4 response types affects both X and Y.
        bn = bayesnet(:X => [:x0, :x1], :Y => [:y0, :y1]; mechanisms=[:Y => :X])
        # U_type: (:never, :complier, :defier, :always) with weights [0.2, 0.35, 0.15, 0.3]
        # X depends on U_type and U_X (so confounded with Y!).
        scm = StructuralCausalModel(bn,
                                    Dict(:U_type => ([:never, :complier, :defier, :always] => [0.2,
                                                                                               0.35,
                                                                                               0.15,
                                                                                               0.3]),
                                         :U_X => ([:a, :b] => [0.6, 0.4])),
                                    Dict(:X => ((ut, ux) -> (ut in (:complier, :always) ?
                                                             (ux == :a ? :x1 : :x0) :
                                                             (ux == :a ? :x0 : :x1))),
                                         :Y => ((x, ut) -> ut == :never ? :y0 :
                                                           ut == :always ? :y1 :
                                                           ut == :complier ?
                                                           (x == :x1 ? :y1 : :y0) :
                                                           (x == :x1 ? :y0 : :y1)));
                                    exogenous_parents=Dict(:X => [:U_type, :U_X],
                                                           :Y => [:U_type]))

        # PNS must equal P(U_type == :complier) = 0.35 exactly!
        pns = probability_of_necessity_and_sufficiency(scm, :X => :x1, :Y => :y1)
        @test isapprox(pns, 0.35; atol=1e-12)

        # Verify Pearl's general identity PNS = P(X=x1, Y=y1)*PN + P(X=x0, Y=y0)*PS
        # even when monotonicity FAILS (defiers present) and X, Y are confounded!
        obs = counterfactual(scm, [:X, :Y], Pair{Symbol,Symbol}[])
        p_11 = probability(obs, (:x1, :y1))
        p_00 = probability(obs, (:x0, :y0))
        pn = probability_of_necessity(scm, :X => :x1, :Y => :y1)
        ps = probability_of_sufficiency(scm, :X => :x1, :Y => :y1)
        @test isapprox(pns, p_11 * pn + p_00 * ps; atol=1e-12)
    end

    @testset "alternative BayesModel lifts (:independent and :gumbel_max) and errors" begin
        bn = bayesnet(:A => [:a0, :a1], :B => [:b0, :b1], :C => [:c0, :c1];
                      mechanisms=[:B => :A, :C => :B])
        m = bind_cpt(BayesModel(bn),
                     [:A => [0.3, 0.7], :B => [0.85 0.15; 0.25 0.75],
                      :C => [0.7 0.3; 0.1 0.9]])

        # :independent lift matches observational and interventional distributions exactly.
        scm_ind = StructuralCausalModel(m; mechanism=:independent)
        @test counterfactual(scm_ind, :C, Pair{Symbol,Symbol}[]) ≈ marginal(m, :C)
        @test counterfactual(scm_ind, :C, :B => :b1) ≈
              marginal(do_intervention(m, :B => :b1), :C)
        # Under independent response functions, counterfactual Y_{x1} is independent of
        # factual Y_{x0} given X = x0, so P(C_{B=b1} = c1 | B = b0, C = c0) = P(C = c1 | do(B = b1)) = 0.9!
        cf_ind = counterfactual(scm_ind, :C, :B => :b1, Dict(:B => :b0, :C => :c0))
        @test isapprox(probability(cf_ind, :c1), 0.9; atol=1e-12)

        # :gumbel_max lift approximates observational and interventional marginals.
        scm_gm = StructuralCausalModel(m; mechanism=:gumbel_max, n_samples=400,
                                       rng=MersenneTwister(77))
        @test isapprox(counterfactual(scm_gm, :C, :B => :b1).table,
                       marginal(do_intervention(m, :B => :b1), :C).table; atol=0.08)

        # Errors: impossible evidence, unknown variable, unknown state, bad mechanism.
        scm_inv = StructuralCausalModel(m)
        m_det = bind_cpt(BayesModel(bayesnet(:X => [:x0, :x1], :Y => [:y0, :y1];
                                             mechanisms=[:Y => :X])),
                         [:X => [1.0, 0.0], :Y => [1.0 0.0; 0.0 1.0]])
        scm_impos = StructuralCausalModel(m_det)
        @test_throws ImpossibleEvidenceError abduct(scm_impos, :Y => :y1)
        @test_throws ImpossibleEvidenceError counterfactual(scm_impos, :Y, :X => :x1,
                                                            :Y => :y1)
        @test_throws UnknownVariableError counterfactual(scm_inv, :NoSuch, :A => :a0)
        @test_throws UnknownStateError counterfactual(scm_inv, :C, :A => :nope)
        @test_throws ArgumentError StructuralCausalModel(m; mechanism=:bogus)
    end
end
