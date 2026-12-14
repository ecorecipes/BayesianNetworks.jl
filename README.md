# BayesianNetworks.jl

[![Build Status](https://github.com/ecorecipes/BayesianNetworks.jl/actions/workflows/CI.yml/badge.svg)](https://github.com/ecorecipes/BayesianNetworks.jl/actions/workflows/CI.yml)
[![Docs](https://img.shields.io/badge/docs-dev-blue.svg)](https://ecorecipes.github.io/BayesianNetworks.jl/)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Compositional Bayesian belief networks as attributed C-sets: mechanisms, interventions, dynamic
networks and reference finite-stochastic semantics.

The package needs **no Catlab** (ADR 0009): it depends on ACSets, GATlab, `FiniteKernels.jl`,
`BayesianNetworkFormats.jl`, Graphs and Graphviz_jll. Open networks as structured cospans, their
composition, the wiring-diagram view and the free Markov-category semantics live in
`CategoricalBayesianNetworks.jl`, which adds them as methods and types on top of everything here.

Part of the ecorecipes compositional Bayesian-network ecosystem:
`FiniteKernels.jl` → `BayesianNetworks.jl` → `BayesianNetworkInference.jl` →
`InfluenceDiagrams.jl`, with `MarkovCategories.jl` → `CategoricalBayesianNetworks.jl` on the
categorical side, `BayesianNetworkFormats.jl` (file formats) and
`EcologicalBayesianNetworks.jl` (model zoo).

## Features

Structural layer (available now):

- `SchVariableSpace` / `SchBayesNet` ACSet schemas and the `BayesNet` type: variables with
  ordered states, mechanisms with a target, ordered inputs; no primitive edges, no numerical
  tables in the ACSet. The Lean project in `proofs/` carries a second, hand-written
  definition of the same schema; neither side is generated from the other, and CI checks
  that the two agree (`lake exe emit_schema --check` plus a Julia test against
  `generate_json_acset_schema`).
- `KernelRef` sum type (`NamedRef`, `PointMassRef`, `PolicyRef`, `NoRef`) for the semantic
  references carried by variables and mechanisms, with JSON round-tripping.
- Builders (`bayesnet`, `add_variable!`, `add_state!`, `add_mechanism!`, `add_input!`) and
  inspection (`states`, `parents`, `children`, `mechanism_of`, `inputs`, `roots`, ...).
- Derived graphs: `variable_graph`, `topological_order`, `is_acyclic`, `moral_graph`
  (Graphs.jl `SimpleDiGraph` / `SimpleGraph`, with vertex id = variable part id), plus
  graphical independence queries (`ancestors`, `descendants`, `markov_blanket`, `d_separated`).
- `validate` / `validation_errors` / `isvalid` with typed exceptions for every structural
  check of SPEC §11 (open and closed networks). Every exception the package defines is a
  `BayesNetError` (the Graphviz submodule's two apart), and `AnyBayesNetError` also catches
  those two and the FiniteKernels and BayesianNetworkFormats errors that pass through
  (ADR 0013).
- `canonicalize` and `is_isomorphic` for order-independent comparison.
- JSON serialisation (`json_bayesnet`, `write_json_bayesnet`, ...) in a versioned envelope
  around ACSets' JSON, and `schema_json`.
- `rename_variable` on a network or a model (the spaces and the kernel axes follow).
- The `BayesModel` wrapper (syntax, spaces, kernels, evidence, history) with `observe` /
  `unobserve`, hard `do_intervention` and `soft_intervention` as local mechanism rewrites,
  and provenance (`history`, `intervened_variables`).

Semantic layer:

- `BayesModel` binds one `FiniteKernel` from FiniteKernels.jl to every mechanism
  (`bind_kernel`, `bind_cpt` with the parents-first / child-last table layout of ADR 0002),
  with typed checks of axis labels, parent order and normalisation (SPEC §11 items 8-10).
- Reference evaluation: brute-force `joint_distribution` (a composable state) and
  `joint_table`, `marginal` and `conditional` with evidence, ancestral `sample` and
  `empirical_marginal`. A posterior whose binary64 run is untrusted (its evidence mass, or
  a product it computed, below `floatmin`) is recomputed exactly and correctly rounded
  (ADR 0014, ADR 0016). The categorical route to the same joint (`to_free_expression`,
  `categorical_joint`, Proposition 1) and the kernel semantics of open networks
  (`interpret`, Propositions 2 and 3) are in `CategoricalBayesianNetworks.jl`.
- Causal identification, adjustment and counterfactuals (Pearl's 3-rung causal hierarchy):
  `d_separated` and `markov_blanket`; back-door and front-door criteria and exact adjustment
  (`satisfies_backdoor`, `find_backdoor_set`, `backdoor_adjustment`, `satisfies_frontdoor`,
  `find_frontdoor_set`, `frontdoor_adjustment`, raising `CausalIdentificationError` on
  inadmissible adjustment sets); and `StructuralCausalModel` with abduction–action–prediction
  (`abduct`, `counterfactual`) and probabilities of causation (`probability_of_necessity`,
  `probability_of_sufficiency`, `probability_of_necessity_and_sufficiency`).
- `read_bayesnet` / `write_bayesnet` through BayesianNetworkFormats.jl (Netica, GeNIe,
  HUGIN, BIF, DSC, UAI) and `json_model` with a semantics sidecar.
- Dynamic networks (SPEC §43): `DynamicBayesNet(initial, transition)` templates with
  lagged inputs named `lagged(:X, k)` (`X[t-1]`), validated as templates; `unroll(dbn, h)`
  compiles a finite horizon into a closed `BayesNet` with variables `X_t` (exact boundary:
  the initial network covers the first `lags` slices), `DynamicBayesModel` unrolls kernels
  per slice, `rollout` / `filter_marginal` give per-slice marginals, and the ecological
  `vegetation_herbivore_dbn` / `vegetation_herbivore_model` example (with optional
  `Management`). Unrolling agrees with gluing slices as open networks, which
  `CategoricalBayesianNetworks.jl` checks.

Views and export:

- `proof_certificate` emits exact rational finite-model data for the separate
  Lean literal-certificate consumer, preserving raw row order, repeated parent
  slots, reference identities and evidence. See the
  [certificate guide](docs/src/certificates.md); runtime tolerance is not exact
  rational normalization, and checking data does not verify the Julia runtime.
- Graphviz drawings with `to_graphviz` (the DAG of a network or model, with evidence,
  interventions and states marked), built as a DOT syntax tree by the package's own
  `Graphviz` submodule and rendered to SVG through Graphviz_jll -- no Catlab needed to draw
  a network. `CategoricalBayesianNetworks.jl` adds the methods for open networks and for
  wiring diagrams.
- CatColab export (export-only; CatColab has no Bayesian-network theory yet):
  `catcolab_schema_document` (the schema as a `simple-schema` model document with
  deterministic UUIDs), `catcolab_instance_document` (a network as a diagram in it),
  `catcolab_model`, `parse_catcolab_schema`, and `presentation_json` for the generators
  of the free Markov-category presentation.

Reporting:

- `ModelCard` and `report`: the minimum reporting record the ecology literature asks for
  (decision context; endpoint and spatial/temporal extent; graph rationale and named
  alternative structures; state definitions; per-mechanism `ParameterProvenance` with
  source type, citation, dataset, estimator, expert, timestamp and notes, SPEC §49;
  elicitation protocol; validation summary and a `validation_scores` slot for
  BayesianNetworkInference.jl; intended use, limitations, licence and versions).
  `ModelCard(m)` prefills it from a model, `provenance!` attaches sources,
  `undocumented_mechanisms` lists the gaps, `report` writes Markdown, and
  `json_model(m; card)` / `read_json_card` carry it in the JSON envelope (files without a
  card still read exactly as before).

## Formal proofs

`proofs/` is a Lean 4 / Mathlib project (`leanprover/lean4:v4.30.0`, ADR 0005) checked by the
`Lean` workflow. What it establishes, and with what qualifications:

- Proved, `sorry`-free, on only `propext`, `Classical.choice` and `Quot.sound`: Proposition 1
  (the local product sums to one and the sequential evaluator computes it), Proposition 2
  (tensor compositionality, `⟦A ⊗ B⟧ = ⟦A⟧ ⊗ ⟦B⟧` for the disjoint union of two networks),
  Proposition 3 (sequential compositionality) and Proposition 4 (hard
  intervention, truncated factorisation), together with the **open-network closure theorem**:
  `composeNet_target_injective` in `Finite/Open.lean` shows that composition along a matched
  interface preserves "at most one mechanism per variable", with `compose_input_exogenous`,
  `compose_exogenous_input` and `composeTopo` (acyclicity *derived*, not assumed) giving the
  other three clauses of the typed-interface rule, so `compose` returning an `OpenFinBayesNet`
  is itself the proof.
- Proposition 3 is proved in split form, `marg (S ∪ T) ⟦B ∘ A⟧ = marg S (⟦A⟧ · marg T ⟦B⟧)`
  (`marg_joint_compose_split`), which is its mathematical content; `joint_compose`,
  `marg_joint_compose`, `local_compose`, `normalised_compose`, `closed_compose` and
  `sum_joint_compose_eq_one` come with it. The own-variable statement `osem_compose` is
  now proved in `Finite/OpenSemantics.lean`, with its original hypotheses. The stronger
  `osem_compose_glue` drops locality, normalisation and match surjectivity, but still
  requires disjoint input/output sets on both networks. `osem_compose_passthrough` removes
  that last condition: for arbitrary pass-through on either side, with no hypotheses at all,
  the composite semantics is the product of the two own open semantics summed over the
  glued variables the composite hides, while a glued variable that stays on the interface
  keeps its value. Every B input is matched into A's outputs, and unused A outputs are
  retained; two-sided partial gluing, leaving a B input unmatched, is outside this
  representation.
- `Finite/OrderedParents.lean` proves an exact positional-CPT/local-kernel equivalence
  and coherent parent-axis reindexing for a supplied duplicate-free parent ordering.
  `Finite/VariableElimination.lean` implements scoped finite-function bucket elimination
  and proves agreement with the existing joint marginal, including compilation of local
  mechanisms and independence of a duplicate-free elimination order.
- The propositions above are about the original `FinBayesNet` / `OpenFinBayesNet` layer,
  which has finite variable and mechanism types, unordered parent sets and functional
  kernels. `Finite/RawRecords.lean` and `Finite/ReferenceTables.lean` now check finite
  variable/state/mechanism/input records, derive positional bijections and topological
  order, retain attributes and resolve named, policy and point-mass references.
  Repeated input slots compile diagonally; complete raw CPT columns, ordered labels,
  nonnegative rational weights and exact normalization are checked separately.
  `proof_certificate(m)` supplies that data interface without changing bound numbers; the
  literal certificate consumer checks it with `decide +kernel`, not native-decision axioms.
- `Finite/JsonRecords.lean` decodes the ACSets JSON of `write_json_bayesnet`, from a parsed
  `Lean.Json` tree, into those records. `decodeTables_eq_ok` proves that the decoder succeeds
  with rows `t` exactly when every table of the document has `t`'s row count and every column
  of every row holds `t`'s value, hom columns as one-based part IDs and positions one-based, and
  `decodeTables_encodeTables` that decoding the encoded rows gives them back. A missing table
  or column, a hom ID out of range or a value of the wrong JSON type is an error, never a
  defaulted row. With the computed causal rank and `Network.check`, `decodeChecked` succeeds
  exactly on documents whose rows decode and are valid. `Lean.Json.parse` and Julia's
  JSON3/ACSets writer are trusted, not proved; `lake exe check_records` and
  `proofs/scripts/check_records.jl` cross-check the decoded summary against Julia.
- `Finite/Assignments.lean` and `Finite/Posterior.lean` prove explicit
  clamping/dropping of evidence equivalent to indicator-factor elimination, and VE
  numerator/normalized-posterior correctness. Distributions live on retained
  assignments, and zero global mass is rejected even for empty or observed queries, and only
  zero mass: a posterior is returned whenever the evidence has positive mass.
  Julia's empty `infer` query is instead an unnormalized evidence-mass API.
- `Finite/JunctionTree.lean` defines actual cached Shafer-Shenoy collect/distribute
  passes and proves clique/query agreement with VE and the joint posterior.
  Hypotheses are structural running intersection, complete factor assignment and
  variable coverage, not precomputed correct messages. Binary grafting represents
  arbitrary branching and empty-separator roots represent disconnected forests.
- `Finite/DSeparation.lean` proves, for a closed network with a topological order and
  local normalised kernels, that the moralized-ancestral **graph path** criterion implies
  the conditional-independence event identity. With nonnegative local kernels this has
  its probability interpretation; conditioning
  is divided out only at positive mass. It does not verify a concrete Julia graph-query
  routine. `Finite/NumericalContracts.lean` supplies
  input-perturbation and posterior L1 bounds with an explicit evidence-mass floor (the
  bound and its smallness condition scale with the number of joint assignments), plus a
  rounded-product bound conditional on local arithmetic contracts.
- `Numeric/Binary64.lean` checks the correct rounding of ADR 0016 on a transcription of
  `_rational_exponent`, `_nearest_binary64` and `_dyadic` (`src/exact_rounding.jl`) over
  mathematical integers and rationals. `rationalExponent_eq_log` proves that
  `_rational_exponent(n, d)` is `⌊log₂(n/d)⌋` for positive `n` and `d`.
  `nearestBinary64_roundsTo` proves that, for every rational `q`, the transcribed
  `_nearest_binary64` returns a 64-bit word that is the infinity of the sign of `q` exactly
  when `|q| ≥ 2^1024 - 2^970`, and otherwise a finite word with the sign of `q`, a result of
  zero included, whose value is at least as near `q` as the value of every finite binary64
  word, and whose significand is even when a finite word of a different value is equally
  near. `dyadic_value` proves that `_dyadic` returns an integer and an exponent whose value
  is the finite word's value, and `nearestBinary64_value` that rounding the value of a finite
  word returns that word, both zeros returning `+0.0`. These are theorems about the
  transcribed algorithm, not about Julia's execution of it or GMP's `BigInt` arithmetic.
  Uniqueness and monotonicity of rounding are not proved.
- `Numeric/ErrorBounds.lean` bounds the ordinary Float64 paths under the standard rounding
  model, in which each operation's computed result is its exact result times `1 + δ` with
  `|δ| ≤ u`, and `γ n = (1 + u)^n - 1`. Its bridge, `roundsTo_relative`, proves that IEEE
  round-to-nearest of a rational `q` with `2^-1022 ≤ |q| < 2^1024 - 2^970` has relative error
  at most `2^-53`, by exhibiting a finite word that near `q`; `roundsTo_subnormal` gives the
  absolute error `2^-1075` below `2^-1022`. That Julia's Float64 operations round correctly is
  IEEE 754 together with Julia's and the hardware's semantics, assumed and not proved.
  Products of `k` and sums of `n` nonnegative numbers, in any order and association, are
  within relative `γ(k-1)` and `γ(n-1)` (`compProd_forward_error`, `sumRun_forward_error`),
  and `eliminateAll_forward_error` puts every entry of an approximate variable-elimination
  run over nonnegative factors within relative `γ N` of the exact entry, `N` being the
  number of factors plus the summed state counts of the eliminated variables, less one.
  `ve_posterior_forward_error` proves that, for variable elimination over the compiled
  nonnegative CPT factors and the evidence indicator with every product, sum and division
  rounded in the standard model with `u ≥ 0`, in any order and association, whenever the
  evidence mass is positive and `γ K < 1`, the computed evidence mass is within relative
  `γ(K-1)` of the exact evidence mass and every computed posterior entry is within relative
  `(1 + γ K)/(1 - γ K) - 1` of the exact posterior entry, where `K` is the number of
  mechanisms plus the summed state counts of the eliminated variables plus the number of
  query assignments. `logSumExp_forward_error` bounds the `_LogDomain` sum-out on the log
  scale, taking relative error `u` for `exp` and `log` as a hypothesis. These bounds exclude
  underflow and overflow (a run whose evidence mass, or a product it computed, is below
  `floatmin` goes to the exact fallback of ADR 0014 and ADR 0016), and they are theorems
  about the factor algebra under an abstract rounding model, not about Julia's loop order
  or its execution, nor about the junction tree, belief propagation or brute-force paths.
- These are exact finite-model/data results, not verification of Julia execution.
  In particular, the new raw-record compiler feeds the existing `FinBayesNet`
  reduct, whose parent sets erase slot multiplicity only after diagonal evaluation.
  Full ACSet/array translation, reference binding, CliqueTrees construction and IEEE
  arithmetic remain separate; of the JSON, only the decoding of a parsed tree into records is
  proved (`Finite/JsonRecords.lean`), not the parsing of the text or Julia's writer. Of the
  IEEE arithmetic, only two pieces are covered. The algorithm of the one rounding the exact
  fallbacks apply, `_nearest_binary64`, is proved correct as transcribed over mathematical
  integers and rationals (`Numeric/Binary64.lean`), not as Julia executes it with GMP, and
  uniqueness and monotonicity of rounding are not proved. The factor algebra of variable
  elimination has forward error bounds under the standard rounding model
  (`Numeric/ErrorBounds.lean`), with underflow and overflow excluded and correct rounding of
  Julia's Float64 operations assumed, not proved; they do not cover Julia's loop order or
  execution, the junction tree, belief propagation or the brute-force paths. Formal forest
  beliefs include outside-component scalar masses; Julia stores component-local beliefs
  and checks global mass separately. Their raw arrays must not be identified without that
  scaling relationship.
- The general category is now constructed in `CategoricalBayesianNetworks.jl/proofs/`
  (ADR 0010): explicit arbitrary output legs, ordered repeated slots, structural
  isomorphism, pushout gluing and Mathlib category/monoidal/symmetric/copy-discard
  instances. The old subset-foot cardinality obstruction explains why it needs a
  richer representation. That project also supplies the general exact FinStoch
  interpretation as a strong braided monoidal functor. The complete Julia/ACSet
  runtime refinement remains separate.
- `InfluenceDiagrams.jl/proofs/InfluenceDiagramsProofs/Finite/DVE/` proves a checked exact finite-function
  DVE algorithm, including generated no-forgetting schedules, policy reconstruction,
  global optimality and all-row diagnostic completeness. This is not a proof of
  literal floating-point backend/oracle equality.
- No default or compatibility Roadmap target contains a `sorry`. Headline results are
  included in `Audit.lean`, whose dependencies are only the three axioms listed above.
- The schemas are *checked to agree*, as described above. Neither the Lean `SchemaDesc` terms
  nor the Julia `BasicSchema` declarations are generated from the other, so neither is a source
  of truth for the other.
- `proofs/Finite/Open.lean`, which carries the open-network closure theorem and Proposition 3,
  is about the layer that now lives in `CategoricalBayesianNetworks.jl`. The Lean project has
  not moved: it also emits the `SchBayesNet` schema JSON that is compared against this
  package's own declarations.

## Installation

The ecosystem packages are not registered; they are resolved through GitHub URL `[sources]`
entries (Julia ≥ 1.13), so one command installs this package and its dependencies:

```julia
using Pkg
Pkg.add(url="https://github.com/ecorecipes/BayesianNetworks.jl")
```

Requires Julia ≥ 1.13.

## Quick Start

```julia
using BayesianNetworks

# SPEC §45 reference network (structure only)
bn = bayesnet(:Climate => [:dry, :normal, :wet],
              :Irrigation => [:low, :high],
              :SoilMoisture => [:low, :medium, :high],
              :GrazingPressure => [:low, :high],
              :Vegetation => [:sparse, :moderate, :dense],
              :HabitatQuality => [:poor, :good],
              :Occupancy => [:absent, :present];
              mechanisms = [:SoilMoisture => (:Climate, :Irrigation),
                            :Vegetation => (:SoilMoisture, :GrazingPressure),
                            :HabitatQuality => :Vegetation,
                            :Occupancy => :HabitatQuality])
# or simply: bn = reference_habitat_bn()

validate(bn; closed = true)                              # nothing
states(bn, :SoilMoisture)                                 # [:low, :medium, :high]
variable_name.(Ref(bn), parents(bn, :Vegetation))         # [:SoilMoisture, :GrazingPressure]
variable_name.(Ref(bn), topological_order(bn))

canonicalize(bn) == canonicalize(parse_json_bayesnet(json_bayesnet(bn)))   # true

# Bind conditional probability tables (parents first, child last; ADR 0002)
m = BayesModel(bn)
m = bind_cpt(m, :Climate => [0.3, 0.5, 0.2])
m = bind_cpt(m, :HabitatQuality => [0.85 0.15; 0.4 0.6; 0.15 0.85])   # rows = Vegetation
missing_kernels(m)                          # [:SoilMoisture, :Vegetation, :Occupancy, :Irrigation, :GrazingPressure]
m = reference_habitat_model()               # the same network with every table bound
validate(m; closed = true, semantics = true)

# Joint and marginals
J = joint_distribution(m)                   # FiniteKernel I -> Climate ⊗ ... ⊗ Occupancy
sum(J.table) ≈ 1                            # true (1.0000000000000002 in floating point)
marginal(m, :Occupancy).table               # [0.5238, 0.4762]
probability(conditional(m, :Occupancy, :Vegetation), :present, :dense)

# Observation versus intervention: seeing dense vegetation says something about the soil,
# forcing dense vegetation does not
marginal(observe(m, :Vegetation => :dense), :SoilMoisture).table
marginal(do_intervention(m, :Vegetation => :dense), :SoilMoisture) ≈ marginal(m, :SoilMoisture)   # true
sample(m, 1000)[1]                          # Dict(:Climate => :dry, ...)

# Read a Netica file (also .xdsl, .net, .bif, .dsc, .uai)
m2 = read_bayesnet(fixture_path("dne/habitat_reference.dne"))
m2 ≈ m                                      # true
marginal(read_bayesnet(fixture_path("bif/asia.bif")), :dysp).table   # [0.436, 0.564]

# Drawings (a Graphviz.Graph; shows as SVG in notebooks and quarto)
to_graphviz(m)                              # the DAG with states, evidence and interventions

# CatColab export (export-only) and the free presentation
doc = catcolab_schema_document(BayesNet)    # simple-schema model document, deterministic UUIDs
parse_catcolab_schema(doc) == acset_schema(BayesNet())   # true (acset_schema is re-exported)
presentation_json(m)                        # {"format":"markov-presentation/0.1","objects":[...],"generators":[...]}
```

## Vignettes

| # | Vignette | Description |
|---|---|---|
| 1 | [Bayesian networks as networks of mechanisms](https://github.com/ecorecipes/BayesianNetworks.jl/blob/main/vignettes/01_bayesian_networks_as_mechanisms/01_bayesian_networks_as_mechanisms.md) | Variables, states and mechanisms; validation; the derived graph; binding tables; brute-force evaluation |
| 2 | [Observation versus intervention](https://github.com/ecorecipes/BayesianNetworks.jl/blob/main/vignettes/02_observation_vs_intervention/02_observation_vs_intervention.md) | Conditioning versus intervening on a chain and a fork, soft interventions and provenance |
| 3 | [Serialisation, provenance and CatColab export](https://github.com/ecorecipes/BayesianNetworks.jl/blob/main/vignettes/03_serialization_and_provenance/03_serialization_and_provenance.md) | The package's JSON, interchange formats, the free Markov category presentation, CatColab export and the Lean-emitted schema |
| 4 | [Dynamic networks: templates and unrolling](https://github.com/ecorecipes/BayesianNetworks.jl/blob/main/vignettes/04_dynamic_networks/04_dynamic_networks.md) | Templates for feedback cycles, unrolling as gluing, forward marginals and interventions in one slice |
| 5 | [Model cards and parameter provenance](https://github.com/ecorecipes/BayesianNetworks.jl/blob/main/vignettes/05_model_cards_and_provenance/05_model_cards_and_provenance.md) | A model card, where the numbers came from, honest validation and the report |
| 6 | [Causal queries: d-separation, adjustment criteria, and counterfactuals](https://github.com/ecorecipes/BayesianNetworks.jl/blob/main/vignettes/06_causal_queries/06_causal_queries.md) | Graphical d-separation, back-door and front-door adjustment, and Structural Causal Model counterfactuals (PN, PS, PNS) |

Each vignette is also published as a tutorial in the [documentation](https://ecorecipes.github.io/BayesianNetworks.jl/);
the sources are the `.qmd` files in [`vignettes/`](vignettes/). The wiring-diagram and open-network vignettes are in `CategoricalBayesianNetworks.jl`.

## References

The package implements known constructions rather than new theory; the works it follows
most directly are:

- Fong, B. (2012). *Causal theories: a categorical perspective on Bayesian networks*.
  MSc thesis, University of Oxford. [arXiv:1301.6201](https://arxiv.org/abs/1301.6201).
- Baez, J. C. and Courser, K. (2020). Structured cospans. *Theory and Applications of
  Categories* 35(48), 1771-1822. [arXiv:1911.04630](https://arxiv.org/abs/1911.04630).
- Jacobs, B., Kissinger, A. and Zanasi, F. (2019). Causal inference by string diagram
  surgery. *FoSSaCS 2019*, LNCS 11425, 313-329.
  [doi:10.1007/978-3-030-17127-8_18](https://doi.org/10.1007/978-3-030-17127-8_18).
- Lorenz, R. and Tull, S. (2023). Causal models in string diagrams.
  [arXiv:2304.07638](https://arxiv.org/abs/2304.07638).
- Pearl, J. (2009). *Causality: Models, Reasoning, and Inference*, 2nd ed. Cambridge
  University Press. [doi:10.1017/CBO9780511803161](https://doi.org/10.1017/CBO9780511803161).
- Fritz, T. (2020). A synthetic approach to Markov kernels, conditional independence and
  theorems on sufficient statistics. *Advances in Mathematics* 370, 107239.
  [doi:10.1016/j.aim.2020.107239](https://doi.org/10.1016/j.aim.2020.107239).
- Cho, K. and Jacobs, B. (2019). Disintegration and Bayesian inversion via string
  diagrams. *Mathematical Structures in Computer Science* 29(7), 938-971.
  [doi:10.1017/S0960129518000488](https://doi.org/10.1017/S0960129518000488).
- Lorenzin, A. and Zanasi, F. (2025). Bayesian networks, Markov networks, moralisation,
  triangulation: a categorical perspective.
  [arXiv:2512.09908](https://arxiv.org/abs/2512.09908).
- Patterson, E., Lynch, O. and Fairbanks, J. (2022). Categorical data structures for
  technical computing. *Compositionality* 4(5).
  [doi:10.32408/compositionality-4-5](https://doi.org/10.32408/compositionality-4-5).
- Libkind, S., Baas, A., Halter, M., Patterson, E. and Fairbanks, J. P. (2022). An
  algebraic framework for structured epidemic modelling. *Phil. Trans. R. Soc. A*
  380(2233), 20210309. [doi:10.1098/rsta.2021.0309](https://doi.org/10.1098/rsta.2021.0309).
- Koller, D. and Friedman, N. (2009). *Probabilistic Graphical Models: Principles and
  Techniques*. MIT Press.
- Marcot, B. G., Steventon, J. D., Sutherland, G. D. and McCann, R. K. (2006).
  Guidelines for developing and updating Bayesian belief networks applied to ecological
  modeling and conservation. *Can. J. For. Res.* 36(12), 3063-3074.
  [doi:10.1139/x06-135](https://doi.org/10.1139/x06-135).
- Chen, S. H. and Pollino, C. A. (2012). Good practice in Bayesian network modelling.
  *Environmental Modelling & Software* 37, 134-145.
  [doi:10.1016/j.envsoft.2012.03.016](https://doi.org/10.1016/j.envsoft.2012.03.016).

The full bibliography for the ecosystem is `docs/src/references.bib` (also in
`vignettes/references.bib`); the rendered list is the References page of the
[documentation](https://ecorecipes.github.io/BayesianNetworks.jl/).
