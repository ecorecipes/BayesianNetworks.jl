# Causal queries: d-separation, adjustment criteria, and counterfactuals
Simon Frost

- [Overview](#overview)
- [Setup](#setup)
- [1. Graphical independence and
  d-separation](#1-graphical-independence-and-d-separation)
- [2. Back-door identification and
  adjustment](#2-back-door-identification-and-adjustment)
- [3. Front-door identification when confounders are
  unobserved](#3-front-door-identification-when-confounders-are-unobserved)
- [4. Structural Causal Models and Rung-3
  counterfactuals](#4-structural-causal-models-and-rung-3-counterfactuals)
- [References](#references)

## Overview

Vignette 2 showed the difference between conditioning (`observe`) and
intervening (`do_intervention`). Beyond direct graph surgery,
`BayesianNetworks.jl` implements Pearl’s three-rung causal hierarchy
([Pearl 2009](#ref-Pearl2009)):

1.  **Graphical independence (`d_separated`, `markov_blanket`,
    `ancestors`, `descendants`)** — reading conditional independencies
    directly from the DAG without computing a joint table;
2.  **Causal identification and adjustment** — checking and applying
    Pearl’s **back-door** (`satisfies_backdoor`, `find_backdoor_set`,
    `backdoor_adjustment`) and **front-door** (`satisfies_frontdoor`,
    `find_frontdoor_set`, `frontdoor_adjustment`) criteria to recover
    interventional distributions from observational data;
3.  **Rung-3 counterfactuals (`StructuralCausalModel`)** —
    abduction–action–prediction queries (`abduct`, `counterfactual`) and
    probabilities of causation (`probability_of_necessity`,
    `probability_of_sufficiency`,
    `probability_of_necessity_and_sufficiency`).

## Setup

``` julia
using BayesianNetworks
```

## 1. Graphical independence and d-separation

On the reference habitat network (`reference_habitat_bn`), `Climate` and
`Irrigation` are independent root causes that meet at the collider
`SoilMoisture`. They are d-separated marginally, become dependent when
we condition on `SoilMoisture` (or its descendant `Occupancy`), and
`Climate` is d-separated from `Occupancy` once we condition on the
mediating node `Vegetation`:

``` julia
bn = reference_habitat_bn()

(
    climate_indep_irrigation = d_separated(bn, :Climate, :Irrigation),
    collider_opens_at_soil = !d_separated(bn, :Climate, :Irrigation, :SoilMoisture),
    collider_opens_at_descendant = !d_separated(bn, :Climate, :Irrigation, :Occupancy),
    chain_blocked_by_vegetation = d_separated(bn, :Climate, :Occupancy, :Vegetation),
    soil_markov_blanket = sort(markov_blanket(bn, :SoilMoisture)),
)
```

    (climate_indep_irrigation = true, collider_opens_at_soil = true, collider_opens_at_descendant = true, chain_blocked_by_vegetation = true, soil_markov_blanket = [:Climate, :GrazingPressure, :Irrigation, :Vegetation])

Every variable is guaranteed to be d-separated from every non-blanket
variable given its `markov_blanket`:

``` julia
all(variable_names(bn)) do v
    mb = markov_blanket(bn, v)
    outside = setdiff(variable_names(bn), vcat([v], mb))
    d_separated(bn, v, outside, mb)
end
```

    true

## 2. Back-door identification and adjustment

Suppose wetland `Rainfall` confounds both `Grazing` management and
amphibian `Occupancy`: `Rainfall -> Grazing`, `Rainfall -> Occupancy`,
and `Grazing -> Occupancy`. Comparing observational
`conditional(m, :Occupancy, :Grazing)` against `do_intervention` shows
confounding bias, whereas adjusting for the back-door set `[:Rainfall]`
recovers the exact interventional kernel:

``` julia
bd_bn = bayesnet(
    :Rainfall => [:dry, :wet],
    :Grazing => [:low, :high],
    :Occupancy => [:absent, :present];
    mechanisms = [:Grazing => :Rainfall, :Occupancy => (:Grazing, :Rainfall)],
)
bd_m = bind_cpt(
    BayesModel(bd_bn),
    [
        :Rainfall => [0.4, 0.6],
        :Grazing => [0.8 0.2; 0.25 0.75],                                     # rows = Rainfall
        :Occupancy => reshape([0.9, 0.4, 0.6, 0.1, 0.1, 0.6, 0.4, 0.9], 2, 2, 2),
    ],
)

z_bd = find_backdoor_set(bd_bn, :Grazing, :Occupancy)
k_obs = conditional(bd_m, :Occupancy, :Grazing)
k_bd = backdoor_adjustment(bd_m, :Grazing, :Occupancy, z_bd)
p_do_high = marginal(do_intervention(bd_m, :Grazing => :high), :Occupancy)

(
    backdoor_set = z_bd,
    empty_set_valid = satisfies_backdoor(bd_bn, :Grazing, :Occupancy, Symbol[]),
    obs_present_given_high = round(probability(k_obs, :present, :high); digits = 4),
    bd_present_do_high = round(probability(k_bd, :present, :high); digits = 4),
    do_present_do_high = round(probability(p_do_high, :present); digits = 4),
    exact_match = isapprox(probability(k_bd, :present, :high), probability(p_do_high, :present); atol = 1e-12),
)
```

    (backdoor_set = [:Rainfall], empty_set_valid = false, obs_present_given_high = 0.8547, bd_present_do_high = 0.78, do_present_do_high = 0.78, exact_match = true)

Notice that the observational association (`0.8547`) overstates
`P(Occupancy = present | do(Grazing = high))` (`0.78`) because wetter
years increase both grazing and occupancy; `backdoor_adjustment` removes
that confounding bias exactly.

## 3. Front-door identification when confounders are unobserved

What if an unmeasured habitat factor `SoilType` confounds both `Fire`
and `Invasion`, but all causal effect of `Fire` on `Invasion` passes
through an unconfounded mediator `CanopyGap` (`SoilType -> Fire`,
`SoilType -> Invasion`, `Fire -> CanopyGap -> Invasion`)? Even if
`SoilType` were unobserved, `CanopyGap` satisfies Pearl’s **front-door
criterion**, and `frontdoor_adjustment` recovers the exact
interventional effect:

``` julia
fd_bn = bayesnet(
    :SoilType => [:poor, :rich],
    :Fire => [:none, :burned],
    :CanopyGap => [:closed, :open],
    :Invasion => [:absent, :invaded];
    mechanisms = [
        :Fire => :SoilType,
        :CanopyGap => :Fire,
        :Invasion => (:CanopyGap, :SoilType),
    ],
)

inv_cpt = zeros(2, 2, 2)  # (CanopyGap, SoilType, Invasion)
inv_cpt[1, 1, :] = [0.95, 0.05]
inv_cpt[1, 2, :] = [0.75, 0.25]
inv_cpt[2, 1, :] = [0.60, 0.40]
inv_cpt[2, 2, :] = [0.20, 0.80]

fd_m = bind_cpt(
    BayesModel(fd_bn),
    [
        :SoilType => [0.55, 0.45],
        :Fire => [0.85 0.15; 0.20 0.80],
        :CanopyGap => [0.90 0.10; 0.15 0.85],
        :Invasion => inv_cpt,
    ],
)

z_fd = find_frontdoor_set(fd_bn, :Fire, :Invasion)
k_fd = frontdoor_adjustment(fd_m, :Fire, :Invasion, z_fd)
p_do_burn = marginal(do_intervention(fd_m, :Fire => :burned), :Invasion)

(
    frontdoor_set = z_fd,
    fd_valid = satisfies_frontdoor(fd_bn, :Fire, :Invasion, :CanopyGap),
    fd_invaded_do_burned = round(probability(k_fd, :invaded, :burned); digits = 4),
    do_invaded_do_burned = round(probability(p_do_burn, :invaded); digits = 4),
    exact_match = isapprox(probability(k_fd, :invaded, :burned), probability(p_do_burn, :invaded); atol = 1e-12),
)
```

    (frontdoor_set = [:CanopyGap], fd_valid = true, fd_invaded_do_burned = 0.514, do_invaded_do_burned = 0.514, exact_match = true)

## 4. Structural Causal Models and Rung-3 counterfactuals

Interventional queries ask *“what happens if we act?”* Counterfactual
queries ask *“given what actually happened, what would have happened had
we acted differently?”* Answering them requires a
`StructuralCausalModel` specifying exogenous noise priors
(`exogenous_priors`) and deterministic structural equations
(`structural_equations`).

Consider an ecological overdetermination example (structurally
isomorphic to Pearl’s firing squad): an upstream `Drought` triggers both
`LowFlow` and `WarmWater`, and either stressor alone kills a cold-water
stream’s trout population (`Collapse`), while `LowFlow` can also occur
independently from rare irrigation abstraction (`U_Abstract`,
probability `0.05`).

``` julia
scm_bn = bayesnet(
    :Drought => [:normal, :drought],
    :LowFlow => [:normal, :low],
    :WarmWater => [:cool, :warm],
    :Collapse => [:persists, :collapsed];
    mechanisms = [
        :LowFlow => :Drought,
        :WarmWater => :Drought,
        :Collapse => (:LowFlow, :WarmWater),
    ],
)

scm = StructuralCausalModel(
    scm_bn,
    Dict(
        :U_Drought => ([:no, :yes] => [0.80, 0.20]),
        :U_Abstract => ([:no, :yes] => [0.95, 0.05]),
    ),
    Dict(
        :Drought => (u -> u == :yes ? :drought : :normal),
        :LowFlow => ((d, ua) -> (d == :drought || ua == :yes) ? :low : :normal),
        :WarmWater => (d -> d == :drought ? :warm : :cool),
        :Collapse => ((lf, ww) -> (lf == :low || ww == :warm) ? :collapsed : :persists),
    );
    exogenous_parents = Dict(
        :Drought => [:U_Drought],
        :LowFlow => [:U_Abstract],
        :WarmWater => Symbol[],
        :Collapse => Symbol[],
    ),
)

# 1. Abduction: given the trout population collapsed, what is P(U_Drought, U_Abstract)?
u_post = abduct(scm, :Collapse => :collapsed)

# 2. Counterfactual: given collapse occurred, would restoring normal flow have saved the trout?
cf_restore_flow = counterfactual(scm, :Collapse, :LowFlow => :normal, :Collapse => :collapsed)

# 3. Counterfactual: given collapse occurred, would preventing drought have saved the trout?
cf_no_drought = counterfactual(scm, :Collapse, :Drought => :normal, :Collapse => :collapsed)

# 4. Probabilities of causation for Drought and LowFlow causing Collapse
(
    p_persists_if_flow_restored = round(probability(cf_restore_flow, :persists); digits = 4),
    p_persists_if_no_drought = round(probability(cf_no_drought, :persists); digits = 4),
    pn_drought = round(probability_of_necessity(scm, :Drought => :drought, :Collapse => :collapsed); digits = 4),
    ps_drought = round(probability_of_sufficiency(scm, :Drought => :drought, :Collapse => :collapsed); digits = 4),
    pns_drought = round(probability_of_necessity_and_sufficiency(scm, :Drought => :drought, :Collapse => :collapsed); digits = 4),
    pn_lowflow = round(probability_of_necessity(scm, :LowFlow => :low, :Collapse => :collapsed); digits = 4),
    ps_lowflow = round(probability_of_sufficiency(scm, :LowFlow => :low, :Collapse => :collapsed); digits = 4),
)
```

    (p_persists_if_flow_restored = 0.1667, p_persists_if_no_drought = 0.7917, pn_drought = 0.95, ps_drought = 1.0, pns_drought = 0.95, pn_lowflow = 0.1667, ps_lowflow = 1.0)

Because `Drought` simultaneously triggers `WarmWater`, restoring
`LowFlow` alone only saves the population in the small fraction of
collapses caused by standalone irrigation abstraction (`P ≈ 0.1667`),
whereas `Drought` is both sufficient (`PS = 1.0`, always causing
collapse when it occurs) and nearly necessary (`PN = 0.95`, since only
`5%` of drought-free years collapse via standalone abstraction, giving
`PNS = 0.95`).

## References

```@raw html
<div id="refs" class="references csl-bib-body hanging-indent">
```

```@raw html
<div id="ref-Pearl2009" class="csl-entry">
```

Pearl, Judea. 2009. *Causality: Models, Reasoning, and Inference*. 2nd
ed. Cambridge University Press.
<https://doi.org/10.1017/CBO9780511803161>.

```@raw html
</div>
```

```@raw html
</div>
```
