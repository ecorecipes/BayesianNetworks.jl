import BayesianNetworksProofs.Finite.Evaluation
import Mathlib.Data.Real.Basic

/-!
# SA-Pass shadow module: "the local product sums to one"

Claim `bn.joint-distribution`, from `sum_joint_eq_one`. (An earlier revision of the README said
"is a distribution", which a reader takes to include nonnegative weights; `sum_joint_eq_one` is
a normalisation identity over a commutative semiring and says nothing about signs, so the
nonnegativity shadow was correctly unprovable. The prose has been narrowed to what is proved.)
-/

set_option autoImplicit false

namespace BayesianNetworksProofs.Shadows.JointDistribution

open BayesianNetworksProofs BayesianNetworksProofs.FinBayesNet

/-- `sum_joint_eq_one` over `ℝ`, restated abstractly. -/
abbrev Candidate : Prop :=
  ∀ (bn : FinBayesNet) (κ : bn.Kernel ℝ), bn.Closed → bn.TopoOrder →
    (∀ m, Local κ m) → (∀ m, Normalised κ m) → ∑ x, joint κ x = 1

/-- Total mass one, unfolding `joint` to the explicit product of local kernels. -/
abbrev Shadow1 : Prop :=
  ∀ (bn : FinBayesNet) (κ : bn.Kernel ℝ), bn.Closed → bn.TopoOrder →
    (∀ m, Local κ m) → (∀ m, Normalised κ m) → ∑ x, ∏ m, κ m x (x (bn.target m)) = 1

/-- The joint product is not identically zero: a consequence of unit mass, not a restatement of it. -/
abbrev Shadow2 : Prop :=
  ∀ (bn : FinBayesNet) (κ : bn.Kernel ℝ), bn.Closed → bn.TopoOrder →
    (∀ m, Local κ m) → (∀ m, Normalised κ m) → ∃ x, (∏ m, κ m x (x (bn.target m))) ≠ 0

theorem forward1 : Candidate → Shadow1 := fun h bn κ hc ord hloc hnorm =>
  h bn κ hc ord hloc hnorm

theorem forward2 : Candidate → Shadow2 := by
  intro h bn κ hclosed ord hloc hnorm
  by_contra hcon
  have hall : ∀ x : bn.Assignment, (∏ m, κ m x (x (bn.target m))) = 0 := fun x =>
    Classical.byContradiction fun hne => hcon ⟨x, hne⟩
  have hsum := h bn κ hclosed ord hloc hnorm
  unfold joint at hsum
  rw [Finset.sum_congr rfl (fun x _ => hall x)] at hsum
  simp at hsum

theorem backward : Shadow1 → Shadow2 → Candidate := fun h1 _ bn κ hc ord hloc hnorm =>
  h1 bn κ hc ord hloc hnorm

/-- SA-Pass anchor: the cited theorem proves `Candidate` as stated, so a restatement that
drifts from the proved theorem stops compiling. -/
theorem anchor : Candidate := fun _ κ hc ord hloc hnorm =>
  BayesianNetworksProofs.FinBayesNet.sum_joint_eq_one κ hc ord hloc hnorm

end BayesianNetworksProofs.Shadows.JointDistribution
