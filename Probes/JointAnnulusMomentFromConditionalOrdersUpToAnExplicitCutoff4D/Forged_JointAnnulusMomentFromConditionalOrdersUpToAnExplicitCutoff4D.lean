/-
  A forged claim against root 1672,
  JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D. STAKED 2026-12-20
  BEFORE THE RUN: the claim below says that the stretched variable is at most the cutoff
  itself. The module holds the bound by twice the cutoff. The compile is to end with
  LEAN_RC=1 and one error, a type mismatch at the proof term.
-/
import Aperanton.JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D
open Aperanton.JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D

noncomputable section

example {B c : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (p L R : ℕ) {b a : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ 2 * b) :
    2 / expRate B * (c⁻¹ * (R : ℝ) ^ p * a) ^ (1 / (L : ℝ)) ≤
      (orderCutoff B c p L R b : ℝ) :=
  stretched_le_cutoff hB hc p L R ha0 hab

end
