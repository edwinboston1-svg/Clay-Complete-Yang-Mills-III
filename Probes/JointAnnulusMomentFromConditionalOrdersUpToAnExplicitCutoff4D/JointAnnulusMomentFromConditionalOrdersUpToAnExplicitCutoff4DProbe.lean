/-
  Known answers of root 1672,
  JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D.
  KA1: the stretched variable built on `0` is at most twice the cutoff.
  KA2: at the radius `0` the centred annulus mean is at most twice the supremum of the field.
  KA3: the cutoff is at least the real number whose ceiling it is.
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

namespace Aperanton.ExplicitCutoffProbe

noncomputable section

theorem ka1 {B c : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (p L R : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    2 / expRate B * (c⁻¹ * (R : ℝ) ^ p * 0) ^ (1 / (L : ℝ)) ≤
      2 * (orderCutoff B c p L R b : ℝ) :=
  stretched_le_cutoff hB hc p L R le_rfl (mul_nonneg zero_le_two hb)

theorem ka2 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ : Continuous (ψ 0))
    (U : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M 0 ψ 0 U| ≤ 2 * siteZeroSupNorm ψ :=
  abs_annulus_le hs β 0 ψ hψ U

theorem ka3 (B c : ℝ) (p L R : ℕ) (b : ℝ) :
    1 / expRate B * (c⁻¹ * (R : ℝ) ^ p * (2 * b)) ^ (1 / (L : ℝ)) ≤
      (orderCutoff B c p L R b : ℝ) :=
  Nat.le_ceil _

end
end Aperanton.ExplicitCutoffProbe

#print axioms Aperanton.ExplicitCutoffProbe.ka1
#print axioms Aperanton.ExplicitCutoffProbe.ka2
#print axioms Aperanton.ExplicitCutoffProbe.ka3
