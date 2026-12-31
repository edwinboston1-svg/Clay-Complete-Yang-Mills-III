/-
  Known answers of root 1670,
  JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D.
  KA1: the conditional mean of the indicator of an event is at most `1`.
  KA2: the mass of the density is nonnegative.
  KA3: the exponential moment at the largest exponent the module reads, `expRate B / 2`.
-/
import Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

namespace Aperanton.FiniteConditionalOrdersProbe

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

theorem ka1 (hs : Continuous s) (β : ℝ) (r : ℕ) (S : Set Ω) (W : Ω) :
    ballCondExpect G s β M r 0 (S.indicator fun _ ↦ (1 : ℝ)) W ≤ 1 := by
  have h := ball_indicator_eq_integral s β r S (fun _ ↦ (1 : ℝ)) W
  simp only [mul_one] at h
  rw [h]
  exact ballDensity_mass_le_one hs β r S W

theorem ka2 (hs : Continuous s) (β : ℝ) (r : ℕ) (S : Set Ω) (W : Ω) :
    0 ≤ ∫ u, ballDensity s β r S W u ∂ballLinkHaar G M r 0 :=
  integral_nonneg fun u ↦ ballDensity_nonneg hs β r S W u

theorem ka3 (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω} (hS : MeasurableSet S)
    {X : Ω → ℝ} (hX : Measurable X) (hx : ∀ U, 0 ≤ X U) {n : ℕ} (hb : ∀ U, X U ≤ 2 * n)
    {B : ℝ} (hB : 1 ≤ B) (W : Ω)
    (ho : Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ X (patchBallLinks M r 0 u W)) n B) :
    ballCondExpect G s β M r 0 (S.indicator fun U ↦ Real.exp (expRate B / 2 * X U)) W ≤
      1 + Real.sqrt 2 :=
  ball_exp_le_of_orders hs β r hS hX hx hb hB W ho (half_pos (rate_pos hB)) le_rfl

end
end Aperanton.FiniteConditionalOrdersProbe

#print axioms Aperanton.FiniteConditionalOrdersProbe.ka1
#print axioms Aperanton.FiniteConditionalOrdersProbe.ka2
#print axioms Aperanton.FiniteConditionalOrdersProbe.ka3
