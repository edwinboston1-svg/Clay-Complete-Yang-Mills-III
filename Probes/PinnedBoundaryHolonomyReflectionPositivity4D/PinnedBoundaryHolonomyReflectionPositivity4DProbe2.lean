import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DProbe2

open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of the controls of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.
-- (The third control of the landing has no copy here: its unbent copy is refused too, at the
-- same argument; the copy and its record are kept in the lane folder named in the check file.)

-- The unbent copy of `Forged1` (the control asks `1 ≤ N 1` for `2 ≤ N 1`).
theorem unbent_forged1
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1)
    (β β_pin : ℝ) (g₁ g₂ : SU2Group) :
    twoPinPartition4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N g₁ g₂ =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (g₂⁻¹ * g₁) :=
  @twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    N inferInstance hN1 (charPlaq SU2Group su2FundRep)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) β β_pin g₁ g₂

-- The unbent copy of `Forged2` (the control asks `1 ≤ n` for `2 ≤ n`).
theorem unbent_forged2
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (n : ℕ) (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) (x : SU2Group) :
    |pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N x| ≤
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 :=
  abs_pinnedHolonomyZ4D_le_one_50_3_c SU2Group (N := N) (n := n) hN0 h2n hN1
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) β β_pin x

-- The unbent copy of `Forged4` (the control asks `≤ ... + 4` for `=`).
theorem unbent_forged4
    (β β_pin : ℝ)
    (hblind : ∀ u : SU2Group,
      charPlaq SU2Group su2FundRep (su2NegOne⁻¹ * u) = charPlaq SU2Group su2FundRep u) :
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) su2NegOne =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) 1 :=
  pinnedHolonomyZ4D_eq_of_blind SU2Group (N := fun _ : Fin 4 ↦ 4)
    (charPlaq SU2Group su2FundRep) β β_pin (z := su2NegOne) hblind

-- The unbent copy of `Forged5`: `PBHR3b` kept whole on every box with an even time side
-- `2 * n`, `2 ≤ n`, and at every unit axis.
theorem unbent_forged5
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (n : ℕ) (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 ≤
      ∫ t in (0 : ℝ)..Real.pi, |su2PinnedMeanCurrent4D β β_pin N hunit t| :=
  su2_pinned_mean_current_integral_bound_54_3 (N := N) (n := n) hN0 h2n hN1 β β_pin hunit

-- The unbent copy of `Forged6`: `PBHR2a` kept whole at SU(2) on every box with an even time
-- side, for a family of three group elements.
theorem unbent_forged6
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (n : ℕ) (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) (g : Fin 3 → SU2Group) (c : Fin 3 → ℝ) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N ((g j)⁻¹ * g i) :=
  pinnedHolonomyZ4D_posDef_50_3_b SU2Group (N := N) (n := n) hN0 h2n hN1
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) β β_pin g c

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged4
#print axioms unbent_forged5
#print axioms unbent_forged6

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DProbe2
