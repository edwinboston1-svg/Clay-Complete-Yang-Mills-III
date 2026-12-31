/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D

set_option autoImplicit false

namespace Aperanton.OneRungRefPickupCoarseChartLipschitzProbe

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D

noncomputable section

private abbrev dimTwo4 : Fin 4 → ℕ := fun _ ↦ 2
private abbrev dimFour4 : Fin 4 → ℕ := fun _ ↦ 4

private lemma hNf_two_four : ∀ μ : Fin 4, dimFour4 μ = 2 * dimTwo4 μ :=
  fun _ ↦ rfl

/-- Positive KAT 1: `oneRungRefPickupCarrier` on `SU(2)` evaluates the constant pickup `fun _ ↦ 7`
    identically to `7` at every coarse configuration and satisfies global continuity on
    `Link4D dimTwo4 → carrierRange su2IsCompactConnectedSimpleLieGroup`. -/
theorem su2_oneRungRefPickupCarrier_const_kat (Vc : Link4D dimTwo4 → SU2Group) :
    oneRungRefPickup SU2Group hNf_two_four su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        1 1 Finset.univ (fun _ ↦ (7 : ℝ)) Vc =
      oneRungRefPickupCarrier su2IsCompactConnectedSimpleLieGroup hNf_two_four 1 1 Finset.univ
        (fun _ ↦ (7 : ℝ)) (fun ℓ ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (Vc ℓ)) ∧
    Continuous (oneRungRefPickupCarrier su2IsCompactConnectedSimpleLieGroup hNf_two_four 1 1
      Finset.univ (fun _ ↦ (7 : ℝ))) := by
  obtain ⟨heq, hcont, _, _, _⟩ := oneRungRefPickup_eq_carrier_and_laws
    su2IsCompactConnectedSimpleLieGroup hNf_two_four 1 1 Finset.univ
    (Ψ_in := fun _ ↦ (7 : ℝ)) continuous_const (BΨ := 7) (fun _ ↦ by norm_num)
  exact ⟨heq Vc, hcont⟩

/-- Positive KAT 2: Exponential slice cushion budget and `R`-uniform `(1 / 16)` multi-rung sum at
    `R' = 4`, `r = 3` (`R = 80 ≤ 2^4 * 5`), `C_step = 1`, `ρ_pad = 1 / 32`. -/
theorem cushion_and_sixteenth_rung_sum_kat :
    (∀ j : ℕ, (j + 1) ^ 2 ≤ 2 ^ j * 4) ∧
    (80 : ℝ) ^ 4 *
        (∑ j ∈ Finset.range 4, (1 : ℝ) * (1 / 16 : ℝ) ^ (4 - j) * (1 / 32 : ℝ) ^ (j + 1)) ≤
      (5 : ℝ) ^ 4 := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · simpa only [one_mul] using
      dyadicCushionBudget_fits_exponential_slice.2 (C_pad := 1) (R' := 4) (by decide) j
  · simpa only [one_mul, show (4 : ℝ) + 1 = 5 by norm_num,
        show ((80 : ℕ) : ℝ) = 80 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num] using
      geom_sixteenth_rung_sum_mul_quartic_le (r := 3) (R := 80) (R' := 4) (C_step := 1)
        (ρ_pad := 1 / 32) (by decide) zero_le_one (by norm_num) le_rfl

#print axioms su2_oneRungRefPickupCarrier_const_kat
#print axioms cushion_and_sixteenth_rung_sum_kat

end

end Aperanton.OneRungRefPickupCoarseChartLipschitzProbe
