/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# Positive Probe (`CSFH1`–`CSFH4`) for `Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4DProbe

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys Aperanton.DefectCurvatureSlopeBound4D
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-- `CSFH1` & `CSFH2`: Concrete `SU(2)` curvature ceiling and super-exponential dyadic slope
    convergence in the `1/75` sublevel. -/
theorem csfh1_csfh2_su2_probe {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hsub : swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N₀ ≤
      1 / 75) :
    0 ≤ actionVariance (G := SU2Group) (charPlaq SU2Group su2FundRep) β (cube4 2) ∧
    defectCurvature (G := SU2Group) (charPlaq SU2Group su2FundRep) β 2 ≤
      2 * (48 * 2 * (2 : ℝ) ^ 4) ^ 2 ∧
    Tendsto (fun m : ℕ ↦
      max (defectSlope su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ m * N₀)) 0)
      atTop (𝓝 0) :=
  ⟨actionVariance_nonneg SU2Group (continuous_charPlaq SU2Group su2FundRep) β (cube4 2),
   defectCurvature_le_two_mul_fortyeight_sq SU2Group (continuous_charPlaq SU2Group su2FundRep)
     zero_le_two (abs_charPlaq_le_dim SU2Group su2FundRep) β 2,
   tendsto_cold_sublevel_dyadic_defectSlope_posPart_zero SU2Group
     su2IsCompactConnectedSimpleLieGroup hβ hN₀ hsub⟩

/-- `CSFH3` & `CSFH4`: Ground-eigenvalue cancellation, excited sum bound, Feynman–Hellmann
    derivative, Shannon bound, and gap-beta slope bound on `Fin 2`. -/
theorem csfh3_csfh4_spectral_probe :
    2 * Real.log ((3 : ℝ) ^ 4 * (1 + ∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 10 : ℝ))) -
        Real.log ((3 : ℝ) ^ (2 * 4) *
          (1 + ∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 10 : ℝ) ^ 2)) =
      2 * Real.log (1 + ∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 10 : ℝ)) -
        Real.log (1 + ∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 10 : ℝ) ^ 2) ∧
    HasDerivAt
      (fun b : ℝ ↦
        2 * Real.log (1 + ∑ _i ∈ (Finset.univ : Finset (Fin 2)), Real.exp (-(4 : ℝ) * b)) -
          Real.log (1 + ∑ _i ∈ (Finset.univ : Finset (Fin 2)),
            (Real.exp (-(4 : ℝ) * b)) ^ 2))
      (∑ _i ∈ (Finset.univ : Finset (Fin 2)), 2 * (-(1 : ℝ) / 1) *
        (Real.exp (-(4 : ℝ) * 1) * Real.log (1 / Real.exp (-(4 : ℝ) * 1))) *
        (1 / (1 + ∑ _j ∈ (Finset.univ : Finset (Fin 2)), Real.exp (-(4 : ℝ) * 1)) -
          Real.exp (-(4 : ℝ) * 1) /
            (1 + ∑ _j ∈ (Finset.univ : Finset (Fin 2)), (Real.exp (-(4 : ℝ) * 1)) ^ 2)))
      1 ∧
    (∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ) * Real.log (1 / (1 / 2 : ℝ))) ≤
      (∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ)) *
        Real.log (((Finset.univ : Finset (Fin 2)).card : ℝ) /
          ∑ _i ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ)) :=
  ⟨spectralDefect_ground_cancel Finset.univ (by norm_num : (0 : ℝ) < 3) 4 _
     (fun _ _ ↦ by norm_num),
   hasDerivAt_spectralDefect_feynman_hellmann Finset.univ 4 (fun _ b ↦ b) (fun _ ↦ 1) 1
     (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ hasDerivAt_id 1),
   sum_mul_log_inv_le_shannon Finset.univ _ (fun _ _ ↦ by norm_num) (by norm_num)⟩

abbrev csfh4b_check := @spectralDefect_deriv_le_of_gap_beta_ratio (Fin 2)

end Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4DProbe
