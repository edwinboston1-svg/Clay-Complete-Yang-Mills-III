/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedConvexExtensionHerbstDipoleAndSeamWeld4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive KATs & Axiom Audit for `CurvedConvexExtensionHerbstDipoleAndSeamWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.CurvedConvexHerbstDipoleProbe

open MeasureTheory Set
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.CurvedConvexExtensionHerbstDipoleAndSeamWeld4D

/-- `K1`: Concrete check of global majorization `1 - cos t ≤ convexCosExt (π / 3) t` on `ℝ`
    and exact small-field agreement at `t = π / 6`. -/
theorem kat1_pi_div_three_global_maj_and_sf_eq :
    (∀ t : ℝ, 1 - Real.cos t ≤ convexCosExt (Real.pi / 3) t) ∧
    convexCosExt (Real.pi / 3) (Real.pi / 6) = 1 - Real.cos (Real.pi / 6) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun t ↦ (one_sub_cos_le_convexCosExt (by linarith) (by linarith) t).2, ?_⟩
  exact (convexCosExt_eq_one_sub_cos_of_abs_le (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩)).2.2

/-- `K2`: Concrete `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`) instantiation of
    `pureUV_tentAnnulus_herbst_dipole_linear_and_quad_mgf_le` at `R = 2, β_min = 0, β = 204`
    for zero observable `X = 0` on `probHaar SU2Group`. -/
theorem kat2_su2_pureUV_tentAnnulus_dipole_bounds :
    let c_dip := 4802 * (1 : ℝ) ^ 2 /
      Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.kappaPureUVBE
        su2IsCompactConnectedSimpleLieGroup 1 0
    0 < c_dip ∧
    (∀ t : ℝ,
      probGibbsExpect (probHaar SU2Group) (fun _ ↦ 1)
        (Set.univ.indicator fun _ ↦ Real.exp (t * (0 : ℝ))) ≤
        Real.exp (((c_dip * ((2 : ℕ) : ℝ)⁻¹ ^ 4) / 2) * t ^ 2)) ∧
    probGibbsExpect (probHaar SU2Group) (fun _ ↦ 1)
      (Set.univ.indicator fun _ ↦
        Real.exp (((4 * (c_dip * ((2 : ℕ) : ℝ)⁻¹ ^ 4))⁻¹) * (0 : ℝ) ^ 2)) ≤ 2 := by
  have h := pureUV_tentAnnulus_herbst_dipole_linear_and_quad_mgf_le
    su2IsCompactConnectedSimpleLieGroup (probHaar SU2Group)
    (a := 1) (β_min := 0) (β := 204) (C_dW := 1)
    one_pos le_rfl (by norm_num) one_pos (R := 2) (by norm_num)
    (fun _ ↦ 0) 0 1
    (fun x _ ↦ by simp [bwdDiffZ4])
    (w_true := fun _ ↦ 1) (w_ext := fun _ ↦ 1) (X := fun _ ↦ 0)
    continuous_const (fun _ ↦ one_pos)
    continuous_const (fun _ ↦ one_pos)
    (fun _ ↦ le_rfl) MeasurableSet.univ (fun _ _ ↦ rfl)
    continuous_const (by simp)
    (L_lip := 0)
    (by
      have hnn : 0 ≤ ∑ x ∈ boxZ4 (2 * 2 + 1),
          ((-(bwdDiffZ4 0 (fun _ ↦ 0) x)) ^ 2 + (bwdDiffZ4 1 (fun _ ↦ 0) x) ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith)
    (fun s ↦ by
      have : IsProbabilityMeasure (probHaar SU2Group) := inferInstance
      simp [probGibbsZ])
  exact h

/-- `K3`: Foil check at `r₀ = 2 * π / 3`. -/
theorem kat3_foil_two_pi_div_three :
    convexCosExt (2 * Real.pi / 3) (4 * Real.pi) < 1 - Real.cos (4 * Real.pi) :=
  convexCosExt_gt_pi_div_two_fails_majorization_foil.2


end Aperanton.CurvedConvexHerbstDipoleProbe
