/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HubbardStratonovichQuadShellMGF4D

/-!
# Positive Probe (`HSQM1`–`HSQM4`) for `Aperanton.HubbardStratonovichQuadShellMGF4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.HubbardStratonovichQuadShellMGF4DProbe

open MeasureTheory Set Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.HubbardStratonovichQuadShellMGF4D

/-- `HSQM1a`, `HSQM1b`, & `HSQM2a`: Concrete Hubbard–Stratonovich, Dirac square MGF, and discrete
    exponential convexity checks. -/
theorem hsqm1_hsqm2a_probe (y : ℝ) :
    Real.exp ((1 : ℝ) * y ^ 2) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ z : ℝ, Real.exp (-(z ^ 2) + (2 * Real.sqrt 1 * z) * y) ∧
    (∫ _x : ℝ, (Set.univ : Set ℝ).indicator
        (fun _ ↦ Real.exp ((1 / 8 : ℝ) * (0 : ℝ) ^ 2)) _x ∂(Measure.dirac (0 : ℝ)) ≤
      1 / Real.sqrt (1 - 4 * (1 / 8 : ℝ) * (1 : ℝ) ^ 2)) ∧
    Real.exp (∑ j : Fin 2, (1 / 2 : ℝ) * (j : ℝ)) ≤
      ∑ j : Fin 2, (1 / 2 : ℝ) * Real.exp (j : ℝ) := by
  refine ⟨hubbard_stratonovich_exp_sq_eq zero_le_one y, ?_, ?_⟩
  · refine indicator_subgaussian_sq_mgf_le (Measure.dirac (0 : ℝ)) MeasurableSet.univ
      (Z := fun _ : ℝ ↦ (0 : ℝ)) measurable_const (B_Z := 0) (fun _ _ ↦ by simp)
      (σ := 1) (fun s ↦ ?_) (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    simp only [Set.indicator_univ, mul_zero, Real.exp_zero, integral_const, probReal_univ,
      one_smul]
    exact Real.one_le_exp (by positivity)
  · exact discrete_exp_weighted_sum_le two_pos (fun _ ↦ by norm_num) (by norm_num)

/-- `HSQM2b`: Concrete 2-component quadratic sub-Gaussian MGF bound on `(ℝ, Measure.dirac 0)`. -/
theorem hsqm2b_multicomp_dirac_probe :
    (∫ x : ℝ, (Set.univ : Set ℝ).indicator
        (fun _ ↦ Real.exp ((1 : ℝ) * ∑ _j : Fin 2, (0 : ℝ) ^ 2)) x ∂(Measure.dirac (0 : ℝ))) ≤
      1 / Real.sqrt (1 - 4 * (1 : ℝ) * (∑ _j : Fin 2, (1 : ℝ) ^ 2) / 16) := by
  refine multiComp_indicator_subgaussian_sq_mgf_le (Measure.dirac (0 : ℝ)) MeasurableSet.univ
    two_pos (Z := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ measurable_const) (B_Z := 0) (fun _ _ _ ↦ by simp)
    (L := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (κ := 16) (by norm_num) (fun _ _ ↦ ?_)
    zero_le_one (by norm_num)
  simp only [Set.indicator_univ, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
  exact Real.one_le_exp (by positivity)

/-- `HSQM4`: Concrete 4D `SU(2)` `R ^ 4 * R ^ (-4) = 1` harmonic-response cold-pair MGF bound. -/
theorem hsqm4_su2_coldpair_quad_probe
    (F : FaithfulGaugeCarrier SU2Group 2)
    {β : ℝ} (hβ_lo : max 1 (16 * (F.c_R * 1)⁻¹ * 1 / (3 * 1)) ≤ β)
    (hG_meas : MeasurableSet (spanningCutSetGoodEvent4D F (1 / 10) 4 2))
    {Z : Fin 1 → (Link4D (cube4 4) → SU2Group) → ℝ} (hZ_cont : ∀ j : Fin 1, Continuous (Z j))
    (hZ_subg : ∀ (j : Fin 1) (s : ℝ),
      ymExpect4D SU2Group F.wilsonPlaq β (cube4 4)
        ((spanningCutSetGoodEvent4D F (1 / 10) 4 2).indicator
          (fun U ↦ Real.exp (s * Z j U))) ≤
        Real.exp (((2 : ℝ)⁻¹ ^ 2) ^ 2 * s ^ 2 / (1 * β)))
    (hdom : ∀ U ∈ spanningCutSetGoodEvent4D F (1 / 10) 4 2,
      |annulusCondCentred SU2Group F.wilsonPlaq β 4 2 (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
        1 * ((2 : ℝ)⁻¹) ^ 4 + ∑ j : Fin 1, (Z j U) ^ 2) :
    ymExpect4D SU2Group F.wilsonPlaq β (cube4 4)
      ((spanningCutSetGoodEvent4D F (1 / 10) 4 2).indicator
        (fun U ↦ Real.exp (((F.c_R * 1)⁻¹ * ((2 : ℕ) : ℝ) ^ 4) *
          |annulusCondCentred SU2Group F.wilsonPlaq β 4 2
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
      2 * Real.exp ((F.c_R * 1)⁻¹ * 1) :=
  coldPair_mgf_of_quadratic_harmonic_response F (1 / 10) zero_lt_one zero_lt_one zero_le_one
    (M := 4) (R := 2) (by omega) hβ_lo hG_meas one_pos hZ_cont
    (L := fun _ ↦ (2 : ℝ)⁻¹ ^ 2) (fun _ ↦ by norm_num) (by norm_num) hZ_subg hdom

end Aperanton.HubbardStratonovichQuadShellMGF4DProbe
