/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe (`SGHB1`–`SGHB4b`) for `Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4DProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ExteriorBandChessboardCutoff4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

/-- `SGHB1`: Concrete sub-Gamma Herbst bound on `Measure.dirac (0 : ℝ)` with `X ≡ 0`,
    `c = 1`, `θ = 1 / 2`, `t = 1`. -/
theorem sghb1_dirac_probe :
    ∫ _x : ℝ, Real.exp ((1 : ℝ) * (0 : ℝ)) ∂(Measure.dirac (0 : ℝ)) ≤
      Real.exp ((1 : ℝ) * (1 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) * |(1 : ℝ)|)) :=
  herbst_lsi_subgamma_bernstein_mgf_le (Measure.dirac (0 : ℝ))
    (X := fun _ ↦ 0) aestronglyMeasurable_const (B_X := 0) (c := 1) (θ := 1 / 2)
    (fun _ ↦ by simp) (by simp)
    (fun s ↦ by
      simp only [mul_zero, sub_zero, add_zero, one_mul, mul_one,
        Real.exp_zero, integral_const, probReal_univ, one_smul, Real.log_one]
      exact sq_nonneg s)
    (t := 1) (by norm_num)

/-- `SGHB2`: Concrete `SU(2)` expanding exterior band tail bound for all `R ≥ 1` and `N_shells`. -/
theorem sghb2_su2_probe :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ {β : ℝ}, β_star ≤ β →
      ∀ {n M R N_shells : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      4 * (R + N_shells + 1) ≤ M →
        Real.exp (2 * ((1 : ℝ) * (R : ℝ) ^ 4)) *
          (∑ k ∈ Finset.range N_shells,
            ymExpect4D (SUNGroup 2)
              (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
              (fun U ↦ 1 - superBandCutoff
                (sunFaithfulGaugeCarrier 2 (by decide))
                (1 / 10) (1 / 10) M R k U)) ≤ 1 :=
  superBandCutoff_sum_mul_exp_two_a_le_one_evenBox
    (sunFaithfulGaugeCarrier 2 (by decide))
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) ≤ 1)

/-- `SGHB3a` & `SGHB3c`: Quadratic exponential Taylor bound and `SU2Group` half-side `r = 2` on
    `cube4 4` (`4 / 2 ≤ 2`). -/
theorem sghb3_su2_probe (u β : ℝ) (W : Link4D (cube4 4) → SU2Group) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| ∧
    ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 2 0
      (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) W =
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) :=
  ⟨exp_le_one_add_id_add_half_sq_exp_abs u,
    ballCondExpect_eq_ymExpect4D_of_div_two_le SU2Group
      (continuous_charPlaq SU2Group su2FundRep) β (by decide : 4 / 2 ≤ 2) 0
      (continuous_plaqCubeCellField (continuous_charPlaq SU2Group su2FundRep) 0) W⟩

end Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4DProbe
