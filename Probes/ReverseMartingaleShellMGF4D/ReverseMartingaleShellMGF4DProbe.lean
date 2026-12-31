/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D

/-!
# Positive Probe (`RM0`–`RM7`) for `Aperanton.ReverseMartingaleShellMGF4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.ReverseMartingaleShellMGF4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.ReverseMartingaleShellMGF4D

/-- `RM0`: Elementary Hoeffding secant and `cosh u ≤ exp (u ^ 2 / 2)` instantiated at `b = 2`. -/
theorem rm0_probe (u x t : ℝ) (hx : |x| ≤ 2) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) ∧
    Real.exp (t * x) ≤
      (Real.exp (t * 2) + Real.exp (-(t * 2))) / 2 +
        ((Real.exp (t * 2) - Real.exp (-(t * 2))) / (2 * 2)) * x :=
  ⟨avg_exp_neg_le_exp_sq_half u, exp_mul_le_affine_cosh (by norm_num : (0 : ℝ) < 2) hx t⟩

/-- `RM1` & `RM2`: Concrete `SU2Group` shell MGF bound on `cube4 4` for `Φ ≡ 0`. -/
theorem rm1_rm2_su2_probe (β t : ℝ) (W : Link4D (cube4 4) → SU2Group) :
    ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 2 0
      (fun U ↦ Real.exp (t *
        (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 1 0 (fun _ ↦ (0 : ℝ)) U -
          ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 2 0 (fun _ ↦ (0 : ℝ)) U)))
      W ≤ Real.exp (t ^ 2 * 1 ^ 2 / 2) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
      (fun U ↦ Real.exp (∑ i ∈ Finset.range 2, (1 : ℝ) *
        (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 (1 + i) 0
          (fun _ ↦ (0 : ℝ)) U -
          ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 (1 + i + 1) 0
            (fun _ ↦ (0 : ℝ)) U))) ≤
      Real.exp (∑ _i ∈ Finset.range 2, (1 : ℝ) ^ 2 * 1 ^ 2 / 2) := by
  have hs : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  have hosc : ∀ (r R : ℕ) (U : Link4D (cube4 4) → SU2Group),
      |ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 r 0 (fun _ ↦ (0 : ℝ)) U -
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 R 0 (fun _ ↦ (0 : ℝ)) U| ≤
        1 := by
    intro r R U
    have hz : ∀ m : ℕ,
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 m 0
          (fun _ ↦ (0 : ℝ)) U = 0 := fun m ↦ by
      unfold ballCondExpect
      simp only [mul_zero, MeasureTheory.integral_zero, zero_div]
    rw [hz r, hz R, sub_self, abs_zero]
    exact zero_le_one
  refine ⟨ballCondExpect_exp_increment_le_of_osc SU2Group hs β (by omega : 1 ≤ 2) 0
      continuous_const zero_lt_one (hosc 1 2) t W,
    ymExpect4D_exp_sum_shell_increments_le SU2Group hs β 0 continuous_const
      (fun _ ↦ 1) (fun _ ↦ 1 ^ 2 * 1 ^ 2 / 2) 1 2 fun i _ W' ↦
        ballCondExpect_exp_increment_le_of_osc SU2Group hs β (Nat.le_succ _) 0
          continuous_const zero_lt_one (hosc (1 + i) (1 + i + 1)) 1 W'⟩

/-- `RM3` & `RM6`: Concrete `SU2Group` `annulusCondCentred` decomposition on `cube4 4`. -/
theorem rm3_rm6_su2_probe (β : ℝ) (U : Link4D (cube4 4) → SU2Group) :
    annulusCondCentred SU2Group (charPlaq SU2Group su2FundRep) β 4 1
      (plaqCubeCellField (charPlaq SU2Group su2FundRep)) 0 U =
    ∑ k ∈ Finset.range (1 + 2), annShellWeight 1 k *
      (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 (1 + k) 0
        (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) U -
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 (1 + k + 1) 0
          (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) U) :=
  annulusCondCentred_eq_all_shells SU2Group (continuous_charPlaq SU2Group su2FundRep) β
    (le_rfl : 1 ≤ 1) (by omega : 4 ≤ 1 + 1 + 2)
    (continuous_plaqCubeCellField (continuous_charPlaq SU2Group su2FundRep) 0) U

/-- `RM4` & `RM7`: Concrete `SU(2)` Riccati potential peel-off on `cube4 4` and sub-Gaussian
    shell cold-pair reduction. -/
theorem rm4_and_rm7_su2_probe (β : ℝ) (F : FaithfulGaugeCarrier SU2Group 2)
    (hshell_cold : ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (b : ℝ),
      swapDefect4D SU2Group F.wilsonPlaq b (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ (1 / 16 : ℝ) * (dyadicConfBase M₁ m : ℝ) →
        ∃ (n : ℕ) (σ : ℕ → ℝ),
          twoLoopTorusSide M₁ K m ≤ R + R + n ∧
          (∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2 ≤
            2 * Real.log (2 / 2) * (F.c_R * 1) ^ 2 / (R : ℝ) ^ 8) ∧
          ∀ k : ℕ, k < R + n →
            ∀ (t : ℝ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group),
              ballCondExpect SU2Group F.wilsonPlaq b (twoLoopTorusSide M₁ K m) (R + k + 1) 0
                (fun U ↦ Real.exp (t *
                  (ballCondExpect SU2Group F.wilsonPlaq b (twoLoopTorusSide M₁ K m) (R + k) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U -
                    ballCondExpect SU2Group F.wilsonPlaq b (twoLoopTorusSide M₁ K m) (R + k + 1) 0
                      (plaqCubeCellField F.wilsonPlaq 0) U))) W ≤
                Real.exp (t ^ 2 * σ (R + k) ^ 2 / 2)) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (fun U ↦ (1 : ℝ) * (∏ _i ∈ Finset.range 2, (1 : ℝ)) *
          Real.exp (0 + ∑ i ∈ Finset.range 2, (1 : ℝ) *
            (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 (1 + i) 0
              (fun _ ↦ (0 : ℝ)) U -
              ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 (1 + i + 1) 0
                (fun _ ↦ (0 : ℝ)) U))) ≤
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (fun _ ↦ (1 : ℝ) * Real.exp 0) *
        Real.exp (∑ _i ∈ Finset.range 2, (1 : ℝ) ^ 2 * 1 ^ 2 / 2) ∧
    ColdPairSpanningCutSetMGFHyp F (1 / 16) 1 2 (1 / 10) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hosc : ∀ (r R : ℕ) (U : Link4D (cube4 4) → SU2Group),
      |ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 r 0 (fun _ ↦ (0 : ℝ)) U -
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 R 0 (fun _ ↦ (0 : ℝ)) U| ≤
        1 := by
    intro r R U
    have hz : ∀ m : ℕ,
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β 4 m 0
          (fun _ ↦ (0 : ℝ)) U = 0 := fun m ↦ by
      unfold ballCondExpect
      simp only [mul_zero, MeasureTheory.integral_zero, zero_div]
    rw [hz r, hz R, sub_self, abs_zero]
    exact zero_le_one
  refine ⟨ymExpect4D_exp_riccati_cutoff_shells_le SU2Group hs β (M := 4) 0
      (Φ := fun _ ↦ (0 : ℝ)) continuous_const (fun _ ↦ 1) (fun _ ↦ (1 : ℝ) ^ 2 * 1 ^ 2 / 2)
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) 1 2
      (G_out := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ continuous_const) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const)
      (fun _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ rfl) (fun i _ W ↦ ?_),
    coldPair_mgf_of_shell_subgaussian F zero_lt_one le_rfl hshell_cold⟩
  rw [one_mul, one_mul, add_zero]
  simp only [add_zero]
  exact ballCondExpect_exp_increment_le_of_osc SU2Group hs β (Nat.le_succ _) 0
    continuous_const zero_lt_one (hosc (1 + i) (1 + i + 1)) 1 W

end Aperanton.ReverseMartingaleShellMGF4DProbe
