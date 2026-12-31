/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D

/-!
# Positive KAT and Axiom Probe for
# `ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D

abbrev su2Lie := su2IsCompactConnectedSimpleLieGroup

/-- `K1`: Concrete `SU(2)` positivity and `β`-uniform `< 1` contraction ratio across `β = 0` and
    `β = 10^6`. -/
theorem kat1_su2_clean_contraction_ratio_beta_uniform :
    0 < cleanCollarChartRadius su2Lie ∧
    0 < cleanStapledKerCrossConst su2Lie ∧
    0 ≤ annulusCleanContractionRatio su2Lie (1 / 10 ^ 19) ∧
    annulusCleanContractionRatio su2Lie (1 / 10 ^ 19) < 1 ∧
    (annulusCleanCrossConst su2Lie 0 0) ^ 2 /
        ((annulusCleanCrossConst su2Lie 0 0) ^ 2 +
          (kappaStapledChart su2Lie (1 / 10 ^ 19) 0) ^ 2) ≤
      annulusCleanContractionRatio su2Lie (1 / 10 ^ 19) ∧
    (annulusCleanCrossConst su2Lie ((1 / 10 ^ 19) * (10 ^ 6 : ℝ)) (10 ^ 6 : ℝ)) ^ 2 /
        ((annulusCleanCrossConst su2Lie
            ((1 / 10 ^ 19) * (10 ^ 6 : ℝ)) (10 ^ 6 : ℝ)) ^ 2 +
          (kappaStapledChart su2Lie (1 / 10 ^ 19) (10 ^ 6 : ℝ)) ^ 2) ≤
      annulusCleanContractionRatio su2Lie (1 / 10 ^ 19) := by
  have hq := annulusCleanContractionRatio_beta_independent su2Lie
    (a_ker := (1 / 10 ^ 19 : ℝ)) (by norm_num)
  refine ⟨cleanCollarChartRadius_pos su2Lie,
    cleanStapledKerCrossConst_pos su2Lie,
    hq.1, hq.2.1, ?_, hq.2.2 (by norm_num)⟩
  simpa using hq.2.2 (β := 0) le_rfl

/-- `K2`: Concrete frustrated `M = 0` two-point quadratic growth check at `a = 10, δ = 1 / 20`,
    and degenerate `a = 0` clean-collar mixed-difference check on `SU(2)`. -/
theorem kat2_frustrated_quadratic_bed_and_zero_a_su2 :
    (let Z : ℝ → ℝ → ℝ := fun s t ↦
        (Real.exp (10 * (s + t)) + Real.exp (-(10 * (s + t)))) / 2;
      (1 / 24 : ℝ) ≤
        (Real.log (Z (1 / 20) (1 / 20)) - Real.log (Z 0 (1 / 20))) -
          (Real.log (Z (1 / 20) 0) - Real.log (Z 0 0))) ∧
    (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
      (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
      let K : ℝ → ℝ → ℝ := fun _s _t ↦
        -Real.log (stapledLinkKer (Nc := Nc) (Nf := Nf)
          (carrierRange su2Lie) (matrixPlaq su2Lie)
          0 (fun _ : Link4D Nf ↦ 1) ((0 : Site4D Nc), (0 : Fin 4)) 1);
      |(K 1 1 - K 0 1) - (K 1 0 - K 0 0)| ≤ 0) := by
  refine ⟨?_, ?_⟩
  · have hb := frustratedTwoPoint_logMean_mixedDiff_quadratic_bed
      (a := 10) (δ₁ := 1 / 20) (δ₂ := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hb ⊢
    linarith
  · intro Nc Nf _ _ hNf
    have hch : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        condStepHol (fun _ : Link4D Nf ↦ (1 : carrierRange su2Lie)) y ν b = 1 :=
      fun _ _ b ↦ by cases b <;> rfl
    have hfw : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        fwdTransPath (fun _ : Link4D Nf ↦ (1 : carrierRange su2Lie)) y η σ = 1 :=
      fun _ _ _ ↦ by unfold fwdTransPath; simp only [hch, mul_one]
    have hlg : ∀ (y : Site4D Nf) (μ : Fin 4),
        longTwoStep (fun _ : Link4D Nf ↦ (1 : carrierRange su2Lie)) y μ = 1 :=
      fun _ _ ↦ by unfold longTwoStep; dsimp only; exact mul_one 1
    have h0 := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a
      su2Lie hNf (a := 0) le_rfl ((0 : Site4D Nc), (0 : Fin 4))
      (fun _ _ _ ↦ 1) 1 (δ₁ := 0) (δ₂ := 0) le_rfl le_rfl zero_le_two zero_le_two
      (fun _ _ _ _ η _ σ ↦ by
        have hhol : stapledPathHolonomy
            (fun _ : Link4D Nf ↦ (1 : carrierRange su2Lie))
            ((0 : Site4D Nc), (0 : Fin 4)) η σ = 1 := by
          unfold stapledPathHolonomy; simp only [hfw, hlg, inv_one, mul_one]
        rw [hhol, sub_self, frobNorm_zero]
        have hrb := cleanCollarChartRadius_pos su2Lie
        unfold cleanCollarPathRadius
        positivity)
      (fun _ _ _ _ _ _ _ _ ↦ by rw [sub_self, frobNorm_zero, zero_mul])
      (fun _ _ _ _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ _ _ _ ↦ by rw [sub_self, frobNorm_zero, zero_mul])
      (fun _ _ _ _ _ _ _ _ ↦ rfl) 1
    dsimp only at h0 ⊢
    simpa only [mul_zero] using h0

/-- `K3`: `W_out`-independence of `annulusInnerPot` at `r_in = 0` on `SU(2)` (`Nc`, `Nf`)
    and existence of positive chart radius `r_0 > 0` in `CCCL3`. -/
theorem kat3_su2_innerPot_indep_and_weld_radius :
    (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (W_out₁ W_out₀ :
          Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D.NonTreeOut4D
            Nc Nf hNf (concentricBlockAnnulus4D (0 : Site4D Nc) 0 1) → SU2Group)
        (x_in : Fin (annulusShellDim4D su2Lie hNf (0 : Site4D Nc) 0 1 1) → ℝ),
      annulusInnerPot su2Lie hNf 0 0 1 1 1 (fun _ ↦ 1) W_out₁ (fun _ ↦ 1) x_in =
        annulusInnerPot su2Lie hNf 0 0 1 1 1 (fun _ ↦ 1) W_out₀ (fun _ ↦ 1) x_in) ∧
    (∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 100) := by
  refine ⟨fun hNf W_out₁ W_out₀ x_in ↦ annulusInnerPot_indep_of_W_out_at_zero
    su2Lie hNf 0 1 1 1 (fun _ ↦ 1) W_out₁ W_out₀ (fun _ ↦ 1) x_in, ?_⟩
  obtain ⟨r_0, hr0, _, h100, _⟩ :=
    concentricBlockAnnulus_condFluctExpect_cleanCollar_weld su2Lie
  exact ⟨r_0, hr0, h100⟩

#print axioms kat1_su2_clean_contraction_ratio_beta_uniform
#print axioms kat2_frustrated_quadratic_bed_and_zero_a_su2
#print axioms kat3_su2_innerPot_indep_and_weld_radius

end Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzProbe
