/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D

/-!
# Positive KAT and Axiom Probe for `ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D`
-/

set_option autoImplicit false

namespace Aperanton.ConcentricAnnulusMarkovShellProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D

/-- `K1`: Degenerate `r_in = 0, n = 0` singleton check, general `SU2Group` annulus dimension
    equality, and 2-shell plaquette span check across all `(Nc, z₀, p)`. -/
theorem kat1_annulus_twoShell_and_su2_dim
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ)
    (p : Plaquette4D (scaleBox4D 1 Nc)) :
    annulusBlockShell4D z₀ 0 0 0 = {z₀} ∧
    plaquetteMaxShellDist (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ p ≤
      plaquetteMinShellDist (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ p + 1 ∧
    regBlockFibreDim su2IsCompactConnectedSimpleLieGroup
        (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
        (concentricBlockAnnulus4D z₀ r_in n) =
      flatDim (annulusShellDim4D su2IsCompactConnectedSimpleLieGroup
        (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ r_in n) n :=
  ⟨annulusBlockShell_zero_n_eq_singleton z₀ 0,
   (plaquetteMaxShellDist_le_min_add_one (fun _ ↦ rfl) z₀ p).2,
   regBlockFibreDim_annulus_eq_flatDim su2IsCompactConnectedSimpleLieGroup
     (fun _ ↦ rfl) z₀ r_in n⟩

/-- `K2`: Degenerate `lam = 0` (`0` linearized step sum) and concrete `lam = 20, κ = 1 / 10`
    (`lam^2 / κ = 4000`) linearized convex exterior step bound `≤ 2 * (20 / √(1/10))`. -/
theorem kat2_convex_interp_linearization :
    (let M₀ := convexStepCount 0 1
     (M₀ : ℝ) * Real.sqrt (Real.exp (((0 / (M₀ : ℝ)) ^ 2) / 1) - 1) ≤ 0) ∧
    (let M₁ := convexStepCount 20 (1 / 10)
     (M₁ : ℝ) * Real.sqrt (Real.exp (((20 / (M₁ : ℝ)) ^ 2) / (1 / 10)) - 1) ≤
       2 * (20 / Real.sqrt (1 / 10))) := by
  refine ⟨?_, (convex_interp_step_sum_le_two_mul_linear
    (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (0 : ℝ) < 1 / 10)).2.2⟩
  have h0 := (convex_interp_step_sum_le_two_mul_linear
    (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1)).2.2
  refine h0.trans ?_
  norm_num

/-- `K3`: Degenerate `β = 0` check of `annulusLayerWilsonPart_crossLip_le` on `SU2Group`
    (`0` mixed difference!). -/
theorem kat3_zero_beta_wilson_crossLip_su2
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ)
    (W_bg_Λ : NonTreeIn4D Nc (scaleBox4D 1 Nc) (fun _ ↦ rfl)
      (concentricBlockAnnulus4D z₀ r_in 1) → SU2Group)
    (y y' : Fin (annulusShellDim4D su2IsCompactConnectedSimpleLieGroup
      (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ r_in 1 1) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-0 : ℝ) 0) (hy' : ∀ j, y' j ∈ Set.Icc (-0 : ℝ) 0)
    (x x' : Fin (annulusShellDim4D su2IsCompactConnectedSimpleLieGroup
      (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ r_in 1 0) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-0 : ℝ) 0) (hx' : ∀ i, x' i ∈ Set.Icc (-0 : ℝ) 0) :
    let A_W := annulusLayerWilsonPart su2IsCompactConnectedSimpleLieGroup
      (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ r_in 1 0 W_bg_Λ 0
    |(A_W y' x - A_W y x) - (A_W y' x' - A_W y x')| ≤ 0 := by
  intro A_W
  have h := annulusLayerWilsonPart_crossLip_le su2IsCompactConnectedSimpleLieGroup
    (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ r_in 1 (le_rfl : (0 : ℝ) ≤ 0)
    (by simp : Real.sqrt _ * 0 ≤ 1 / 10) W_bg_Λ (by decide : 0 < 1)
    y y' hy hy' x x' hx hx'
  dsimp only [A_W]
  refine h.trans ?_
  norm_num

#print axioms kat1_annulus_twoShell_and_su2_dim
#print axioms kat2_convex_interp_linearization
#print axioms kat3_zero_beta_wilson_crossLip_su2

end Aperanton.ConcentricAnnulusMarkovShellProbe
