/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedSliceStiffnessDialShare4D

/-!
# Consumer Probe for `IntegratedSliceStiffnessDialShare4D`

Instantiates Task B1 (`(d3)`) / Task A4 SWITCH's Gaussian block mode-by-mode dial share,
dimension-free exponential box face-weight decay, exact finite-box `[-1, 1]` virial stiffness and
whole-exponent dial derivative, parity vanishing of odd cubic dial responses, multi-rung
`(1 / 16) ^ n` product bounds, and `SU2Group` lattice integrated-slice dial-share responses and
16-cell `1 / 16` share on `ymExpect4D`, and prints the kernel footprint of every exported
declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.IntegratedSliceStiffnessDialShare4D

namespace Aperanton.IntegratedSliceStiffnessDialShareProbe

noncomputable section

/-- Concrete Gaussian mode dial-share instantiation at `s_Θ = 1 / 16`, `a_ker = 1 / 4`. -/
theorem probe_gaussian_mode_dialShare :
    HasDerivAt (fun lam : ℝ ↦ wholeExpModeStiffness 64 lam (1 / 16) (1 / 4) 1)
        ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * 1 / (1 + 1 / 4))) 0 ∧
      HasDerivAt (fun lam : ℝ ↦ fineOnlyModeStiffness 64 lam (1 / 16) (1 / 4) 1)
        ((1 / 16 : ℝ) * 1 * ((1 / 4 : ℝ) / (1 / 4 + 1)) ^ 2) 0 :=
  ⟨(hasDerivAt_wholeExpModeStiffness 64 (1 / 16) (1 / 4) 1 (by norm_num) zero_le_one).1,
   (hasDerivAt_fineOnlyModeStiffness (by norm_num) (by norm_num) (by norm_num) zero_le_one).1⟩

/-- Concrete instantiation of `faceWeight_ratio_le_of_midpoint_convex` on `[-1, 1] ^ 4`. -/
theorem probe_faceWeight_exp_decay (κ : ℝ) (hκ : 0 < κ) :
    let u : (Fin 4 → ℝ) → ℝ := fun x ↦ (κ / 2) * ∑ i : Fin 4, (x i) ^ 2
    faceWeight 3 (-1) 1 u 1 /
        boxIterIntegral 4 (-1) 1 (fun x ↦ Real.exp (-u x)) ≤
      4 * Real.exp (-(9 / 32) * κ) := by
  intro u
  have hu : Continuous u :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)
  have hsc : ∀ x x' : Fin 4 → ℝ,
      (∀ i, x i ∈ Set.Icc (-1) 1) → (∀ i, x' i ∈ Set.Icc (-1) 1) →
      u (fun i ↦ (x i + x' i) / 2) ≤
        (u x + u x') / 2 - (κ / 8) * ∑ i : Fin 4, (x i - x' i) ^ 2 := by
    intro x x' _ _
    dsimp only [u]
    have hsum : (∑ i : Fin 4, ((x i + x' i) / 2) ^ 2) =
        (∑ i : Fin 4, (x i) ^ 2 + ∑ i : Fin 4, (x' i) ^ 2) / 2 -
          (1 / 4 : ℝ) * ∑ i : Fin 4, (x i - x' i) ^ 2 := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsum]; linarith
  have hout := (faceWeight_ratio_le_of_midpoint_convex (r := 1) (κ := κ) (M_asym := 0)
    zero_lt_one hκ 3 hu hsc
    (fun s hs xs _ ↦ by
      dsimp only [u]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_zero]
      have hsq : (2 * s - 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
      exact mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) (by positivity))
    (fun s hs xs _ ↦ by
      dsimp only [u]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_zero]
      have hsq : (2 * s + 1) ^ 2 ≤ (-1 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
      exact mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) (by positivity))).1
  simpa using hout

/-- Concrete instantiation of `hasDerivAt_wholeExpQuadraticBox1D_stiffness_dialShare` and
    `multiRung_dialShare_product_invSq_bounds`. -/
theorem probe_box1D_dialShare_and_multiRung (n : ℕ) :
    (∃ D_box : ℝ,
      |D_box - (1 / 16 : ℝ) * ((1 / 4 : ℝ) * 1 / (1 + 1 / 4))| ≤
        (1 / 16 : ℝ) * (8 * (1 / 4 : ℝ) ^ 2 / (1 + 1 / 4)) *
          (1 + 64 * (1 + 1 / 4) * (1 : ℝ) ^ 2 / 2) *
          Real.exp (-(9 / 32) * (64 * (1 + 1 / 4)) * (1 : ℝ) ^ 2)) ∧
    (1 / 16 : ℝ) ^ n * Real.exp (-(2 * ((1 : ℝ) * (1 / 10 ^ 2 + 1 / (1 * 10))))) ≤
      (∏ _j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + (0 : ℝ)))) := by
  obtain ⟨D_box, _, hbd, _⟩ :=
    hasDerivAt_wholeExpQuadraticBox1D_stiffness_dialShare
      (r := 1) (κ := 64) (s_Θ := 1 / 16) (μ := 1) (a_ker := 1 / 4)
      zero_lt_one (by norm_num) (by norm_num) zero_le_one (by norm_num)
  have hm := (multiRung_dialShare_product_invSq_bounds
    (κ_base := 10) (δ_step := 1) (C_d3 := 1)
    (by norm_num) zero_lt_one zero_le_one (by norm_num)
    (fun j ↦ 10 + (j : ℝ) * 1) (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun j ↦ by simp; positivity) n).1
  exact ⟨⟨D_box, hbd⟩, hm⟩

/-- Concrete `SU(2)` instantiation of `oneRung_dialShare_coarseLink_first_and_second_response` and
    `intraBlock_sixteenCells_pinnedBlock_sum_and_flatShare_one_sixteenth` on `ymExpect4D`. -/
theorem probe_su2_lattice_dialShare_and_sixteenCells
    (V : Link4D (cube4 2) → carrierRange su2IsCompactConnectedSimpleLieGroup)
    (X : rangeTangent su2IsCompactConnectedSimpleLieGroup) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log
        (dialledCoarseWeight (matrixPlaq su2IsCompactConnectedSimpleLieGroup)
          (fun _ ↦ (1 : ℝ)) 2 (cube4 2) 1 (fun _ ↦ (1 : ℝ)) τ
          (coarseCurve su2IsCompactConnectedSimpleLieGroup (0, 0) V X 0)))
      (pinnedBlock (matrixPlaq su2IsCompactConnectedSimpleLieGroup)
        (fun _ ↦ (1 : ℝ)) 2 (cube4 2) 1 (fun _ ↦ (1 : ℝ))
        (coarseCurve su2IsCompactConnectedSimpleLieGroup (0, 0) V X 0)) 0 ∧
    ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 2 (scaleBox4D 1 (cube4 2))
        (plaqCubeCellField su2GaugeCarrier.wilsonPlaq
          (blockSite4D (Nc := cube4 2) (Nf := scaleBox4D 1 (cube4 2)) 0 (fun _ ↦ false))) =
      (1 / 16 : ℝ) * ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 2 (scaleBox4D 1 (cube4 2))
        (fun U ↦ ∑ η : Fin 4 → Bool,
          plaqCubeCellField su2GaugeCarrier.wilsonPlaq
            (blockSite4D (Nc := cube4 2) (Nf := scaleBox4D 1 (cube4 2)) 0 η) U) := by
  have h1 := (oneRung_dialShare_coarseLink_first_and_second_response
    su2IsCompactConnectedSimpleLieGroup (cube4 2) (fun _ ↦ (1 : ℝ)) 2 (0, 0) V X
    (φ := fun _ ↦ (1 : ℝ)) continuous_const (Cφ := 1) (fun _ ↦ by norm_num) 0).1
  have h2 := (intraBlock_sixteenCells_pinnedBlock_sum_and_flatShare_one_sixteenth
    su2GaugeCarrier.continuous_wilsonPlaq (fun _ ↦ (0 : ℝ)) 2 (cube4 2) 0
    (fun x ↦ continuous_plaqCubeCellField su2GaugeCarrier.continuous_wilsonPlaq x)
    (fun x u U ↦ plaqCubeCellField_shift su2GaugeCarrier.wilsonPlaq x u U)
    (fun _ ↦ (1 : SU2Group)) (fun _ ↦ false)).2.1
  exact ⟨h1, h2⟩

end

end Aperanton.IntegratedSliceStiffnessDialShareProbe

#print axioms Aperanton.IntegratedSliceStiffnessDialShareProbe.probe_gaussian_mode_dialShare
#print axioms Aperanton.IntegratedSliceStiffnessDialShareProbe.probe_faceWeight_exp_decay
#print axioms Aperanton.IntegratedSliceStiffnessDialShareProbe.probe_box1D_dialShare_and_multiRung
#print axioms Aperanton.IntegratedSliceStiffnessDialShareProbe.probe_su2_lattice_dialShare_and_sixteenCells
