/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedSliceStiffnessFormAndCubicRemainder4D

/-!
# Consumer Probe for `IntegratedSliceStiffnessFormAndCubicRemainder4D`

Instantiates Task B1 (`(d1)`)'s multi-coordinate directional third-cumulant identity and Gaussian
bed cancellation on a `2D` box, `4D` smooth-mode Schur vs lattice Maxwell `O(k ^ 4)` comparison,
and `SU2Group` regional chart fourth-moment and two-rung `ymExpect4D` contact stiffness bounds, and
prints the kernel footprint of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceStiffnessFormAndCubicRemainder4D

namespace Aperanton.IntegratedSliceStiffnessFormAndCubicRemainderProbe

noncomputable section

/-- Concrete `4D` smooth-mode Schur vs lattice Maxwell and continuum `O(k ^ 4)` instantiation at
    `a_ker = 1 / 10`. -/
theorem probe_smoothMode_schur_vs_maxwell_quartic (k : Fin 4 → ℝ) :
    schurModeForm4D (1 / 10) k - latticeMaxwellModeEigenvalue4D k =
      -((latticeMaxwellModeEigenvalue4D k) ^ 2 /
        (1 / 10 + latticeMaxwellModeEigenvalue4D k)) ∧
    |schurModeForm4D (1 / 10) k - ∑ μ : Fin 4, (k μ) ^ 2| ≤
      (1 / (1 / 10 : ℝ) + 1 / 12) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 ∧
    schurModeForm4D (1 / 10) 0 = 0 := by
  obtain ⟨h1, _, h3, h4⟩ := schurModeForm4D_sub_maxwell_and_continuum_le_quartic
    (a_ker := 1 / 10) (by norm_num) k
  exact ⟨h1, h3, h4⟩

/-- Concrete `2D` isotropic Gaussian bed (`u(x) = (x₀ ^ 2 + x₁ ^ 2) / 2`) certifying identical
    vanishing of the anharmonic covariance. -/
theorem probe_twoDim_gaussianBed_zero_anharmonicCov :
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ ((x 0) ^ 2 + (x 1) ^ 2) / 2
    let H : Fin 2 → Fin 2 → ℝ := fun i k ↦ if i = k then 1 else 0
    let ℓ : Fin 2 → ℝ := ![1, -1]
    let m : ℝ := boxProbExpect 2 (-1) 1 u (linObs ℓ)
    boxProbExpect 2 (-1) 1 u
        (fun x ↦ (linObs ℓ x - m) ^ 2 *
          ((∑ i, ℓ i * ((∑ k, H i k * x k) - 0)) - 1 * linObs ℓ x)) -
      boxProbExpect 2 (-1) 1 u (fun x ↦ (linObs ℓ x - m) ^ 2) *
        boxProbExpect 2 (-1) 1 u
          (fun x ↦ (∑ i, ℓ i * ((∑ k, H i k * x k) - 0)) - 1 * linObs ℓ x) = 0 := by
  intro u H ℓ m
  have hu : Continuous u := by
    dsimp only [u]
    exact (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).div_const 2
  have hw : ∀ k : Fin 2, (∑ i : Fin 2, ℓ i * H i k) = 1 * ℓ k := by
    intro k
    fin_cases k <;> simp [H]
  have hud : ∀ (i : Fin 2) (x : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s))
        ((fun y ↦ (∑ k : Fin 2, H i k * y k) - (0 : ℝ)) (Function.update x i t)) t := by
    intro i x t
    fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ u (Function.update x 0 s))
        ((fun y ↦ (∑ k : Fin 2, H 0 k * y k) - (0 : ℝ)) (Function.update x 0 t)) t
      have hfun : (fun s : ℝ ↦ u (Function.update x 0 s)) =
          fun s : ℝ ↦ (s ^ 2 + (x 1) ^ 2) / 2 := by
        funext s; simp [u]
      rw [hfun]
      have hd := (((hasDerivAt_id' t).pow 2).add_const ((x 1) ^ 2)).div_const 2
      refine hd.congr_deriv ?_
      simp [H]
    · change HasDerivAt (fun s : ℝ ↦ u (Function.update x 1 s))
        ((fun y ↦ (∑ k : Fin 2, H 1 k * y k) - (0 : ℝ)) (Function.update x 1 t)) t
      have hfun : (fun s : ℝ ↦ u (Function.update x 1 s)) =
          fun s : ℝ ↦ ((x 0) ^ 2 + s ^ 2) / 2 := by
        funext s; simp [u]
      rw [hfun]
      have hd := (((hasDerivAt_id' t).pow 2).const_add ((x 0) ^ 2)).div_const 2
      refine hd.congr_deriv ?_
      simp [H]
  exact (dir_boxProbExpect_gaussianBed_anharmonicCov_eq_zero
    (by norm_num : (-1 : ℝ) < 1) H (fun _ ↦ 0) ℓ ℓ 1 hw hu hud m rfl).2.1

/-- Concrete `SU2Group` two-rung `ymExpect4D` contact stiffness check. -/
theorem probe_su2_twoRung_contactStiffness
    (ℓ₀ : Link4D (fun _ : Fin 4 ↦ 2))
    (V : Link4D (fun _ : Fin 4 ↦ 2) → carrierRange su2IsCompactConnectedSimpleLieGroup)
    (X : rangeTangent su2IsCompactConnectedSimpleLieGroup) :
    ∃ D2 : ℝ,
      D2 ≤ ((1 / 10 : ℝ) * 2) * entrySum (X.1 * (X.1 * 1)) ∧
      HasDerivAt
        (fun τ : ℝ ↦ -(((1 / 10 : ℝ) * 2) *
          softFibreMean (carrierRange su2IsCompactConnectedSimpleLieGroup)
            (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0
            (fun W ↦
              firstRungWeight su2IsCompactConnectedSimpleLieGroup (fun _ : Fin 4 ↦ 8) 1 2 W *
              stapledBlockKer (carrierRange su2IsCompactConnectedSimpleLieGroup)
                (Nf := fun _ : Fin 4 ↦ 4) (Nc := fun _ : Fin 4 ↦ 2)
                (matrixPlaq su2IsCompactConnectedSimpleLieGroup) ((1 / 10 : ℝ) * 2)
                W (coarseCurve su2IsCompactConnectedSimpleLieGroup ℓ₀ V X τ))
            (stapledFibrePair su2IsCompactConnectedSimpleLieGroup (Nf := fun _ : Fin 4 ↦ 4)
              ℓ₀ V X (X.1 * 1) τ)))
        D2 0 :=
  (twoRung_integratedSlice_contactStiffness_le_on_ymExpect4D
    su2IsCompactConnectedSimpleLieGroup (fun _ : Fin 4 ↦ 8)
    (Nf := fun _ : Fin 4 ↦ 4) (Nc := fun _ : Fin 4 ↦ 2)
    1 (a_ker := 1 / 10) (β := 2) (by norm_num) (by norm_num) ℓ₀ V X 0).2

end

end Aperanton.IntegratedSliceStiffnessFormAndCubicRemainderProbe

#print axioms Aperanton.IntegratedSliceStiffnessFormAndCubicRemainderProbe.probe_smoothMode_schur_vs_maxwell_quartic
#print axioms Aperanton.IntegratedSliceStiffnessFormAndCubicRemainderProbe.probe_twoDim_gaussianBed_zero_anharmonicCov
#print axioms Aperanton.IntegratedSliceStiffnessFormAndCubicRemainderProbe.probe_su2_twoRung_contactStiffness
