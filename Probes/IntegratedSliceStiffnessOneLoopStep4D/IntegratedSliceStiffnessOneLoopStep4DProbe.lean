/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedSliceStiffnessOneLoopStep4D

/-!
# Consumer Probe for `IntegratedSliceStiffnessOneLoopStep4D`

Instantiates Task B2 (`(d2)` Part 1)'s spin-1 transverse polarization log-determinant curvature,
`SU2Group` continuum shell slope `faithfulOneLoopSlope`, summable dyadic torus and Symanzik
one-loop artifacts, 4D compliance telescope `O(4 ^ (-r))` vs `0D` and `5D` foils, and lattice
`ymExpect4D` integrated-slice variance softening, and prints the kernel footprint of every
exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineFibreGaussianShift4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.IntegratedSliceStiffnessOneLoopStep4D

namespace Aperanton.IntegratedSliceStiffnessOneLoopStepProbe

noncomputable section

/-- Concrete instantiation of `spin1TransversePair_logDet_secondDeriv_eq_neg_eleven_thirds` at
    `κ = 64`, `μ₀ = 2`. -/
theorem probe_spin1_logDet_secondDeriv :
    HasDerivAt
      (backgroundLogDetFreeEnergy 64 (fun _ : Fin 2 ↦ (2 : ℝ))
        (fun i ↦ if i = 0 then 4 else -4) (fun _ ↦ (1 / 3 : ℝ))) 0 0 ∧
    HasDerivAt
      (fun F : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2,
        ((if i = 0 then (4 : ℝ) else -4) + 2 * (1 / 3 : ℝ) * F) /
          ((2 : ℝ) + (if i = 0 then (4 : ℝ) else -4) * F + (1 / 3 : ℝ) * F ^ 2))
      (-(11 / 3 : ℝ)) 0 := by
  have h := spin1TransversePair_logDet_secondDeriv_eq_neg_eleven_thirds
    (κ := 64) (μ₀ := 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · have hb : (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) * 2 else -(2 * 2)) =
        fun i ↦ if i = 0 then (4 : ℝ) else -4 := by
      funext i; fin_cases i <;> norm_num
    have hc : (fun _ : Fin 2 ↦ (1 / 6 : ℝ) * 2) = fun _ ↦ (1 / 3 : ℝ) := by
      funext _; norm_num
    have hfirst := h.1
    rwa [hb, hc] at hfirst
  · have hsec := h.2
    have hfn : (fun F : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2,
          ((if i = 0 then (2 : ℝ) * 2 else -(2 * 2)) + 2 * ((1 / 6 : ℝ) * 2) * F) /
            ((2 : ℝ) + (if i = 0 then (2 : ℝ) * 2 else -(2 * 2)) * F +
              (1 / 6 : ℝ) * 2 * F ^ 2)) =
        (fun F : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2,
          ((if i = 0 then (4 : ℝ) else -4) + 2 * (1 / 3 : ℝ) * F) /
            ((2 : ℝ) + (if i = 0 then (4 : ℝ) else -4) * F + (1 / 3 : ℝ) * F ^ 2)) := by
      funext F
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> norm_num
    rwa [hfn] at hsec

/-- Concrete `SU(2)` instantiation of `continuum4DShell_eq_faithfulOneLoopSlope_mul_log` and
    summable dyadic artifacts at `M₀ = 8`. -/
theorem probe_su2_shell_and_summable_artifacts (J : ℕ) :
    let F_su2 : FaithfulGaugeCarrier SU2Group 2 :=
      FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        (fun _ _ h ↦ su2_ext_iff.mpr h)
    let c₁ := faithfulOneLoopSlope F_su2
    ((-(1 / 2 : ℝ) *
          Matrix.trace (((2 : ℝ) • lorentzSpin1Gen 0 1) * ((2 : ℝ) • lorentzSpin1Gen 0 1)) -
        ((4 - 2 : ℝ) * (1 / 6 : ℝ))) *
      (∫ k in (1 / 2 : ℝ)..1, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) *
      killingRatio su2IsCompactConnectedSimpleLieGroup = c₁ * Real.log 2) ∧
    (∑ j ∈ Finset.range (J + 1),
      |latticeShellLeftSum c₁ (1 / 2) (2 ^ j * 8) - c₁ * Real.log 2|) ≤ c₁ / 8 ∧
    (∑ j ∈ Finset.range (J + 1), ((1 / 4 : ℝ) / (2 : ℝ) ^ j) ^ 2) ≤ 1 / 12 := by
  intro F_su2 c₁
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp only [c₁]; unfold faithfulOneLoopSlope
    have := F_su2.hc_R_pos; positivity
  have hshell := continuum4DShell_eq_faithfulOneLoopSlope_mul_log
    su2IsCompactConnectedSimpleLieGroup F_su2 rfl
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hlog : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  rw [hlog] at hshell
  have hart := (dyadicTorusShellArtifact_abs_and_sum_le hc₁_nn (M₀ := 8) (by norm_num) J).2
  have hsym := symanzikDyadicArtifact_sum_le (a₀ := 1 / 4) (by norm_num) J
  refine ⟨hshell, ?_, by linarith⟩
  simpa using hart

/-- Concrete instantiation of 4D compliance telescope vs `0D` and `5D` foils. -/
theorem probe_compliance_telescope_and_foils (r : ℕ) (hr : 1 ≤ r) :
    |baseModeStiffness4D (1 / 4) (1 / 2) (r + 1) - baseModeStiffness4D (1 / 4) (1 / 2) r| ≤
      (1 / 4 : ℝ) ^ r ∧
    1 / (1 / (1 / 2 : ℝ) + (r : ℝ) / (1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) / (r : ℝ) ∧
    (∫ k in (8 : ℝ)..16, k ^ 4 * (k ^ 4)⁻¹) = 8 := by
  have h4d := (baseModeStiffness4D_step_diff_le_four_inv_pow
    (a_ker := 1 / 4) (lam := 1 / 2) (by norm_num) (by norm_num) r).1
  have h0d := unscaledCompliance0D_foil (a_ker := 1 / 4) (lam := 1 / 2)
    (by norm_num) (by norm_num) hr
  have h5d := (fiveDimShellIntegral_linear_cutoff_foil (Λ := 16) (by norm_num)).1
  refine ⟨?_, h0d, ?_⟩
  · have h1 : ((1 / 2 : ℝ) ^ 2 / (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ r = (1 / 4 : ℝ) ^ r := by
      norm_num
    linarith [h4d, h1]
  · simpa [show (16 : ℝ) / 2 = 8 by norm_num] using h5d

/-- Concrete `SU(2)` instantiation of
    `oneRung_coarseLink_integratedSlice_softening_on_ymExpect4D`. -/
theorem probe_su2_ymExpect4D_softening
    (V : Link4D (cube4 2) → carrierRange su2IsCompactConnectedSimpleLieGroup)
    (X : rangeTangent su2IsCompactConnectedSimpleLieGroup) :
    0 ≤ (1 : ℝ) ^ 2 * softFibreVar (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 2
      (fun U ↦ stapledBlockKer (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (Nf := scaleBox4D 1 (cube4 2)) (Nc := cube4 2)
        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 1 U
        (coarseCurve su2IsCompactConnectedSimpleLieGroup (0, 0) V X 0))
      (stapledFibrePair su2IsCompactConnectedSimpleLieGroup
        (Nf := scaleBox4D 1 (cube4 2)) (0, 0) V X (X.1 * 1) 0) :=
  (oneRung_coarseLink_integratedSlice_softening_on_ymExpect4D
    su2IsCompactConnectedSimpleLieGroup (Nf := scaleBox4D 1 (cube4 2)) (Nc := cube4 2)
    1 2 (0, 0) V X 0).2.2.2

end

end Aperanton.IntegratedSliceStiffnessOneLoopStepProbe

#print axioms Aperanton.IntegratedSliceStiffnessOneLoopStepProbe.probe_spin1_logDet_secondDeriv
#print axioms Aperanton.IntegratedSliceStiffnessOneLoopStepProbe.probe_su2_shell_and_summable_artifacts
#print axioms Aperanton.IntegratedSliceStiffnessOneLoopStepProbe.probe_compliance_telescope_and_foils
#print axioms Aperanton.IntegratedSliceStiffnessOneLoopStepProbe.probe_su2_ymExpect4D_softening
