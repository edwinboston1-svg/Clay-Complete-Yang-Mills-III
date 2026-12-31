/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

/-!
# Positive KAT and Axiom Probe for Small-Field Gaussian Planar-Square Box Discharge

Verifies `kat1_su2_boxAxialGauge_and_singleSite_invariance`,
`kat2_maurey_fourth_moment_zero_lip`, and
`kat3_su2_twoLoop_rg_telescope_vs_superlog_freezeout`, and audits the axiom footprint of every
exported theorem of the small-field Gaussian planar-square discharge module.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldGaussianPlanarSquareProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

noncomputable section

/-- **K1:** Concrete `SUNGroup 2` check of `condExpectGood4D_and_cumulant4_boxAxialGauge_invariance`
    on `cube4 4`: axial-comb gauge invariance of `condSiteCumulant4Good4D` and single-site gauge
    invariance of `plaqCubeCellField`. -/
theorem kat1_su2_boxAxialGauge_and_singleSite_invariance
    (U : Link4D (cube4 4) → SUNGroup 2) (g₀ : SUNGroup 2)
    (σ : Fin 4 → Site4D (cube4 4)) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    condSiteCumulant4Good4D (SUNGroup 2) F₂.wilsonPlaq 2 (cube4 4)
        (spanningCutSetGoodEvent4D F₂ (1 / 2) 4 1)
        (fun z V ↦ plaqCubeCellField F₂.wilsonPlaq z (boxAxialGauge4D V 0)) σ =
      condSiteCumulant4Good4D (SUNGroup 2) F₂.wilsonPlaq 2 (cube4 4)
        (spanningCutSetGoodEvent4D F₂ (1 / 2) 4 1)
        (plaqCubeCellField F₂.wilsonPlaq) σ ∧
    plaqCubeCellField F₂.wilsonPlaq 0 (gaugeTransform4D (Function.update 1 0 g₀) U) =
      plaqCubeCellField F₂.wilsonPlaq 0 U := by
  intro F₂
  have h := condExpectGood4D_and_cumulant4_boxAxialGauge_invariance F₂ (0 : Site4D (cube4 4))
  exact ⟨h.2.2.1 (1 / 2) 2 1 σ, (h.2.2.2.1 0 0 g₀ U (1 / 2) 1).1⟩

/-- **K2:** Concrete `D = 3` Euclidean chart-box check of `maurey_box_fourth_moment_le` on
    `[-1, 1]^3` for the quadratic potential `W x = ∑ i, (x i)^2` (`κ = 2`). -/
theorem kat2_maurey_fourth_moment_zero_lip :
    boxProbExpect 3 (-1) 1 (fun x ↦ ∑ i : Fin 3, (x i) ^ 2)
      (fun _ ↦ ((1 : ℝ) - boxProbExpect 3 (-1) 1
        (fun x ↦ ∑ i : Fin 3, (x i) ^ 2) (fun _ ↦ (1 : ℝ))) ^ 4) ≤
      96 * (0 : ℝ) ^ 4 / (2 : ℝ) ^ 2 := by
  refine maurey_box_fourth_moment_le 3 (by norm_num : (-1 : ℝ) < 1) two_pos
    (le_rfl : (0 : ℝ) ≤ 0)
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
    (fun x y _ _ ↦ ?_) (fun _ _ _ _ ↦ by rw [sub_self, abs_zero, zero_mul])
  simp only [Fin.sum_univ_three]
  exact le_of_eq (by ring)

/-- **K3:** Concrete `SUNGroup 2` check of
    `faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil`
    at `s₀ = 3`: two-loop RG telescoping matches `s₀` identically while `2^m` freezes out to `0`. -/
theorem kat3_su2_twoLoop_rg_telescope_vs_superlog_freezeout :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let c₁ := faithfulOneLoopSlope F₂
    let β_c := 2 * c₁
    let Δ₂ := fun m : ℕ ↦ ∑ k ∈ Finset.Ico 3 m, faithfulTwoLoopStep F₂ β_c (fun _ ↦ 0) k
    faithfulTwoLoopBetaSchedule F₂ β_c (fun _ ↦ 0) 10 - Δ₂ 10 =
      faithfulTwoLoopBetaSchedule F₂ β_c (fun _ ↦ 0) 3 + 0 ∧
    Tendsto (fun m : ℕ ↦ (c₁ / ((2 : ℝ) ^ m - Δ₂ m)) ^ 2) atTop (𝓝 0) := by
  intro F₂ c₁ β_c Δ₂
  have h := faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil F₂ (le_rfl : 2 * c₁ ≤ β_c)
    (le_rfl : (0 : ℝ) ≤ 0) (fun _ ↦ by norm_num : ∀ m : ℕ, |(0 : ℝ)| ≤ 0) 3
  exact ⟨h.1 (by decide : 3 ≤ 10), h.2.2.2.2⟩

#print axioms condExpectGood4D_and_cumulant4_boxAxialGauge_invariance
#print axioms maurey_box_fourth_moment_le
#print axioms perturbedProb_cumulant4_diff_le
#print axioms faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil
#print axioms spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer
#print axioms hUrs_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldGaussianTransfer

end

end Aperanton.UVSmallFieldGaussianPlanarSquareProbe
