/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D

/-
Positive KATs and Axiom Probe for
SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
-/

set_option autoImplicit false

namespace Aperanton.SliceInteriorTreeGaugeReductionProbe

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D

/-- `K1`: Degenerate constant-observable slice check (`Φ = 7`), one-block collar coverage, and
    sharp dyadic-halving pyramid finest-slice coverage at the origin (`r = 2, R' = 1, m = 3`,
    where `m + 1 = 4 ≤ 2 ^ 2 * 1` covers `3` concentric shells even at coarsest radius `R' = 1`). -/
theorem kat1_slice_reduction_const_collar_and_origin_dyadic
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ_int : Finset (Site4D Nc))
    (U : Link4D Nf → SU2Group) :
    let S_col : Link4D Nf → Prop := fun e ↦ fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 1 Λ_int;
    SliceCoversBlockInterior4D hNf S_col Λ_int ∧
    (∫ u : Subtype S_col → SU2Group,
        (fun _ : Link4D Nf → SU2Group ↦ (7 : ℝ)) (patchLinks S_col u U)
        ∂(Measure.pi (fun _ : Subtype S_col ↦ probHaar SU2Group))) = 7 ∧
    SliceCoversBlockInterior4D (fun _ ↦ rfl)
      (finestLinkSet (pyrSlicePred 4 3 1 (0 : Site4D (cube4 4))))
      (concentricBlockBall4D (0 : Site4D (scaleBox4D 2 (cube4 4))) 3) := by
  intro S_col
  have hcov : SliceCoversBlockInterior4D hNf S_col Λ_int :=
    sliceCoversBlockInterior_of_blockCollar hNf S_col Λ_int fun _ h ↦ h
  have hred := stepSetIntegral_eq_rim_nonTreeIn_integral SU2Group hNf S_col Λ_int hcov
    (Φ := fun _ ↦ (7 : ℝ)) continuous_const (fun _ _ _ ↦ rfl) U
  have : IsProbabilityMeasure (nonTreeInHaar4D SU2Group Nc Nf hNf Λ_int) := by
    unfold nonTreeInHaar4D; infer_instance
  have : IsProbabilityMeasure
      (Measure.pi (fun _ : Subtype (sliceRimPred4D hNf S_col Λ_int) ↦ probHaar SU2Group)) :=
    inferInstance
  refine ⟨hcov, ?_, pyrFinestSlice_covers_concentricBlockBall_origin (M := 4) (r := 2) (m := 3)
    (R' := 1) (by decide)⟩
  rw [hred]
  simp [probReal_univ]

/-- `K2`: On `SU(2)`, `regTreeGaugePartition` splits strictly into `regChartBoxPartition > 0`
    plus `regOffBoxPartition ≥ 0` (`0 ≤ regOffBoxWeight < 1`), and at `W_out₁ = W_out₀` the
    `regTreeGaugeCondExpect` difference vanishes identically. -/
theorem kat2_su2_chart_split_and_zero_self_shift
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (Vc : Link4D Nc → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r_sf <
      haarChartRadius (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) :
    let L := su2IsCompactConnectedSimpleLieGroup;
    0 < regChartBoxPartition L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out ∧
    regTreeGaugePartition SU2Group hNf Λ L.carrier.wilsonPlaq 1 2 Vc W_out =
      regChartBoxPartition L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out +
        regOffBoxPartition L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out ∧
    0 ≤ regOffBoxWeight L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out ∧
    regOffBoxWeight L hNf Λ 1 2 W_bg_Λ r_sf Vc W_out < 1 ∧
    |regTreeGaugeCondExpect SU2Group hNf Λ L.carrier.wilsonPlaq 1 2
        (fun _ ↦ (3 : ℝ)) Vc W_out -
      regTreeGaugeCondExpect SU2Group hNf Λ L.carrier.wilsonPlaq 1 2
        (fun _ ↦ (3 : ℝ)) Vc W_out| = 0 := by
  intro L
  obtain ⟨hpos, _, hsplit, _, hw0, hw1⟩ :=
    regTreeGaugePartition_eq_box_add_offBox L hNf Λ 1 2 W_bg_Λ hr_pos hr_lt Vc W_out
  exact ⟨hpos, hsplit, hw0, hw1, by simp⟩

#print axioms kat1_slice_reduction_const_collar_and_origin_dyadic
#print axioms kat2_su2_chart_split_and_zero_self_shift

end Aperanton.SliceInteriorTreeGaugeReductionProbe
