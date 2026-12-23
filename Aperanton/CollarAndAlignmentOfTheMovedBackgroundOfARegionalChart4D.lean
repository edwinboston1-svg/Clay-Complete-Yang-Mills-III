/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
import Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The collar and the alignment of the moved background of a regional chart

Namespace `Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D`.

## What it binds

`movedBg`, `nonTreeBgToGroupField_movedBg` of root 2118; `regChartField` of root 2113;
`plaquetteHolonomy4D`, `stapledPathHolonomy` of the library; the exponential chart of root 480.

## What it proves

For every compact connected simple Lie group in its carrier and every region of coarse sites:

1. `frobNorm_inv_mul_sub_one`: the Frobenius distance from the unit of `Γ⁻¹ v` is the distance
   of `v` from `Γ`. `frobNorm_plaquetteHolonomy4D_sub_le`: if every link of two fields of the
   carrier is within `δ`, every plaquette is within `4 δ`.
2. `frobNorm_regChartField_sub_le`: on the box of the radius `r` with `sqrt m r ≤ 1 / 10`
   every link of the fine field of the regional chart is within `3 / 2 (sqrt m r)` of the
   link of the background.
3. `movedBg_plaquette_le`: a plaquette of the background within `2 r_plaq` of the unit is, at
   the background moved to a chart point of that box, within `2 (r_plaq + 3 (sqrt m r))`.
   `movedBg_aligned_le`: a stapled path of the background aligned with an element `v` within
   `2 r_align` is, at the moved background, aligned with `v` within
   `2 (r_align + 15 / 2 (sqrt m r))`.

## The fields it works towards

The two hypotheses on the background of `puncturedChart_flatChainConvex` (root 1988) and of
`ClassicalMinimiserDisplacement` (root 2115), at the background moved to a chart point: the
plaquettes of the collar within `2 r_plaq'` and the stapled paths of the active coarse links
aligned with the coarse field within `2 r_align'`, with `r_plaq' = r_plaq + 3 (sqrt m r)` and
`r_align' = r_align + 15 / 2 (sqrt m r)`.

## Domain of the theorems

Every compact connected simple Lie group in its carrier; every region; `r ≥ 0` with
`sqrt m r ≤ 1 / 10`, `m` the dimension of the Lie algebra.
-/

set_option autoImplicit false

namespace Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The links, the plaquettes and the paths of two fields -/

/-- The distance from the unit of `Γ⁻¹ v` is the distance of `v` from `Γ`. -/
theorem frobNorm_inv_mul_sub_one (L : IsCompactConnectedSimpleLieGroup G)
    (Γ v : carrierRange L) :
    frobNorm ((Γ⁻¹ * v).1.1 - 1) = frobNorm (v.1.1 - Γ.1.1) := by
  have hinv : (Γ⁻¹).1.1 * Γ.1.1 = 1 :=
    congrArg (fun g : carrierRange L ↦ g.1.1) (inv_mul_cancel Γ)
  have e : (Γ⁻¹ * v).1.1 - 1 = (Γ⁻¹).1.1 * (v.1.1 - Γ.1.1) := by
    change (Γ⁻¹).1.1 * v.1.1 - 1 = _
    rw [Matrix.mul_sub, hinv]
  rw [e, frobNorm_unitary_mul L.repDim (Γ⁻¹).1]

/-- **THE DISTANCE OF THE PLAQUETTES OF TWO FIELDS.** If every link of two fields of the
    carrier is within `δ`, every plaquette is within `4 δ`. -/
theorem frobNorm_plaquetteHolonomy4D_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (U U' : Link4D N → carrierRange L) {δ : ℝ}
    (hδ : ∀ e : Link4D N, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (p : Plaquette4D N) :
    frobNorm ((plaquetteHolonomy4D U p).1.1 - (plaquetteHolonomy4D U' p).1.1) ≤ 4 * δ := by
  have h1 := hδ (p.1, p.2.1.1)
  have h2 := hδ (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  have h3 := hδ (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  have h4 := hδ (p.1, p.2.1.2)
  have hAB := frobNorm_range_mul_sub_le L (U (p.1, p.2.1.1)) (U' (p.1, p.2.1.1))
    (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
  have hC := frobNorm_range_inv_sub_inv L (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))
    (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))
  have hD := frobNorm_range_inv_sub_inv L (U (p.1, p.2.1.2)) (U' (p.1, p.2.1.2))
  have hABC := frobNorm_range_mul_sub_le L
    (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
  have hABCD := frobNorm_range_mul_sub_le L
    (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
    (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
    (U (p.1, p.2.1.2))⁻¹ (U' (p.1, p.2.1.2))⁻¹
  rw [hC] at hABC
  rw [hD] at hABCD
  change frobNorm ((U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹).1.1 -
    (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹).1.1) ≤ 4 * δ
  linarith

/-! ## Section 2. The fine field of a regional chart against its background -/

/-- **THE LINKS OF THE CHART FIELD AGAINST THE BACKGROUND.** On the box of the radius `r` with
    `sqrt m r ≤ 1 / 10` every link of the fine field of the regional chart is within
    `3 / 2 (sqrt m r)` of the link of the background. -/
theorem frobNorm_regChartField_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r)
    (e : Link4D Nf) :
    frobNorm ((regChartField L hNf Λ W_bg W_out x e).1.1 -
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1) ≤
      3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  have hxe : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦
    abs_le.mpr ((embedRegChartVec_laws L hNf Λ).2.2.2.1 hr0 x hx j)
  have hξ := norm_blockFibreEuclField_le L Nc Nf (embedRegChartVec L hNf Λ x) hr0 hxe e
  have hmat : ((regChartField L hNf Λ W_bg W_out x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 *
        ((expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e)).1.1 - 1) := by
    change (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 *
        (expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e)).1.1 -
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 = _
    rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hmat, frobNorm_unitary_mul L.repDim
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1]
  have h1 := expEucl_sub_one_le (carrierRange L) (isClosed_carrierRange L) (hξ.trans hr)
  linarith

/-! ## Section 3. The collar and the alignment of the moved background -/

/-- **A PLAQUETTE OF THE MOVED BACKGROUND.** If a plaquette of the background is within
    `2 r_plaq` of the unit, the plaquette of the background moved to a chart point of the box
    of the radius `r` is within `2 (r_plaq + 3 (sqrt m r))`. -/
theorem movedBg_plaquette_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {r r_plaq : ℝ} (hr0 : 0 ≤ r) (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r)
    (p : Plaquette4D Nf)
    (hp : frobNorm ((plaquetteHolonomy4D
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤ 2 * r_plaq) :
    frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
      (patchNonTree hNf Λ (movedBg L hNf Λ W_bg W_out x) W_out)) p).1.1 - 1) ≤
      2 * (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) := by
  rw [nonTreeBgToGroupField_movedBg]
  have h := frobNorm_plaquetteHolonomy4D_sub_le L (regChartField L hNf Λ W_bg W_out x)
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
    (fun e ↦ frobNorm_regChartField_sub_le L hNf Λ W_bg W_out hr0 hr x hx e) p
  have e : ((plaquetteHolonomy4D (regChartField L hNf Λ W_bg W_out x) p).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 =
      ((plaquetteHolonomy4D (regChartField L hNf Λ W_bg W_out x) p).1.1 -
        (plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1) +
      ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) := by
    abel
  rw [e]
  refine (frobNorm_add_le _ _).trans ?_
  linarith

/-- **A STAPLED PATH OF THE MOVED BACKGROUND.** If a stapled path of the background is aligned
    with an element `v` within `2 r_align`, the stapled path of the background moved to a
    chart point of the box of the radius `r` is aligned with `v` within
    `2 (r_align + 15 / 2 (sqrt m r))`. -/
theorem movedBg_aligned_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {r r_align : ℝ} (hr0 : 0 ≤ r) (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : carrierRange L)
    (h : frobNorm (((stapledPathHolonomy
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ * v).1.1 - 1) ≤
      2 * r_align) :
    frobNorm (((stapledPathHolonomy (nonTreeBgToGroupField L
      (patchNonTree hNf Λ (movedBg L hNf Λ W_bg W_out x) W_out)) ℓ η σ)⁻¹ * v).1.1 - 1) ≤
      2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) := by
  rw [nonTreeBgToGroupField_movedBg, frobNorm_inv_mul_sub_one]
  rw [frobNorm_inv_mul_sub_one] at h
  have hδ0 : 0 ≤ 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hr0)
  have hp := frobNorm_stapledPathHolonomy_sub_le L (regChartField L hNf Λ W_bg W_out x)
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) hδ0
    (fun e ↦ frobNorm_regChartField_sub_le L hNf Λ W_bg W_out hr0 hr x hx e) ℓ η σ
  have e : (v.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
      (stapledPathHolonomy (regChartField L hNf Λ W_bg W_out x) ℓ η σ).1.1 =
      (v.1.1 - (stapledPathHolonomy
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ).1.1) -
      ((stapledPathHolonomy (regChartField L hNf Λ W_bg W_out x) ℓ η σ).1.1 -
        (stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ).1.1) := by
    abel
  rw [e]
  refine (frobNorm_sub_le _ _).trans ?_
  linarith

end Carrier

end

end Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
