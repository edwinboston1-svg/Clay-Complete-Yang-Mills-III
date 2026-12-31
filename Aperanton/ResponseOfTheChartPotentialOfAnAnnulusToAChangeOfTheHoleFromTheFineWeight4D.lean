/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D

/-!
# The response of the chart potential of an annulus to a change of the hole

Namespace
`Aperanton.ResponseOfTheChartPotentialOfAnAnnulusToAChangeOfTheHoleFromTheFineWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The regional chart potential `stepChartPot` of a step at a fine weight (root 2591) on an
annulus of blocks, in the coordinates of its shells (root 886); the three terms of the kernel
part of that potential, `annulusExtConst`, `annulusInnerPot`, `annulusOuterPot` (root 886), with
their locality at every inner radius (root 913); the inner block `flatInnerBlock` of a flat
vector (root 2583) and the split `flatRangeSplitEquiv` (root 925).

## What it proves

1. `flatHead_eq_of_flatInnerBlock_eq`: two flat vectors of the layers `0, …, m + 1 + r` with
   the same inner block of the layers `m + 1, …, m + 1 + r` have the same head (the layer
   `m + 1 + r`).
2. `flatInnerZeroExtend`, `flatInnerBlock_flatInnerZeroExtend`,
   `continuous_flatInnerZeroExtend`, `flatInnerZeroExtend_mem_box`: the flat vector with a
   given inner block and zero on the outer layers; its inner block; it is continuous; it is in
   every box that holds zero and the block.
3. `annulus_stepChartPot_sub_eq`: THE RESPONSE OF THE CHART POTENTIAL TO A CHANGE OF THE
   EXTERIOR INSIDE THE ANNULUS. For two exteriors that agree beyond the annulus, the
   difference of the two chart potentials of the step at a positive fine weight is the
   difference of the two exterior constants, plus the difference of the two potentials of the
   innermost shell at the head, less the difference of the logarithms of the weight at the two
   chart fields.
4. `annulus_response_within_of_weight_fourPoint`: THE TWO RESPONSES TO A CHANGE OF THE HOLE ARE
   WITHIN THE FOUR-POINT BOUND OF THE WEIGHT OF ONE FUNCTION OF THE INNER BLOCK. For four
   exteriors `W₁₁`, `W₁₀`, `W₀₁`, `W₀₀`, equal in pairs inside the hole and in pairs beyond the
   annulus: if at every two chart points of the box with the same inner block the four
   logarithms of the weight satisfy `|l₁₁ (z) - l₀₁ (z) - (l₁₀ (z') - l₀₀ (z'))| ≤ ε` and
   `|l₁₀ (z) - l₀₀ (z) - (l₁₀ (z') - l₀₀ (z'))| ≤ ε`, then there is a continuous `d` of the
   inner block with `|P (W₁₁) - P (W₀₁) - d| ≤ ε` and `|P (W₁₀) - P (W₀₀) - d| ≤ ε` on the box:
   the third hypothesis of root 2599.
5. `regGlueOut_agree_hole`, `regGlueOut_agree_outside`: two exteriors of an annulus glued from
   one hole value agree inside the hole; two glued from one outside agree beyond the annulus.

## From which hypotheses

Statements 1, 2, 3, 5: none beside the agreement of the exteriors written in them. Statement 4:
a continuous positive fine weight, `sqrt (blockFibreLieDim L) r_sf` below the Haar chart
radius, and the two four-point bounds of the logarithm of the weight at the chart fields,
which are hypotheses.

## The row in the library

Root 913 holds the locality of the three terms of the kernel part at every inner radius
(`annulusInnerPot_congr_hole`, `annulusOuterPot_congr_outside`,
`annulusExtConst_fourPoint_add_eq`) and uses it for Wilson's weight, where the response to a
change of the hole is a function of the innermost shell plus a constant. Root 886 holds the
form of the kernel part in the shell coordinates
(`regStapledChartNegLogDensity_annulus_eq_flatLayered`). Root 2599 takes the two responses
within `ε` of one function of the inner block as its third hypothesis.

## The constants at the values the hypotheses force

No new constant: the bound of the responses is the four-point bound of the weight.

## The controls

For a weight that is constant the four logarithms cancel, the hypotheses hold with `ε = 0`,
and the statement is the one of Wilson's weight in root 913: the two responses are one
function of the innermost shell plus one constant.

## The field it works towards

The hypothesis of root 2599 on the responses to a change of the hole, for a weight of a level
whose four-point ratio across the inner block is bounded; through it the covariances
`levelCov` of the levels below the top (root 2589) and the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371).

## Domain of the theorems

Every compact connected simple Lie group in the frame of the library, every doubled lattice,
every centre, inner radius and numbers `m`, `r` of shells, every sharpness.
-/

set_option autoImplicit false

namespace Aperanton.ResponseOfTheChartPotentialOfAnAnnulusToAChangeOfTheHoleFromTheFineWeight4D

noncomputable section

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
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
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D
open Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D
open Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D

open Aperanton.RegionalFourPointInnerSideStep4D (regGlueOut regGlueOut_of_mem
  regGlueOut_of_notMem)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot stepChartPot_eq)

/-! ## Section 1. The head and the inner block of a flat vector -/

/-- **(1) `flatHead_eq_of_flatInnerBlock_eq`.** Two flat vectors with the same inner block have
    the same head. -/
theorem flatHead_eq_of_flatInnerBlock_eq (D : ℕ → ℕ) (m r : ℕ)
    {z z' : Fin (flatDim D (m + 1 + r)) → ℝ}
    (h : flatInnerBlock D m r z = flatInnerBlock D m r z') :
    flatHead D (m + 1 + r) z = flatHead D (m + 1 + r) z' := by
  cases r with
  | zero =>
      change (fun i : Fin (D (m + 1)) ↦ z (Fin.castAdd (flatDim D m) i)) =
        fun i ↦ z' (Fin.castAdd (flatDim D m) i)
      funext i
      have hi : z (flatRangeSplitEquiv D m 0 (Fin.castAdd (flatDim D m) i)) =
          z' (flatRangeSplitEquiv D m 0 (Fin.castAdd (flatDim D m) i)) := congrFun h i
      have hc : flatRangeSplitEquiv D m 0 (Fin.castAdd (flatDim D m) i) =
          Fin.castAdd (flatDim D m) i := by
        ext; rfl
      rw [hc] at hi
      exact hi
  | succ r' =>
      change (fun i : Fin (D (m + 1 + (r' + 1))) ↦
          z (Fin.castAdd (flatDim D (m + 1 + r')) i)) =
        fun i ↦ z' (Fin.castAdd (flatDim D (m + 1 + r')) i)
      funext i
      have hi : z (flatRangeSplitEquiv D m (r' + 1) (Fin.castAdd (flatDim D m)
            (Fin.castAdd (flatDim (fun q ↦ D (m + 1 + q)) r') i))) =
          z' (flatRangeSplitEquiv D m (r' + 1) (Fin.castAdd (flatDim D m)
            (Fin.castAdd (flatDim (fun q ↦ D (m + 1 + q)) r') i))) :=
        congrFun h (Fin.castAdd (flatDim (fun q ↦ D (m + 1 + q)) r') i)
      have hc : flatRangeSplitEquiv D m (r' + 1) (Fin.castAdd (flatDim D m)
            (Fin.castAdd (flatDim (fun q ↦ D (m + 1 + q)) r') i)) =
          Fin.castAdd (flatDim D (m + 1 + r')) i := by
        ext; rfl
      rw [hc] at hi
      exact hi

/-- **(2) `flatInnerZeroExtend`.** The flat vector of the layers `0, …, m + 1 + r` with a given
    inner block and zero on the outer layers `0, …, m`. -/
def flatInnerZeroExtend (D : ℕ → ℕ) (m r : ℕ)
    (y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) : Fin (flatDim D (m + 1 + r)) → ℝ :=
  fun idx ↦ Fin.append y (fun _ : Fin (flatDim D m) ↦ (0 : ℝ))
    ((flatRangeSplitEquiv D m r).symm idx)

/-- The inner block of the extension is the given block. -/
theorem flatInnerBlock_flatInnerZeroExtend (D : ℕ → ℕ) (m r : ℕ)
    (y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) :
    flatInnerBlock D m r (flatInnerZeroExtend D m r y) = y :=
  flatInnerBlock_append D m r y _

/-- The extension is continuous in the block. -/
theorem continuous_flatInnerZeroExtend (D : ℕ → ℕ) (m r : ℕ) :
    Continuous (flatInnerZeroExtend D m r) := by
  refine continuous_pi fun idx ↦ ?_
  unfold flatInnerZeroExtend
  generalize (flatRangeSplitEquiv D m r).symm idx = k
  induction k using Fin.addCases with
  | left i =>
      simp only [Fin.append_left]
      exact continuous_apply i
  | right j =>
      simp only [Fin.append_right]
      exact continuous_const

/-- The extension of a block of a box that holds zero is in the box. -/
theorem flatInnerZeroExtend_mem_box (D : ℕ → ℕ) (m r : ℕ) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) {y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) :
    ∀ idx, flatInnerZeroExtend D m r y idx ∈ Set.Icc a b := by
  intro idx
  unfold flatInnerZeroExtend
  generalize (flatRangeSplitEquiv D m r).symm idx = k
  induction k using Fin.addCases with
  | left i =>
      rw [Fin.append_left]
      exact hy i
  | right j =>
      rw [Fin.append_right]
      exact ⟨ha, hb⟩

/-! ## Section 2. The response of the chart potential to a change of the exterior -/

/-- **(3) `annulus_stepChartPot_sub_eq`.** THE RESPONSE OF THE CHART POTENTIAL OF AN ANNULUS TO
    A CHANGE OF THE EXTERIOR INSIDE THE ANNULUS: for two exteriors that agree beyond the
    annulus, the difference of the chart potentials of the step at a positive fine weight is
    the difference of the exterior constants, plus the difference of the potentials of the
    innermost shell at the head, less the difference of the logarithms of the weight. -/
theorem annulus_stepChartPot_sub_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ) (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (Vc : Link4D Nc → G) (W_H : (Link4D Nf → carrierRange L) → ℝ)
    {W W' : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G}
    (hout : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n),
      r_in + n < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W v = W' v)
    (z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) n) → ℝ) :
    stepChartPot L hNf (concentricBlockAnnulus4D z₀ r_in n) a W_H W_bg W Vc
          (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in n i)) -
        stepChartPot L hNf (concentricBlockAnnulus4D z₀ r_in n) a W_H W_bg W' Vc
          (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in n i)) =
      (annulusExtConst L hNf z₀ r_in n a 0 W_bg W Vc -
          annulusExtConst L hNf z₀ r_in n a 0 W_bg W' Vc) +
        (annulusInnerPot L hNf z₀ r_in n a 0 W_bg W Vc
            (flatHead (annulusShellDim4D L hNf z₀ r_in n) n z) -
          annulusInnerPot L hNf z₀ r_in n a 0 W_bg W' Vc
            (flatHead (annulusShellDim4D L hNf z₀ r_in n) n z)) -
        (Real.log (W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg W))
            (embedRegChartVec L hNf (concentricBlockAnnulus4D z₀ r_in n)
              (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in n i))))) -
          Real.log (W_H (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg W'))
            (embedRegChartVec L hNf (concentricBlockAnnulus4D z₀ r_in n)
              (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in n i)))))) := by
  have hB : annulusOuterPot L hNf z₀ r_in n a 0 W_bg W Vc =
      annulusOuterPot L hNf z₀ r_in n a 0 W_bg W' Vc :=
    funext fun x₀ ↦ annulusOuterPot_congr_outside L hNf z₀ r_in n a 0 W_bg hout Vc x₀
  have h1 := regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ r_in n a 0 W_bg W
    Vc z
  have h2 := regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ r_in n a 0 W_bg W'
    Vc z
  dsimp only at h1 h2
  rw [hB] at h1
  have e1 := stepChartPot_eq L hNf (concentricBlockAnnulus4D z₀ r_in n) a W_H W_bg W Vc
    (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in n i))
  have e2 := stepChartPot_eq L hNf (concentricBlockAnnulus4D z₀ r_in n) a W_H W_bg W' Vc
    (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in n i))
  rw [e1, e2]
  linarith [h1, h2]

/-! ## Section 3. Glued exteriors -/

/-- **(5) `regGlueOut_agree_hole`.** Two exteriors of an annulus glued from one hole value
    agree inside the hole. -/
theorem regGlueOut_agree_hole {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (W_i : NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G)
    (W_o W_o' : NonTreeOut4D Nc Nf hNf
      (concentricBlockAnnulus4D z₀ r_in n ∪ annulusHoleBlocks4D z₀ r_in) → G)
    (v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n))
    (hlt : siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in) :
    regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in n) (annulusHoleBlocks4D z₀ r_in) W_i W_o v =
      regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in n) (annulusHoleBlocks4D z₀ r_in)
        W_i W_o' v := by
  have hvi : fineBlock4D hNf v.1.1.1 ∈ annulusHoleBlocks4D z₀ r_in :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  rw [regGlueOut_of_mem hNf _ _ W_i W_o v hvi, regGlueOut_of_mem hNf _ _ W_i W_o' v hvi]

/-- **(5) `regGlueOut_agree_outside`.** Two exteriors of an annulus glued from one outside agree
    beyond the annulus. -/
theorem regGlueOut_agree_outside {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (W_i W_i' : NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G)
    (W_o : NonTreeOut4D Nc Nf hNf
      (concentricBlockAnnulus4D z₀ r_in n ∪ annulusHoleBlocks4D z₀ r_in) → G)
    (v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n))
    (hgt : r_in + n < siteInfDist z₀ (fineBlock4D hNf v.1.1.1)) :
    regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in n) (annulusHoleBlocks4D z₀ r_in) W_i W_o v =
      regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in n) (annulusHoleBlocks4D z₀ r_in)
        W_i' W_o v := by
  have hvni : fineBlock4D hNf v.1.1.1 ∉ annulusHoleBlocks4D z₀ r_in := fun hvi ↦ by
    have hlt := (Finset.mem_filter.mp hvi).2
    omega
  rw [regGlueOut_of_notMem hNf _ _ W_i W_o v hvni, regGlueOut_of_notMem hNf _ _ W_i' W_o v hvni]

/-! ## Section 4. The two responses to a change of the hole -/

/-- **(4) `annulus_response_within_of_weight_fourPoint`.** THE TWO RESPONSES OF THE CHART
    POTENTIAL TO A CHANGE OF THE HOLE ARE WITHIN THE FOUR-POINT BOUND OF THE WEIGHT OF ONE
    CONTINUOUS FUNCTION OF THE INNER BLOCK. -/
theorem annulus_response_within_of_weight_fourPoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m r : ℕ)
    {r_sf ε : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (Vc : Link4D Nc → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    {W₁₁ W₁₀ W₀₁ W₀₀ :
      NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G}
    (hin₁ : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)),
      siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W₁₁ v = W₁₀ v)
    (hin₀ : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)),
      siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W₀₁ v = W₀₀ v)
    (hout₁ : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)),
      r_in + (m + 1 + r) < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W₁₁ v = W₀₁ v)
    (hout₀ : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)),
      r_in + (m + 1 + r) < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W₁₀ v = W₀₀ v) :
    let Γ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let P : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ :=
      fun W y ↦ stepChartPot L hNf Γ a W_H W_bg W Vc (fun i ↦ y (e i))
    let lw : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ :=
      fun W y ↦ Real.log (W_H (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
        (embedRegChartVec L hNf Γ (fun i ↦ y (e i)))))
    (∀ z z' : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) → flatInnerBlock D m r z = flatInnerBlock D m r z' →
      |lw W₁₁ z - lw W₀₁ z - (lw W₁₀ z' - lw W₀₀ z')| ≤ ε) →
    (∀ z z' : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) → flatInnerBlock D m r z = flatInnerBlock D m r z' →
      |lw W₁₀ z - lw W₀₀ z - (lw W₁₀ z' - lw W₀₀ z')| ≤ ε) →
    ∃ d : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ, Continuous d ∧
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |P W₁₁ z - P W₀₁ z - d (flatInnerBlock D m r z)| ≤ ε) ∧
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |P W₁₀ z - P W₀₀ z - d (flatInnerBlock D m r z)| ≤ ε) := by
  intro Γ D e P lw h4a h4b
  -- the continuity of the chart potentials in the shell coordinates
  have hgc : ∀ W : NonTreeOut4D Nc Nf hNf Γ → G,
      Continuous (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
        blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
          (embedRegChartVec L hNf Γ x)) := fun W ↦
    (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Γ).1
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ a 0 W_bg hr_pos hr_lt
  have hPc : ∀ W : NonTreeOut4D Nc Nf hNf Γ → G, Continuous (P W) := fun W ↦ by
    have hpot : Continuous (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
        stepChartPot L hNf Γ a W_H W_bg W Vc x) := by
      have heq : (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
          stepChartPot L hNf Γ a W_H W_bg W Vc x) =
          fun x ↦ regStapledChartNegLogDensity L hNf Γ a 0 W_bg W Vc x -
            Real.log (W_H (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
              (embedRegChartVec L hNf Γ x))) :=
        funext fun x ↦ stepChartPot_eq L hNf Γ a W_H W_bg W Vc x
      rw [heq]
      exact (hZbox_props W Vc).2.sub ((hW.comp (hgc W)).log fun x ↦ (hW0 _).ne')
    exact hpot.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hbox0 : (-r_sf) ≤ 0 ∧ (0 : ℝ) ≤ r_sf := ⟨by linarith, hr_pos.le⟩
  refine ⟨fun y ↦ P W₁₀ (flatInnerZeroExtend D m r y) - P W₀₀ (flatInnerZeroExtend D m r y),
    ((hPc W₁₀).comp (continuous_flatInnerZeroExtend D m r)).sub
      ((hPc W₀₀).comp (continuous_flatInnerZeroExtend D m r)), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨z', hz'def⟩ : ∃ z' : Fin (flatDim D (m + 1 + r)) → ℝ,
        z' = flatInnerZeroExtend D m r (flatInnerBlock D m r z) := ⟨_, rfl⟩
    have hz' : ∀ i, z' i ∈ Set.Icc (-r_sf) r_sf := by
      rw [hz'def]
      exact flatInnerZeroExtend_mem_box D m r hbox0.1 hbox0.2
        (flatInnerBlock_mem_box D m r hz)
    have hinb : flatInnerBlock D m r z = flatInnerBlock D m r z' := by
      rw [hz'def, flatInnerBlock_flatInnerZeroExtend]
    have hhead : flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r) z =
        flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r) z' :=
      flatHead_eq_of_flatInnerBlock_eq _ m r hinb
    have r1 := annulus_stepChartPot_sub_eq L hNf z₀ r_in (m + 1 + r) a W_bg Vc W_H hout₁ z
    have r0 := annulus_stepChartPot_sub_eq L hNf z₀ r_in (m + 1 + r) a W_bg Vc W_H hout₀ z'
    rw [← hhead] at r0
    have hJ1 := annulusInnerPot_congr_hole L hNf z₀ r_in (m + 1 + r) a 0 W_bg hin₁ Vc
      (flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r) z)
    have hJ0 := annulusInnerPot_congr_hole L hNf z₀ r_in (m + 1 + r) a 0 W_bg hin₀ Vc
      (flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r) z)
    have hC := annulusExtConst_fourPoint_add_eq L hNf z₀ r_in (m + 1 + r) a 0 W_bg hin₁ hin₀
      hout₁ hout₀ Vc
    have h4 := h4a z z' hz hz' hinb
    have key : P W₁₁ z - P W₀₁ z - (P W₁₀ z' - P W₀₀ z') =
        -(lw W₁₁ z - lw W₀₁ z - (lw W₁₀ z' - lw W₀₀ z')) := by
      dsimp only [P, lw, Γ, e]
      linarith [r1, r0, hJ1, hJ0, hC]
    change |P W₁₁ z - P W₀₁ z - (P W₁₀ (flatInnerZeroExtend D m r (flatInnerBlock D m r z)) -
      P W₀₀ (flatInnerZeroExtend D m r (flatInnerBlock D m r z)))| ≤ ε
    rw [← hz'def, key, abs_neg]
    exact h4
  · obtain ⟨z', hz'def⟩ : ∃ z' : Fin (flatDim D (m + 1 + r)) → ℝ,
        z' = flatInnerZeroExtend D m r (flatInnerBlock D m r z) := ⟨_, rfl⟩
    have hz' : ∀ i, z' i ∈ Set.Icc (-r_sf) r_sf := by
      rw [hz'def]
      exact flatInnerZeroExtend_mem_box D m r hbox0.1 hbox0.2
        (flatInnerBlock_mem_box D m r hz)
    have hinb : flatInnerBlock D m r z = flatInnerBlock D m r z' := by
      rw [hz'def, flatInnerBlock_flatInnerZeroExtend]
    have hhead : flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r) z =
        flatHead (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r) z' :=
      flatHead_eq_of_flatInnerBlock_eq _ m r hinb
    have r1 := annulus_stepChartPot_sub_eq L hNf z₀ r_in (m + 1 + r) a W_bg Vc W_H hout₀ z
    have r0 := annulus_stepChartPot_sub_eq L hNf z₀ r_in (m + 1 + r) a W_bg Vc W_H hout₀ z'
    rw [← hhead] at r0
    have h4 := h4b z z' hz hz' hinb
    have key : P W₁₀ z - P W₀₀ z - (P W₁₀ z' - P W₀₀ z') =
        -(lw W₁₀ z - lw W₀₀ z - (lw W₁₀ z' - lw W₀₀ z')) := by
      dsimp only [P, lw, Γ, e]
      linarith [r1, r0]
    change |P W₁₀ z - P W₀₀ z - (P W₁₀ (flatInnerZeroExtend D m r (flatInnerBlock D m r z)) -
      P W₀₀ (flatInnerZeroExtend D m r (flatInnerBlock D m r z)))| ≤ ε
    rw [← hz'def, key, abs_neg]
    exact h4

end

end Aperanton.ResponseOfTheChartPotentialOfAnAnnulusToAChangeOfTheHoleFromTheFineWeight4D
