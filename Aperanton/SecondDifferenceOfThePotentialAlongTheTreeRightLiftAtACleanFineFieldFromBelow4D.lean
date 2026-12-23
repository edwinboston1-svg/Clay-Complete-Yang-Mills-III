/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D
import Aperanton.HessianOfTheIntegratedSliceAlongTheTreeRightLift4D
/-!
# The potential along the tree right lift at a clean fine field: the midpoint from below

Namespace
`Aperanton.SecondDifferenceOfThePotentialAlongTheTreeRightLiftAtACleanFineFieldFromBelow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`treeLiftPotential`, `treeLiftModel`, `turnField`, `fibrePotentialAt_treeLift_eq_model`
(root 1212); `treeGaugeConfig`, `configRightMul`, `oneParam`, `rangeTangent`;
`kernelTerm`, `jointLinkErr`, `threePart_joint_region_midpoint` (the root before this one).

## What it proves

1. `liftField`, `liftCoarse`, `liftMatrix`: the fine field, the coarse values and the
   displacement of the fine chart of the joint move of root 1212 at a parameter `τ`: the
   tree-gauge field of `U` times `exp (τ Yf)`, the coarse values `V ℓ exp (τ B ℓ Xf ℓ)`, the
   matrices `τ Yf e`. `oneParam_inv`: the inverse of a one-parameter subgroup.
2. `treeLiftPotential_eq_kernelTerms`: the potential of root 1212 at the parameter `τ` is
   minus Wilson's action of `liftField τ` plus the sum over the coarse links of the kernel
   terms at `liftCoarse τ`.
3. `treeLiftPotential_midpoint_of_clean`: THE MIDPOINT FROM BELOW AT A CLEAN FINE FIELD. For a
   group of the dimension two with the law of the peak, `a ≥ 4`, `β ≥ 0`, a region `Λ`, a
   field `Yf` that vanishes on the tree links and outside the region, coefficients `B` that
   vanish at the coarse links that are not active, and a fine field `U` whose tree-gauge
   field is small on the plaquettes of the collar of `Λ`, with `|τ| |Yf e| ≤ r_sf_m` and
   every path of an active link at the three pairs within `ε ≤ 10⁻⁸` of the unit:

       Φ 0 ≤ (Φ τ + Φ (-τ)) / 2 - (β / 2) Σ_p |curl (τ Yf)|² - (a / 32) Σ_active |A - B|²
             + 96 β (285 d (120 r_sf_m) + 8 r_plaq) Σ_e |τ Yf e|² + Σ_active jointLinkErr,

   `Φ` the potential `treeLiftPotential` at the fine field `U`, the curl the covariant
   plaquette curl at the tree-gauge field of `U`, `A`, `B` the means of the 192 path matrices
   of the link at the parameters `τ` and `-τ`.

## The row

`hessFormAt_eq_of_treeRightLift` (root 1212) is the Hessian form of the integrated slice as
the fibre mean of the second derivative of `Φ` at `0` less the fibre variance of the first;
root 2300 holds the second difference of an integrated slice from below by the mean of the
second difference of the potential along two measure-preserving moves less a multiple of the
two variances. Item 3 bounds the second difference `Φ τ + Φ (-τ) - 2 Φ 0` at ONE fine field
from below, in the letters of root 1212, with no limit taken: at a clean field it is at least
`β Σ |curl (τ Yf)|² + (a / 16) Σ |A - B|²` less the errors.

## The constants at the values the hypotheses force

With `r_sf_m = |τ| max |Yf e|` the error of Wilson's part is
`96 β (570 · 120 |τ| max |Yf| + 8 r_plaq) τ² Σ |Yf e|²` at `d = 2`: as `τ` tends to zero it
is `768 β r_plaq τ² Σ |Yf e|²`, against `β τ² Σ |curl Yf|²` of the main term.

## The controls

`Yf = 0`, `B = 0`: the three fields and the three coarse fields are equal, and the statement
reads `Φ 0 ≤ Φ 0 + Σ jointLinkErr` with `K = H = 0`. `Λ` empty: no link is active, the sums
over the active links are empty, and `Yf = 0`, `B = 0` are forced.

## The field it works towards

The mean of the second difference of the potential along the joint move from below (`E[J₂]`
of `hessFormAt_eq_of_treeRightLift`, root 1212, and the first term of root 2300), on the
clean event of the fibre: the lower half of part (d1) of the rung theorem (the plan of the
seven statements, section 3) at the first rung, on the way to the fields `hrung`, `hpos`,
`hneg` of root 2215 at the rungs below the top (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`liftField`; `liftCoarse`; `liftMatrix`; `oneParam_inv`; `treeLiftPotential_eq_kernelTerms`;
`treeLiftPotential_midpoint_of_clean`.

## The domain of the statements

1, 2: every compact connected simple Lie group in its carrier, every doubled torus, every
real `a`, `β`, `τ`. 3: groups of the dimension two with `PeakNormaliserLaw` (SU(2): root
2132), `a ≥ 4`, `β ≥ 0`, every region of coarse blocks, `120000 r_sf_m + 10 r_plaq ≤ 10⁻⁸`.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfThePotentialAlongTheTreeRightLiftAtACleanFineFieldFromBelow4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
open Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D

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
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open private NormMidTuple_lbrc normMidTuple_mul_lbrc normMidTuple_weaken_lbrc
  MidpointBounded_lbrc link_normMidTuple_fwd_inv_lbrc lassoPlaq_midpointBounded_lbrc
  stapledRibbon_midpointBounded_lbrc twoCellPlaqRms_lbrc twoCellLinkRms_lbrc
  twoCellRms_sum_sq_eq_lbrc wire1Curl_lbrc covPlaqCurl_lbrc
  fwdTransPath_one_of_tree_one_lbrc stapledPathHolonomy_congr_twoCells_lbrc
  wilsonAction4D_collar_midpoint_lbrc stapledLinkAct_active_midpoint_lbrc
  nonTree_covPlaq_wire1_coercive_lbrc blockFibreFields_basic_lbrc
  extendTreeOne_mem_tree_lbrc frobNorm_smul_real_lbrc shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.HessianOfTheIntegratedSliceInTheWordsOfAnyLift4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.HessianOfTheIntegratedSliceAlongTheTreeRightLift4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The fields of the joint move -/

/-- The fine field of the joint move at the parameter `τ`: the tree-gauge field of `U` moved
    to the right by the turns of `Yf`. -/
def liftField (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Yf : Link4D Nf → rangeTangent L) (U : Link4D Nf → carrierRange L) (τ : ℝ) :
    Link4D Nf → carrierRange L :=
  configRightMul (turnField L Yf τ) (treeGaugeConfig hNf U)

/-- The coarse values of the joint move at the parameter `τ`. -/
def liftCoarse (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (τ : ℝ) : Link4D Nc → carrierRange L :=
  fun ℓ ↦ V ℓ * oneParam L (Xf ℓ) (B ℓ * 0) * oneParam L (Xf ℓ) (B ℓ * τ)

/-- The displacement of the fine chart of the joint move at the parameter `τ`. -/
def liftMatrix (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    (Yf : Link4D Nf → rangeTangent L) (τ : ℝ) :
    Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  fun e ↦ τ • (Yf e).1

/-- The inverse of a one-parameter subgroup is the subgroup at the opposite parameter. -/
theorem oneParam_inv (L : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent L) (t : ℝ) :
    (oneParam L X t)⁻¹ = oneParam L X (-t) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← oneParam_add, neg_add_cancel, oneParam_zero]

/-- **THE POTENTIAL ALONG THE JOINT MOVE IN THE KERNEL TERMS.** The potential of root 1212
    at the parameter `τ` is minus Wilson's action of the moved tree-gauge field plus the sum
    of the kernel terms of the coarse links at the moved coarse values. -/
theorem treeLiftPotential_eq_kernelTerms (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) (U : Link4D Nf → carrierRange L) (τ : ℝ) :
    treeLiftPotential L a β hNf Xf V B Yf U τ =
      -wilsonAction4D (matrixPlaq L) β (liftField L hNf Yf U τ) +
        ∑ ℓ : Link4D Nc, kernelTerm L a (liftField L hNf Yf U τ) ℓ (liftCoarse L Xf V B τ ℓ) := by
  have h := fibrePotentialAt_treeLift_eq_model L a β hNf Xf V B Yf 0 τ U
  rw [zero_add] at h
  unfold treeLiftPotential
  rw [h]
  unfold treeLiftModel kernelTerm liftField liftCoarse
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-! ## Section 2. The second difference of the potential at a clean fine field -/

set_option maxHeartbeats 1600000 in
-- The statement applies the three-part potential of a region at three pairs to the fields of
-- the joint move; the elaboration of that application exceeds the default limit.
/-- **THE POTENTIAL ALONG THE JOINT MOVE AT A CLEAN FINE FIELD: THE MIDPOINT FROM BELOW.** For a
    group of the dimension two with the law of the peak, `a ≥ 4`, `β ≥ 0`, a region `Λ`, a
    field `Yf` of tangent vectors of the fine links that vanishes on the tree links and
    outside the region, coefficients `B` that vanish at the coarse links that are not
    active, and a fine field `U` whose tree-gauge field is small on the plaquettes of the
    collar: with the moves of the parameter `τ` inside the chart (`|τ| |Yf e| ≤ r_sf_m`) and
    every path of an active link at the three pairs within `ε ≤ 10⁻⁸` of the unit, the
    potential at `0` is at most the mean of the potential at `τ` and at `-τ`, less
    `β / 2` times the sum of the squares of the covariant plaquette curls of `τ Yf`, less
    `a / 32` times the sum over the active links of the squares of the distances of the two
    means of the paths, plus the errors of root 852 and of root 2320. -/
theorem treeLiftPotential_midpoint_of_clean (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (Xf : Link4D Nc → rangeTangent L) (V : Link4D Nc → carrierRange L) (B : Link4D Nc → ℝ)
    (Yf : Link4D Nf → rangeTangent L) (U : Link4D Nf → carrierRange L) (τ : ℝ)
    {a β r_sf_m r_plaq ε : ℝ} (ha : 4 ≤ a) (hβ : 0 ≤ β) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hY : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Yf e = 0)
    (hYΛ : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Yf e = 0)
    (hYn : ∀ e : Link4D Nf, |τ| * frobNorm (Yf e).1 ≤ r_sf_m)
    (hBin : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → B ℓ = 0)
    (hplaq_col : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D (treeGaugeConfig hNf U) p).1.1 - 1) ≤ 2 * r_plaq)
    (hnp : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (liftField L hNf Yf U τ) ℓ η σ)⁻¹ *
          liftCoarse L Xf V B τ ℓ).1.1) - 1) ≤ ε)
    (hnm : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (liftField L hNf Yf U (-τ)) ℓ η σ)⁻¹ *
          liftCoarse L Xf V B (-τ) ℓ).1.1) - 1) ≤ ε)
    (hn0 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (liftField L hNf Yf U 0) ℓ η σ)⁻¹ *
          liftCoarse L Xf V B 0 ℓ).1.1) - 1) ≤ ε)
    (w1 w2 : Link4D Nc → ℝ)
    (hw1 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep (liftField L hNf Yf U τ) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
          liftCoarse L Xf V B τ ℓ).1.1 -
        ((longTwoStep (liftField L hNf Yf U (-τ)) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
          liftCoarse L Xf V B (-τ) ℓ).1.1)) ≤ w1 ℓ)
    (hw2 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep (liftField L hNf Yf U τ) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
          liftCoarse L Xf V B τ ℓ).1.1 +
        ((longTwoStep (liftField L hNf Yf U (-τ)) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
          liftCoarse L Xf V B (-τ) ℓ).1.1) -
      ((longTwoStep (liftField L hNf Yf U 0) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
        liftCoarse L Xf V B 0 ℓ).1.1) ≤ w2 ℓ) :
    treeLiftPotential L a β hNf Xf V B Yf U 0 ≤
      (treeLiftPotential L a β hNf Xf V B Yf U τ +
          treeLiftPotential L a β hNf Xf V B Yf U (-τ)) / 2 -
      β / 2 * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (treeGaugeConfig hNf U e).1)
          (liftMatrix L Yf τ) p) ^ 2) -
      a / 32 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (pathMeanMat L (liftField L hNf Yf U τ) ℓ (liftCoarse L Xf V B τ ℓ) -
          pathMeanMat L (liftField L hNf Yf U (-τ)) ℓ (liftCoarse L Xf V B (-τ) ℓ)) ^ 2) +
      96 * β * (285 * (L.repDim : ℝ) * (120 * r_sf_m) + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (liftMatrix L Yf τ e) ^ 2) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        jointLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
          (twoCellPlaqRms_lbrc hNf (fun e ↦ (treeGaugeConfig hNf U e).1) (liftMatrix L Yf τ) ℓ)
          (twoCellLinkRms_lbrc hNf (liftMatrix L Yf τ) ℓ) (w1 ℓ) (w2 ℓ) := by
  have hZ1 := treeGaugeConfig_eq_one_of_mem_treeLinkFinset hNf U
  have hval : ∀ (t : ℝ) (e : Link4D Nf),
      liftField L hNf Yf U t e = treeGaugeConfig hNf U e * oneParam L (Yf e) t :=
    fun _ _ ↦ rfl
  have hzero : ∀ (t : ℝ) (e : Link4D Nf), Yf e = 0 →
      liftField L hNf Yf U t e = treeGaugeConfig hNf U e := fun t e he ↦ by
    rw [hval, oneParam_of_eq_zero L he t, mul_one]
  have hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), liftField L hNf Yf U τ e = 1 :=
    fun e he ↦ by rw [hzero τ e (hY e he), hZ1 e he]
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), liftMatrix L Yf τ e = 0 :=
    fun e he ↦ by
      change τ • (Yf e).1 = 0
      rw [hY e he]
      exact smul_zero τ
  have hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      liftField L hNf Yf U τ e = treeGaugeConfig hNf U e ∧
        liftField L hNf Yf U (-τ) e = treeGaugeConfig hNf U e ∧
        liftField L hNf Yf U 0 e = treeGaugeConfig hNf U e ∧ liftMatrix L Yf τ e = 0 :=
    fun e he ↦ by
      refine ⟨hzero τ e (hYΛ e he), hzero (-τ) e (hYΛ e he), hzero 0 e (hYΛ e he), ?_⟩
      change τ • (Yf e).1 = 0
      rw [hYΛ e he]
      exact smul_zero τ
  have hMH_norm : ∀ e : Link4D Nf,
      frobNorm ((fun _ : Link4D Nf ↦ (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e) +
        frobNorm (liftMatrix L Yf τ e) ≤ r_sf_m := fun e ↦ by
    change frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) +
      frobNorm (τ • (Yf e).1) ≤ r_sf_m
    rw [frobNorm_zero, zero_add, frobNorm_smul]
    exact hYn e
  have hHf_skew : ∀ e : Link4D Nf, (liftMatrix L Yf τ e)ᴴ = -liftMatrix L Yf τ e :=
    fun e ↦ skew_real_smul τ (Yf e).2.1
  have hmat : ∀ (t : ℝ) (e : Link4D Nf),
      (liftField L hNf Yf U t e).1.1 =
        (treeGaugeConfig hNf U e).1.1 * NormedSpace.exp (t • (Yf e).1) := fun _ _ ↦ rfl
  have hmatinv : ∀ (t : ℝ) (e : Link4D Nf),
      ((liftField L hNf Yf U t e)⁻¹).1.1 =
        NormedSpace.exp ((-t) • (Yf e).1) * ((treeGaugeConfig hNf U e)⁻¹).1.1 := fun t e ↦ by
    have e1 : (liftField L hNf Yf U t e)⁻¹ =
        oneParam L (Yf e) (-t) * (treeGaugeConfig hNf U e)⁻¹ := by
      rw [hval, _root_.mul_inv_rev, oneParam_inv]
    rw [e1]
    rfl
  have hUp_val : ∀ e : Link4D Nf,
      (liftField L hNf Yf U τ e).1.1 = (treeGaugeConfig hNf U e).1.1 *
          NormedSpace.exp ((fun _ : Link4D Nf ↦
            (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e + liftMatrix L Yf τ e) ∧
        ((liftField L hNf Yf U τ e)⁻¹).1.1 = NormedSpace.exp (-((fun _ : Link4D Nf ↦
            (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e + liftMatrix L Yf τ e)) *
          ((treeGaugeConfig hNf U e)⁻¹).1.1 := fun e ↦ by
    refine ⟨?_, ?_⟩
    · rw [hmat]
      change _ = (treeGaugeConfig hNf U e).1.1 * NormedSpace.exp (0 + τ • (Yf e).1)
      rw [zero_add]
    · rw [hmatinv]
      change _ = NormedSpace.exp (-(0 + τ • (Yf e).1)) * ((treeGaugeConfig hNf U e)⁻¹).1.1
      rw [zero_add, neg_smul]
  have hUm_val : ∀ e : Link4D Nf,
      (liftField L hNf Yf U (-τ) e).1.1 = (treeGaugeConfig hNf U e).1.1 *
          NormedSpace.exp ((fun _ : Link4D Nf ↦
            (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e - liftMatrix L Yf τ e) ∧
        ((liftField L hNf Yf U (-τ) e)⁻¹).1.1 = NormedSpace.exp (-((fun _ : Link4D Nf ↦
            (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e - liftMatrix L Yf τ e)) *
          ((treeGaugeConfig hNf U e)⁻¹).1.1 := fun e ↦ by
    refine ⟨?_, ?_⟩
    · rw [hmat]
      change _ = (treeGaugeConfig hNf U e).1.1 * NormedSpace.exp (0 - τ • (Yf e).1)
      rw [zero_sub, neg_smul]
    · rw [hmatinv]
      change _ = NormedSpace.exp (-(0 - τ • (Yf e).1)) * ((treeGaugeConfig hNf U e)⁻¹).1.1
      rw [zero_sub, neg_neg, neg_neg]
  have hU0_val : ∀ e : Link4D Nf,
      (liftField L hNf Yf U 0 e).1.1 = (treeGaugeConfig hNf U e).1.1 *
          NormedSpace.exp ((fun _ : Link4D Nf ↦
            (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e) ∧
        ((liftField L hNf Yf U 0 e)⁻¹).1.1 = NormedSpace.exp (-((fun _ : Link4D Nf ↦
            (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) e)) *
          ((treeGaugeConfig hNf U e)⁻¹).1.1 := fun e ↦ by
    refine ⟨?_, ?_⟩
    · rw [hmat]
      change _ = (treeGaugeConfig hNf U e).1.1 *
        NormedSpace.exp (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      rw [zero_smul]
    · rw [hmatinv]
      change _ = NormedSpace.exp (-(0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) *
        ((treeGaugeConfig hNf U e)⁻¹).1.1
      rw [neg_zero, neg_zero, zero_smul]
  have hin : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
      liftCoarse L Xf V B τ ℓ = liftCoarse L Xf V B 0 ℓ ∧
        liftCoarse L Xf V B (-τ) ℓ = liftCoarse L Xf V B 0 ℓ := fun ℓ hℓ ↦ by
    unfold liftCoarse
    rw [hBin ℓ hℓ]
    constructor <;> simp only [zero_mul]
  have h := threePart_joint_region_midpoint L hd2 hlaw hNf Λ (treeGaugeConfig hNf U)
    (liftField L hNf Yf U τ) (liftField L hNf Yf U (-τ)) (liftField L hNf Yf U 0)
    (fun _ ↦ 0) (liftMatrix L Yf τ) ha hβ hr_sf_m_nn hrplaq hε0 hε8 hρ8 hZ1 hUp_tr1 hH_tree
    hplaq_col hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val (liftCoarse L Xf V B τ)
    (liftCoarse L Xf V B (-τ)) (liftCoarse L Xf V B 0) hin hnp hnm hn0 w1 w2 hw1 hw2
  rw [treeLiftPotential_eq_kernelTerms L a β hNf Xf V B Yf U 0,
    treeLiftPotential_eq_kernelTerms L a β hNf Xf V B Yf U τ,
    treeLiftPotential_eq_kernelTerms L a β hNf Xf V B Yf U (-τ)]
  exact h

end

end Aperanton.SecondDifferenceOfThePotentialAlongTheTreeRightLiftAtACleanFineFieldFromBelow4D
