/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
import Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
/-!
# The frames of a curve of coarse fields at one innermost link, and the moves between them

Namespace
`Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`oneParam`, `oneParam_zero` (root 456); `oneParam_curve_divided_differences` (root 2008);
`frobNorm_mul_unitary` (root 1052); `liftFromCarrier`, `liftFromCarrier_laws` (root 929);
`innerCoarseCrossConst` (root 2099); `headSourceConst`, `headSourceConst_mono` (roots 2176,
2183); `classicalThirdConst` (root 2171); `movedBg_plaquette_le`, `movedBg_aligned_le`
(root 2121); `exists_frame_points_of_family_sharp`,
`frame_moves_of_three_coarse_fields_sharp` (root 2183); `layerNorm` (root 2088).

## What it proves

1. `frobNorm_oneParam_curve_sub_le`: two points of the curve `s ↦ v₀ exp (s X)` of the carrier
   are at a Frobenius distance of at most `2 ‖X‖ |s' - s|`, for `|s' - s| ‖X‖ ≤ 1 / 2`.
   `frobNorm_oneParam_curve_second_diff_le`: its second difference over a step `τ` is at most
   `4 ‖X‖ ^ 2 τ ^ 2`, and the difference of its two first differences at most `4 ‖X‖ τ`.
2. `IsLinkCurve L ℓ₀ v₀ X Vc`: a curve of coarse fields whose members agree off the link `ℓ₀`
   and have the carrier matrix `v₀ exp (s X)` at `ℓ₀`. `exists_isLinkCurve`: every coarse field
   is, on its carrier matrices, the member at zero of such a curve at each link.
   `innerCoarseCrossConst_linkCurve_le` (`15 |a| (2 ‖X‖ |s' - s|)`),
   `headSourceConst_linkCurve_le`
   (`|a_ker| (traceNorm d 2 ^ 10) sqrt m (120 (4 ‖X‖ ^ 2 τ ^ 2) + 7200 sqrt m Hs (4 ‖X‖ τ))`),
   `linkCurve_aligned_le` (the member at `s` is aligned within `r_align + ‖X‖ |s|` where the
   member at zero is aligned within `r_align`).
3. `linkCurveSecondConst L a_ker E κ₂ r`, and `frames_of_linkCurve_sharp`: THE FRAMES OF A CURVE
   AT ONE INNERMOST LINK. Under `SharpChartConvexity` and `RadiusNormaliserLaw` there is
   `r_0 > 0`, at most `1 / 4032`, such that for a punctured ring group of `n + 2` shells with a
   clean collar at a background `W` that is an exact frame of `Vc 0`, a curve `Vc` at an
   innermost coarse link, `t ‖X‖ ≤ 1 / 4`, `r > 1` with `κ₂ = κ₀ / 2 - ℓ₁ (r - r⁻¹) > 0` and
   `30 a_ker ‖X‖ t / κ₂ ≤ r'`: there are points `Xc s` of the chain such that for `|s| ≤ t`
   (a) `|Xc s i| ≤ r'` and the classical part of the chain at `Vc s` grows from `Xc s` like
   `κ₀ / 4` times the square of the distance on the box of the radius `r_sf`;
   (b) `layerNorm (n + 1 - m) (Xc s) ≤ 30 a_ker ‖X‖ |s| / (κ₂ r ^ m)`;
   (c) the background moved to `Xc s` has its collar plaquettes within
   `2 (r_plaq + 3 sqrt m r')` and is aligned with `Vc s` within
   `2 (r_al + 15 / 2 sqrt m r')`, `r_al ≥ r_align + ‖X‖ t`;
   (d) for `τ > 0` with `|s| + τ ≤ t` there are `dp`, `dm` with
   `movedBg (movedBg W (Xc s)) dp = movedBg W (Xc (s + τ))`, the same for `dm` and `s - τ`,
   `layerNorm (n + 1 - m) dp ≤ 30 a_ker ‖X‖ τ / (κ₂ r ^ m)`, the same for `dm`, and
   `layerNorm (n + 1 - m) (dp + dm) ≤ linkCurveSecondConst L a_ker ‖X‖ κ₂ r τ ^ 2 / (κ₂ r ^ m)`.

## The field it works towards

The curves `Bg`, `Vc` and the orders in the step of `abs_meanSecondDiff3_le_of_localStepData`
(root 2164): with `Bg s = movedBg W (Xc s)`, (c) is the clean exterior of every frame, (d)
gives the moves of the frames at `s + τ`, `s - τ` from the frame at `s` with a length on the
`m`-th shell of the first order in `τ` and their sum of the second order; through root 2185
these are the gauges `a = A τ ϑ ^ k`, `a2 = A2 τ ^ 2 ϑ ^ k` (`ϑ = 1 / r`) of the plaquette terms
and of the link actions over two and three frames (roots 2173, 2186), and statement 1 gives
the changes `e1 = 2 ‖X‖ τ`, `e2 = 4 ‖X‖ ^ 2 τ ^ 2` of the coarse value at the link `ℓ₀`
(root 2186). Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## The constant at the values its hypotheses force

At SU(2) (`d = 2`, `m = 3`), `a_ker = 1`, `ℓ₁ (r - r⁻¹) = κ₀ / 4`: `κ₂ = 1 / (64 · 10 ^ 8)`;
the first order is `30 ‖X‖ / κ₂ = 1.92 · 10 ^ 11 ‖X‖`; the head part of
`linkCurveSecondConst` is `9.6 · 10 ^ 19 ‖X‖ ^ 2`, over `κ₂`: `6.2 · 10 ^ 29 ‖X‖ ^ 2`; its
other part is `classicalThirdConst (1.92 · 10 ^ 11 ‖X‖) ^ 2 (r ^ 2 + 2) r / (r - 1)`. No
number of shells, no side of the lattice and no coupling enters.

## Domain of the theorems

1: every compact connected simple group. 2, 3: every such group with the two named laws,
every punctured ring group of `n + 2` shells, every curve at an innermost coarse link.
-/

set_option autoImplicit false

namespace Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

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
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D

open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D

open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D

open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D

open Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D

open Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D

open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D

open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

open Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
open Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D

open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D

open private puncturedOuterShells4D puncturedOuterShells4D_top puncturedOuterPairToFlatEquiv
  puncturedOuterPairEquiv_reads_flatLayerProj flatLayerProj_succ_pos_pasr
  flatLayerProj_succ_neg_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The matrices of a one-parameter curve of a coarse link -/

/-- Two points of the curve `s ↦ v₀ exp (s X)` are at a Frobenius distance of at most
    `2 ‖X‖ |s' - s|`, for `|s' - s| ‖X‖ ≤ 1 / 2`. -/
theorem frobNorm_oneParam_curve_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (v₀ : carrierRange L) (X : rangeTangent L) (s s' : ℝ)
    (h : |s' - s| * frobNorm X.1 ≤ 1 / 2) :
    frobNorm ((v₀ * oneParam L X s').1.1 - (v₀ * oneParam L X s).1.1) ≤
      2 * frobNorm X.1 * |s' - s| := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · have hτ : 0 < s' - s := sub_pos.mpr hlt
    have habs : |s' - s| = s' - s := abs_of_pos hτ
    rw [habs] at h ⊢
    obtain ⟨Ap, Am, A₂, hp, -, -, -, -, hAp, -, -⟩ :=
      oneParam_curve_divided_differences L v₀ X s (s' - s) hτ h
    have e : s + (s' - s) = s' := by ring
    rw [e] at hp
    rw [hp, frobNorm_smul, abs_of_pos hτ]
    have h2 := mul_le_mul_of_nonneg_left hAp hτ.le
    exact h2.trans (le_of_eq (by ring))
  · subst heq
    rw [sub_self, sub_self, abs_zero, mul_zero, frobNorm_zero]
  · have hτ : 0 < s - s' := sub_pos.mpr hgt
    have habs : |s' - s| = s - s' := by rw [abs_sub_comm]; exact abs_of_pos hτ
    rw [habs] at h ⊢
    obtain ⟨Ap, Am, A₂, -, hm, -, -, -, -, hAm, -⟩ :=
      oneParam_curve_divided_differences L v₀ X s (s - s') hτ h
    have e : s - (s - s') = s' := by ring
    rw [e] at hm
    rw [hm, frobNorm_smul, abs_of_pos hτ]
    have h2 := mul_le_mul_of_nonneg_left hAm hτ.le
    exact h2.trans (le_of_eq (by ring))

/-- The second difference of the curve `s ↦ v₀ exp (s X)` over a step `τ` is at most
    `4 ‖X‖ ^ 2 τ ^ 2`, and the difference of its two first differences at most `4 ‖X‖ τ`. -/
theorem frobNorm_oneParam_curve_second_diff_le (L : IsCompactConnectedSimpleLieGroup G)
    (v₀ : carrierRange L) (X : rangeTangent L) (s τ : ℝ) (hτ : 0 < τ)
    (hX : τ * frobNorm X.1 ≤ 1 / 2) :
    frobNorm (((v₀ * oneParam L X (s + τ)).1.1 - (v₀ * oneParam L X s).1.1) +
        ((v₀ * oneParam L X (s - τ)).1.1 - (v₀ * oneParam L X s).1.1)) ≤
      4 * frobNorm X.1 ^ 2 * τ ^ 2 ∧
    frobNorm (((v₀ * oneParam L X (s + τ)).1.1 - (v₀ * oneParam L X s).1.1) -
        ((v₀ * oneParam L X (s - τ)).1.1 - (v₀ * oneParam L X s).1.1)) ≤
      4 * frobNorm X.1 * τ := by
  obtain ⟨Ap, Am, A₂, hp, hm, hsum, -, -, hAp, hAm, hA₂⟩ :=
    oneParam_curve_divided_differences L v₀ X s τ hτ hX
  rw [hp, hm]
  constructor
  · rw [← smul_add, hsum, frobNorm_smul, frobNorm_smul, abs_of_pos hτ]
    have h2 := mul_le_mul_of_nonneg_left hA₂ (mul_pos hτ hτ).le
    exact (le_of_eq (by ring)).trans (h2.trans (le_of_eq (by ring)))
  · rw [← smul_sub, frobNorm_smul, abs_of_pos hτ]
    have h := (frobNorm_sub_le Ap Am).trans (add_le_add hAp hAm)
    have h2 := mul_le_mul_of_nonneg_left h hτ.le
    exact h2.trans (le_of_eq (by ring))

/-! ## Section 2. A curve of coarse fields that moves one coarse link -/

/-- **A curve of coarse fields that moves one coarse link along a one-parameter subgroup.**
    Off the link `ℓ₀` every member is the member at zero, and at `ℓ₀` the member at `s` has
    the carrier matrix `v₀ exp (s X)`. -/
def IsLinkCurve (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (ℓ₀ : Link4D Nc) (v₀ : carrierRange L) (X : rangeTangent L)
    (Vc : ℝ → Link4D Nc → G) : Prop :=
  (∀ s : ℝ, ∀ ℓ : Link4D Nc, ℓ ≠ ℓ₀ → Vc s ℓ = Vc 0 ℓ) ∧
    ∀ s : ℝ, carrierOnto L (Vc s ℓ₀) = v₀ * oneParam L X s

/-- Every coarse field is, on its carrier matrices, the member at zero of a curve at each of
    its links along each one-parameter subgroup. -/
theorem exists_isLinkCurve (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (V : Link4D Nc → G) (ℓ₀ : Link4D Nc) (X : rangeTangent L) :
    ∃ Vc : ℝ → Link4D Nc → G, IsLinkCurve L ℓ₀ (carrierOnto L (V ℓ₀)) X Vc ∧
      ∀ ℓ : Link4D Nc, carrierOnto L (Vc 0 ℓ) = carrierOnto L (V ℓ) := by
  classical
  refine ⟨fun s ℓ ↦ if ℓ = ℓ₀ then
    liftFromCarrier L (carrierOnto L (V ℓ₀) * oneParam L X s) else V ℓ, ?_, fun ℓ ↦ ?_⟩
  · unfold IsLinkCurve
    refine ⟨fun s ℓ hℓ ↦ ?_, fun s ↦ ?_⟩
    · beta_reduce
      rw [ite_eq_right hℓ, ite_eq_right hℓ]
    · beta_reduce
      rw [ite_eq_left rfl, (liftFromCarrier_laws L).2]
  · beta_reduce
    by_cases hℓ : ℓ = ℓ₀
    · rw [ite_eq_left hℓ, (liftFromCarrier_laws L).2, oneParam_zero, mul_one, hℓ]
    · rw [ite_eq_right hℓ]

/-- The crossing constant of two members of a curve at one link. -/
theorem innerCoarseCrossConst_linkCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ)
    {ℓ₀ : Link4D Nc} {v₀ : carrierRange L} {X : rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsLinkCurve L ℓ₀ v₀ X Vc) (s s' : ℝ) (h : |s' - s| * frobNorm X.1 ≤ 1 / 2) :
    innerCoarseCrossConst L z₀ r_in a (Vc s) (Vc s') ≤
      15 * |a| * (2 * frobNorm X.1 * |s' - s|) := by
  classical
  unfold innerCoarseCrossConst
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (abs_nonneg a))
  have hB : 0 ≤ 2 * frobNorm X.1 * |s' - s| :=
    mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _)) (abs_nonneg _)
  have hzero : ∀ ℓ : Link4D Nc, ℓ ≠ ℓ₀ →
      frobNorm ((carrierOnto L (Vc s' ℓ)).1.1 - (carrierOnto L (Vc s ℓ)).1.1) = 0 := by
    intro ℓ hℓ
    rw [hc.1 s' ℓ hℓ, hc.1 s ℓ hℓ, sub_self, frobNorm_zero]
  by_cases hmem : ℓ₀ ∈ Finset.univ.filter
      (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in)
  · rw [Finset.sum_eq_single_of_mem ℓ₀ hmem (fun ℓ _ hℓ ↦ hzero ℓ hℓ), hc.2 s', hc.2 s]
    exact frobNorm_oneParam_curve_sub_le L v₀ X s s' h
  · rw [Finset.sum_eq_zero (fun ℓ hℓ ↦ hzero ℓ (fun e ↦ hmem (e ▸ hℓ)))]
    exact hB

/-- The constant of the head source at three members of a curve at one link. -/
theorem headSourceConst_linkCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} (a_ker : ℝ) (S : Finset (Link4D Nc))
    {ℓ₀ : Link4D Nc} {v₀ : carrierRange L} {X : rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsLinkCurve L ℓ₀ v₀ X Vc) (s τ : ℝ) (hτ : 0 < τ)
    (hX : τ * frobNorm X.1 ≤ 1 / 2) {Hs : ℝ} (hHs : 0 ≤ Hs) :
    headSourceConst L a_ker S (Vc s) (Vc (s + τ)) (Vc (s - τ)) Hs ≤
      |a_ker| * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
        (120 * (4 * frobNorm X.1 ^ 2 * τ ^ 2) +
          7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs * (4 * frobNorm X.1 * τ)) := by
  classical
  unfold headSourceConst
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (traceNorm_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _))
  obtain ⟨h1, h2⟩ := frobNorm_oneParam_curve_second_diff_le L v₀ X s τ hτ hX
  have hB : 0 ≤ 120 * (4 * frobNorm X.1 ^ 2 * τ ^ 2) +
      7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs * (4 * frobNorm X.1 * τ) :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hHs)
        (mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _)) hτ.le))
  have hzero : ∀ ℓ : Link4D Nc, ℓ ≠ ℓ₀ →
      (120 * ‖((carrierOnto L (Vc (s + τ) ℓ)).1.1 - (carrierOnto L (Vc s ℓ)).1.1) +
            ((carrierOnto L (Vc (s - τ) ℓ)).1.1 - (carrierOnto L (Vc s ℓ)).1.1)‖ +
        7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs *
          ‖((carrierOnto L (Vc (s + τ) ℓ)).1.1 - (carrierOnto L (Vc s ℓ)).1.1) -
            ((carrierOnto L (Vc (s - τ) ℓ)).1.1 - (carrierOnto L (Vc s ℓ)).1.1)‖) = 0 := by
    intro ℓ hℓ
    rw [hc.1 (s + τ) ℓ hℓ, hc.1 (s - τ) ℓ hℓ, hc.1 s ℓ hℓ]
    simp
  by_cases hmem : ℓ₀ ∈ S
  · rw [Finset.sum_eq_single_of_mem ℓ₀ hmem (fun ℓ _ hℓ ↦ hzero ℓ hℓ), hc.2 (s + τ),
      hc.2 (s - τ), hc.2 s, ← frobNorm_eq_frob, ← frobNorm_eq_frob]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hHs))
  · rw [Finset.sum_eq_zero (fun ℓ hℓ ↦ hzero ℓ (fun e ↦ hmem (e ▸ hℓ)))]
    exact hB

/-- **The alignment of the members of a curve at one link.** Where the member at zero is
    aligned with a path holonomy `P` within `r_align`, the member at `s` is aligned with it
    within `r_align + ‖X‖ |s|`. -/
theorem linkCurve_aligned_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} {ℓ₀ : Link4D Nc} {v₀ : carrierRange L} {X : rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsLinkCurve L ℓ₀ v₀ X Vc) (s : ℝ)
    (hs : |s| * frobNorm X.1 ≤ 1 / 2) (ℓ : Link4D Nc) (P : carrierRange L) {r_align : ℝ}
    (h : frobNorm ((P⁻¹ * carrierOnto L (Vc 0 ℓ)).1.1 - 1) ≤ 2 * r_align) :
    frobNorm ((P⁻¹ * carrierOnto L (Vc s ℓ)).1.1 - 1) ≤
      2 * (r_align + frobNorm X.1 * |s|) := by
  have hE0 : 0 ≤ frobNorm X.1 * |s| := mul_nonneg (frobNorm_nonneg _) (abs_nonneg _)
  by_cases hℓ : ℓ = ℓ₀
  · rw [hℓ] at h ⊢
    rw [hc.2 0, oneParam_zero, mul_one] at h
    rw [hc.2 s]
    have hE := frobNorm_oneParam_curve_sub_le L 1 X 0 s (by rwa [sub_zero])
    rw [one_mul, one_mul, oneParam_zero, sub_zero] at hE
    have hE' : frobNorm ((oneParam L X s).1.1 - 1) ≤ 2 * frobNorm X.1 * |s| := hE
    have hsplit : (P⁻¹ * (v₀ * oneParam L X s)).1.1 - 1 =
        ((P⁻¹ * v₀).1.1 - 1) * (oneParam L X s).1.1 + ((oneParam L X s).1.1 - 1) := by
      change P⁻¹.1.1 * (v₀.1.1 * (oneParam L X s).1.1) - 1 =
        (P⁻¹.1.1 * v₀.1.1 - 1) * (oneParam L X s).1.1 + ((oneParam L X s).1.1 - 1)
      rw [sub_mul, one_mul, Matrix.mul_assoc]
      abel
    rw [hsplit]
    refine (frobNorm_add_le _ _).trans ?_
    rw [frobNorm_mul_unitary L.repDim _ (oneParam L X s).1]
    linarith
  · rw [hc.1 s ℓ hℓ]
    linarith

/-! ## Section 3. The frames of a curve at one link and the moves between them -/

/-- The constant of the second difference of the moves of the frames along a curve at one
    link: the sum of the two moves over a step `τ` is at most this constant times
    `τ ^ 2 / (κ₂ r ^ m)` on the `m`-th shell. -/
def linkCurveSecondConst (L : IsCompactConnectedSimpleLieGroup G) (a_ker E κ₂ r : ℝ) : ℝ :=
  a_ker * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
      (120 * (4 * E ^ 2) +
        7200 * Real.sqrt (blockFibreLieDim L : ℝ) * (60 * a_ker * E / κ₂) * (4 * E)) +
    classicalThirdConst L a_ker * (30 * a_ker * E / κ₂) ^ 2 * (r ^ 2 + 2) * (r / (r - 1))

/-- **THE FRAMES OF A CURVE OF COARSE FIELDS AT ONE INNERMOST LINK, AND THE MOVES BETWEEN
    THEM.** Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a
    punctured ring group with a clean collar at a background that is an exact frame of the
    member at zero of a curve `Vc` that moves one innermost coarse link along the
    one-parameter subgroup of `X`, and `t ‖X‖ ≤ 1 / 4`: there are points `Xc s` of the chain
    such that for `|s| ≤ t` the classical part at `Vc s` grows from `Xc s`, on the `m`-th
    shell `Xc s` is at most `30 a_ker ‖X‖ |s| / (κ₂ r ^ m)`, the background moved to `Xc s`
    has a clean collar and is aligned with `Vc s`, and for `τ > 0` with `|s| + τ ≤ t` the
    frames at `s + τ` and `s - τ` are the frame at `s` moved by two points `dp`, `dm` that
    are at most `30 a_ker ‖X‖ τ / (κ₂ r ^ m)` on the `m`-th shell, with
    `dp + dm` at most `linkCurveSecondConst τ ^ 2 / (κ₂ r ^ m)` there. -/
theorem frames_of_linkCurve_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (ℓ₀ : Link4D Nc) (v₀ : carrierRange L) (X : rangeTangent L)
        (Vc : ℝ → Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → t * frobNorm X.1 ≤ 1 / 4 →
        r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        r_align + frobNorm X.1 * t ≤ r_al →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_s) ≤ radBall L.repDim / 24 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_al ≤ a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc 0 ℓ)).1.1) - 1) ≤ 2 * r_align) →
        IsLinkCurve L ℓ₀ v₀ X Vc →
        coarseLinkMaxShellDist z₀ ℓ₀ = r_in →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          30 * a_ker * frobNorm X.1 * t /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          ∃ Xc : ℝ → Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            ∀ s : ℝ, |s| ≤ t →
              (∀ i, |Xc s i| ≤ r') ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
                    a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
                  classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
              (∀ m ≤ n + 1,
                layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (Xc s) ≤
                  30 * a_ker * frobNorm X.1 * |s| /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ p : Plaquette4D Nf,
                fineBlock4D hNf p.1 ∈
                  regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
                frobNorm ((plaquetteHolonomy4D
                  (nonTreeBgToGroupField L (patchNonTree hNf
                    (puncturedAnnulus4D z₀ r_in (n + 1) H)
                    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                    W_out)) p).1.1 - 1) ≤
                  2 * (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))) ∧
              (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
                ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
                  frobNorm ((((stapledPathHolonomy
                    (nonTreeBgToGroupField L (patchNonTree hNf
                      (puncturedAnnulus4D z₀ r_in (n + 1) H)
                      (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                      W_out)) ℓ η σ)⁻¹ *
                    carrierOnto L (Vc s ℓ)).1.1) - 1) ≤
                    2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))) ∧
              ∀ τ : ℝ, 0 < τ → |s| + τ ≤ t →
                ∃ dp dm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                    (n + 1)) → ℝ,
                  movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                      (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                      W_out
                      (fun i ↦ dp (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                    movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ Xc (s + τ)
                        (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
                  movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                      (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                      W_out
                      (fun i ↦ dm (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                    movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ Xc (s - τ)
                        (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
                  (∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) dp ≤
                      30 * a_ker * frobNorm X.1 * τ /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
                  (∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) dm ≤
                      30 * a_ker * frobNorm X.1 * τ /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
                  ∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) (fun i ↦ dp i + dm i) ≤
                      linkCurveSecondConst L a_ker (frobNorm X.1)
                          (a_ker / (16 * 10 ^ 8) / 2 -
                            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r * τ ^ 2 /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hfam⟩ := exists_frame_points_of_family_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hmov⟩ := frame_moves_of_three_coarse_fields_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t W_bg W_out ℓ₀ v₀ X Vc
    ha_pos ha_max ht0 htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s hrad h6sf h6s
    hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hℓ₀ hzero r hr hδ hr'
  have hE0 : 0 ≤ frobNorm X.1 := frobNorm_nonneg _
  have hr0 : 0 ≤ r := by linarith
  have hκ : 0 < a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by
    linarith
  have hm1 := one_le_sqrt_lieDim L
  have h30 : 0 ≤ 30 * a_ker * frobNorm X.1 :=
    mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) hE0
  have hr'0 : 0 ≤ r' := le_trans (div_nonneg (mul_nonneg h30 ht0) hκ.le) hr'
  have hrsf_pos : 0 < r_sf := lt_of_le_of_lt hr'0 hr'sf
  have hral0 : 0 ≤ r_al := le_trans (add_nonneg hralign (mul_nonneg hE0 ht0)) hral
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := by
    have h1 : r_s ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r_s :=
      le_mul_of_one_le_left hrs_pos.le hm1
    have h2 : Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_a := hrm_s.trans (min_le_left _ _)
    linarith
  have hclamp : ∀ s : ℝ, |s| ≤ t → max (-t) (min t s) = s := fun s hs ↦ by
    rw [min_eq_right (le_of_abs_le hs), max_eq_right (neg_le_of_abs_le hs)]
  have hcl_abs : ∀ s : ℝ, |max (-t) (min t s)| ≤ t := fun s ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hne : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → ℓ ≠ ℓ₀ :=
    fun ℓ hℓ e ↦ hℓ (by rw [e]; exact hℓ₀)
  have halign_all : ∀ s : ℝ, |s| ≤ t →
      ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L (patchNonTree hNf
              (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
            carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_al := by
    intro s hs ℓ hℓ η hη σ
    have hsX : |s| * frobNorm X.1 ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hs hE0
      linarith
    have h := linkCurve_aligned_le L hc s hsX ℓ _ (halign0 ℓ hℓ η hη σ)
    have h2 : frobNorm X.1 * |s| ≤ frobNorm X.1 * t := mul_le_mul_of_nonneg_left hs hE0
    linarith
  have hicc : ∀ s s' : ℝ, |s' - s| ≤ t →
      innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc s') ≤
        30 * a_ker * frobNorm X.1 * |s' - s| := by
    intro s s' hss
    have hsX : |s' - s| * frobNorm X.1 ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hss hE0
      linarith
    have h := innerCoarseCrossConst_linkCurve_le L z₀ r_in a_ker hc s s' hsX
    rw [abs_of_pos ha_pos] at h
    exact h.trans (le_of_eq (by ring))
  obtain ⟨Xc, hXc⟩ := hfam hNf z₀ r_in n H W_bg W_out (Vc 0)
    (fun s : ℝ ↦ Vc (max (-t) (min t s))) ha_pos ha_max hrsf_pos hrplaq hral0
    (hrm_sf.trans (min_le_left _ _)) hcap1 hcol1 hplaq_col
    (halign_all 0 (by rw [abs_zero]; exact ht0))
    (fun s ↦ halign_all _ (hcl_abs s))
    (fun s ℓ hℓ ↦ hc.1 _ ℓ (hne ℓ hℓ))
    hzero r hr.le hδ
    (fun s ↦ by
      have h := hicc 0 (max (-t) (min t s)) (by rw [sub_zero]; exact hcl_abs s)
      rw [sub_zero] at h
      have h2 : 30 * a_ker * frobNorm X.1 * |max (-t) (min t s)| ≤
          30 * a_ker * frobNorm X.1 * t := mul_le_mul_of_nonneg_left (hcl_abs s) h30
      exact (div_le_div_of_nonneg_right (h.trans h2) hκ.le).trans hr')
  have hpt : ∀ s : ℝ, |s| ≤ t →
      (∀ i, |Xc s i| ≤ r') ∧
      (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
        (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
            a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
      ∀ m ≤ n + 1,
        layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (n + 1 - m) (Xc s) 0 ≤
          innerCoarseCrossConst L z₀ r_in a_ker (Vc 0) (Vc s) /
            ((a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
    intro s hs
    have h := hXc s
    beta_reduce at h
    rw [hclamp s hs] at h
    exact h
  refine ⟨Xc, fun s hs ↦ ?_⟩
  obtain ⟨hXs, hgs, hls⟩ := hpt s hs
  have hxbox : ∀ i, (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hXs _)
  refine ⟨hXs, hgs, fun m hm ↦ ?_, fun p hp ↦ ?_, fun ℓ hℓ η hη σ ↦ ?_, fun τ hτ hsτ ↦ ?_⟩
  · have hi := hicc 0 s (by rw [sub_zero]; exact hs)
    rw [sub_zero] at hi
    exact (hls m hm).trans
      (div_le_div_of_nonneg_right hi (mul_nonneg hκ.le (pow_nonneg hr0 m)))
  · exact movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp)
  · exact movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (Vc s ℓ)) (halign_all s hs ℓ hℓ η hη σ)
  · have hsa := abs_le.mp (le_refl |s|)
    have hsp : |s + τ| ≤ t := abs_le.mpr ⟨by linarith [hsa.1], by linarith [hsa.2]⟩
    have hsm : |s - τ| ≤ t := abs_le.mpr ⟨by linarith [hsa.1], by linarith [hsa.2]⟩
    have hτt : τ ≤ t := by linarith [abs_nonneg s]
    obtain ⟨hXp, hgp, -⟩ := hpt (s + τ) hsp
    obtain ⟨hXm, hgm, -⟩ := hpt (s - τ) hsm
    have eτp : |s + τ - s| = τ := by rw [add_sub_cancel_left, abs_of_pos hτ]
    have eτm : |s - τ - s| = τ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
    have hip := hicc s (s + τ) (by rw [eτp]; exact hτt)
    rw [eτp] at hip
    have him := hicc s (s - τ) (by rw [eτm]; exact hτt)
    rw [eτm] at him
    have hBt : 30 * a_ker * frobNorm X.1 * τ ≤ 30 * a_ker * frobNorm X.1 * t :=
      mul_le_mul_of_nonneg_left hτt h30
    obtain ⟨dp, dm, hmp, hmm, hlp, hlm, hsum, -, -⟩ := hmov hNf z₀ r_in n H W_bg W_out
      (Vc s) (Vc (s + τ)) (Vc (s - τ)) ha_pos ha_max hr'0 hr'sf hrs_pos hrplaq hral0
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hrad h6sf h6s
      hcap2 hcol2 hplaq_col (halign_all s hs) (halign_all _ hsp) (halign_all _ hsm)
      (fun ℓ hℓ ↦ (hc.1 (s + τ) ℓ (hne ℓ hℓ)).trans (hc.1 s ℓ (hne ℓ hℓ)).symm)
      (fun ℓ hℓ ↦ (hc.1 (s - τ) ℓ (hne ℓ hℓ)).trans (hc.1 s ℓ (hne ℓ hℓ)).symm)
      (Xc s) (Xc (s + τ)) (Xc (s - τ)) hXs hXp hXm hgs hgp hgm r hr hδ
      ((div_le_div_of_nonneg_right (hip.trans hBt) hκ.le).trans hr')
      ((div_le_div_of_nonneg_right (him.trans hBt) hκ.le).trans hr')
    have hden : ∀ m : ℕ, 0 ≤ (a_ker / (16 * 10 ^ 8) / 2 -
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m :=
      fun m ↦ mul_nonneg hκ.le (pow_nonneg hr0 m)
    refine ⟨dp, dm, hmp, hmm,
      fun m hm ↦ (hlp m hm).trans (div_le_div_of_nonneg_right hip (hden m)),
      fun m hm ↦ (hlm m hm).trans (div_le_div_of_nonneg_right him (hden m)),
      fun m hm ↦ (hsum m hm).trans (div_le_div_of_nonneg_right ?_ (hden m))⟩
    have hI0 : 0 ≤ innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s + τ)) +
        innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s - τ)) :=
      add_nonneg (innerCoarseCrossConst_nonneg L z₀ r_in a_ker _ _)
        (innerCoarseCrossConst_nonneg L z₀ r_in a_ker _ _)
    have hI : innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s + τ)) +
        innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s - τ)) ≤
        60 * a_ker * frobNorm X.1 * τ := by linarith
    have h60 : 0 ≤ 60 * a_ker * frobNorm X.1 * τ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) hE0) hτ.le
    have hHs := div_le_div_of_nonneg_right hI hκ.le
    have hτX : τ * frobNorm X.1 ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hτt hE0
      linarith
    have hA := (headSourceConst_mono L a_ker
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
      (Vc s) (Vc (s + τ)) (Vc (s - τ)) hHs).trans
      (headSourceConst_linkCurve_le L a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) hc s τ hτ hτX
        (div_nonneg h60 hκ.le))
    rw [abs_of_pos ha_pos] at hA
    have hhalf : (innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s + τ)) +
        innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s - τ))) /
          (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / 2 ≤
        30 * a_ker * frobNorm X.1 * τ /
          (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
      have h := div_le_div_of_nonneg_right hHs (by norm_num : (0 : ℝ) ≤ 2)
      exact h.trans (le_of_eq (by ring))
    have hsq := pow_le_pow_left₀
      (div_nonneg (div_nonneg hI0 hκ.le) (by norm_num : (0 : ℝ) ≤ 2)) hhalf 2
    have hrr : 0 ≤ r / (r - 1) := div_nonneg hr0 (by linarith)
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (classicalThirdConst_nonneg L a_ker))
      (by positivity : (0 : ℝ) ≤ r ^ 2 + 2)) hrr
    refine (add_le_add hA hB).trans (le_of_eq ?_)
    unfold linkCurveSecondConst
    ring

end

end Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
