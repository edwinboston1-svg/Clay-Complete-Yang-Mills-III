/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D

/-!
# The covariance of the top level of a pairing in supremum bounds

Namespace `Aperanton.CovarianceOfTheTopLevelOfAPairingInSupremumBounds4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

For SU(2) with its fundamental plaquette function `chi`: the covariance of the top level
`levelCov chi aSeq β Nc (n + 1) H F n` of a ladder of `n + 1` block steps (root 2589), its
form `levelCov_top_eq` (root 2592), and of root 1696 the retained weight, the covariance of
one step at a fixed retained field `sliceCov`, the identity `pair_difference`, the control
`retained_control` and the bound `wilson_covariance`.

## What it proves

1. `abs_average_le_average_abs`: under a controlled weight the absolute value of the mean of
   a function is at most the mean of its absolute value.
2. `levelCov_top_abs_le_sup`: THE TERM OF THE TOP LEVEL IN SUPREMUM BOUNDS. With the constants
   `δ`, `L`, `D`, `B` and the couplings of `wilson_covariance`: for a ladder whose top step
   has the sharpness `a β`, on boxes of at most `exp (ρ β)` sites, a centre `z`,
   `J + 1 ≤ exp (δ β)`, an inner radius `I`, a continuous `F` with `|F| ≤ X` that reads the
   tree gauge of the ball of the radius `I + 3` and a continuous `H` with `|H| ≤ Y` that reads
   no link of a set holding the links off the tree of the ball of the radius
   `I + reach D B (width L β J) J`:
   `|levelCov H F n| ≤ X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`.

## From which hypotheses

Statement 1: a weight with `Controlled` of root 1690. Statement 2: the hypotheses of
`wilson_covariance` (root 1696) and the sharpness `aSeq n = a β` of the top step; the fine
weight of the top level is Wilson's.

## The row in the library

Root 2592 holds the bound of the same term against the fine second moments,
`(1 / 2) ^ J (E F² + E H²) + 2 X Y exp (-(p β))`, from `wilson_relative`. Root 2511 takes a
bound of a pairing that is a number times a bound of the function of the outside: the bound
here is `Y` times `X (4 (1 / 2) ^ J + 2 exp (-(p β)))`, linear in the bound `Y` of `H`.

## The constants at the values the hypotheses force

No new constant. At `J` of the order of the radius over `(D + 6)(B + 3 J + 2)(L log (β (J +
1)) + 9)` the factor `(1 / 2) ^ J` is below every power of the radius; `p` is prescribed after
the volume rate `ρ`.

## The controls

At `J = 0` the bound is `X Y (4 + 2 exp (-(p β)))`, above `2 X Y`, the bound of a covariance
of two functions with `|F| ≤ X`, `|H| ≤ Y` (`abs_sliceCov` of root 1696).

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371) for SU(2): the term of the top
level of the pairing of the cell field with a function of the outside, in the format of the
hypothesis of root 2511.

## Domain of the theorems

SU(2) with the fundamental plaquette function; every coarsest box with nonzero sides, every
number `n + 1` of block steps, every sharpness sequence whose entry `n` is `a β`.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTheTopLevelOfAPairingInSupremumBounds4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
open Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D

open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
open Aperanton.SU2StapledNormalizer4D (chi)

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

/-- **(1) `abs_average_le_average_abs`.** Under a controlled weight the absolute value of the
    mean of a function is at most the mean of its absolute value. -/
theorem abs_average_le_average_abs {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    {W : (Link4D N → G₂) → ℝ} {r : ℝ} (hw : Controlled W r) (f : (Link4D N → G₂) → ℝ) :
    |LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average W f| ≤
      LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average W
        (fun V ↦ |f V|) := by
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [abs_div, abs_of_pos hw.mass_pos]
  refine div_le_div_of_nonneg_right ?_ hw.mass_nonneg
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change |W V * f V| = W V * |f V|
  rw [abs_mul, abs_of_pos (hw.pos V)]

/-- **(2) `levelCov_top_abs_le_sup`.** THE TERM OF THE TOP LEVEL IN SUPREMUM BOUNDS: under the
    hypotheses of `wilson_covariance` (root 1696), for a ladder whose top step has the
    sharpness `a β`, an `F` with `|F| ≤ X` that reads the tree gauge of the inner ball and an
    `H` with `|H| ≤ Y` that reads no link of a set holding the links off the tree of the outer
    ball: `|levelCov H F n| ≤ X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem levelCov_top_abs_le_sup {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n : ℕ) (aSeq : ℕ → ℝ), aSeq n = a * β →
      ∀ (m : Fin 4 → ℕ), (∀ μ, scaleBox4D n Nc μ = 2 * m μ) →
        (∀ μ, β ≤ scaleBox4D (n + 1) Nc μ) →
      (Fintype.card (Site4D (scaleBox4D n Nc)) : ℝ) ≤ Real.exp (ρ * β) →
      ∀ (z : Site4D (scaleBox4D n Nc)) (J : ℕ), (J : ℝ) + 1 ≤ Real.exp (δ * β) →
      ∀ I : ℕ, (I : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2 →
      ∀ (S : Link4D (scaleBox4D (n + 1) Nc) → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet
            (fun _ ↦ rfl : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ)
            (concentricBlockBall4D z
              (I + SeparatedWilsonInsertionsAcrossSelectedAnnuli4D.reach D B
                (SeparatedWilsonInsertionsAcrossSelectedAnnuli4D.width L β J) J)) e → S e) →
      ∀ {F H : (Link4D (scaleBox4D (n + 1) Nc) → G₂) → ℝ} {X Y : ℝ},
        Continuous F → Continuous H → (∀ U, |F U| ≤ X) → (∀ U, |H U| ≤ Y) →
        ReadsTreeGaugeOn
          (fun _ ↦ rfl : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ)
          (concentricBlockBall4D z (I + 3)) F →
        (∀ U (u : Subtype S → G₂), H (patchLinks S u U) = H U) →
        |levelCov chi aSeq β Nc (n + 1) H F n| ≤
          X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β))) := by
  obtain ⟨δ, L, D, hδ, hL, hD, Hw⟩ := wilson_covariance ha ha'
  refine ⟨δ, L, D, hδ, hL, hD, fun ρ p ↦ ?_⟩
  obtain ⟨B, hB⟩ := Hw ρ p
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_ge_atTop 0] with β hβ hβ₀
  intro Nc _ n aSeq haS m hm hN hv z J hJ I hI S _ hS F H X Y hF hH hX hY hi ho
  have h := hβ (Nc := scaleBox4D n Nc) (Nf := scaleBox4D (n + 1) Nc) (fun _ ↦ rfl) m hm hN hv
    z J hJ I hI S (fun _ ↦ True) hS (fun _ _ ↦ trivial) hF.measurable hH.measurable hX hY
    hi ho 1
  have hw : Controlled (retainedWeight (M := scaleBox4D n Nc) a β (scaleBox4D (n + 1) Nc))
      (pickupRate a * β) :=
    retained_control ha
      (fun _ ↦ rfl : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ) m hm hβ₀ hN
  have e1 : (fun U : Link4D (scaleBox4D (n + 1) Nc) → G₂ ↦ H U * F U) =
      fun U ↦ F U * H U := funext fun U ↦ mul_comm _ _
  have e2 : pairMean (scaleBox4D n Nc) a β H F = pairMean (scaleBox4D n Nc) a β F H := by
    unfold pairMean
    exact congrArg
      (LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
        (retainedWeight (M := scaleBox4D n Nc) a β (scaleBox4D (n + 1) Nc)))
      (funext fun V ↦ mul_comm _ _)
  rw [levelCov_top_eq aSeq n haS hH hF, e1, e2, pair_difference hw hF hH]
  exact (abs_average_le_average_abs hw _).trans h

end

end Aperanton.CovarianceOfTheTopLevelOfAPairingInSupremumBounds4D
