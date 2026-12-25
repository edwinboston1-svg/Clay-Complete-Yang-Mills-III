/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
import Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D

/-!
# The covariance of the top level of a pairing across selected annuli

Namespace `Aperanton.CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

For SU(2) with its fundamental plaquette function `chi`: the covariance of a level `levelCov`,
the mean of a level `levelMean`, the mean of one block step `levelStep` and the blocks
`towerBlock` of the module `PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D`, at the
level below the finest of a ladder of `n + 1` block steps; the weight of a level
`towerLevelWeight` (root 845); and the letters of root 1696: the retained weight
`retainedWeight`, the mean in the fine field at a fixed retained field `pickup`, the pair mean
`pairMean`, and the bound `wilson_relative` of Wilson's covariance across selected annuli.

## What it proves

1. `towerLevelWeight_below_top_eq_retainedWeight`: when the sharpness of the top step is
   `a β`, the weight of the level `n` of a ladder of `n + 1` steps is the retained weight of
   root 1696. `levelStep_top_eq_pickup`: the mean of one block step at the top is `pickup`.
2. `levelCov_top_eq`: THE COVARIANCE OF THE TOP LEVEL. For continuous `H`, `F` of the finest
   field: `levelCov H F n` is Wilson's mean of `H F` less `pairMean H F`.
3. `levelCov_top_le_of_selected_annuli`: THE TERM OF THE TOP LEVEL ACROSS `J` SELECTED ANNULI.
   With the constants `δ`, `L`, `D`, `B` and the couplings of `wilson_relative`: for a ladder
   whose top step has the sharpness `a β`, on boxes of at most `exp (ρ β)` sites, a centre
   `z`, `2 J + 1 ≤ exp (δ β)`, an inner radius `I`, a continuous `F` that reads the tree gauge
   of the ball of the radius `I + 3` with `|F| ≤ X` and a continuous `H` with `|H| ≤ Y` that
   reads no link of a set holding the links off the tree of the ball of the radius
   `I + reach D B (width L β (2 J)) (2 J)`:
   `|levelCov H F n| ≤ (1 / 2) ^ J (E F² + E H²) + 2 X Y exp (-(p β))`.

## From which hypotheses

Statement 1 takes the sharpness `aSeq n = a β`; statement 2 takes it and the continuity of
`H`, `F`. Statement 3 takes the hypotheses of `wilson_relative` (root 1696): `0 < a`,
`a ≤ 1 / (10 ^ 17 d²)`, the coupling beyond a threshold, the even sides, the volume, the
window of `J` and `I`, the supports of `F` and `H`. No hypothesis on a weight of a level
enters: at the top level the fine weight is Wilson's.

## The row in the library

Root 1696 holds `pair_difference` (Wilson's mean of a product less the pair mean is the mean
under the retained weight of the covariance of one step) and `wilson_relative`. The module of
the split holds `ymExpect4D_mul_sub_eq_sum_levelCov`: a pairing is a term of the level `0`
plus the sum over the levels `j < r` of `levelCov`. Here the term `j = r - 1` of that sum is
read as the quantity of root 1696 and takes its bound. The terms `j < r - 1` are covariances
of one block step at the fine weight `towerLevelWeight r (j + 1)`, a weight other than
Wilson's.

## The constants at the values the hypotheses force

No new constant: `δ`, `L`, `D`, `B` are those of `wilson_relative`; the rate `p` is prescribed
after the volume rate `ρ`. With `β` of the order of the logarithm of the inverse spacing and
`p` large, `exp (-(p β))` is below every fixed power of the spacing.

## The controls

At `H = 1` (it reads no link) the statement 2 gives `levelCov 1 F n = 0`: Wilson's mean of
`F` less the mean of its pickup (`average_pickup`). The bound of statement 3 at `J = 0` is
`E F² + E H² + 2 X Y exp (-(p β))`, above `|E (H F) - pairMean|` by Cauchy-Schwarz.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371) for SU(2): the term of the top
level of the pairing of the cell field with a function of the outside (root 2511 and the
split).

## Domain of the theorems

SU(2) with the fundamental plaquette function; every coarsest box with nonzero sides, every
number `n + 1` of block steps, every sharpness sequence whose entry `n` is `a β`.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D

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

open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
open Aperanton.SU2StapledNormalizer4D (chi)

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

/-! ## Section 1. The top step in the letters of root 1696 -/

/-- **(1) `towerLevelWeight_below_top_eq_retainedWeight`.** When the sharpness of the top step
    is `a β`, the weight of the level `n` of a ladder of `n + 1` steps is the retained weight
    of root 1696. -/
theorem towerLevelWeight_below_top_eq_retainedWeight {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a β : ℝ} (aSeq : ℕ → ℝ) (n : ℕ) (ha : aSeq n = a * β) :
    towerLevelWeight G₂ chi aSeq β Nc (n + 1) n =
      retainedWeight (M := scaleBox4D n Nc) a β (scaleBox4D (n + 1) Nc) := by
  rw [towerLevelWeight_step G₂ chi aSeq β Nc (Nat.lt_succ_self n),
    towerLevelWeight_top G₂ chi aSeq β Nc (n + 1), ha]
  rfl

/-- **(1) `levelStep_top_eq_pickup`.** The mean of one block step at the top of the ladder is
    the mean in the fine field at a fixed retained field of root 1696. -/
theorem levelStep_top_eq_pickup {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ}
    (aSeq : ℕ → ℝ) (n : ℕ) (ha : aSeq n = a * β)
    (P : (Link4D (scaleBox4D (n + 1) Nc) → G₂) → ℝ) (X : Link4D (scaleBox4D n Nc) → G₂) :
    levelStep chi aSeq β Nc (n + 1) n P X = pickup a β P X := by
  rw [pickup_eq]
  unfold levelStep weightCondFluctExpect retainedWeight
  rw [towerLevelWeight_top G₂ chi aSeq β Nc (n + 1), ha]

/-! ## Section 2. The covariance of the top level -/

/-- **(2) `levelCov_top_eq`.** THE COVARIANCE OF THE TOP LEVEL: for continuous `H`, `F` of the
    finest field, `levelCov H F n` is Wilson's mean of `H F` less the pair mean of `H`, `F`. -/
theorem levelCov_top_eq {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ}
    (aSeq : ℕ → ℝ) (n : ℕ) (ha : aSeq n = a * β)
    {H F : (Link4D (scaleBox4D (n + 1) Nc) → G₂) → ℝ} (hH : Continuous H)
    (hF : Continuous F) :
    levelCov chi aSeq β Nc (n + 1) H F n =
      ymExpect4D G₂ chi β (scaleBox4D (n + 1) Nc) (fun U ↦ H U * F U) -
        pairMean (scaleBox4D n Nc) a β H F := by
  have hχ : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hconj : ∀ h u : G₂, chi (h * u * h⁻¹) = chi u :=
    (Aperanton.UVSignedPerm384AndLayer2ASynthesis4D.charPlaq_conj_and_inv su2FundRep).1
  have hlt : n < n + 1 := Nat.lt_succ_self n
  have eHt := towerBlock_top chi aSeq β Nc (n + 1) H
  have eFt := towerBlock_top chi aSeq β Nc (n + 1) F
  have eH : ∀ X : Link4D (scaleBox4D n Nc) → G₂,
      towerBlock chi aSeq β Nc (n + 1) H n X = levelStep chi aSeq β Nc (n + 1) n H X :=
    fun X ↦ by
      rw [towerBlock_step chi aSeq β Nc hlt H, eHt]
  have eF : ∀ X : Link4D (scaleBox4D n Nc) → G₂,
      towerBlock chi aSeq β Nc (n + 1) F n X = levelStep chi aSeq β Nc (n + 1) n F X :=
    fun X ↦ by
      rw [towerBlock_step chi aSeq β Nc hlt F, eFt]
  have hpt : ∀ X : Link4D (scaleBox4D n Nc) → G₂,
      levelStep chi aSeq β Nc (n + 1) n
          (fun U ↦ (towerBlock chi aSeq β Nc (n + 1) H (n + 1) U -
              towerBlock chi aSeq β Nc (n + 1) H n X) *
            (towerBlock chi aSeq β Nc (n + 1) F (n + 1) U -
              towerBlock chi aSeq β Nc (n + 1) F n X)) X =
        levelStep chi aSeq β Nc (n + 1) n (fun U ↦ H U * F U) X -
          pickup a β H X * pickup a β F X := fun X ↦ by
    have h := levelStep_mul_sub hχ hconj aSeq β Nc (n + 1) n hH hF 0 X
    simp only [sub_zero] at h
    rw [eHt, eFt, eH X, eF X, ← levelStep_top_eq_pickup aSeq n ha H X,
      ← levelStep_top_eq_pickup aSeq n ha F X]
    linarith [h]
  have hHFn : Continuous (fun X : Link4D (scaleBox4D n Nc) → G₂ ↦
      levelStep chi aSeq β Nc (n + 1) n (fun U ↦ H U * F U) X) :=
    continuous_levelStep hχ hconj aSeq β Nc (n + 1) n (hH.mul hF)
  have hpp : Continuous (fun X : Link4D (scaleBox4D n Nc) → G₂ ↦
      pickup a β H X * pickup a β F X) :=
    (pickup_continuous a β hH).mul (pickup_continuous a β hF)
  unfold levelCov
  rw [funext hpt, levelMean_sub hχ hconj aSeq β Nc (n + 1) n hHFn hpp,
    ← levelMean_succ hχ hconj aSeq β Nc hlt (P := fun U ↦ H U * F U) (hH.mul hF),
    levelMean_top]
  unfold levelMean pairMean LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
    LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.mass
  rw [towerLevelWeight_below_top_eq_retainedWeight aSeq n ha]

/-! ## Section 3. The term of the top level across selected annuli -/

/-- **(3) `levelCov_top_le_of_selected_annuli`.** THE TERM OF THE TOP LEVEL ACROSS `J` SELECTED
    ANNULI: under the hypotheses of `wilson_relative` (root 1696), for a ladder whose top step
    has the sharpness `a β`, an `F` that reads the tree gauge of the inner ball and an `H`
    that reads no link of a set holding the links off the tree of the outer ball:
    `|levelCov H F n| ≤ (1 / 2) ^ J (E F² + E H²) + 2 X Y exp (-(p β))`. -/
theorem levelCov_top_le_of_selected_annuli {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n : ℕ) (aSeq : ℕ → ℝ), aSeq n = a * β →
      ∀ (m : Fin 4 → ℕ), (∀ μ, scaleBox4D n Nc μ = 2 * m μ) →
        (∀ μ, β ≤ scaleBox4D (n + 1) Nc μ) →
      (Fintype.card (Site4D (scaleBox4D n Nc)) : ℝ) ≤ Real.exp (ρ * β) →
      ∀ (z : Site4D (scaleBox4D n Nc)) (J : ℕ), (↑(2 * J : ℕ) : ℝ) + 1 ≤ Real.exp (δ * β) →
      ∀ I : ℕ, (I : ℝ) ≤ (β * ((2 * J : ℕ) + 1 : ℝ)) ^ 2 →
      ∀ (S : Link4D (scaleBox4D (n + 1) Nc) → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet
            (fun _ ↦ rfl : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ)
            (concentricBlockBall4D z
              (I + SeparatedWilsonInsertionsAcrossSelectedAnnuli4D.reach D B
                (SeparatedWilsonInsertionsAcrossSelectedAnnuli4D.width L β (2 * J))
                (2 * J))) e → S e) →
      ∀ {F H : (Link4D (scaleBox4D (n + 1) Nc) → G₂) → ℝ} {X Y : ℝ},
        Continuous F → Continuous H → (∀ U, |F U| ≤ X) → (∀ U, |H U| ≤ Y) →
        ReadsTreeGaugeOn
          (fun _ ↦ rfl : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ)
          (concentricBlockBall4D z (I + 3)) F →
        (∀ U (u : Subtype S → G₂), H (patchLinks S u U) = H U) →
        |levelCov chi aSeq β Nc (n + 1) H F n| ≤
          (1 / 2 : ℝ) ^ J *
              (ymExpect4D G₂ chi β (scaleBox4D (n + 1) Nc) (fun U ↦ F U ^ 2) +
                ymExpect4D G₂ chi β (scaleBox4D (n + 1) Nc) (fun U ↦ H U ^ 2)) +
            2 * X * Y * Real.exp (-(p * β)) := by
  obtain ⟨δ, L, D, hδ, hL, hD, Hw⟩ := wilson_relative ha ha'
  refine ⟨δ, L, D, hδ, hL, hD, fun ρ p ↦ ?_⟩
  obtain ⟨B, hB⟩ := Hw ρ p
  refine ⟨B, ?_⟩
  filter_upwards [hB] with β hβ
  intro Nc _ n aSeq haS m hm hN hv z J hJ I hI S _ hS F H X Y hF hH hX hY hi ho
  have h := hβ (Nc := scaleBox4D n Nc) (Nf := scaleBox4D (n + 1) Nc) (fun _ ↦ rfl) m hm hN hv
    z J hJ I hI S hS hF hH hX hY hi ho
  have e1 : (fun U : Link4D (scaleBox4D (n + 1) Nc) → G₂ ↦ H U * F U) =
      fun U ↦ F U * H U := funext fun U ↦ mul_comm _ _
  have e2 : pairMean (scaleBox4D n Nc) a β H F = pairMean (scaleBox4D n Nc) a β F H := by
    unfold pairMean
    exact congrArg
      (LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
        (retainedWeight (M := scaleBox4D n Nc) a β (scaleBox4D (n + 1) Nc)))
      (funext fun V ↦ mul_comm _ _)
  rw [levelCov_top_eq aSeq n haS hH hF, e1, e2]
  exact h

end

end Aperanton.CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D
