/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
import Aperanton.CovarianceOfTheTopLevelOfAPairingInSupremumBounds4D
import Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
import Aperanton.AnnulusMomentsInFixedOrdersWithTheTopRungOfTheLadderFromItsSmoothScreens4D

/-!
# The term of the top level of the three numbers of a rung of SU(2) across selected annuli

Namespace
`Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungOfSU2AcrossSelectedAnnuli4D`.

## What it binds

The covariance of a level `levelCov` (root 2589) with its bilinearity (root 2612); the bound of
the covariance of the top level of an inside and an outside function for SU(2),
`levelCov_top_abs_le_sup` (root 2596, from `wilson_covariance` of root 1696); the three numbers
of the excess at a rung as a term of a lower level plus the covariances of the levels,
`rungLevelCov`, `onLadder` (root 2597); the smeared fields of a rung as sums over the cells,
`rungSmeared_refl`, `rungStress_refl` (root 2519); the cell fields `faithfulRescaledCubeField`
and `plaqStressTensorField` with their locality and gauge invariance; the functions that read
the tree gauge of a region `ReadsTreeGaugeOn` with `readsTreeGaugeOn_of_gaugeInv_of_local`
(root 2407) and `readsTreeGaugeOn_comp_castCfg` (root 2468).

## What it proves

1. THE DECAY OF THE TOP LEVEL AS ONE STATEMENT (`topReach`, `TopDecayAt`, `exists_topDecayAt`,
   `eventually_topDecayAt_along`). `TopDecayAt a δ L D ρ p B β` is the statement of root 2596 at
   the coupling `β`; for `0 < a ≤ 1 / (10 ^ 17 d²)` there are `δ`, `L`, `D` and, for every `ρ`,
   `p`, a `B` with `TopDecayAt` at every large `β`, hence at every large rung of every
   schedule of couplings that tends to infinity.
2. WEIGHTED SUMS (`levelCov_top_weighted_sums_abs_le`). Under `TopDecayAt`, for a ladder whose
   top step has the sharpness `a β`: if every `ψ k` (continuous, `|ψ k| ≤ X`) reads the tree
   gauge of the ball of the radius `I + 3` round a block `z k` and every `φ i` (continuous,
   `|φ i| ≤ Y`) reads no link off the tree of the balls of the radius `I + topReach` round
   every `z k`, then `|levelCov (∑ c i φ i) (∑ d k ψ k) n|` is at most
   `(∑ |c i|) (∑ |d k|) X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`.
3. NEAR SITES (`torusCoordDist_add_intCast_le_one`, `siteInfDist_le_one_of_siteNear`). Two
   sites that are near at the radius one are at the distance at most one.
4. FUNCTIONS THAT READ THE LINKS NEAR A SITE (`ReadsNearSite`,
   `readsTreeGaugeOn_of_readsNearSite`, `patch_eq_of_readsNearSite_of_far`,
   `patch_comp_castCfg`). On a lattice of doubled sides a gauge-invariant function that reads
   the links near a site reads the tree gauge of the ball of the radius three round the block
   of the site; a function that reads the links near a site reads no link off the tree of a
   ball of blocks whose centre is farther than the radius plus one from the block of the site;
   both pass through the transport of the fields along an equality of boxes.
5. SUMS OVER THE CELLS (`sum_univ_eq_sum_filter_ne_zero_mul`,
   `sum_univ_abs_eq_sum_filter_ne_zero`, `smeared_comp_eq_filter_sum`,
   `smeared_mul_smeared_comp_eq_product_sum`, `sum_abs_mul_sum_abs_eq_product_sum`). A smeared
   field is the sum over the cells with a nonzero cell integral; the product of two smeared
   fields is the sum over the pairs of such cells.
6. SMEARED FIELDS (`levelCov_top_smeared_abs_le`, `levelCov_top_smeared_mul_smeared_abs_le`).
   Under `TopDecayAt`, for a ladder whose finest lattice is `cube4 M'`, site fields that are
   continuous, bounded and read the links near their sites (the second one gauge-invariant),
   and test functions whose cells with nonzero cell integrals are at the distance at least
   `2 topReach + 4` from each other: the covariance of the top level of two smeared fields is
   at most `(∑ |c_f|) (∑ |c_g|) X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`, and that of a product
   of two smeared fields with a third at most the same with the three sums and `X Y Y'`.
7. THE CELL FIELDS (`rescaledCube_readsNearSite`, `rescaledCube_gaugeInv`,
   `abs_rescaledCube_le`, `scaledStress_readsNearSite`, `scaledStress_gaugeInv`,
   `abs_scaledStress_le`). The rescaled cube field of a cell and the scaled component `T₀₀` of
   the stress field of a cell read the links near the cell and are gauge-invariant; they are
   at most `2 |Z|` and `6 |Z|`.
8. THE THREE NUMBERS OF A RUNG OF SU(2) (`rungPairing_topTerm_abs_le`,
   `rungStressPairing_topTerm_abs_le`, `rungStressThird_topTerm_abs_le`). For a level
   `s₁ < m`, under `TopDecayAt` at the coupling `β = β_sc m` of the rung, a top step of the
   sharpness `a β`, a side at least `β`, at most `exp (ρ β)` sites of the level below the
   rung, `J + 1 ≤ exp (δ β)`, and symbols whose cells with nonzero cell integrals (those of
   the reflected symbols against those of the second, respectively of the third symbol) are
   at the distance at least `2 topReach + 4`: the term `j = m - s₁ - 1` of the sum of root
   2597 is at most `E = 4 (1 / 2) ^ J + 2 exp (-(p β))` times
   `(∑ |c_x (θσ)|) (∑ |c_y τ|) (2 |Z|)²` for the pairing of two symbols,
   `(∑ |c_x (θσ)|) (∑ |c_x τ|) (6 |Z|)²` for the pairing of the stress field, and
   `(∑ |c₀ (θσ)|) (∑ |c₁ (θσ)|) (∑ |c₂ τ|) (6 |Z|) (2 |Z|)²` for the third cumulant, with `Z`
   the scale of the rung.

## The row

Root 2597 writes each of the three numbers of the excess at a rung as the term of a lower
level plus the covariances `rungLevelCov … j` of the levels `j < m - s₁`. Root 2596 bounds the
covariance of the top level of ONE function that reads the tree gauge of a ball and ONE
function that reads no link near the ball. The smeared fields of the three numbers are sums
over the cells of the rung of local gauge-invariant fields (root 2519). Root 2612 (the
bilinearity of the covariance of a level) carries the bound of root 2596 to those sums, cell
by cell: statement 8 is the term `j = m - s₁ - 1`, the level at which the fine weight is
Wilson's. The terms `j < m - s₁ - 1` are covariances of one block step at the weight
`towerLevelWeight` of a level below the top; the proof of statement 2 reads `TopDecayAt` only
through the bound of one pair of functions.

## The constants at the values the hypotheses force

`Z = canonicalCubeScale c_R a m = c_R⁻¹ a⁻⁴` with `a` the spacing of the rung, and the sums of
the absolute values of the cell integrals are at most the `L¹` norms of the symbols. Along a
two-loop schedule `log (1 / a) / β` tends to `6 π² / 11`, so `Z² ≤ exp (44 β)` at the large
rungs; `p` is prescribed after the volume rate `ρ`, and `J` may be taken of the order of `β`
(`J + 1 ≤ exp (δ β)`), with `topReach` of the order `(D + 6) (B + 3 J + 2) (L log (β (J + 1))
+ 9)` blocks: at `p = 60` and `J ≥ 90 β` the bound of the pairing is below `exp (-15 β)` times
the two `L¹` norms. The supports of the reflected first symbol and of the second are at the
distance at least `2 t₀ / a` cells when the symbols stand at times at least `t₀`, which is
above `2 topReach + 4` at the large rungs.

## The controls

At `J = 0` the bound of statement 2 is `(∑ |c|) (∑ |d|) X Y (4 + 2 exp (-(p β)))`, above the
bound `2 X Y (∑ |c|) (∑ |d|)` of a covariance of two bounded sums. For symbols with one cell
each statement 8 is the bound of root 2596 for the two cell fields.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489), on the route of the laws of a
level: each of its three numbers at a rung is the term of a lower level plus the covariances
of the levels (root 2597), and the covariance of the top level is bounded here.

## The names it supplies

`topReach`; `TopDecayAt`; `exists_topDecayAt`; `eventually_topDecayAt_along`;
`levelCov_top_weighted_sums_abs_le`; `torusCoordDist_add_intCast_le_one`;
`siteInfDist_le_one_of_siteNear`; `ReadsNearSite`; `readsTreeGaugeOn_of_readsNearSite`;
`patch_eq_of_readsNearSite_of_far`; `patch_comp_castCfg`;
`sum_univ_eq_sum_filter_ne_zero_mul`; `sum_univ_abs_eq_sum_filter_ne_zero`;
`smeared_comp_eq_filter_sum`; `smeared_mul_smeared_comp_eq_product_sum`;
`sum_abs_mul_sum_abs_eq_product_sum`; `levelCov_top_smeared_abs_le`;
`levelCov_top_smeared_mul_smeared_abs_le`; `rescaledCube_readsNearSite`;
`rescaledCube_gaugeInv`; `abs_rescaledCube_le`; `scaledStress_readsNearSite`;
`scaledStress_gaugeInv`; `abs_scaledStress_le`; `rungPairing_topTerm_abs_le`;
`rungStressPairing_topTerm_abs_le`; `rungStressThird_topTerm_abs_le`.

## The domain of the statements

Statements 1, 2, 6 and 8: SU(2) with its fundamental plaquette function, every coarsest box
with nonzero sides, every number of block steps. Statements 3, 4, 5 and 7: every lattice;
statement 7 and the first theorem of statement 4 for every compact second countable Hausdorff
group with a faithful carrier.
-/

set_option autoImplicit false

namespace Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungOfSU2AcrossSelectedAnnuli4D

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
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField
  continuous_plaqStressTensorField)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStress rungStressPairing rungStressThird)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVOctaveScales4D (uvCoarseSide)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (clause_box_eq)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  (castCfg continuous_castCfg ymExpect4D_castCfg)
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.CovarianceOfTheTopLevelOfAPairingAcrossSelectedAnnuli4D
open Aperanton.CovarianceOfTheTopLevelOfAPairingInSupremumBounds4D
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
open Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D
  (rungSmeared_refl rungStress_refl)
open Aperanton.AnnulusMomentsInFixedOrdersWithTheTopRungOfTheLadderFromItsSmoothScreens4D
  (readsTreeGaugeOn_comp_castCfg)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (readsTreeGaugeOn_of_gaugeInv_of_local siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (abs_plaqDual_and_plaqStress_le_plaqCubeDeficit)
open Aperanton.LayerReflInstances4D (plaqCubeCellField_gauge_inv_of_conj)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqStressTensorField_local plaqStressTensorField_gaugeTransform)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.WilsonTimeSymmetries4D (abs_ymExpect4D_le)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (scaleBox_cube)

/-! ## Section 1. The decay of the covariance of the top level as one statement -/

/-- **(1) `topReach`.** The radius, in blocks, of the `J` selected annuli of root 1696 at the
    constants `D`, `B`, `L` and the coupling `β`. -/
def topReach (D B : ℕ) (L β : ℝ) (J : ℕ) : ℕ :=
  SeparatedWilsonInsertionsAcrossSelectedAnnuli4D.reach D B
    (SeparatedWilsonInsertionsAcrossSelectedAnnuli4D.width L β J) J

/-- **(1) `TopDecayAt`.** THE DECAY OF THE COVARIANCE OF THE TOP LEVEL at the constants `δ`, `L`,
    `D`, `B`, the rates `ρ`, `p` and the coupling `β`: for every ladder whose top step has the
    sharpness `a β`, a continuous `F` with `|F| ≤ X` that reads the tree gauge of a ball of
    blocks and a continuous `H` with `|H| ≤ Y` that reads no link off the tree of the ball
    wider by `reach D B (width L β J) J`:
    `|levelCov H F n| ≤ X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`. Root 2596 proves it for every
    large `β` (`exists_topDecayAt`). -/
def TopDecayAt (a δ L : ℝ) (D : ℕ) (ρ p : ℝ) (B : ℕ) (β : ℝ) : Prop :=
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
        X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))

/-- **(1) `exists_topDecayAt`.** THE DECAY HOLDS AT EVERY LARGE COUPLING (root 2596): for a
    sharpness factor `0 < a ≤ 1 / (10 ^ 17 d²)` there are `δ`, `L`, `D` and, for every volume
    rate `ρ` and every rate `p`, a `B` with `TopDecayAt a δ L D ρ p B β` for every large
    `β`. -/
theorem exists_topDecayAt {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop, TopDecayAt a δ L D ρ p B β := by
  obtain ⟨δ, L, D, hδ, hL, hD, Hw⟩ := levelCov_top_abs_le_sup ha ha'
  refine ⟨δ, L, D, hδ, hL, hD, fun ρ p ↦ ?_⟩
  obtain ⟨B, hB⟩ := Hw ρ p
  exact ⟨B, hB.mono fun β hβ ↦ hβ⟩

/-- **(1) `eventually_topDecayAt_along`.** Along every schedule of couplings that tends to
    infinity the decay holds at every large rung, with constants free of the schedule. -/
theorem eventually_topDecayAt_along {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ β_sc : ℕ → ℝ, Tendsto β_sc atTop atTop →
        ∀ᶠ m : ℕ in atTop, TopDecayAt a δ L D ρ p B (β_sc m) := by
  obtain ⟨δ, L, D, hδ, hL, hD, Hw⟩ := exists_topDecayAt ha ha'
  refine ⟨δ, L, D, hδ, hL, hD, fun ρ p ↦ ?_⟩
  obtain ⟨B, hB⟩ := Hw ρ p
  exact ⟨B, fun β_sc hβ ↦ hβ.eventually hB⟩

/-! ## Section 2. The covariance of the top level of two weighted sums -/

/-- **(2) `levelCov_top_weighted_sums_abs_le`.** THE COVARIANCE OF THE TOP LEVEL OF TWO WEIGHTED
    SUMS: under `TopDecayAt`, for a ladder of `r = n + 1` block steps whose top step has the
    sharpness `a β`, continuous `ψ k` with `|ψ k| ≤ X` that read the tree gauge of the balls of
    the radius `I + 3` round blocks `z k`, and continuous `φ i` with `|φ i| ≤ Y` that read no
    link off the tree of the balls of the radius `I + topReach` round every `z k`:
    `|levelCov (∑ c i φ i) (∑ d k ψ k) n|` is at most
    `(∑ |c i|) (∑ |d k|) X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem levelCov_top_weighted_sums_abs_le {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ} {β : ℝ}
    (hT : TopDecayAt a δ L D ρ p B β)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {n r : ℕ} (hr : r = n + 1) {aSeq : ℕ → ℝ}
    (haS : aSeq n = a * β) (m : Fin 4 → ℕ) (hm : ∀ μ, scaleBox4D n Nc μ = 2 * m μ)
    (hN : ∀ μ, β ≤ scaleBox4D r Nc μ)
    (hv : (Fintype.card (Site4D (scaleBox4D n Nc)) : ℝ) ≤ Real.exp (ρ * β))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β))
    {I : ℕ} (hI : (I : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2)
    (hNf : ∀ μ : Fin 4, scaleBox4D r Nc μ = 2 * scaleBox4D n Nc μ)
    {ι κ : Type} (s : Finset ι) (t : Finset κ) (c : ι → ℝ) (d : κ → ℝ)
    {φ : ι → (Link4D (scaleBox4D r Nc) → G₂) → ℝ}
    {ψ : κ → (Link4D (scaleBox4D r Nc) → G₂) → ℝ}
    (z : κ → Site4D (scaleBox4D n Nc)) {X Y : ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ k, Continuous (ψ k))
    (hY : ∀ i U, |φ i U| ≤ Y) (hX : ∀ k U, |ψ k U| ≤ X)
    (hin : ∀ k ∈ t, ReadsTreeGaugeOn hNf (concentricBlockBall4D (z k) (I + 3)) (ψ k))
    (hout : ∀ i ∈ s, ∀ k ∈ t, ∀ (U : Link4D (scaleBox4D r Nc) → G₂)
      (u : Subtype (regNonTreeLinkSet hNf
        (concentricBlockBall4D (z k) (I + topReach D B L β J))) → G₂),
      φ i (patchLinks (regNonTreeLinkSet hNf
        (concentricBlockBall4D (z k) (I + topReach D B L β J))) u U) = φ i U) :
    |levelCov chi aSeq β Nc r (fun U ↦ ∑ i ∈ s, c i * φ i U)
        (fun U ↦ ∑ k ∈ t, d k * ψ k U) n| ≤
      (∑ i ∈ s, |c i|) * (∑ k ∈ t, |d k|) *
        (X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))) := by
  subst hr
  have hχ : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hconj : ∀ h u : G₂, chi (h * u * h⁻¹) = chi u :=
    (Aperanton.UVSignedPerm384AndLayer2ASynthesis4D.charPlaq_conj_and_inv su2FundRep).1
  have hlt : n < n + 1 := Nat.lt_succ_self n
  have hF : Continuous (fun U : Link4D (scaleBox4D (n + 1) Nc) → G₂ ↦
      ∑ k ∈ t, d k * ψ k U) :=
    continuous_finsetSum t fun k _ ↦ continuous_const.mul (hψ k)
  have hpair : ∀ i ∈ s, ∀ k ∈ t,
      |levelCov chi aSeq β Nc (n + 1) (φ i) (ψ k) n| ≤
        X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β))) := fun i hi k hk ↦
    hT Nc n aSeq haS m hm hN hv (z k) J hJ I hI
      (regNonTreeLinkSet hNf (concentricBlockBall4D (z k) (I + topReach D B L β J)))
      (fun e he ↦ he) (hψ k) (hφ i) (hX k) (hY i) (hin k hk) (hout i hi k hk)
  rw [levelCov_weighted_sum_left hχ hconj aSeq β Nc hlt s c hφ hF]
  have h2 : ∀ i ∈ s,
      c i * levelCov chi aSeq β Nc (n + 1) (φ i) (fun U ↦ ∑ k ∈ t, d k * ψ k U) n =
        c i * ∑ k ∈ t, d k * levelCov chi aSeq β Nc (n + 1) (φ i) (ψ k) n := fun i _ ↦ by
    rw [levelCov_weighted_sum_right hχ hconj aSeq β Nc hlt t d (hφ i) hψ]
  rw [Finset.sum_congr rfl h2]
  calc |∑ i ∈ s, c i * ∑ k ∈ t, d k * levelCov chi aSeq β Nc (n + 1) (φ i) (ψ k) n|
      ≤ ∑ i ∈ s, |c i * ∑ k ∈ t, d k * levelCov chi aSeq β Nc (n + 1) (φ i) (ψ k) n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |c i| * ((∑ k ∈ t, |d k|) *
          (X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β))))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ k ∈ t, d k * levelCov chi aSeq β Nc (n + 1) (φ i) (ψ k) n|
            ≤ ∑ k ∈ t, |d k * levelCov chi aSeq β Nc (n + 1) (φ i) (ψ k) n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ t, |d k| *
                (X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hpair i hi k hk) (abs_nonneg _)
          _ = (∑ k ∈ t, |d k|) *
                (X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))) :=
              (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ s, |c i|) * (∑ k ∈ t, |d k|) *
          (X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))) := by
        rw [← Finset.sum_mul]
        ring

/-! ## Section 3. The distance of two near sites -/

/-- **(3) `torusCoordDist_add_intCast_le_one`.** On a circle of any size the distance of a point
    and its shift by an integer of absolute value at most one is at most one. -/
theorem torusCoordDist_add_intCast_le_one (M : ℕ) (u : ZMod M) {k : ℤ} (hk : |k| ≤ 1) :
    torusCoordDist M u (u + (k : ZMod M)) ≤ 1 := by
  have h1 : (1 : ZMod M).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le 1 M
  obtain ⟨hlo, hhi⟩ := abs_le.mp hk
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · have e : u - (u + ((-1 : ℤ) : ZMod M)) = 1 := by
      rw [Int.cast_neg, Int.cast_one]
      ring
    unfold torusCoordDist
    rw [e]
    exact (min_le_left _ _).trans h1
  · have e : u - (u + ((0 : ℤ) : ZMod M)) = 0 := by
      rw [Int.cast_zero, add_zero, sub_self]
    unfold torusCoordDist
    rw [e, ZMod.val_zero]
    exact (min_le_left _ _).trans (Nat.zero_le 1)
  · have e : u + ((1 : ℤ) : ZMod M) - u = 1 := by
      rw [Int.cast_one]
      ring
    unfold torusCoordDist
    rw [e]
    exact (min_le_right _ _).trans h1

/-- **(3) `siteInfDist_le_one_of_siteNear`.** Two sites of a lattice that are near at the radius
    one (`SiteNear4D`) are at the distance at most one. -/
theorem siteInfDist_le_one_of_siteNear {N : Fin 4 → ℕ} {x y : Site4D N}
    (h : SiteNear4D N 1 x y) :
    siteInfDist x y ≤ 1 := by
  obtain ⟨k, hk, hy⟩ := h
  unfold siteInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  rw [hy μ]
  exact torusCoordDist_add_intCast_le_one (N μ) (x μ) (by exact_mod_cast hk μ)

/-! ## Section 4. Functions that read the links near a site -/

/-- **(4) `ReadsNearSite`.** A function of the fields of a lattice that reads only the links
    based within one step of a site: the locality of the cell fields. -/
def ReadsNearSite {G : Type*} {N : Fin 4 → ℕ} (x : Site4D N)
    (φ : (Link4D N → G) → ℝ) : Prop :=
  ∀ U V : Link4D N → G, (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) → φ U = φ V

/-- **(4) `readsTreeGaugeOn_of_readsNearSite`.** On a lattice of doubled sides a gauge-invariant
    function that reads the links near a site reads the tree gauge of the ball of the radius
    three round the block of the site. -/
theorem readsTreeGaugeOn_of_readsNearSite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {x : Site4D Nf} {φ : (Link4D Nf → G) → ℝ}
    (hinv : ∀ (γ : Site4D Nf → G) (U : Link4D Nf → G), φ (gaugeTransform4D γ U) = φ U)
    (hφ : ReadsNearSite x φ) :
    ReadsTreeGaugeOn hNf (concentricBlockBall4D (fineBlock4D hNf x) 3) φ := by
  refine readsTreeGaugeOn_of_gaugeInv_of_local hNf _ hinv
    (B := fun e ↦ SiteNear4D Nf 1 x e.1) hφ ?_
  intro e he
  have h1 := siteInfDist_le_one_of_siteNear he
  have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf x e.1
  unfold concentricBlockBall4D
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by omega⟩

/-- **(4) `patch_eq_of_readsNearSite_of_far`.** A function that reads the links near a site
    reads no link off the tree of a ball of blocks whose centre is farther than the radius plus
    one from the block of the site. -/
theorem patch_eq_of_readsNearSite_of_far {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {x : Site4D Nf} {φ : (Link4D Nf → G) → ℝ} (hφ : ReadsNearSite x φ)
    (z : Site4D Nc) (Rad : ℕ) (hfar : Rad + 1 < siteInfDist z (fineBlock4D hNf x))
    (U : Link4D Nf → G)
    (u : Subtype (regNonTreeLinkSet hNf (concentricBlockBall4D z Rad)) → G) :
    φ (patchLinks (regNonTreeLinkSet hNf (concentricBlockBall4D z Rad)) u U) = φ U := by
  refine hφ _ _ fun e he ↦ ?_
  refine patchLinks_of_neg _ u U fun hS ↦ ?_
  have hmem := hS.2
  unfold concentricBlockBall4D at hmem
  rw [Finset.mem_filter] at hmem
  have h1 := siteInfDist_le_one_of_siteNear he
  have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf x e.1
  have h3 := siteInfDist_triangle z (fineBlock4D hNf e.1) (fineBlock4D hNf x)
  have h4 := siteInfDist_symm (fineBlock4D hNf e.1) (fineBlock4D hNf x)
  have h5 := hmem.2
  omega

/-- **(4) `patch_comp_castCfg`.** A function of the fields of a lattice that reads no link off
    the tree of a region, read on an equal lattice through the transport of the fields, reads
    no link off the tree of the region. -/
theorem patch_comp_castCfg {G : Type*} {Nc N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂)
    (hNf₁ : ∀ μ : Fin 4, N₁ μ = 2 * Nc μ) (hNf₂ : ∀ μ : Fin 4, N₂ μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) {f : (Link4D N₂ → G) → ℝ}
    (hf : ∀ (U : Link4D N₂ → G) (u : Subtype (regNonTreeLinkSet hNf₂ Λ) → G),
      f (patchLinks (regNonTreeLinkSet hNf₂ Λ) u U) = f U)
    (V : Link4D N₁ → G) (u : Subtype (regNonTreeLinkSet hNf₁ Λ) → G) :
    f (castCfg h (patchLinks (regNonTreeLinkSet hNf₁ Λ) u V)) = f (castCfg h V) := by
  subst h
  exact hf V u

/-! ## Section 5. Sums over the cells with a nonzero cell integral -/

/-- **(5) `sum_univ_eq_sum_filter_ne_zero_mul`.** A sum of products over a finite type is the
    sum over the indices at which the first factor does not vanish. -/
theorem sum_univ_eq_sum_filter_ne_zero_mul {ι : Type} [Fintype ι] (c v : ι → ℝ)
    [DecidablePred fun i ↦ c i ≠ 0] :
    ∑ i, c i * v i = ∑ i ∈ Finset.univ.filter (fun i ↦ c i ≠ 0), c i * v i := by
  refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
  intro hc
  exact hne (by rw [hc, zero_mul])

/-- **(5) `sum_univ_abs_eq_sum_filter_ne_zero`.** The sum of the absolute values over a finite
    type is the sum over the indices at which the function does not vanish. -/
theorem sum_univ_abs_eq_sum_filter_ne_zero {ι : Type} [Fintype ι] (c : ι → ℝ)
    [DecidablePred fun i ↦ c i ≠ 0] :
    ∑ i, |c i| = ∑ i ∈ Finset.univ.filter (fun i ↦ c i ≠ 0), |c i| := by
  refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
  intro hc
  exact hne (by rw [hc, abs_zero])

/-- **(5) `smeared_comp_eq_filter_sum`.** A smeared field read through a map of the fields is
    the sum over the cells with a nonzero cell integral. -/
theorem smeared_comp_eq_filter_sum {G : Type*} {N₁ N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (a' : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (f : SchwartzMap Spacetime4 ℂ)
    (κ : (Link4D N₁ → G) → Link4D N → G)
    [DecidablePred fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0] :
    (fun V : Link4D N₁ → G ↦ smeared N a' φ f (κ V)) =
      fun V ↦ ∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
        cellCoeffR N a' f σ * φ σ (κ V) :=
  funext fun V ↦ sum_univ_eq_sum_filter_ne_zero_mul (cellCoeffR N a' f) (fun σ ↦ φ σ (κ V))

/-- **(5) `smeared_mul_smeared_comp_eq_product_sum`.** The product of two smeared fields read
    through a map of the fields is the sum over the pairs of cells with nonzero cell
    integrals. -/
theorem smeared_mul_smeared_comp_eq_product_sum {G : Type*} {N₁ N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (a' : ℝ) (φ φ' : Site4D N → (Link4D N → G) → ℝ)
    (f f' : SchwartzMap Spacetime4 ℂ) (κ : (Link4D N₁ → G) → Link4D N → G)
    [DecidablePred fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0]
    [DecidablePred fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0] :
    (fun V : Link4D N₁ → G ↦ smeared N a' φ f (κ V) * smeared N a' φ' f' (κ V)) =
      fun V ↦ ∑ x ∈ (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0) ×ˢ
          (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
        cellCoeffR N a' f x.1 * cellCoeffR N a' f' x.2 * (φ x.1 (κ V) * φ' x.2 (κ V)) := by
  funext V
  calc smeared N a' φ f (κ V) * smeared N a' φ' f' (κ V)
      = (∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
            cellCoeffR N a' f σ * φ σ (κ V)) *
          ∑ σ' ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
            cellCoeffR N a' f' σ' * φ' σ' (κ V) :=
        congrArg₂ (fun s t : ℝ ↦ s * t)
          (sum_univ_eq_sum_filter_ne_zero_mul (cellCoeffR N a' f) (fun σ ↦ φ σ (κ V)))
          (sum_univ_eq_sum_filter_ne_zero_mul (cellCoeffR N a' f') (fun σ ↦ φ' σ (κ V)))
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
          ∑ σ' ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
            cellCoeffR N a' f σ * φ σ (κ V) * (cellCoeffR N a' f' σ' * φ' σ' (κ V)) :=
        Finset.sum_mul_sum _ _ _ _
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
          ∑ σ' ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
            cellCoeffR N a' f σ * cellCoeffR N a' f' σ' * (φ σ (κ V) * φ' σ' (κ V)) :=
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by ring
    _ = ∑ x ∈ (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0) ×ˢ
            (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
          cellCoeffR N a' f x.1 * cellCoeffR N a' f' x.2 * (φ x.1 (κ V) * φ' x.2 (κ V)) :=
        (Finset.sum_product' _ _
          (fun σ σ' : Site4D N ↦
            cellCoeffR N a' f σ * cellCoeffR N a' f' σ' * (φ σ (κ V) * φ' σ' (κ V)))).symm

/-- **(5) `sum_abs_mul_sum_abs_eq_product_sum`.** The product of the two sums of the absolute
    values of the cell integrals is the sum over the pairs of cells with nonzero cell
    integrals of the absolute values of the products. -/
theorem sum_abs_mul_sum_abs_eq_product_sum (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a' : ℝ)
    (f f' : SchwartzMap Spacetime4 ℂ)
    [DecidablePred fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0]
    [DecidablePred fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0] :
    (∑ σ : Site4D N, |cellCoeffR N a' f σ|) * (∑ σ : Site4D N, |cellCoeffR N a' f' σ|) =
      ∑ x ∈ (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0) ×ˢ
          (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
        |cellCoeffR N a' f x.1 * cellCoeffR N a' f' x.2| := by
  calc (∑ σ : Site4D N, |cellCoeffR N a' f σ|) * (∑ σ : Site4D N, |cellCoeffR N a' f' σ|)
      = (∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
            |cellCoeffR N a' f σ|) *
          ∑ σ' ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
            |cellCoeffR N a' f' σ'| :=
        congrArg₂ (fun s t : ℝ ↦ s * t)
          (sum_univ_abs_eq_sum_filter_ne_zero (cellCoeffR N a' f))
          (sum_univ_abs_eq_sum_filter_ne_zero (cellCoeffR N a' f'))
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
          ∑ σ' ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
            |cellCoeffR N a' f σ| * |cellCoeffR N a' f' σ'| :=
        Finset.sum_mul_sum _ _ _ _
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0),
          ∑ σ' ∈ Finset.univ.filter (fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
            |cellCoeffR N a' f σ * cellCoeffR N a' f' σ'| :=
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ (abs_mul _ _).symm
    _ = ∑ x ∈ (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f σ ≠ 0) ×ˢ
            (Finset.univ.filter fun σ : Site4D N ↦ cellCoeffR N a' f' σ ≠ 0),
          |cellCoeffR N a' f x.1 * cellCoeffR N a' f' x.2| :=
        (Finset.sum_product' _ _
          (fun σ σ' : Site4D N ↦ |cellCoeffR N a' f σ * cellCoeffR N a' f' σ'|)).symm

/-! ## Section 6. The top level of smeared fields through an equality of boxes -/

/-- **(6) `levelCov_top_smeared_abs_le`.** THE COVARIANCE OF THE TOP LEVEL OF TWO SMEARED FIELDS.
    Under `TopDecayAt`, for a ladder of `r = n + 1` block steps whose finest lattice is the
    lattice `cube4 M'`, site fields `φ` (continuous, `|φ σ| ≤ Y`, each reading the links near
    its site) and `ψ` (the same with `X`, and gauge-invariant), and test functions `f`, `g`
    whose cells with nonzero cell integrals are at the distance at least `2 topReach + 4`
    from each other: `|levelCov (smeared φ f) (smeared ψ g) n|` is at most
    `(∑ |c_f σ|) (∑ |c_g τ|) X Y (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem levelCov_top_smeared_abs_le {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ} {β : ℝ}
    (hT : TopDecayAt a δ L D ρ p B β)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {n r : ℕ} (hr : r = n + 1) {aSeq : ℕ → ℝ}
    (haS : aSeq n = a * β) (m : Fin 4 → ℕ) (hm : ∀ μ, scaleBox4D n Nc μ = 2 * m μ)
    (hN : ∀ μ, β ≤ scaleBox4D r Nc μ)
    (hv : (Fintype.card (Site4D (scaleBox4D n Nc)) : ℝ) ≤ Real.exp (ρ * β))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β))
    {M' : ℕ} [NeZero M'] (h : scaleBox4D r Nc = cube4 M') (a' : ℝ)
    {φ ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G₂) → ℝ}
    (f g : SchwartzMap Spacetime4 ℂ) {X Y : ℝ}
    (hφ : ∀ σ, Continuous (φ σ)) (hψ : ∀ τ, Continuous (ψ τ))
    (hY : ∀ σ U, |φ σ U| ≤ Y) (hX : ∀ τ U, |ψ τ U| ≤ X)
    (hφn : ∀ σ, ReadsNearSite σ (φ σ)) (hψn : ∀ τ, ReadsNearSite τ (ψ τ))
    (hψi : ∀ (τ : Site4D (cube4 M')) (γ : Site4D (cube4 M') → G₂)
      (U : Link4D (cube4 M') → G₂), ψ τ (gaugeTransform4D γ U) = ψ τ U)
    (hsep : ∀ σ τ : Site4D (cube4 M'), cellCoeffR (cube4 M') a' f σ ≠ 0 →
      cellCoeffR (cube4 M') a' g τ ≠ 0 → 2 * topReach D B L β J + 4 ≤ siteInfDist τ σ) :
    |levelCov chi aSeq β Nc r (fun V ↦ smeared (cube4 M') a' φ f (castCfg h V))
        (fun V ↦ smeared (cube4 M') a' ψ g (castCfg h V)) n| ≤
      (∑ σ : Site4D (cube4 M'), |cellCoeffR (cube4 M') a' f σ|) *
        (∑ τ : Site4D (cube4 M'), |cellCoeffR (cube4 M') a' g τ|) *
        (X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))) := by
  classical
  subst hr
  have hNf₁ : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ := fun _ ↦ rfl
  have hNf₂ : ∀ μ : Fin 4, cube4 M' μ = 2 * scaleBox4D n Nc μ := fun μ ↦
    (congrFun h μ).symm.trans (hNf₁ μ)
  have hI : ((0 : ℕ) : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2 := by
    rw [Nat.cast_zero]
    exact sq_nonneg _
  have hfar : ∀ σ τ : Site4D (cube4 M'), cellCoeffR (cube4 M') a' f σ ≠ 0 →
      cellCoeffR (cube4 M') a' g τ ≠ 0 →
      0 + topReach D B L β J + 1 <
        siteInfDist (fineBlock4D hNf₂ τ) (fineBlock4D hNf₂ σ) := fun σ τ hσ hτ ↦ by
    have h1 := hsep σ τ hσ hτ
    have h2 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf₂ τ σ
    omega
  rw [smeared_comp_eq_filter_sum a' φ f (castCfg h),
    smeared_comp_eq_filter_sum a' ψ g (castCfg h),
    sum_univ_abs_eq_sum_filter_ne_zero (cellCoeffR (cube4 M') a' f),
    sum_univ_abs_eq_sum_filter_ne_zero (cellCoeffR (cube4 M') a' g)]
  exact levelCov_top_weighted_sums_abs_le hT Nc rfl haS m hm hN hv hJ hI hNf₁ _ _
    (cellCoeffR (cube4 M') a' f) (cellCoeffR (cube4 M') a' g)
    (φ := fun σ V ↦ φ σ (castCfg h V)) (ψ := fun τ V ↦ ψ τ (castCfg h V))
    (fun τ ↦ fineBlock4D hNf₂ τ)
    (fun σ ↦ (hφ σ).comp (continuous_castCfg h))
    (fun τ ↦ (hψ τ).comp (continuous_castCfg h))
    (fun σ V ↦ hY σ (castCfg h V)) (fun τ V ↦ hX τ (castCfg h V))
    (fun τ _ ↦ readsTreeGaugeOn_comp_castCfg h hNf₁ hNf₂ _
      (readsTreeGaugeOn_of_readsNearSite hNf₂ (hψi τ) (hψn τ)))
    (fun σ hσ τ hτ V u ↦ patch_comp_castCfg h hNf₁ hNf₂ _
      (fun U u' ↦ patch_eq_of_readsNearSite_of_far hNf₂ (hφn σ) (fineBlock4D hNf₂ τ)
        (0 + topReach D B L β J)
        (hfar σ τ (Finset.mem_filter.mp hσ).2 (Finset.mem_filter.mp hτ).2) U u') V u)

/-- **(6) `levelCov_top_smeared_mul_smeared_abs_le`.** THE COVARIANCE OF THE TOP LEVEL OF A
    PRODUCT OF TWO SMEARED FIELDS WITH A THIRD. Under the hypotheses of
    `levelCov_top_smeared_abs_le` for the fields `φ`, `φ'` (bounds `Y`, `Y'`) of the product
    and `ψ` (bound `X`, gauge-invariant), with the cells of `f` and of `f'` at the distance at
    least `2 topReach + 4` from the cells of `g`: the covariance of the top level of
    `smeared φ f · smeared φ' f'` and `smeared ψ g` is at most
    `(∑ |c_f|) (∑ |c_f'|) (∑ |c_g|) X Y Y' (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem levelCov_top_smeared_mul_smeared_abs_le {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    {β : ℝ} (hT : TopDecayAt a δ L D ρ p B β)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {n r : ℕ} (hr : r = n + 1) {aSeq : ℕ → ℝ}
    (haS : aSeq n = a * β) (m : Fin 4 → ℕ) (hm : ∀ μ, scaleBox4D n Nc μ = 2 * m μ)
    (hN : ∀ μ, β ≤ scaleBox4D r Nc μ)
    (hv : (Fintype.card (Site4D (scaleBox4D n Nc)) : ℝ) ≤ Real.exp (ρ * β))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β))
    {M' : ℕ} [NeZero M'] (h : scaleBox4D r Nc = cube4 M') (a' : ℝ)
    {φ φ' ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G₂) → ℝ}
    (f f' g : SchwartzMap Spacetime4 ℂ) {X Y Y' : ℝ}
    (hφ : ∀ σ, Continuous (φ σ)) (hφ' : ∀ σ, Continuous (φ' σ))
    (hψ : ∀ τ, Continuous (ψ τ))
    (hY : ∀ σ U, |φ σ U| ≤ Y) (hY' : ∀ σ U, |φ' σ U| ≤ Y') (hX : ∀ τ U, |ψ τ U| ≤ X)
    (hφn : ∀ σ, ReadsNearSite σ (φ σ)) (hφ'n : ∀ σ, ReadsNearSite σ (φ' σ))
    (hψn : ∀ τ, ReadsNearSite τ (ψ τ))
    (hψi : ∀ (τ : Site4D (cube4 M')) (γ : Site4D (cube4 M') → G₂)
      (U : Link4D (cube4 M') → G₂), ψ τ (gaugeTransform4D γ U) = ψ τ U)
    (hsep : ∀ σ τ : Site4D (cube4 M'), cellCoeffR (cube4 M') a' f σ ≠ 0 →
      cellCoeffR (cube4 M') a' g τ ≠ 0 → 2 * topReach D B L β J + 4 ≤ siteInfDist τ σ)
    (hsep' : ∀ σ τ : Site4D (cube4 M'), cellCoeffR (cube4 M') a' f' σ ≠ 0 →
      cellCoeffR (cube4 M') a' g τ ≠ 0 → 2 * topReach D B L β J + 4 ≤ siteInfDist τ σ) :
    |levelCov chi aSeq β Nc r
        (fun V ↦ smeared (cube4 M') a' φ f (castCfg h V) *
          smeared (cube4 M') a' φ' f' (castCfg h V))
        (fun V ↦ smeared (cube4 M') a' ψ g (castCfg h V)) n| ≤
      (∑ σ : Site4D (cube4 M'), |cellCoeffR (cube4 M') a' f σ|) *
        (∑ σ : Site4D (cube4 M'), |cellCoeffR (cube4 M') a' f' σ|) *
        (∑ τ : Site4D (cube4 M'), |cellCoeffR (cube4 M') a' g τ|) *
        (X * (Y * Y') * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β)))) := by
  classical
  subst hr
  have hNf₁ : ∀ μ : Fin 4, scaleBox4D (n + 1) Nc μ = 2 * scaleBox4D n Nc μ := fun _ ↦ rfl
  have hNf₂ : ∀ μ : Fin 4, cube4 M' μ = 2 * scaleBox4D n Nc μ := fun μ ↦
    (congrFun h μ).symm.trans (hNf₁ μ)
  have hI : ((0 : ℕ) : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2 := by
    rw [Nat.cast_zero]
    exact sq_nonneg _
  have hfar : ∀ σ τ : Site4D (cube4 M'), cellCoeffR (cube4 M') a' f σ ≠ 0 →
      cellCoeffR (cube4 M') a' g τ ≠ 0 →
      0 + topReach D B L β J + 1 <
        siteInfDist (fineBlock4D hNf₂ τ) (fineBlock4D hNf₂ σ) := fun σ τ hσ hτ ↦ by
    have h1 := hsep σ τ hσ hτ
    have h2 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf₂ τ σ
    omega
  have hfar' : ∀ σ τ : Site4D (cube4 M'), cellCoeffR (cube4 M') a' f' σ ≠ 0 →
      cellCoeffR (cube4 M') a' g τ ≠ 0 →
      0 + topReach D B L β J + 1 <
        siteInfDist (fineBlock4D hNf₂ τ) (fineBlock4D hNf₂ σ) := fun σ τ hσ hτ ↦ by
    have h1 := hsep' σ τ hσ hτ
    have h2 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf₂ τ σ
    omega
  have hYY : ∀ (x : Site4D (cube4 M') × Site4D (cube4 M'))
      (V : Link4D (scaleBox4D (n + 1) Nc) → G₂),
      |φ x.1 (castCfg h V) * φ' x.2 (castCfg h V)| ≤ Y * Y' := fun x V ↦ by
    rw [abs_mul]
    exact mul_le_mul (hY _ _) (hY' _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hY x.1 (castCfg h V)))
  have hout : ∀ x ∈ (Finset.univ.filter fun σ : Site4D (cube4 M') ↦
        cellCoeffR (cube4 M') a' f σ ≠ 0) ×ˢ
        (Finset.univ.filter fun σ : Site4D (cube4 M') ↦ cellCoeffR (cube4 M') a' f' σ ≠ 0),
      ∀ τ ∈ Finset.univ.filter (fun τ : Site4D (cube4 M') ↦
        cellCoeffR (cube4 M') a' g τ ≠ 0),
      ∀ (V : Link4D (scaleBox4D (n + 1) Nc) → G₂)
        (u : Subtype (regNonTreeLinkSet hNf₁
          (concentricBlockBall4D (fineBlock4D hNf₂ τ) (0 + topReach D B L β J))) → G₂),
        φ x.1 (castCfg h (patchLinks (regNonTreeLinkSet hNf₁
            (concentricBlockBall4D (fineBlock4D hNf₂ τ) (0 + topReach D B L β J))) u V)) *
          φ' x.2 (castCfg h (patchLinks (regNonTreeLinkSet hNf₁
            (concentricBlockBall4D (fineBlock4D hNf₂ τ) (0 + topReach D B L β J))) u V)) =
        φ x.1 (castCfg h V) * φ' x.2 (castCfg h V) := by
    intro x hx τ hτ V u
    have hx' := Finset.mem_product.mp hx
    rw [patch_comp_castCfg h hNf₁ hNf₂ _
        (fun U u' ↦ patch_eq_of_readsNearSite_of_far hNf₂ (hφn x.1) (fineBlock4D hNf₂ τ)
          (0 + topReach D B L β J)
          (hfar x.1 τ (Finset.mem_filter.mp hx'.1).2 (Finset.mem_filter.mp hτ).2) U u') V u,
      patch_comp_castCfg h hNf₁ hNf₂ _
        (fun U u' ↦ patch_eq_of_readsNearSite_of_far hNf₂ (hφ'n x.2) (fineBlock4D hNf₂ τ)
          (0 + topReach D B L β J)
          (hfar' x.2 τ (Finset.mem_filter.mp hx'.2).2 (Finset.mem_filter.mp hτ).2) U u') V u]
  rw [smeared_mul_smeared_comp_eq_product_sum a' φ φ' f f' (castCfg h),
    smeared_comp_eq_filter_sum a' ψ g (castCfg h),
    sum_abs_mul_sum_abs_eq_product_sum (cube4 M') a' f f',
    sum_univ_abs_eq_sum_filter_ne_zero (cellCoeffR (cube4 M') a' g)]
  exact levelCov_top_weighted_sums_abs_le hT Nc rfl haS m hm hN hv hJ hI hNf₁ _ _
    (fun x : Site4D (cube4 M') × Site4D (cube4 M') ↦
      cellCoeffR (cube4 M') a' f x.1 * cellCoeffR (cube4 M') a' f' x.2)
    (cellCoeffR (cube4 M') a' g)
    (φ := fun x V ↦ φ x.1 (castCfg h V) * φ' x.2 (castCfg h V))
    (ψ := fun τ V ↦ ψ τ (castCfg h V))
    (fun τ ↦ fineBlock4D hNf₂ τ)
    (fun x ↦ ((hφ x.1).comp (continuous_castCfg h)).mul
      ((hφ' x.2).comp (continuous_castCfg h)))
    (fun τ ↦ (hψ τ).comp (continuous_castCfg h))
    hYY (fun τ V ↦ hX τ (castCfg h V))
    (fun τ _ ↦ readsTreeGaugeOn_comp_castCfg h hNf₁ hNf₂ _
      (readsTreeGaugeOn_of_readsNearSite hNf₂ (hψi τ) (hψn τ)))
    hout

/-! ## Section 7. The cell fields -/

/-- **(7) `rescaledCube_readsNearSite`.** The rescaled cube field of a cell reads the links near
    the cell. -/
theorem rescaledCube_readsNearSite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) :
    ReadsNearSite x (faithfulRescaledCubeField F Z β N x) :=
  fun U V h ↦ faithfulRescaledCubeField_local F Z β N x U V h

/-- **(7) `rescaledCube_gaugeInv`.** The rescaled cube field of a cell is gauge-invariant. -/
theorem rescaledCube_gaugeInv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (γ : Site4D N → G)
    (U : Link4D N → G) :
    faithfulRescaledCubeField F Z β N x (gaugeTransform4D γ U) =
      faithfulRescaledCubeField F Z β N x U := by
  change Z * (plaqCubeCellField F.wilsonPlaq x (gaugeTransform4D γ U) - _) =
    Z * (plaqCubeCellField F.wilsonPlaq x U - _)
  rw [plaqCubeCellField_gauge_inv_of_conj (s := F.wilsonPlaq)
    (fun g u ↦ charPlaq_conj G F.rep g u) x γ U]

/-- **(7) `abs_rescaledCube_le`.** The rescaled cube field of a cell is at most twice the
    absolute value of its scale. -/
theorem abs_rescaledCube_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (U : Link4D N → G) :
    |faithfulRescaledCubeField F Z β N x U| ≤ |Z| * 2 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1 : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [charPlaq_one_dim F.rep]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have habs : ∀ g : G, |F.wilsonPlaq g| ≤ F.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G F.rep g| ≤ charPlaq G F.rep 1
    rw [charPlaq_one_dim F.rep]
    exact abs_charPlaq_le_dim G F.rep g
  have hp : ∀ (y : Site4D N) (V : Link4D N → G),
      |plaqCubeCellField F.wilsonPlaq y V| ≤ 1 :=
    fun y V ↦ abs_plaqCubeCellField_le F.wilsonPlaq habs hs1 y V
  have hm : |fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq)| ≤ 1 :=
    abs_ymExpect4D_le G hs β N (continuous_plaqCubeCellField hs 0) (hp 0)
  change |Z * (plaqCubeCellField F.wilsonPlaq x U -
    fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq))| ≤ |Z| * 2
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Z)
  have h1 := abs_sub (plaqCubeCellField F.wilsonPlaq x U)
    (fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq))
  linarith [hp x U]

/-- **(7) `scaledStress_readsNearSite`.** The scaled component `T₀₀` of the stress field of a
    cell reads the links near the cell. -/
theorem scaledStress_readsNearSite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z : ℝ)
    {N : Fin 4 → ℕ} (x : Site4D N) :
    ReadsNearSite x (fun V : Link4D N → G ↦ Z * plaqStressTensorField F.wilsonPlaq 0 0 x V) :=
  fun U V h ↦ congrArg (fun t : ℝ ↦ Z * t)
    (plaqStressTensorField_local F.wilsonPlaq 0 0 x U V h)

/-- **(7) `scaledStress_gaugeInv`.** The scaled component `T₀₀` of the stress field of a cell is
    gauge-invariant. -/
theorem scaledStress_gaugeInv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z : ℝ)
    {N : Fin 4 → ℕ} (x : Site4D N) (γ : Site4D N → G) (U : Link4D N → G) :
    Z * plaqStressTensorField F.wilsonPlaq 0 0 x (gaugeTransform4D γ U) =
      Z * plaqStressTensorField F.wilsonPlaq 0 0 x U := by
  rw [plaqStressTensorField_gaugeTransform F.wilsonPlaq
    (fun h u ↦ charPlaq_conj G F.rep h u) 0 0 x γ U]

/-- **(7) `abs_scaledStress_le`.** The scaled component `T₀₀` of the stress field of a cell is
    at most six times the absolute value of its scale. -/
theorem abs_scaledStress_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z : ℝ)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    |Z * plaqStressTensorField F.wilsonPlaq 0 0 x U| ≤ |Z| * 6 := by
  have hd1 : 1 ≤ d := le_trans one_le_two F.two_le_dim
  have hs1 : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [charPlaq_one_dim F.rep]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have habs : ∀ g : G, |F.wilsonPlaq g| ≤ F.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G F.rep g| ≤ charPlaq G F.rep 1
    rw [charPlaq_one_dim F.rep]
    exact abs_charPlaq_le_dim G F.rep g
  have hp := abs_plaqCubeCellField_le F.wilsonPlaq habs hs1 x U
  have hT : |plaqStressTensorField F.wilsonPlaq 0 0 x U| ≤
      3 * (1 - plaqCubeCellField F.wilsonPlaq x U) :=
    (abs_plaqDual_and_plaqStress_le_plaqCubeDeficit hd1 F.rep x U).2 0 0
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Z)
  have h2 := (abs_le.mp hp).1
  linarith [hT]

/-! ## Section 8. The term of the top level of the three numbers of a rung -/

/-- **(8) `rungPairing_topTerm_abs_le`.** THE TERM OF THE TOP LEVEL OF THE PAIRING OF TWO SYMBOLS
    AT A RUNG OF SU(2). For a level `s₁ < m`, under `TopDecayAt` at the coupling of the rung,
    a top step of the sharpness `a β`, a side at least `β`, and symbols whose cells with nonzero
    cell integrals (the first symbol reflected) are at the distance at least
    `2 topReach + 4` from each other: the covariance of the top level of the ladder is at most
    `(∑ |c_x (θσ)|) (∑ |c_y τ|) (2 |Z|)² (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem rungPairing_topTerm_abs_le {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    (F : FaithfulGaugeCarrier G₂ 2) (hplaq : F.wilsonPlaq = chi)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ < m) (hT : TopDecayAt a δ L D ρ p B (β_sc m))
    {aSeq : ℕ → ℝ} (haS : aSeq (m - s₁ - 1) = a * β_sc m)
    (hside : β_sc m ≤ (twoLoopTorusSide M₁ K m : ℝ))
    (hv : (Fintype.card (Site4D (scaleBox4D (m - s₁ - 1)
      (cube4 (uvCoarseSide M₁ K s₁ m)))) : ℝ) ≤ Real.exp (ρ * β_sc m))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β_sc m)) (x y : Sym)
    (hsep : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) y.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ) :
    |rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm.le
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U))
        (rungSmeared F ℓ_conf M₁ K β_sc m y) (m - s₁ - 1)| ≤
      (∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (reflFn x.1) σ|) *
        (∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            y.1 τ|) *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2 *
          (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2) *
          (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m)))) := by
  have hr : m - s₁ = m - s₁ - 1 + 1 := by omega
  have hmEven : ∀ μ : Fin 4, scaleBox4D (m - s₁ - 1) (cube4 (uvCoarseSide M₁ K s₁ m)) μ =
      2 * (fun _ : Fin 4 ↦ 2 ^ (m - s₁ - 1) * (2 ^ K m * dyadicConfBase M₁ s₁)) μ :=
    fun μ ↦ by
      rw [scaleBox_cube]
      change 2 ^ (m - s₁ - 1) * (2 * (2 ^ K m * dyadicConfBase M₁ s₁)) =
        2 * (2 ^ (m - s₁ - 1) * (2 ^ K m * dyadicConfBase M₁ s₁))
      ring
  have hN : ∀ μ : Fin 4,
      β_sc m ≤ scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)) μ := fun μ ↦ by
    rw [congrFun (clause_box_eq K hsm.le) μ]
    exact hside
  have eH : onLadder M₁ K hsm.le
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U)) =
      fun V ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x.1)
        (castCfg (clause_box_eq K hsm.le) V) :=
    funext fun V ↦ rungSmeared_refl F hℓ M₁ K β_sc m x (castCfg (clause_box_eq K hsm.le) V)
  have eF : onLadder M₁ K hsm.le (rungSmeared F ℓ_conf M₁ K β_sc m y) =
      fun V ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) y.1
        (castCfg (clause_box_eq K hsm.le) V) := rfl
  rw [hplaq]
  unfold rungLevelCov
  rw [eH, eF]
  exact levelCov_top_smeared_abs_le hT (cube4 (uvCoarseSide M₁ K s₁ m)) hr haS _ hmEven hN hv
    hJ (clause_box_eq K hsm.le) (twoLoopSpacing ℓ_conf M₁ m) (reflFn x.1) y.1
    (fun σ ↦ continuous_faithfulRescaledCubeField F _ _ _ σ)
    (fun τ ↦ continuous_faithfulRescaledCubeField F _ _ _ τ)
    (fun σ U ↦ abs_rescaledCube_le F _ _ _ σ U) (fun τ U ↦ abs_rescaledCube_le F _ _ _ τ U)
    (fun σ ↦ rescaledCube_readsNearSite F _ _ _ σ)
    (fun τ ↦ rescaledCube_readsNearSite F _ _ _ τ)
    (fun τ γ U ↦ rescaledCube_gaugeInv F _ _ _ τ γ U) hsep

/-- **(8) `rungStressPairing_topTerm_abs_le`.** THE TERM OF THE TOP LEVEL OF THE PAIRING OF THE
    STRESS FIELD OF A SYMBOL WITH ITSELF AT A RUNG OF SU(2): under the hypotheses of
    `rungPairing_topTerm_abs_le` with the symbol against its reflection, the covariance of the
    top level of the ladder is at most
    `(∑ |c_x (θσ)|) (∑ |c_x τ|) (6 |Z|)² (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem rungStressPairing_topTerm_abs_le {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    (F : FaithfulGaugeCarrier G₂ 2) (hplaq : F.wilsonPlaq = chi)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ < m) (hT : TopDecayAt a δ L D ρ p B (β_sc m))
    {aSeq : ℕ → ℝ} (haS : aSeq (m - s₁ - 1) = a * β_sc m)
    (hside : β_sc m ≤ (twoLoopTorusSide M₁ K m : ℝ))
    (hv : (Fintype.card (Site4D (scaleBox4D (m - s₁ - 1)
      (cube4 (uvCoarseSide M₁ K s₁ m)))) : ℝ) ≤ Real.exp (ρ * β_sc m))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β_sc m)) (x : Sym)
    (hsep : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ) :
    |rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm.le
        (fun U ↦ rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U))
        (rungStress F ℓ_conf M₁ K m x) (m - s₁ - 1)| ≤
      (∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (reflFn x.1) σ|) *
        (∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            x.1 τ|) *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6 *
          (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6) *
          (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m)))) := by
  have hr : m - s₁ = m - s₁ - 1 + 1 := by omega
  have hmEven : ∀ μ : Fin 4, scaleBox4D (m - s₁ - 1) (cube4 (uvCoarseSide M₁ K s₁ m)) μ =
      2 * (fun _ : Fin 4 ↦ 2 ^ (m - s₁ - 1) * (2 ^ K m * dyadicConfBase M₁ s₁)) μ :=
    fun μ ↦ by
      rw [scaleBox_cube]
      change 2 ^ (m - s₁ - 1) * (2 * (2 ^ K m * dyadicConfBase M₁ s₁)) =
        2 * (2 ^ (m - s₁ - 1) * (2 ^ K m * dyadicConfBase M₁ s₁))
      ring
  have hN : ∀ μ : Fin 4,
      β_sc m ≤ scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)) μ := fun μ ↦ by
    rw [congrFun (clause_box_eq K hsm.le) μ]
    exact hside
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G₂ F.rep
  have eH : onLadder M₁ K hsm.le
        (fun U ↦ rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U)) =
      fun V ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (fun y W ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
          plaqStressTensorField F.wilsonPlaq 0 0 y W) (reflFn x.1)
        (castCfg (clause_box_eq K hsm.le) V) :=
    funext fun V ↦ rungStress_refl F hℓ M₁ K m x (castCfg (clause_box_eq K hsm.le) V)
  have eF : onLadder M₁ K hsm.le (rungStress F ℓ_conf M₁ K m x) =
      fun V ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (fun y W ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
          plaqStressTensorField F.wilsonPlaq 0 0 y W) x.1
        (castCfg (clause_box_eq K hsm.le) V) := rfl
  rw [hplaq]
  unfold rungLevelCov
  rw [eH, eF]
  exact levelCov_top_smeared_abs_le hT (cube4 (uvCoarseSide M₁ K s₁ m)) hr haS _ hmEven hN hv
    hJ (clause_box_eq K hsm.le) (twoLoopSpacing ℓ_conf M₁ m) (reflFn x.1) x.1
    (fun σ ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 σ))
    (fun τ ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 τ))
    (fun σ U ↦ abs_scaledStress_le F _ σ U) (fun τ U ↦ abs_scaledStress_le F _ τ U)
    (fun σ ↦ scaledStress_readsNearSite F _ σ) (fun τ ↦ scaledStress_readsNearSite F _ τ)
    (fun τ γ U ↦ scaledStress_gaugeInv F _ τ γ U) hsep

/-- **(8) `rungStressThird_topTerm_abs_le`.** THE TERM OF THE TOP LEVEL OF THE THIRD CUMULANT OF
    THE REFLECTED PAIR OF TWO SYMBOLS WITH THE STRESS FIELD OF A THIRD AT A RUNG OF SU(2): under
    the hypotheses of `rungPairing_topTerm_abs_le`, with the reflected cells of the first two
    symbols at the distance at least `2 topReach + 4` from the cells of the third, the
    covariance of the top level of the ladder is at most
    `(∑ |c₀ (θσ)|) (∑ |c₁ (θσ)|) (∑ |c₂ τ|) (6 |Z|) (2 |Z|)² (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem rungStressThird_topTerm_abs_le {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    (F : FaithfulGaugeCarrier G₂ 2) (hplaq : F.wilsonPlaq = chi)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ < m) (hT : TopDecayAt a δ L D ρ p B (β_sc m))
    {aSeq : ℕ → ℝ} (haS : aSeq (m - s₁ - 1) = a * β_sc m)
    (hside : β_sc m ≤ (twoLoopTorusSide M₁ K m : ℝ))
    (hv : (Fintype.card (Site4D (scaleBox4D (m - s₁ - 1)
      (cube4 (uvCoarseSide M₁ K s₁ m)))) : ℝ) ≤ Real.exp (ρ * β_sc m))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β_sc m)) (x₀ x₁ x₂ : Sym)
    (hsep₀ : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x₀.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₂.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ)
    (hsep₁ : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x₁.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₂.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ) :
    |rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm.le
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
          rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))
        (rungStress F ℓ_conf M₁ K m x₂) (m - s₁ - 1)| ≤
      (∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (reflFn x₀.1) σ|) *
        (∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (reflFn x₁.1) σ|) *
        (∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            x₂.1 τ|) *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6 *
          (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2 *
            (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2)) *
          (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m)))) := by
  have hr : m - s₁ = m - s₁ - 1 + 1 := by omega
  have hmEven : ∀ μ : Fin 4, scaleBox4D (m - s₁ - 1) (cube4 (uvCoarseSide M₁ K s₁ m)) μ =
      2 * (fun _ : Fin 4 ↦ 2 ^ (m - s₁ - 1) * (2 ^ K m * dyadicConfBase M₁ s₁)) μ :=
    fun μ ↦ by
      rw [scaleBox_cube]
      change 2 ^ (m - s₁ - 1) * (2 * (2 ^ K m * dyadicConfBase M₁ s₁)) =
        2 * (2 ^ (m - s₁ - 1) * (2 ^ K m * dyadicConfBase M₁ s₁))
      ring
  have hN : ∀ μ : Fin 4,
      β_sc m ≤ scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)) μ := fun μ ↦ by
    rw [congrFun (clause_box_eq K hsm.le) μ]
    exact hside
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G₂ F.rep
  have eH : onLadder M₁ K hsm.le
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
          rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) =
      fun V ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x₀.1)
          (castCfg (clause_box_eq K hsm.le) V) *
        smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x₁.1)
          (castCfg (clause_box_eq K hsm.le) V) :=
    funext fun V ↦ congrArg₂ (fun s t : ℝ ↦ s * t)
      (rungSmeared_refl F hℓ M₁ K β_sc m x₀ (castCfg (clause_box_eq K hsm.le) V))
      (rungSmeared_refl F hℓ M₁ K β_sc m x₁ (castCfg (clause_box_eq K hsm.le) V))
  have eF : onLadder M₁ K hsm.le (rungStress F ℓ_conf M₁ K m x₂) =
      fun V ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (fun y W ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
          plaqStressTensorField F.wilsonPlaq 0 0 y W) x₂.1
        (castCfg (clause_box_eq K hsm.le) V) := rfl
  rw [hplaq]
  unfold rungLevelCov
  rw [eH, eF]
  exact levelCov_top_smeared_mul_smeared_abs_le hT (cube4 (uvCoarseSide M₁ K s₁ m)) hr haS _
    hmEven hN hv hJ (clause_box_eq K hsm.le) (twoLoopSpacing ℓ_conf M₁ m)
    (reflFn x₀.1) (reflFn x₁.1) x₂.1
    (fun σ ↦ continuous_faithfulRescaledCubeField F _ _ _ σ)
    (fun σ ↦ continuous_faithfulRescaledCubeField F _ _ _ σ)
    (fun τ ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 τ))
    (fun σ U ↦ abs_rescaledCube_le F _ _ _ σ U) (fun σ U ↦ abs_rescaledCube_le F _ _ _ σ U)
    (fun τ U ↦ abs_scaledStress_le F _ τ U)
    (fun σ ↦ rescaledCube_readsNearSite F _ _ _ σ)
    (fun σ ↦ rescaledCube_readsNearSite F _ _ _ σ)
    (fun τ ↦ scaledStress_readsNearSite F _ τ)
    (fun τ γ U ↦ scaledStress_gaugeInv F _ τ γ U) hsep₀ hsep₁

end

end Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungOfSU2AcrossSelectedAnnuli4D
