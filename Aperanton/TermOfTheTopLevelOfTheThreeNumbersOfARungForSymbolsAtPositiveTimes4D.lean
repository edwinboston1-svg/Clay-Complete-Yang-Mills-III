/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungOfSU2AcrossSelectedAnnuli4D
import Aperanton.ClaySpecRealTime4D

/-!
# The term of the top level of the three numbers of a rung for symbols at positive times

Namespace
`Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungForSymbolsAtPositiveTimes4D`.

## What it binds

The bounds of the term of the top level of the three numbers of the excess at a rung of SU(2)
(`rungPairing_topTerm_abs_le`, `rungStressPairing_topTerm_abs_le`,
`rungStressThird_topTerm_abs_le`, with `TopDecayAt` and `topReach`, root 2619); the cell
integrals `cellCoeffR` of a test function with `cellCoeff_ne_zero_time` (a cell that meets the
support of a function at times at least `t₀` has its time coordinate between `r` and `n - r`),
`cellCoeffR_timeRefl` (the cell integrals of the reflected function are those of the reflected
cells) and `sum_abs_cellCoeffR_le` (their absolute sum is at most the `L¹` norm); the
reflection of the cells `cellRefl0`; the distance `siteInfDist` of two sites of a lattice.

## What it proves

1. THE DISTANCE ON A CIRCLE (`torusCoordDist_intCast_ge`). On a circle of `N₀` sites, two points
   whose difference is the class of an integer `j` with `c ≤ j` and `j + c ≤ N₀` are at the
   distance at least `c`.
2. THE DISTANCE OF A CELL AND A REFLECTED CELL (`siteInfDist_ge_of_time_coords`,
   `siteInfDist_ge_of_cellCoeffR_refl_ne_zero`). If the time coordinate of `τ` is the class of
   `k'`, that of the reflection of `σ` the class of `k`, `c ≤ k' + k + 1` and
   `k' + k + 1 + c ≤ N 0`, then `c ≤ siteInfDist τ σ`. Hence, on a lattice of the time side
   `2 n`, for two test functions supported in `|v| ≤ R` at times at least `t₀`, with
   `r a ≤ t₀` and `R + r a < n a`: a cell `τ` with a nonzero cell integral of the second
   function and a cell `σ` with a nonzero cell integral of the REFLECTED first function are at
   the distance at least `2 r + 1`.
3. THE THREE NUMBERS AT SYMBOLS AT POSITIVE TIMES (`rungPairing_topTerm_abs_le_of_supports`,
   `rungStressPairing_topTerm_abs_le_of_supports`, `rungStressThird_topTerm_abs_le_of_supports`).
   For a level `s₁ < m`, under `TopDecayAt` at the coupling `β = β_sc m` of the rung, a top step
   of the sharpness `a β`, a side at least `β`, at most `exp (ρ β)` sites of the level below
   the rung, `J + 1 ≤ exp (δ β)`, symbols supported in `|v| ≤ R` at times at least `t₀`, and,
   with `r = topReach + 2` and `a_m` the spacing of the rung, `r a_m ≤ t₀` and
   `R + r a_m < n a_m` (`2 n` the side of the rung): the term `j = m - s₁ - 1` of the sums of
   root 2597 is at most `E = 4 (1 / 2) ^ J + 2 exp (-(p β))` times
   `‖θx‖₁ ‖y‖₁ (2 |Z|)²` for the pairing of two symbols, `‖θx‖₁ ‖x‖₁ (6 |Z|)²` for the pairing
   of the stress field, and `‖θx₀‖₁ ‖θx₁‖₁ ‖x₂‖₁ (6 |Z|) (2 |Z|)²` for the third cumulant, with
   `‖·‖₁` the `L¹` norm, `θ` the reflection of the time and `Z` the scale of the rung.

## The row

Root 2619 bounds the term of the top level of the three numbers under a hypothesis on the
distance of the cells with nonzero cell integrals, with the sums of the absolute values of the
cell integrals in the bound. The symbols of the excess (`StressExcessAtLargeRungs`, root 2489)
are supported in a ball at times at least `t₀ > 0`: statement 2 gives the distance of the
cells from the supports, and `sum_abs_cellCoeffR_le` gives the `L¹` norms, which are free of
the rung. Searched on 2026-12-25: no theorem of the library names `cellRefl0` together with a
lower bound of a distance of two sites.

## The constants at the values the hypotheses force

`r = topReach D B L β J + 2` blocks; the spacing of the rung is `ℓ / (2 ^ m M₁)` and the half
side is `n = 2 ^ (K m) 2 ^ m M₁`, so `n a_m = 2 ^ (K m) ℓ ≥ ℓ` and the two conditions on `r`
read `r a_m ≤ t₀` and `R + r a_m < 2 ^ (K m) ℓ`: for `R < ℓ` they hold once
`r a_m ≤ min t₀ (ℓ - R)`.

## The controls

At `r = 0` statement 2 gives the distance at least one: a cell at a time `k' ≥ 0` and the
reflection of a cell at a time `k ≥ 0` are different cells. Statement 1 at `c = 0` is the
positivity of a distance.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489): the term of the top level of
each of its three numbers, at its own symbols, in a bound whose factors on the symbols are
free of the rung.

## The names it supplies

`torusCoordDist_intCast_ge`; `siteInfDist_ge_of_time_coords`;
`siteInfDist_ge_of_cellCoeffR_refl_ne_zero`; `rungPairing_topTerm_abs_le_of_supports`;
`rungStressPairing_topTerm_abs_le_of_supports`; `rungStressThird_topTerm_abs_le_of_supports`.

## The domain of the statements

Statements 1 and 2: every lattice with nonzero sides, every positive spacing. Statement 3:
SU(2) with its fundamental plaquette function, every rung of every two-loop schedule and
every lower level.
-/

set_option autoImplicit false

namespace Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungForSymbolsAtPositiveTimes4D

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
open Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungOfSU2AcrossSelectedAnnuli4D
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.ClaySpecRealTime4D (sum_abs_cellCoeffR_le)

/-! ## Section 1. The distance on a circle -/

/-- **(1) `torusCoordDist_intCast_ge`.** On a circle of `N₀` sites, two points whose difference
    is the class of an integer `j` with `c ≤ j` and `j + c ≤ N₀` are at the distance at least
    `c`. -/
theorem torusCoordDist_intCast_ge {N₀ : ℕ} [NeZero N₀] {j : ℤ} {c : ℕ} (hlo : (c : ℤ) ≤ j)
    (hhi : j + c ≤ N₀) (u v : ZMod N₀) (huv : u - v = (j : ZMod N₀)) :
    c ≤ torusCoordDist N₀ u v := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact Nat.zero_le _
  have hc' : (1 : ℤ) ≤ (c : ℤ) := by omega
  have h1 : ((u - v).val : ℤ) = j := by
    rw [huv, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  have e : v - u = (((N₀ : ℤ) - j : ℤ) : ZMod N₀) := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, ← huv]
    ring
  have h2 : ((v - u).val : ℤ) = (N₀ : ℤ) - j := by
    rw [e, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  unfold torusCoordDist
  refine le_min ?_ ?_
  · have h3 : (c : ℤ) ≤ ((u - v).val : ℤ) := by
      rw [h1]
      exact hlo
    exact_mod_cast h3
  · have h3 : (c : ℤ) ≤ ((v - u).val : ℤ) := by
      rw [h2]
      linarith
    exact_mod_cast h3

/-! ## Section 2. The distance of a cell and a reflected cell -/

/-- **(2) `siteInfDist_ge_of_time_coords`.** If the time coordinate of `τ` is the class of `k'`,
    that of the reflection of `σ` the class of `k`, `c ≤ k' + k + 1` and
    `k' + k + 1 + c ≤ N 0`, then the two sites are at the distance at least `c`. -/
theorem siteInfDist_ge_of_time_coords {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {τ σ : Site4D N}
    {k k' : ℤ} {c : ℕ} (hτ : τ 0 = ((k' : ℤ) : ZMod (N 0)))
    (hσ : cellRefl0 σ 0 = ((k : ℤ) : ZMod (N 0))) (hlo : (c : ℤ) ≤ k' + k + 1)
    (hhi : k' + k + 1 + c ≤ N 0) :
    c ≤ siteInfDist τ σ := by
  have h := hσ
  unfold cellRefl0 at h
  rw [Function.update_self] at h
  have hσ0 : σ 0 = -((k : ℤ) : ZMod (N 0)) - 1 := by
    rw [← h]
    ring
  have huv : τ 0 - σ 0 = ((k' + k + 1 : ℤ) : ZMod (N 0)) := by
    rw [hτ, hσ0, Int.cast_add, Int.cast_add, Int.cast_one]
    ring
  have h1 := torusCoordDist_intCast_ge hlo hhi (τ 0) (σ 0) huv
  unfold siteInfDist
  exact h1.trans (Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist (N μ) (τ μ) (σ μ))
    (Finset.mem_univ 0))

/-- **(2) `siteInfDist_ge_of_cellCoeffR_refl_ne_zero`.** THE DISTANCE OF THE CELLS OF A FUNCTION
    AND OF A REFLECTED FUNCTION: on a lattice of the time side `2 n`, for two test functions
    supported in `|v| ≤ R` at times at least `t₀`, with `r a ≤ t₀` and `R + r a < n a`, a cell
    with a nonzero cell integral of the second function and a cell with a nonzero cell integral
    of the reflected first function are at the distance at least `2 r + 1`. -/
theorem siteInfDist_ge_of_cellCoeffR_refl_ne_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ}
    (hN0 : N 0 = 2 * n) {a : ℝ} (ha : 0 < a) {R t₀ : ℝ} (hR : 0 < R)
    {f g : SchwartzMap Spacetime4 ℂ}
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hg_bdd : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg_pos : ∀ v : Spacetime4, g v ≠ 0 → t₀ ≤ v 0)
    {r : ℕ} (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {σ τ : Site4D N} (hσ : cellCoeffR N a (reflFn f) σ ≠ 0) (hτ : cellCoeffR N a g τ ≠ 0) :
    2 * r + 1 ≤ siteInfDist τ σ := by
  have hσ' : cellCoeff N a f (cellRefl0 σ) ≠ 0 := by
    intro h0
    apply hσ
    rw [cellCoeffR_timeRefl ha]
    unfold cellCoeffR
    rw [h0, Complex.zero_re]
  have hτ' : cellCoeff N a g τ ≠ 0 := by
    intro h0
    apply hτ
    unfold cellCoeffR
    rw [h0, Complex.zero_re]
  obtain ⟨k, hk1, hk2, hk3⟩ := cellCoeff_ne_zero_time ha hf_bdd hR hf_pos hlow hhigh hσ'
  obtain ⟨k', hk'1, hk'2, hk'3⟩ := cellCoeff_ne_zero_time ha hg_bdd hR hg_pos hlow hhigh hτ'
  refine siteInfDist_ge_of_time_coords hk'3 hk3 ?_ ?_
  · push_cast
    omega
  · rw [hN0]
    push_cast
    omega

/-! ## Section 3. The three numbers at symbols at positive times -/

/-- **(3) `rungPairing_topTerm_abs_le_of_supports`.** THE TERM OF THE TOP LEVEL OF THE PAIRING OF
    TWO SYMBOLS AT POSITIVE TIMES: under the hypotheses of `rungPairing_topTerm_abs_le` on the
    rung, for symbols supported in `|v| ≤ R` at times at least `t₀` with
    `(topReach + 2) a_m ≤ t₀` and `R + (topReach + 2) a_m < n a_m`, the term is at most
    `‖θx‖₁ ‖y‖₁ (2 |Z|)² (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem rungPairing_topTerm_abs_le_of_supports {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    (F : FaithfulGaugeCarrier G₂ 2) (hplaq : F.wilsonPlaq = chi)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ < m) (hT : TopDecayAt a δ L D ρ p B (β_sc m))
    {aSeq : ℕ → ℝ} (haS : aSeq (m - s₁ - 1) = a * β_sc m)
    (hside : β_sc m ≤ (twoLoopTorusSide M₁ K m : ℝ))
    (hv : (Fintype.card (Site4D (scaleBox4D (m - s₁ - 1)
      (cube4 (uvCoarseSide M₁ K s₁ m)))) : ℝ) ≤ Real.exp (ρ * β_sc m))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β_sc m)) (x y : Sym)
    {R t₀ : ℝ} (hR : 0 < R)
    (hx_bdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hx_pos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hy_bdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hy_pos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((topReach D B L (β_sc m) J + 2 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + ((topReach D B L (β_sc m) J + 2 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) :
    |rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm.le
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U))
        (rungSmeared F ℓ_conf M₁ K β_sc m y) (m - s₁ - 1)| ≤
      (∫ v : Spacetime4, ‖reflFn x.1 v‖) * (∫ v : Spacetime4, ‖y.1 v‖) *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2 *
          (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2) *
          (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m)))) := by
  have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m :=
    (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 m
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have hsep : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) y.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ := fun σ τ hσ hτ ↦ by
    have h := siteInfDist_ge_of_cellCoeffR_refl_ne_zero hN0 ha_pos hR hx_bdd hx_pos hy_bdd
      hy_pos hlow hhigh hσ hτ
    omega
  have h1 := rungPairing_topTerm_abs_le F hplaq hℓ M₁ K β_sc hsm hT haS hside hv hJ x y hsep
  have hE : 0 ≤ |canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2 *
      (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2) *
      (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m))) := by positivity
  have hsx := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) (reflFn x.1)
  have hsy := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) y.1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hsx hsy (Finset.sum_nonneg fun τ _ ↦ abs_nonneg _)
      ((Finset.sum_nonneg fun σ _ ↦ abs_nonneg _).trans hsx)) hE)

/-- **(3) `rungStressPairing_topTerm_abs_le_of_supports`.** THE TERM OF THE TOP LEVEL OF THE
    PAIRING OF THE STRESS FIELD OF A SYMBOL AT POSITIVE TIMES WITH ITSELF: under the hypotheses
    of `rungPairing_topTerm_abs_le_of_supports`, the term is at most
    `‖θx‖₁ ‖x‖₁ (6 |Z|)² (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem rungStressPairing_topTerm_abs_le_of_supports {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    (F : FaithfulGaugeCarrier G₂ 2) (hplaq : F.wilsonPlaq = chi)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ < m) (hT : TopDecayAt a δ L D ρ p B (β_sc m))
    {aSeq : ℕ → ℝ} (haS : aSeq (m - s₁ - 1) = a * β_sc m)
    (hside : β_sc m ≤ (twoLoopTorusSide M₁ K m : ℝ))
    (hv : (Fintype.card (Site4D (scaleBox4D (m - s₁ - 1)
      (cube4 (uvCoarseSide M₁ K s₁ m)))) : ℝ) ≤ Real.exp (ρ * β_sc m))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β_sc m)) (x : Sym)
    {R t₀ : ℝ} (hR : 0 < R)
    (hx_bdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hx_pos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((topReach D B L (β_sc m) J + 2 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + ((topReach D B L (β_sc m) J + 2 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) :
    |rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm.le
        (fun U ↦ rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U))
        (rungStress F ℓ_conf M₁ K m x) (m - s₁ - 1)| ≤
      (∫ v : Spacetime4, ‖reflFn x.1 v‖) * (∫ v : Spacetime4, ‖x.1 v‖) *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6 *
          (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6) *
          (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m)))) := by
  have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m :=
    (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 m
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have hsep : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ := fun σ τ hσ hτ ↦ by
    have h := siteInfDist_ge_of_cellCoeffR_refl_ne_zero hN0 ha_pos hR hx_bdd hx_pos hx_bdd
      hx_pos hlow hhigh hσ hτ
    omega
  have h1 := rungStressPairing_topTerm_abs_le F hplaq hℓ M₁ K β_sc hsm hT haS hside hv hJ x
    hsep
  have hE : 0 ≤ |canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6 *
      (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6) *
      (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m))) := by positivity
  have hsx := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) (reflFn x.1)
  have hsy := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) x.1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hsx hsy (Finset.sum_nonneg fun τ _ ↦ abs_nonneg _)
      ((Finset.sum_nonneg fun σ _ ↦ abs_nonneg _).trans hsx)) hE)

/-- **(3) `rungStressThird_topTerm_abs_le_of_supports`.** THE TERM OF THE TOP LEVEL OF THE THIRD
    CUMULANT OF THE REFLECTED PAIR OF TWO SYMBOLS WITH THE STRESS FIELD OF A THIRD, FOR SYMBOLS
    AT POSITIVE TIMES: under the hypotheses of `rungPairing_topTerm_abs_le_of_supports` for the
    three symbols, the term is at most
    `‖θx₀‖₁ ‖θx₁‖₁ ‖x₂‖₁ (6 |Z|) (2 |Z|)² (4 (1 / 2) ^ J + 2 exp (-(p β)))`. -/
theorem rungStressThird_topTerm_abs_le_of_supports {a δ L : ℝ} {D : ℕ} {ρ p : ℝ} {B : ℕ}
    (F : FaithfulGaugeCarrier G₂ 2) (hplaq : F.wilsonPlaq = chi)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {s₁ m : ℕ} (hsm : s₁ < m) (hT : TopDecayAt a δ L D ρ p B (β_sc m))
    {aSeq : ℕ → ℝ} (haS : aSeq (m - s₁ - 1) = a * β_sc m)
    (hside : β_sc m ≤ (twoLoopTorusSide M₁ K m : ℝ))
    (hv : (Fintype.card (Site4D (scaleBox4D (m - s₁ - 1)
      (cube4 (uvCoarseSide M₁ K s₁ m)))) : ℝ) ≤ Real.exp (ρ * β_sc m))
    {J : ℕ} (hJ : (J : ℝ) + 1 ≤ Real.exp (δ * β_sc m)) (x₀ x₁ x₂ : Sym)
    {R t₀ : ℝ} (hR : 0 < R)
    (h0_bdd : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (h0_pos : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (h1_bdd : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (h1_pos : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (h2_bdd : ∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (h2_pos : ∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((topReach D B L (β_sc m) J + 2 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + ((topReach D B L (β_sc m) J + 2 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) :
    |rungLevelCov F.wilsonPlaq aSeq (β_sc m) M₁ K hsm.le
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) *
          rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))
        (rungStress F ℓ_conf M₁ K m x₂) (m - s₁ - 1)| ≤
      (∫ v : Spacetime4, ‖reflFn x₀.1 v‖) * (∫ v : Spacetime4, ‖reflFn x₁.1 v‖) *
        (∫ v : Spacetime4, ‖x₂.1 v‖) *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6 *
          (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2 *
            (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2)) *
          (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m)))) := by
  have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m :=
    (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 m
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have hsep₀ : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x₀.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₂.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ := fun σ τ hσ hτ ↦ by
    have h := siteInfDist_ge_of_cellCoeffR_refl_ne_zero hN0 ha_pos hR h0_bdd h0_pos h2_bdd
      h2_pos hlow hhigh hσ hτ
    omega
  have hsep₁ : ∀ σ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (reflFn x₁.1) σ ≠ 0 →
      cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₂.1 τ ≠ 0 →
      2 * topReach D B L (β_sc m) J + 4 ≤ siteInfDist τ σ := fun σ τ hσ hτ ↦ by
    have h := siteInfDist_ge_of_cellCoeffR_refl_ne_zero hN0 ha_pos hR h1_bdd h1_pos h2_bdd
      h2_pos hlow hhigh hσ hτ
    omega
  have h1 := rungStressThird_topTerm_abs_le F hplaq hℓ M₁ K β_sc hsm hT haS hside hv hJ
    x₀ x₁ x₂ hsep₀ hsep₁
  have hE : 0 ≤ |canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 6 *
      (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2 *
        (|canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m| * 2)) *
      (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β_sc m))) := by positivity
  have hs0 := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) (reflFn x₀.1)
  have hs1 := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) (reflFn x₁.1)
  have hs2 := sum_abs_cellCoeffR_le (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) x₂.1
  have hn0 : 0 ≤ ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (reflFn x₀.1) σ| := Finset.sum_nonneg fun σ _ ↦ abs_nonneg _
  have hn1 : 0 ≤ ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (reflFn x₁.1) σ| := Finset.sum_nonneg fun σ _ ↦ abs_nonneg _
  have hn2 : 0 ≤ ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      |cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        x₂.1 τ| := Finset.sum_nonneg fun τ _ ↦ abs_nonneg _
  have h01 := mul_le_mul hs0 hs1 hn1 (hn0.trans hs0)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h01 hs2 hn2 ((mul_nonneg hn0 hn1).trans h01)) hE)

end

end Aperanton.TermOfTheTopLevelOfTheThreeNumbersOfARungForSymbolsAtPositiveTimes4D
