/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
import Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
/-!
# The third order of a level on a region from the level below and the mean of its far configurations

Namespace
`Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`NearMinimum`, `SmallWeight`, `offDist`, `freeDirs` (root 2759): a point near a minimum of a
potential of group fields and the weight of the configurations far from it; `potMean` (root 2680);
`BackDir`, `backPoint`, `backGauge`, `exists_backDir`, `chainBase_of_backDir` (the module of the
background of a coarse field); `ChainBase`, `greenNum`, `powGreen`, `chainGap`, `sizeNum` (root
2798): the finite problem about a base point; `TreeBounds`, `TurnedBase`, `thirdMain`, `thirdRest`,
`crudeSum`, `thirdNum` (the module of the third derivative of a chain in the tree form);
`HasLifts`, `abs_third_links_le` (the module of the third derivative at three coarse links).

## What it proves

1. `freeBall`, `potential_ge_in_ball`, `smallWeight_of_cost`: THE WEIGHT OF THE CONFIGURATIONS
   FARTHER THAN `s` FROM A POINT NEAR A MINIMUM, FROM THE MEAN OF THE ONES OFF A FIXED BALL: the
   potential enters through its slope and its second derivative at the fields of the ball alone.
   `potMean_ballCompl_mono`: the mean of the configurations off a ball about a nearby point.
2. `StepNumbers`: THE NUMBERS OF A STEP THROUGH `m` LEVELS at a sharpness and the inequalities
   between them. `chainBase_of_numbers`: the background of the coarse field is then a base point of
   the chain with a small slope.
3. `exists_point_of_base`, `turnedBase_of_near`, `exists_stepPoint`: THE POINT OF A STEP: near the
   background there is a configuration near a minimum of the joint potential along the free links,
   where the hypotheses of the third order hold with the gauge of the background, and where every
   coarse link at a depth of the region has its exact lifts.
4. `abs_third_region_le`: THE THIRD ORDER OF A LEVEL ON A REGION: at three coarse links at the depth
   `D` of the region the third derivative of the free energy of the finer fields is at most

       thirdMain + thirdRest (1 + R₀) ^ 40

   times the tree form of the three places, from the local bounds of the level `m` steps below, its
   form at the unit field, and one number: the mean of the configurations with a free link farther
   than `b₀` from the background.

## The row

Root 2759 has the derivatives of a free energy near a minimum from the weight of the far
configurations, root 2798 the nearly critical point near a base point, root 2804 the contraction of
the third order along three lifts. Joined here for a region of a ladder: the far configurations
enter through one mean over the configurations off a ball about an explicit background, the form in
which the cost of a rough place is stated.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2`, `m = 3765` (`qa_const.cjs` beside the module's text in the
working folder): `greenNum = 10 ^ 51631`, `powGreen = 10 ^ 269926`,
`chainGap = 10 ^ (-51632)`. AGAINST THE QUANTITIES THEY ARE USED WITH: the inequalities of
`StepNumbers` hold in the order `m`, the rate `θ`, the constant of the third order, the radius
`r₀`, the sharpness (the module of the order of the constants); the slope `t` is of the order
of the logarithm of the sharpness over the sharpness and of `r₀ θ`, so the point stays in the
ball.

## The controls

`V = 1`: the background is the unit field. `S` the set of all links: no free link, the free
energy is the potential. `e` small: `thirdRest` reads the radius `s` alone. The mean of the
far configurations at `b₀` as large as the group is zero.

## The field it works towards

The member `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.82 and 24.83) on a region of every level. With it the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root
2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`freeBall`; `potential_ge_in_ball`; `smallWeight_of_cost`; `potMean_ballCompl_mono`;
`exists_potential_drop`; `StepNumbers`; `lowMat_pair_sums`; `chainBase_of_numbers`;
`near_base_of_near`; `turnedBase_of_near`; `exists_point_of_base`; `exists_stepPoint`;
`abs_third_region_le`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every family of lattices whose sides
double from level to level, with `2 ^ m n₀ ≤ N ≤ Λ 2 ^ m n₀`, `1 ≤ n₀`, `12 ≤ m`, at the
finest one; every set of frozen links that holds the trees of the blocks; every coarse field
with a background; the mean of the far configurations is a hypothesis with its number
`e ^ 3 / 2`.
-/

set_option autoImplicit false

namespace Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
open Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_add potMean potMean_add)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn paramFree)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D (SmallWeight)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField fieldRoot)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs offDist indicator_one_mem bddMeas_indicator potMean_le_of_le potMean_indicator_le
    contDiff_slice exists_segment expSegment_lower measure_freeBall smallBallLog smallBallConst
    smallBallConst_nonneg smallBallLog_le NearMinimum bddMeas_potential potential_ball_le
    measurableSet_near)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential contDiff_chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (chainConst)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D (traceSize)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (liftAmp liftRate liftRate_pos liftRate_le)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
  (tailSum)
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
open Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
open Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
open Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D

/-! ## Section 1. The weight of the configurations off the ball from the mean of the far ones -/

section Cost

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J] [DecidableEq J]

/-- The configurations with every free link within `b` of the one of `U₀`. -/
def freeBall (S : Finset J) (U₀ : J → carrierRange L) (b : ℝ) : Set (J → carrierRange L) :=
  {U | ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ b}

variable {L}

/-- **The potential from below at a configuration of the ball farther than `s`** from a point near a
    minimum: the slope and the second derivative at the fields of the ball are enough. -/
theorem potential_ge_in_ball {S : Finset J}
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {U₀ : J → carrierRange L} {b g lam Lam h : ℝ} (H : NearMinimum L S Q U₀ b g lam Lam h)
    (hlam : 0 < lam) (hbL : b < expSurjDelta L) {s : ℝ} (hs : 0 ≤ s) {U : J → carrierRange L}
    (hU : U ∈ freeBall L S U₀ b) (hsU : s < offDist L S U₀ U) :
    Q (unitOn S (matrixHom L) U₀) + (lam / 4 * s ^ 2 - g ^ 2 / lam) ≤
      Q (unitOn S (matrixHom L) U) := by
  have hn : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ b := hU
  obtain ⟨x, hx, h1, -, h3, h4⟩ := exists_segment L S hbL hn
  have k := expSegment_lower hQ (unitOn S (matrixHom L) U₀) x (c := lam * fieldRoot x ^ 2)
    fun t ht ↦ by
      obtain ⟨V, hV1, hV2⟩ := h4 t ht
      rw [← hV1]
      exact H.lower V hV2 x hx
  have k2 := (abs_le.mp (H.slope x hx)).1
  have k3 : g * fieldRoot x - lam / 4 * fieldRoot x ^ 2 ≤ g ^ 2 / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith [sq_nonneg (g - lam / 2 * fieldRoot x)]
  have k5 : lam / 4 * s ^ 2 ≤ lam / 4 * fieldRoot x ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (hsU.le.trans h1) 2) (by positivity)
  rw [h3]
  linarith

/-- **THE WEIGHT OF THE CONFIGURATIONS FARTHER THAN `s` FROM A POINT NEAR A MINIMUM, FROM THE MEAN
    OF THE ONES OFF A FIXED BALL.** The potential enters through its slope and its second
    derivative at the fields of the ball of the radius `b`, at the sharpness `k`; off the ball the
    mean of the indicator is at most half of the bound. -/
theorem smallWeight_of_cost {S : Finset J}
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {U₀ : J → carrierRange L} {b Γ c Λ k h : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbL : b < expSurjDelta L) (hΓ : 0 ≤ Γ) (hc : 0 < c) (hΛ : 0 ≤ Λ) (hk : 1 ≤ k)
    (H : NearMinimum L S Q U₀ b (Γ * Real.sqrt k) (c * k) (Λ * k) h) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (p : ℕ) {s W : ℝ}
    (hW : (Sᶜ.card : ℝ) * (smallBallConst L * (1 + Real.log k + Real.log (1 / b)) + 2 * Γ + 2 * Λ) +
      (p : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W) (hs : 0 ≤ s)
    (hs2 : 4 / (c * k) * (W + Γ ^ 2 / c) ≤ s ^ 2)
    (hcost : potMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ Q (unitOn S (matrixHom L) U))
      ((freeBall L S U₀ b)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ e ^ p / 2) :
    SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ Q (unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e p := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hq : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk
  have hq0 : 0 < Real.sqrt k := zero_lt_one.trans_le hq
  have hr0 : 0 < b / Real.sqrt k := div_pos hb hq0
  have hrb : b / Real.sqrt k ≤ b := div_le_self hb.le hq
  have hn0 : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := Nat.cast_nonneg _
  have hsn : Real.sqrt (Sᶜ.card : ℝ) ≤ (Sᶜ.card : ℝ) := by
    rcases Nat.eq_zero_or_pos Sᶜ.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.sqrt_zero]
    · have h1 : (1 : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast h0
      exact Real.sqrt_le_iff.mpr ⟨hn0, by nlinarith⟩
  have hsq : Real.sqrt (Sᶜ.card : ℝ) ^ 2 = (Sᶜ.card : ℝ) := Real.sq_sqrt hn0
  have hlogr : Real.log (1 / (b / Real.sqrt k)) ≤ Real.log k + Real.log (1 / b) := by
    have h1 : 1 / (b / Real.sqrt k) = Real.sqrt k * (1 / b) := by
      field_simp
    rw [h1, Real.log_mul hq0.ne' (one_div_pos.mpr hb).ne', Real.log_sqrt hk0.le]
    have := Real.log_nonneg hk
    linarith
  have hball : (Sᶜ.card : ℝ) * smallBallLog L (b / Real.sqrt k) ≤
      (Sᶜ.card : ℝ) * (smallBallConst L * (1 + Real.log k + Real.log (1 / b))) := by
    refine mul_le_mul_of_nonneg_left ((smallBallLog_le L hr0 (hrb.trans hb1)).trans ?_) hn0
    refine mul_le_mul_of_nonneg_left ?_ (smallBallConst_nonneg L)
    linarith
  have h1 : 2 * (Γ * Real.sqrt k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) ≤
      (Sᶜ.card : ℝ) * (2 * Γ) := by
    have e1 : 2 * (Γ * Real.sqrt k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) =
        2 * Γ * (b * Real.sqrt (Sᶜ.card : ℝ)) := by
      field_simp
    rw [e1, mul_comm (Sᶜ.card : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hb1).trans hsn
  have h2 : 2 * (Λ * k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 ≤
      (Sᶜ.card : ℝ) * (2 * Λ) := by
    have e1 : 2 * (Λ * k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 =
        2 * Λ * (b ^ 2 * (Sᶜ.card : ℝ)) := by
      rw [mul_pow, hsq, div_pow, Real.sq_sqrt hk0.le]
      field_simp
    rw [e1, mul_comm (Sᶜ.card : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_left hn0 (pow_le_one₀ hb.le hb1)
  have h3 : (Γ * Real.sqrt k) ^ 2 / (c * k) = Γ ^ 2 / c := by
    rw [mul_pow, Real.sq_sqrt hk0.le]
    field_simp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = c * k / 4 * s ^ 2 - (Γ * Real.sqrt k) ^ 2 / (c * k) := ⟨_, rfl⟩
  have h4 : W ≤ D := by
    have h5 := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ c * k / 4)
    have h6 : c * k / 4 * (4 / (c * k) * (W + Γ ^ 2 / c)) = W + Γ ^ 2 / c := by
      field_simp
    rw [h6] at h5
    rw [hD, h3]
    linarith
  have h7 : Real.log (1 / e) = -Real.log e := by rw [one_div, Real.log_inv]
  -- the configurations of the ball farther than `s`
  obtain ⟨hm, hv⟩ := measure_freeBall L S U₀ hr0
  obtain ⟨hmb, -⟩ := measure_freeBall L S U₀ hb
  have hpos : 0 < (Measure.pi fun _ : J ↦ probHaar (carrierRange L)).real
      {U : J → carrierRange L | ∀ j ∉ S,
        frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ b / Real.sqrt k} := by
    rw [hv]
    exact Real.exp_pos _
  obtain ⟨A, hA⟩ : ∃ A : Set (J → carrierRange L),
    A = {U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact (measurableSet_near L S U₀ s).compl
  have hBm : MeasurableSet (freeBall L S U₀ b) := hmb
  have hin : ∀ U ∈ A ∩ freeBall L S U₀ b,
      Q (unitOn S (matrixHom L) U₀) + D ≤ Q (unitOn S (matrixHom L) U) := fun U hU ↦ by
    have hU1 : U ∈ {U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ := by
      rw [← hA]
      exact hU.1
    have hU2 : ¬offDist L S U₀ U ≤ s := hU1
    rw [hD]
    exact potential_ge_in_ball hQ H (mul_pos hc hk0) hbL hs hU.2 (not_le.mp hU2)
  have hnear : potMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ Q (unitOn S (matrixHom L) U))
      ((A ∩ freeBall L S U₀ b).indicator fun _ ↦ (1 : ℝ)) ≤ e ^ p / 2 := by
    refine (potMean_indicator_le (bddMeas_potential L S hQ) (hAm.inter hBm) hm hin
      (fun U hU ↦ potential_ball_le L hQ H (by positivity) (by positivity) hbL hr0.le hrb hU)
        hpos).trans ?_
    have h8 : e ^ p / 2 = Real.exp ((p : ℝ) * Real.log e - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log zero_lt_two, ← Real.log_pow, Real.exp_log (pow_pos he p)]
    rw [hv, ← Real.exp_sub, h8]
    refine Real.exp_le_exp.mpr ?_
    rw [h7] at hW
    linarith
  -- the two parts
  have hfar := bddMeas_indicator (A := (freeBall L S U₀ b)ᶜ) hBm.compl
  have hnr := bddMeas_indicator (A := A ∩ freeBall L S U₀ b) (hAm.inter hBm)
  have hle : ∀ U, A.indicator (fun _ ↦ (1 : ℝ)) U ≤
      (A ∩ freeBall L S U₀ b).indicator (fun _ ↦ (1 : ℝ)) U +
        (freeBall L S U₀ b)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    by_cases hUA : U ∈ A
    · by_cases hUB : U ∈ freeBall L S U₀ b
      · rw [Set.indicator_of_mem hUA,
          Set.indicator_of_mem (show U ∈ A ∩ freeBall L S U₀ b from ⟨hUA, hUB⟩)]
        exact le_add_of_nonneg_right (indicator_one_mem _ U).1
      · rw [Set.indicator_of_mem hUA, Set.indicator_of_mem (show U ∈ (freeBall L S U₀ b)ᶜ from hUB)]
        exact le_add_of_nonneg_left (indicator_one_mem _ U).1
    · rw [Set.indicator_of_notMem hUA]
      exact add_nonneg (indicator_one_mem _ U).1 (indicator_one_mem _ U).1
  rw [← hA]
  exact
    { meas := bddMeas_indicator hAm
      nonneg := fun U ↦ (indicator_one_mem _ U).1
      le_one := fun U ↦ (indicator_one_mem _ U).2
      pos := he
      small := he1
      mean := by
        have k1 := potMean_le_of_le (μ := Measure.pi fun _ : J ↦ probHaar (carrierRange L))
          (bddMeas_potential L S hQ) (bddMeas_indicator hAm) (bddMeas_add hnr hfar) hle
        rw [potMean_add _ (bddMeas_potential L S hQ) hnr hfar] at k1
        linarith }

/-- The mean of the configurations off the ball about a point near `U₀`, from the one about `U₀`. -/
theorem potMean_ballCompl_mono {S : Finset J}
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {U₀ U₁ : J → carrierRange L} {b₀ b d : ℝ} (hb₀ : 0 < b₀) (hb : 0 < b)
    (h : ∀ j, frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ d) (hbd : b₀ + d ≤ b) :
    potMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (fun U ↦ Q (unitOn S (matrixHom L) U))
        ((freeBall L S U₁ b)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      potMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (fun U ↦ Q (unitOn S (matrixHom L) U))
        ((freeBall L S U₀ b₀)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have m0 : MeasurableSet (freeBall L S U₀ b₀) := (measure_freeBall L S U₀ hb₀).1
  have m1 : MeasurableSet (freeBall L S U₁ b) := (measure_freeBall L S U₁ hb).1
  refine potMean_le_of_le (bddMeas_potential L S hQ) (bddMeas_indicator m1.compl)
    (bddMeas_indicator m0.compl) fun U ↦ ?_
  by_cases hU : U ∈ freeBall L S U₀ b₀
  · have hU0 : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ b₀ := hU
    have hU1 : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₁ j).1.1) ≤ b := fun j hj ↦ by
      have e1 : (U j).1.1 - (U₁ j).1.1 =
          ((U j).1.1 - (U₀ j).1.1) + -((U₁ j).1.1 - (U₀ j).1.1) := by abel
      rw [e1]
      refine (frobNorm_add_le _ _).trans ?_
      rw [frobNorm_neg]
      exact (add_le_add (hU0 j hj) (h j)).trans hbd
    have hU2 : U ∈ freeBall L S U₁ b := hU1
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hU2)]
    exact (indicator_one_mem _ U).1
  · rw [Set.indicator_of_mem (show U ∈ (freeBall L S U₀ b₀)ᶜ from hU)]
    exact (indicator_one_mem _ U).2

/-- The potential is bounded from below on the configurations of the group. -/
theorem exists_potential_drop (S : Finset J)
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (U₀ : J → carrierRange L) : ∃ h₀ : ℝ, h₀ ≤ 0 ∧ ∀ U : J → carrierRange L,
      Q (unitOn S (matrixHom L) U₀) + h₀ ≤ Q (unitOn S (matrixHom L) U) := by
  obtain ⟨-, M, hM⟩ := bddMeas_potential L S hQ
  refine ⟨-(2 * |M|), by linarith [abs_nonneg M], fun U ↦ ?_⟩
  have k1 : |Q (unitOn S (matrixHom L) U₀)| ≤ |M| := (hM U₀).trans (le_abs_self M)
  have k2 : |Q (unitOn S (matrixHom L) U)| ≤ |M| := (hM U).trans (le_abs_self M)
  linarith [(abs_le.mp k1).2, (abs_le.mp k2).1]

end Cost

/-! ## Section 2. The point of a step: near a minimum, turned close to the unit, with its lifts -/

section Point

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **THE NUMBERS OF A STEP THROUGH `m` LEVELS** at the sharpness `κ`: `c`, `σ`, `τ`, `ν` those of
    the background of the coarse field (`BackDir`), `ϑ` the radius of the kernels, `ρ` the
    distance of the turned finest fields from the unit, `δ` the radius about the background, `n`
    the number of the error of the second order of the finest level, `Rm`, `R₁` the rates of the
    kernels at the orders two and one, `t` the slope over `κ`, `b₀` the radius of the ball of the
    cost and `b₂` the one about the point near the minimum. -/
structure StepNumbers (L : IsCompactConnectedSimpleLieGroup G) (amin amax C b₁ a₀ κ ε r₀ B₃ : ℝ)
    (b : ℕ → ℝ) (m : ℕ) (c σ τ ν ϑ ρ δ n Rm R₁ t b₀ b₂ : ℝ) : Prop where
  kernel : KernelBounds L C b₁ a₀
  sharp : ∀ j, a₀ ≤ κ * b j
  small_dir : 2 * σ + c ≤ 1 / 2
  radius : 1920 * ϑ ≤ b₁
  delta_nonneg : 0 ≤ δ
  size : c + δ ≤ ϑ
  moved : τ + 2 * (2 * σ + c) ^ 2 + δ ≤ ρ
  moved_radius : ρ < expSurjDelta L
  moved_level : 2 * ρ ≤ r₀
  err_nonneg : 0 ≤ ε
  err : nearNum κ ε (towerPow amin amax) σ B₃ ρ ≤ n
  second : ∀ j, secondRate C ϑ (fun j ↦ κ * b j) j ≤ Rm
  second_nonneg : 0 ≤ Rm
  first : ∀ j, C * (1 + Real.log (κ * b j)) ≤ R₁
  gap : 88519680 * Rm * 3 ^ m + n * 128 ≤ chainGap amin amax m * κ
  weight : powGreen amin amax m / κ * (sizeNum m * Rm + n * (2 ^ 20 * 256)) ≤ 1 / 2
  slope_nonneg : 0 ≤ t
  slope : 15361 * R₁ + κ * ν + 15361 * (Rm * (1921 * c)) + n * 128 * c ≤ κ * t
  ball_pos : 0 < b₀
  ball : b₂ = b₀ + 2 * greenNum amin amax m * t
  ball_delta : 2 * b₂ + 2 * greenNum amin amax m * t ≤ δ
  ball_radius : b₂ < expSurjDelta L

section Generic

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {amin amax C b₁ a₀ κ ε r₀ B₂ B₃ Mf : ℝ}
  {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)} {c σ τ ν ϑ ρ δ n Rm R₁ t b₀ b₂ : ℝ}
  {q e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
  {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {V : Link4D (N k) → carrierRange L}
  {X : (Link4D (N k) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (ChainIdx N k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
  {ψ : Site4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}

/-- The rows, the columns and the sums against the weight of the error of the finest level. -/
theorem lowMat_pair_sums {x n : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n) (k m : ℕ) :
    (∀ i, ∑ j, lowMat N k m (fun i j ↦ x * pairPow 20 i.1 j.1) i j ≤ n * 128) ∧
      (∀ j, ∑ i, lowMat N k m (fun i j ↦ x * pairPow 20 i.1 j.1) i j ≤ n * 128) ∧
      ∀ p i, ∑ l, lowMat N k m (fun i j ↦ x * pairPow 20 i.1 j.1) i l * chainPow N k m p l ≤
        n * (2 ^ 20 * 256) * chainPow N k m p i :=
  ⟨fun i ↦ (sum_lowMat_pair_row_le hx k m i).trans
      (mul_le_mul_of_nonneg_right hxn (by norm_num)),
    fun j ↦ (sum_lowMat_pair_col_le hx k m j).trans
      (mul_le_mul_of_nonneg_right hxn (by norm_num)),
    fun p i ↦ (sum_lowMat_pair_chainPow_le hx k m p i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxn (by norm_num)) (chainPow_pos N k m p i).le)⟩

/-- **The background is a base point of the chain, with a slope at most `κ t`.** -/
theorem chainBase_of_numbers (h0 : 0 < amin) (h01 : amin ≤ amax)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hκ : 0 < κ)
    (hX : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ b m c σ τ ν ϑ ρ δ n Rm R₁ t b₀ b₂)
    (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃)
    (hqQ : ∀ i j, |q i j| ≤ towerPow amin amax * pairPow 20 i.1 j.1)
    (hq : ∀ i j, q i j = q j i)
    (hform : NearMat L F 1 κ q fun i j ↦ κ * ε * pairPow 20 i.1 j.1) :
    ChainBase L N C b₁ a₀ κ b k m S F q
        (fun i j ↦ nearNum κ ε (towerPow amin amax) σ B₃ ρ * pairPow 20 i.1 j.1) V
        (backPoint hX) ϑ δ ∧
      ∀ y : freeDirs L S, |rightDer y.1 (fun u ↦ chainPotential N (fun j ↦ κ * b j) Rt
          (matrixHom L) k m F (carrierMatField L V, u))
        (unitOn S (matrixHom L) (backPoint hX))| ≤ κ * t * ∑ j, frobNorm (y.1 j) := by
  have hc0 := hX.sizeNonneg
  obtain ⟨base, slope⟩ := chainBase_of_backDir hX hN hn.small_dir hn.kernel hn.sharp hn.radius
    hn.delta_nonneg hn.size hF.gauge hF.three hB₃ hn.moved hn.moved_radius hn.moved_level hκ.le
    (towerPow_nonneg h0 h01) hn.err_nonneg hqQ hform
  refine ⟨base, fun y ↦ ?_⟩
  refine (slope hq hn.first hn.second hn.second_nonneg y.1 y.2).trans ?_
  have hY0 : 0 ≤ ∑ j, frobNorm (y.1 j) := Finset.sum_nonneg fun j _ ↦ frobNorm_nonneg _
  have k1 : ∑ j, ‖y.1 j‖ = ∑ j, frobNorm (y.1 j) :=
    Finset.sum_congr rfl fun j _ ↦ ringNorm_eq_frobNorm _
  rw [k1]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hn.slope) hY0
  have k2 : nearNum κ ε (towerPow amin amax) σ B₃ ρ * 128 * c ≤ n * 128 * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn.err (by norm_num)) hc0
  linarith

omit [∀ k μ, NeZero (N k μ)] in
/-- A configuration near a point that is near the base point is near the base point. -/
theorem near_base_of_near {U₀ U₁ U : ChainIdx N k m → carrierRange L} {d x δ : ℝ}
    (h1 : ∀ j, frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ d) (hd : x + d ≤ δ)
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₁ j).1.1) ≤ x) :
    ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ := fun j hj ↦ by
  have e1 : (U j).1.1 - (U₀ j).1.1 =
      ((U j).1.1 - (U₁ j).1.1) + ((U₁ j).1.1 - (U₀ j).1.1) := (sub_add_sub_cancel _ _ _).symm
  rw [e1]
  exact (frobNorm_add_le _ _).trans ((add_le_add (hU j hj) (h1 j)).trans hd)

/-- **The hypotheses of the third order at a point near the background**, with the gauge change of
    the background. -/
theorem turnedBase_of_near {d : ℝ} (hX : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (base : ChainBase L N C b₁ a₀ κ b k m S F q e V (backPoint hX) ϑ δ)
    (hs : 2 * σ + c ≤ 1 / 2) (hδ : 0 ≤ δ) (hρ : τ + 2 * (2 * σ + c) ^ 2 + δ ≤ r₀)
    (hle : ∀ j, κ * b j ≤ amax) (hF : TreeBounds L F r₀ B₂ B₃ Mf)
    {U₁ : ChainIdx N k m → carrierRange L}
    (h1 : ∀ j, frobNorm ((U₁ j).1.1 - (backPoint hX j).1.1) ≤ d) (hd : 2 * b₂ + d ≤ δ) :
    TurnedBase L N C b₁ a₀ amax (fun j ↦ κ * b j) k m S F r₀ B₂ B₃ Mf V U₁ ϑ b₂ σ
      (backGauge hX) where
  kernel := base.kernel
  sharp := base.sharp
  sharp_le := hle
  radius_nonneg := base.radius_nonneg
  radius := base.radius
  level := hF
  near := fun _ hU ↦ nearUnit_of_chainBase base (near_base_of_near h1 hd hU)
  sites := expSites_backGauge hX
  turn := norm_backGauge_sub_one_le hX
  moved := fun _ hU e ↦
    (norm_moved_sub_one_le hX hs hδ (near_base_of_near h1 hd hU) e).trans hρ

end Generic

variable {amin amax C b₁ a₀ κ ε r₀ B₂ B₃ Mf : ℝ} {bSeq : ℕ → ℝ}
  {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m : ℕ}
  {c σ τ ν ϑ ρ δ n Rm R₁ t b₀ b₂ : ℝ}
  {F : (Link4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {V : Link4D (scaleBox4D k Nc) → carrierRange L}
  {X : (Link4D (scaleBox4D k Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
  {ψ : Site4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}

/-- **A point near a minimum from a base point with a small slope**: the bound at every other
    configuration that the construction asks is the trivial one, by compactness. -/
theorem exists_point_of_base {e : Link4D (scaleBox4D (k + m) Nc) →
      Link4D (scaleBox4D (k + m) Nc) → ℝ} {E : ℝ}
    {U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hkm : k + m ≤ r) (hκ : 0 < κ)
    (base : ChainBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) e V U₀ ϑ δ)
    (hR : ∀ j, secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rm)
    (hE1 : ∀ i, ∑ j, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hE2 : ∀ j, ∑ i, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hsmall : 88519680 * Rm * 3 ^ m + E ≤ chainGap amin amax m * κ) (ht : 0 ≤ t)
    (hslope : ∀ y : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
      |rightDer y.1 (fun u ↦ chainPotential (fun j ↦ scaleBox4D j Nc)
          (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L) k m F (carrierMatField L V, u))
        (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U₀)| ≤
        κ * t * ∑ j, frobNorm (y.1 j)) (hb₀ : 0 < b₀)
    (hbe : b₂ = b₀ + 2 * greenNum amin amax m * t)
    (hδ : 2 * b₂ + 2 * greenNum amin amax m * t ≤ δ) (hbL : b₂ < expSurjDelta L)
    (hb₂ : 0 ≤ b₂) :
    ∃ (U₁ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L) (h' : ℝ),
      (∀ j, frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ 2 * greenNum amin amax m * t) ∧
      NearMinimum L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
        (fun u ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
          (matrixHom L) k m F (carrierMatField L V, u)) U₁ b₂ (Real.sqrt κ)
        ((chainFloor amin amax m - chainGap amin amax m) * κ)
        ((chainRow amin amax m + chainGap amin amax m) * κ) h' := by
  subst hbe
  have hPs := contDiff_slice (contDiff_chainPotential (fun j ↦ scaleBox4D j Nc)
    (fun j ↦ κ * bSeq (r - 1 - j)) Rt (unitaryHom_matrixHom L).cont k m base.smooth)
      (carrierMatField L V)
  obtain ⟨h₀, hh₀, hdrop⟩ := exists_potential_drop
    (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) hPs U₀
  have hfl := chainFloor_pos h0 ((hb 0).1.trans (hb 0).2) m
  have h2 : h₀ - 2 / chainFloor amin amax m ≤ chainFloor amin amax m / 8 * κ *
      (b₀ + 2 * greenNum amin amax m * t) ^ 2 - 2 / chainFloor amin amax m := by
    have k1 : 0 ≤ chainFloor amin amax m / 8 * κ * (b₀ + 2 * greenNum amin amax m * t) ^ 2 := by
      positivity
    linarith
  obtain ⟨U₁, hU1, hU2⟩ := exists_chain_nearMinimum L h0 hb hS hkm hκ base hR hE1 hE2 hsmall ht
    hslope hb₀.le hδ hbL hb₂ le_rfl (fun U _ ↦ hdrop U) le_rfl h2
  exact ⟨U₁, _, hU1, hU2⟩

/-- **THE POINT OF A STEP.** With the numbers of a step, a background of the coarse field and the
    local bounds of the level at the end of the chain with its form at the unit field: within
    `2 greenNum t` of the background there is a configuration near a minimum of the joint potential
    along the free links, at which the hypotheses of the third order hold with the gauge change of
    the background, and at which every coarse link at the distance `D` of the frozen links off the
    trees has its exact lifts. -/
theorem exists_stepPoint (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hm : 1 ≤ m) (hkm : k + m ≤ r) (hκ : 0 < κ)
    (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃)
    (hform : NearMat L F 1 κ (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
      fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    (hX : BackDir L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) V X ψ c σ τ ν)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ (fun j ↦ bSeq (r - 1 - j)) m c σ τ ν ϑ ρ δ n
      Rm R₁ t b₀ b₂) :
    ∃ (U₁ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L) (h' : ℝ),
      (∀ j, frobNorm ((U₁ j).1.1 - (backPoint hX j).1.1) ≤ 2 * greenNum amin amax m * t) ∧
      NearMinimum L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
        (fun u ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
          (matrixHom L) k m F (carrierMatField L V, u)) U₁ b₂ (Real.sqrt κ)
        ((chainFloor amin amax m - chainGap amin amax m) * κ)
        ((chainRow amin amax m + chainGap amin amax m) * κ) h' ∧
      TurnedBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ (κ * amax) (fun j ↦ κ * bSeq (r - 1 - j)) k m
        (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F r₀ B₂ B₃ Mf V U₁ ϑ b₂ σ (backGauge hX) ∧
      ∀ (ℓ₀ : Link4D (scaleBox4D k Nc)) {D : ℝ},
        (∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
          i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
            D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
              (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)) →
        HasLifts (L := L) (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) k m
          (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F V U₁ (liftAmp amin amax)
          (√(chainConst amin amax) * (1 + 24 * m))
          (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax)
          (liftErr amin amax κ Rm (n * (2 ^ 20 * 256)) D m)
          (1 + tailNum amin amax m + liftErr amin amax κ Rm (n * (2 ^ 20 * 256)) D m) ℓ₀ := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hτ0 := hX.nearNonneg
  have hδ0 := hn.delta_nonneg
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hn.moved
  have hd0 : 0 ≤ 2 * greenNum amin amax m * t :=
    mul_nonneg (mul_nonneg zero_le_two (greenNum_nonneg h0 h01 m)) hn.slope_nonneg
  have hb₂ : 0 ≤ b₂ := by
    rw [hn.ball]
    linarith [hn.ball_pos]
  have hnn := nearNum_nonneg (ρ := ρ) hκ.le hn.err_nonneg (towerPow_nonneg h0 h01)
    hX.siteNonneg hB₃ hρ0
  obtain ⟨base, slope⟩ := chainBase_of_numbers h0 h01 (fun _ _ ↦ rfl) hκ hX hn hF hB₃
    (abs_towerKernel_le_pairPow h0 hb (r - (k + m)) (scaleBox4D (k + m) Nc))
    (fun i j ↦ towerKernel_symm (fun j ↦ h0.trans_le (hb j).1) _ _ i j) hform
  obtain ⟨hE1, hE2, hE'⟩ := lowMat_pair_sums (N := fun j ↦ scaleBox4D j Nc) hnn hn.err k m
  obtain ⟨U₁, h', hU1, hU2⟩ := exists_point_of_base h0 hb hS hkm hκ base hn.second hE1 hE2
    hn.gap hn.slope_nonneg slope hn.ball_pos hn.ball hn.ball_delta hn.ball_radius hb₂
  have hmv : τ + 2 * (2 * σ + c) ^ 2 + δ ≤ r₀ := by linarith [hn.moved, hn.moved_level]
  refine ⟨U₁, h', hU1, hU2, turnedBase_of_near hX base hn.small_dir hδ0 hmv
    (fun j ↦ mul_le_mul_of_nonneg_left (hb _).2 hκ.le) hF hU1 hn.ball_delta, fun ℓ₀ D hD ↦ ?_⟩
  exact hasLifts_of_chainBase h0 hb hS hkm (by omega) hm hκ base hn.second_nonneg hn.second hE1
    hn.gap (mul_nonneg (hnn.trans hn.err) (by norm_num)) hE' hn.weight ℓ₀ hD fun j _ ↦
      (hU1 j).trans (by linarith [hn.ball_delta])

/-! ## Section 3. The third order of the next level on a region -/

/-- **THE THIRD ORDER OF A LEVEL ON A REGION, FROM THE LOCAL BOUNDS OF THE LEVEL `m` STEPS BELOW
    AND THE MEAN OF THE FAR CONFIGURATIONS.** The coarse field `V` has a background with the
    numbers of a step; under the law of the finer fields above `V` the mean of the configurations
    with a free link farther than `b₀` from the background is at most `e ^ 3 / 2`; `W` bounds the
    number of the free links times the logarithm of the sharpness, and `s ^ 2` is `W` over the
    sharpness. Then at three coarse links within `R₀` of the first and at the distance `D` of the
    frozen links off the trees the third derivative of the free energy is at most `thirdMain +
    thirdRest (1 + R₀) ^ 40` times the tree form of the three places, in the distances of the
    coarse lattice: the contraction `treeFactor` of the third order of the finer level, the second
    order of the finer level with `treeLow`, the kernels, and the fluctuation. -/
theorem abs_third_region_le (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hm12 : 12 ≤ m) (hkm : k + m ≤ r) (hκ : 1 ≤ κ)
    (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hMf : 0 ≤ Mf)
    (hform : NearMat L F 1 κ (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
      fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    (hX : BackDir L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) V X ψ c σ τ ν)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ (fun j ↦ bSeq (r - 1 - j)) m c σ τ ν ϑ ρ δ n
      Rm R₁ t b₀ b₂) (hb₂ : b₂ ≤ 1) {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀)
    (hNf : ∀ μ, 2 ^ m * n₀ ≤ (scaleBox4D (k + m) Nc μ : ℝ))
    (hΛ : ∀ μ, (scaleBox4D (k + m) Nc μ : ℝ) ≤ Λ * (2 ^ m * n₀))
    (hr₀ : r₀ ≤ treeRadius (liftAmp amin amax) (√(chainConst amin amax) * (1 + 24 * m))
      (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ m)
    (hA : 0 < liftAmp amin amax) {e s W : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hW : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) *
        (smallBallConst L * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 +
          2 * (chainRow amin amax m + chainGap amin amax m)) +
      ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W) (hs : 0 ≤ s) (hsb : s ≤ b₂)
    (hs2 : 4 / ((chainFloor amin amax m - chainGap amin amax m) * κ) *
      (W + 1 ^ 2 / (chainFloor amin amax m - chainGap amin amax m)) ≤ s ^ 2)
    (hcost : potMean (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦
        probHaar (carrierRange L))
      (fun U ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
        (matrixHom L) k m F (carrierMatField L V,
          unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U))
      ((freeBall L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (backPoint hX) b₀)ᶜ.indicator
        fun _ ↦ (1 : ℝ)) ≤ e ^ 3 / 2) {D R₀ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : Link4D (scaleBox4D k Nc)}
    (hD : ∀ ℓ₀ ∈ [ℓ₁, ℓ₂, ℓ₃], ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
        D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i))
    (f₂ : (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) ≤ R₀) (f₃ : (siteInfDist ℓ₁.1 ℓ₃.1 : ℝ) ≤ R₀)
    {c₁ c₂ c₃ : 𝓜} (hc₁ : c₁ ∈ 𝔤) (hc₂ : c₂ ∈ 𝔤) (hc₃ : c₃ ∈ 𝔤) (hn₁ : ‖c₁‖ ≤ 1)
    (hn₂ : ‖c₂‖ ≤ 1) (hn₃ : ‖c₃‖ ≤ 1) {η B : ℝ}
    (hη : η = liftErr amin amax κ Rm (n * (2 ^ 20 * 256)) D m)
    (hBe : B = 1 + tailNum amin amax m + η) :
    |rightDers [atLink ℓ₁ c₁, atLink ℓ₂ c₂, atLink ℓ₃ c₃] (paramFree
        (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦ probHaar (carrierRange L))
        (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L))
        (chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
          (matrixHom L) k m F)) (carrierMatField L V)| ≤
      (thirdMain (liftAmp amin amax) (√(chainConst amin amax) * (1 + 24 * m))
          (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ η σ B
          (C * (κ * amax)) B₂ B₃ m +
        thirdRest (thirdNum C (κ * amax) B₃) (B * tailSum m)
          (crudeSum (traceSize L * (κ * amax)) (B * tailSum m) Mf) s e * (1 + R₀) ^ 40) *
        treeW 20 ℓ₁.1 ℓ₂.1 ℓ₃.1 := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hN : ∀ j μ, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ := fun _ _ ↦ rfl
  have hfl := chainFloor_pos h0 h01 m
  have hgap := chainGap_pos h0 h01 m
  have hgapf := chainGap_le_floor amin amax m
  have hrow := chainRow_pos h0 h01 m
  have hd0 : 0 ≤ 2 * greenNum amin amax m * t :=
    mul_nonneg (mul_nonneg zero_le_two (greenNum_nonneg h0 h01 m)) hn.slope_nonneg
  have hb₂0 : 0 < b₂ := by
    rw [hn.ball]
    linarith [hn.ball_pos]
  obtain ⟨U₁, h', hU1, hmin, hturn, hlift⟩ := exists_stepPoint h0 hb hS (by omega) hkm hκ0 hF hB₃
    hform hX hn
  have hPs := contDiff_slice (contDiff_chainPotential (fun j ↦ scaleBox4D j Nc)
    (fun j ↦ κ * bSeq (r - 1 - j)) Rt (unitaryHom_matrixHom L).cont k m hF.gauge.smooth)
      (carrierMatField L V)
  have hw := smallWeight_of_cost hPs hb₂0 hb₂ hn.ball_radius zero_le_one
    (sub_pos.mpr (by linarith : chainGap amin amax m < chainFloor amin amax m))
    (add_nonneg hrow.le hgap.le) hκ (Γ := 1) (h := h') (by rw [one_mul]; exact hmin) he he1 3
    hW hs hs2
    ((potMean_ballCompl_mono hPs hn.ball_pos hb₂0 hU1 (le_of_eq hn.ball.symm)).trans hcost)
  have hη0 : 0 ≤ η := by
    rw [hη]
    refine liftErr_nonneg h0 h01 hκ0 hn.second_nonneg (mul_nonneg ?_ (by norm_num)) D m
    refine le_trans (nearNum_nonneg (ρ := ρ) hκ0.le hn.err_nonneg (towerPow_nonneg h0 h01)
      hX.siteNonneg hB₃ ?_) hn.err
    have := hX.nearNonneg
    have := hn.delta_nonneg
    exact le_trans (by positivity) hn.moved
  have hBn : 0 ≤ B := by
    rw [hBe]
    have := tailNum_nonneg h0 h01 m
    linarith
  have l : ∀ ℓ₀ ∈ [ℓ₁, ℓ₂, ℓ₃], HasLifts (L := L) (fun j ↦ scaleBox4D j Nc)
      (fun j ↦ κ * bSeq (r - 1 - j)) k m (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F V U₁
      (liftAmp amin amax) (√(chainConst amin amax) * (1 + 24 * m))
      (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) η B ℓ₀ :=
    fun ℓ₀ hℓ ↦ by
      rw [hBe, hη]
      exact hlift ℓ₀ (hD ℓ₀ hℓ)
  have hS1 : 0 ≤ √(chainConst amin amax) * (1 + 24 * (m : ℝ)) := by positivity
  have hG1 : 0 ≤ liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m := by
    unfold liftGaugeNum
    positivity
  exact abs_third_links_le hN hturn hB₂ hB₃ hMf hX.siteNonneg hn₀ hm12 hNf hΛ hA hS1 hG1
    (liftRate_pos h0 h01) (liftRate_le h0 h01) hr₀ hη0 hBn hn.ball_radius hs hsb hw f₂ f₃
    (l ℓ₁ (List.Mem.head _)) (l ℓ₂ (List.Mem.tail _ (List.Mem.head _)))
    (l ℓ₃ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hc₁ hc₂ hc₃ hn₁ hn₂ hn₃

end Point

end

end Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D
