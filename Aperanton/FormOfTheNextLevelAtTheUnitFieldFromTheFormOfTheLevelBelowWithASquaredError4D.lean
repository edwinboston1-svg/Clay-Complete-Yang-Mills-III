/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
import Aperanton.SecondOrderOfTheNextLevelIsItsTowerPlusTheErrorFormAlongTheLiftsUpToASquare4D
/-!
# The form of the next level at the unit from the form of the level below, with a squared error

Namespace
`Aperanton.FormOfTheNextLevelAtTheUnitFieldFromTheFormOfTheLevelBelowWithASquaredError4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regionFree`, `regionFar`, `AtDepth`, `RegionStep`, `StepNumbers`, `exists_stepNumbers`,
`eventually_fluctuation_sizes` (the modules of the third order of a level on a region and of
the order of the constants): the region of a ladder, its free energy, the mean of its far
configurations, and the numbers of a step; `BackDir`, `backPoint` (the module of the
background); `abs_second_near_lifts_le`, `abs_second_paramFree_sub_le`, `formErr`,
`secondRest`, `matNum`, `errNum` (the module of the second order of the next level);
`liftErr`, `TreeLift`, `treeRate`, `tailNum` (root 2805); `powGreen`, `greenNum`, `sizeNum`,
`srcNum` (root 2798); `towerKernel` (root 2786), `kerForm` (root 2782).

## What it proves

1. `backDir_one`, `backPoint_one`, `chainBase_one`, `stepNumbers_one`: THE UNIT CONFIGURATION IS THE
   BACKGROUND OF THE UNIT FIELD, with all its numbers zero; the slope there is the first order of
   the kernels alone, a power of the logarithm over the sharpness.
2. `exists_unitPoint`, `IsLinkLift`, `exists_unitLifts`: the point of a step at the unit field
   and the exact lifts of the coarse links there, within `liftErr` of the lifts in the tree
   gauge.
3. `exists_form_at_unit`: THE FORM OF THE NEXT LEVEL AT THE UNIT FIELD, AT ONE SHARPNESS.
4. `liftNum`, `squareNum`, `freshNum`, `formErr_le_square`, `secondRest_le`,
   `eventually_fluctuation_second`, `exists_unit_sizes`: THE ERROR OF THE FORM IS A SQUARE PLUS THE
   SMALL RATES, and the fluctuations are, from some sharpness on, any small part of it.
5. `exists_form_step`: THE FORM OF THE NEXT LEVEL AT THE UNIT FIELD IS THE FORM OF THE EXACT TOWER
   PLUS THE FORM OF THE ERROR ALONG THE LIFTS: if the second derivative of the finer level at the
   unit field is `κ (Q + E)` with `|E| <= ε` times the power weight, then at two coarse links at the
   depth `D` of the region the one of the free energy of `m` steps is `κ` times the kernel of the
   exact tower of the coarser level plus the form of `E` along lifts of the two links, up to

       κ (K (ε + exp (- treeRate D)) ^ 2 + w)

   times the power weight in the distance of the coarse lattice, for any `w > 0` chosen before the
   sharpness.

## The row

The module of the third order at the next level gives back the constant of the third order with half
its size. Here the second order at the unit field comes back with its old error along the lifts, a
square of it, and a part `w` as small as one likes. Read through root 2782 the old error along the
lifts is contracted, which the module of the recursion of the form carries out.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`qa_const.cjs` beside the module's text in the working folder):
at `m = 3765` steps `liftNum = 10 ^ 318490`, `squareNum = 10 ^ 661710`. AGAINST THE QUANTITY
THEY ARE USED WITH: `K` is of the order of `2 ^ 20 squareNum` and stands before the square of
the error, so an error of the form below the inverse of `8 K` leaves a small part of itself;
the numbers read the sharpnesses and `m` alone, and `w` is free.

## The controls

`E = 0`: the exact tower comes back up to `K exp (- 2 treeRate D) + w`. `D` large: the cut at the
frozen links leaves the exponential. The unit field as its own background: every number of
`BackDir` is zero.

## The field it works towards

The member `form` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.82 and 24.83) at every level by induction on the depth. With it the chart modulus of the
weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`backDir_one`; `backPoint_one`; `chainBase_one`; `nearMat_last_of_unit`; `pairPow_topCorner_le`;
`one_le_pow_mul_pairPow`; `stepNumbers_one`; `IsLinkLift`; `exists_unitPoint`;
`exists_unitLifts`; `exists_form_at_unit`; `liftNum`; `liftNum_nonneg`; `liftErr_le_num`;
`squareNum`; `freshNum`; `squareNum_nonneg`; `freshNum_nonneg`; `formErr_le_square`;
`secondRest_le`; `eventually_fluctuation_second`; `exists_unit_sizes`;
`secondRate_le_of_sharp_le`; `exists_form_step`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every sequence of sharpnesses in
`[amin, amax]` times `κ`, `0 < amin`; every family of boxes whose sides double from level to level;
every region whose number of free links is at most a power of the logarithm of the sharpness; the
mean of the far configurations above the unit field is a hypothesis with its number
`(1 / κ ^ (p + 4)) ^ 3 / 2`.
-/

set_option autoImplicit false

namespace Aperanton.FormOfTheNextLevelAtTheUnitFieldFromTheFormOfTheLevelBelowWithASquaredError4D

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
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potMean)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn paramFree)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D (SmallWeight)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun BoundThree atLink)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs offDist contDiff_slice smallBallConst smallBallConst_nonneg)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential contDiff_chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (chainConst)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (traceSize traceSize_nonneg)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D (kerForm)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (liftAmp liftRate liftRate_pos liftRate_le)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_pos treeW)
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
  (crudeNum crudeNum_nonneg tailSum one_le_tailSum)
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
open Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
  (supNum supNum_nonneg siteInfDist_le_topCorner smoothNum exists_smoothNum_le)
open Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
  (liftGaugeNum linkLift_of_treeLift liftErr_nonneg)
open Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
open Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
open Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D
open Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
open Aperanton.SecondOrderOfTheNextLevelIsItsTowerPlusTheErrorFormAlongTheLiftsUpToASquare4D

/-! ## Section 1. The unit configuration as the background of the unit field -/

section Unit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **The unit configuration is a background of the unit field**, with all the numbers zero. -/
theorem backDir_one (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ) (S : Finset (ChainIdx N k m))
    (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ) :
    BackDir L N κ b k m S q (fun _ ↦ 1) 0 0 0 0 0 0 where
  dir := ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  siteDir _ := Submodule.zero_mem _
  sizeNonneg := le_rfl
  siteNonneg := le_rfl
  nearNonneg := le_rfl
  coarse ℓ := by
    change (1 : 𝓜) = NormedSpace.exp (0 : 𝓜)
    rw [NormedSpace.exp_zero]
  held _ _ := rfl
  sizeCoarse ℓ := by
    change ‖(0 : 𝓜)‖ ≤ 0
    rw [norm_zero]
  sizeFine j := by
    change ‖(0 : 𝓜)‖ ≤ 0
    rw [norm_zero]
  site x := by
    change ‖(0 : 𝓜)‖ ≤ 0
    rw [norm_zero]
  near e := by
    rw [map_zero]
    change ‖(0 : 𝓜) + 0 - 0‖ ≤ 0
    rw [add_zero, sub_zero, norm_zero]
  model y _ := by
    rw [map_zero, abs_zero, mul_zero, zero_mul]

variable {κ : ℝ} {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
  {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}

theorem backPoint_one {V : Link4D (N k) → carrierRange L}
    {ψ : Site4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {c σ τ ν : ℝ}
    (h : BackDir L N κ b k m S q V 0 ψ c σ τ ν) : backPoint h = fun _ ↦ 1 := by
  funext j
  refine Subtype.ext (Subtype.ext ?_)
  change NormedSpace.exp (0 : 𝓜) = (1 : 𝓜)
  rw [NormedSpace.exp_zero]

/-- **The unit configuration is a base point of the chain above the unit field**, with every small
    radius `x`: the error of the second order of the finest level is `κ ε` plus the third order
    times `x`. -/
theorem chainBase_one (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {C b₁ a₀ : ℝ}
    (hB : KernelBounds L C b₁ a₀) (ha : ∀ j, a₀ ≤ κ * b j) {x : ℝ} (hx0 : 0 ≤ x)
    (hxb : 1920 * x ≤ b₁) {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    {r₀ B₃ : ℝ} (h3 : ∀ U : Link4D (N (k + m)) → carrierRange L,
      (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀, BoundThree F 𝔤 (carrierMatField L U) e₀
        fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1) (hB₃ : 0 ≤ B₃) (hxL : x < expSurjDelta L)
    (hr : 2 * x ≤ r₀) {Q ε : ℝ} (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hε : 0 ≤ ε)
    (hqQ : ∀ i j, |q i j| ≤ Q * pairPow 20 i.1 j.1)
    (hform : NearMat L F 1 κ q fun i j ↦ κ * ε * pairPow 20 i.1 j.1) :
    ChainBase L N C b₁ a₀ κ b k m S F q
      (fun i j ↦ nearNum κ ε Q 0 B₃ x * pairPow 20 i.1 j.1) (fun _ ↦ 1) (fun _ ↦ 1) x x := by
  have h := (chainBase_of_backDir (backDir_one (L := L) κ b k m S q) hN (by norm_num) hB ha hxb
    hx0 (le_of_eq (zero_add x)) hF h3 hB₃ (le_of_eq (by ring)) hxL hr hκ hQ hε hqQ hform).1
  rwa [backPoint_one] at h

/-- **The second derivative of the finest level at the finest field of a configuration within `x`
    of the unit**, against its second derivative at the unit field. -/
theorem nearMat_last_of_unit {F : (Link4D (N (k + m)) → 𝓜) → ℝ} {r₀ B₂ B₃ Mf : ℝ}
    (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃) {x : ℝ} (hx0 : 0 ≤ x)
    (hxL : x < expSurjDelta L) (hr : 2 * x ≤ r₀)
    (hq : ∀ y z : Link4D (N (k + m)) → 𝓜, (∀ e, y e ∈ 𝔤) → (∀ e, z e ∈ 𝔤) →
      rightDers [y, z] F 1 = κ * matForm (frobBil L.repDim) q y z)
    {V : Link4D (N k) → carrierRange L} {U : ChainIdx N k m → carrierRange L}
    (hU : NearUnit L N x V U) :
    NearMat L F (carrierMatField L (lastGroup L N k m V U)) κ q
      fun i j ↦ B₃ * (2 * x) * ((2 ^ 20 + 1) * 256) * pairPow 20 i.1 j.1 := by
  intro y z hy hz
  have hW : ∀ e, ‖(lastGroup L N k m V U e).1.1 - 1‖ ≤ x := fun e ↦ by
    rw [ringNorm_eq_frobNorm]
    exact nearUnit_last hU e
  have k1 := abs_second_sub_unit_le L hF.gauge hF.three hB₃ hx0 hxL hr hW hy hz
  rw [hq y z hy hz] at k1
  simp only [ringNorm_eq_frobNorm] at k1
  exact k1

/-- The power weight of two corners in the finest lattice of a chain against the one of the coarse
    places. -/
theorem pairPow_topCorner_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (p p' : Site4D (N k)) :
    pairPow 20 (topCorner N k m p) (topCorner N k m p') ≤ 2 ^ 20 * pairPow 20 p p' := by
  have h1 := siteInfDist_le_topCorner N hN k m p p'
  have h2 : (0 : ℝ) ≤ siteInfDist (topCorner N k m p) (topCorner N k m p') := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ siteInfDist p p' := Nat.cast_nonneg _
  have h4 : (siteInfDist (topCorner N k m p) (topCorner N k m p') : ℝ) / 2 ^ m ≤
      siteInfDist (topCorner N k m p) (topCorner N k m p') :=
    div_le_self h2 (one_le_pow₀ one_le_two)
  have h5 : (1 + (siteInfDist p p' : ℝ)) ^ 20 ≤
      (2 * (1 + (siteInfDist (topCorner N k m p) (topCorner N k m p') : ℝ))) ^ 20 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 20
  unfold pairPow
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine h5.trans (le_of_eq ?_)
  ring

/-- A power weight is at least one over the power of one plus a bound of the distance. -/
theorem one_le_pow_mul_pairPow {N₀ : Fin 4 → ℕ} {p p' : Site4D N₀} {R₀ : ℝ}
    (h : (siteInfDist p p' : ℝ) ≤ R₀) : 1 ≤ (1 + R₀) ^ 20 * pairPow 20 p p' := by
  have h3 : (0 : ℝ) ≤ siteInfDist p p' := Nat.cast_nonneg _
  unfold pairPow
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 20

/-- **THE NUMBERS OF A STEP AT THE UNIT FIELD**: those of the background are zero, and the slope is
    the first order of the kernels alone, a power of the logarithm over the sharpness. -/
theorem stepNumbers_one {amin amax C b₁ a₀ ε r₀ B₃ c σ τ ν ϑ ρ δ n Rm R₁ t b₀ b₂ R : ℝ}
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ b m c σ τ ν ϑ ρ δ n Rm R₁ t b₀ b₂)
    (h0 : 0 < amin) (h01 : amin ≤ amax) (hκ : 0 < κ) (hc : 0 ≤ c) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hν : 0 ≤ ν) (hn0 : 0 ≤ n) (hR0 : 0 ≤ R) (hR : ∀ j, C * (1 + Real.log (κ * b j)) ≤ R)
    (hRR : R ≤ R₁) :
    StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ b m 0 0 0 0 ϑ ρ δ n Rm R (15361 * R / κ) b₀
      (b₀ + 2 * greenNum amin amax m * (15361 * R / κ)) := by
  have hG := greenNum_nonneg h0 h01 m
  have hQ := towerPow_nonneg h0 h01
  obtain ⟨t', ht'⟩ : ∃ x, x = 15361 * R / κ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t' := by
    rw [ht']
    positivity
  have hκt : κ * t' = 15361 * R := by rw [ht', mul_comm, div_mul_cancel₀ _ hκ.ne']
  have htt : t' ≤ t := by
    refine le_of_mul_le_mul_left ?_ hκ
    have k1 := hn.slope
    have k2 : 0 ≤ κ * ν + 15361 * (Rm * (1921 * c)) + n * 128 * c := by
      have := hn.second_nonneg
      positivity
    linarith
  have hGt := mul_le_mul_of_nonneg_left htt hG
  have hGt0 := mul_nonneg hG ht0
  have k3 := hn.ball
  have k4 : 0 ≤ 2 * (2 * σ + c) ^ 2 := by positivity
  rw [← ht']
  exact
    { kernel := hn.kernel
      sharp := hn.sharp
      small_dir := by norm_num
      radius := hn.radius
      delta_nonneg := hn.delta_nonneg
      size := by linarith [hn.size]
      moved := by
        have e : (0 : ℝ) + 2 * (2 * 0 + 0) ^ 2 + δ = δ := by ring
        rw [e]
        linarith [hn.moved]
      moved_radius := hn.moved_radius
      moved_level := hn.moved_level
      err_nonneg := hn.err_nonneg
      err := by
        refine le_trans ?_ hn.err
        have k5 := mul_nonneg hκ.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hσ) hQ)
        unfold nearNum
        linarith
      second := hn.second
      second_nonneg := hn.second_nonneg
      first := hR
      gap := hn.gap
      weight := hn.weight
      slope_nonneg := ht0
      slope := by
        rw [hκt]
        refine le_of_eq ?_
        ring
      ball_pos := hn.ball_pos
      ball := rfl
      ball_delta := by
        have k5 := hn.ball_delta
        linarith
      ball_radius := by
        have k5 := hn.ball_radius
        linarith }

end Unit

/-! ## Section 2. The form of the next level at the unit field, at one sharpness -/

section Region

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **`w` IS THE LIFT OF THE COARSE LINK `ℓ₀` IN THE TREE GAUGE** through the levels of the exact
    tower below it: the real field `w i` at the level `k + i` is the smooth lift plus the gradient
    of its gauge function, in the sense of `TreeLift` with the numbers of the sharpnesses. -/
def IsLinkLift (amin amax : ℝ) (bSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    (ℓ₀ : Link4D (scaleBox4D k Nc)) (w : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ) : Prop :=
  ∃ (h v : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ)
    (χ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ)
    (c : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)),
    TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq (liftAmp amin amax)
      √(chainConst amin amax) (liftRate amin amax) ℓ₀ h v χ c ∧
        ∀ i, w i = v i + latticeGrad4D (χ i)

variable {amin amax C b₁ a₀ κ ε r₀ B₂ B₃ Mf : ℝ} {bSeq : ℕ → ℝ}
  {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m : ℕ}
  {ϑ ρ δ n Rm R₁ t b₀ b₂ : ℝ}
  {F : (Link4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}

/-- **THE POINT OF A STEP AT THE UNIT FIELD**, within the slope of the unit configuration, with the
    small weight of the configurations far from it. -/
theorem exists_unitPoint (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hm : 1 ≤ m) (hkm : k + m ≤ r) (hκ : 1 ≤ κ) (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃)
    (hform : NearMat L F 1 κ (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
      fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ (fun j ↦ bSeq (r - 1 - j)) m 0 0 0 0 ϑ ρ δ n
      Rm R₁ t b₀ b₂) (hb₂ : b₂ ≤ 1) {e s W : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hW : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) *
        (smallBallConst L * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 +
          2 * (chainRow amin amax m + chainGap amin amax m)) +
      ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W) (hs : 0 ≤ s)
    (hs2 : 4 / ((chainFloor amin amax m - chainGap amin amax m) * κ) *
      (W + 1 ^ 2 / (chainFloor amin amax m - chainGap amin amax m)) ≤ s ^ 2)
    (hcost : potMean (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦
        probHaar (carrierRange L))
      (fun U ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
        (matrixHom L) k m F (carrierMatField L fun _ ↦ 1,
          unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U))
      ((freeBall L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (fun _ ↦ 1) b₀)ᶜ.indicator
        fun _ ↦ (1 : ℝ)) ≤ e ^ 3 / 2) :
    ∃ (U₁ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L)
      (g : Site4D (scaleBox4D (k + m) Nc) → carrierRange L),
      (∀ j, frobNorm ((U₁ j).1.1 - 1) ≤ 2 * greenNum amin amax m * t) ∧
      TurnedBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ (κ * amax) (fun j ↦ κ * bSeq (r - 1 - j)) k m
        (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F r₀ B₂ B₃ Mf (fun _ ↦ 1) U₁ ϑ b₂ 0 g ∧
      SmallWeight (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦
          probHaar (carrierRange L))
        (fun U ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
          (matrixHom L) k m F (carrierMatField L fun _ ↦ 1,
            unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U))
        ({U : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L |
          offDist L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) U₁ U ≤ s}ᶜ.indicator
            fun _ ↦ (1 : ℝ)) e 3 := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hfl := chainFloor_pos h0 h01 m
  have hgap := chainGap_pos h0 h01 m
  have hgapf := chainGap_le_floor amin amax m
  have hrow := chainRow_pos h0 h01 m
  have hd0 : 0 ≤ 2 * greenNum amin amax m * t :=
    mul_nonneg (mul_nonneg zero_le_two (greenNum_nonneg h0 h01 m)) hn.slope_nonneg
  have hb₂0 : 0 < b₂ := by
    rw [hn.ball]
    linarith [hn.ball_pos]
  have hX := backDir_one (L := L) (N := fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
    (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
    (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
  have e1 : backPoint hX = fun _ ↦ 1 := backPoint_one hX
  obtain ⟨U₁, h', hU1, hmin, hturn, -⟩ := exists_stepPoint h0 hb hS hm hkm hκ0 hF hB₃ hform hX hn
  have hPs := contDiff_slice (contDiff_chainPotential (fun j ↦ scaleBox4D j Nc)
    (fun j ↦ κ * bSeq (r - 1 - j)) Rt (unitaryHom_matrixHom L).cont k m hF.gauge.smooth)
      (carrierMatField L fun _ ↦ 1)
  have hcost' := potMean_ballCompl_mono (S := chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) hPs
    hn.ball_pos hb₂0 hU1 (le_of_eq hn.ball.symm)
  rw [e1] at hcost'
  have hw := smallWeight_of_cost hPs hb₂0 hb₂ hn.ball_radius zero_le_one
    (sub_pos.mpr (by linarith : chainGap amin amax m < chainFloor amin amax m))
    (add_nonneg hrow.le hgap.le) hκ (Γ := 1) (h := h') (by rw [one_mul]; exact hmin) he he1 3
    hW hs hs2 (hcost'.trans hcost)
  rw [e1] at hU1
  exact ⟨U₁, backGauge hX, hU1, hturn, hw⟩

/-- **THE LIFTS OF A COARSE LINK AT THE POINT OF A STEP AT THE UNIT FIELD.** The base point is the
    unit configuration with the radius `x` of the slope, so the exact lifts are within
    `liftErr` of the lift in the tree gauge, at the rates of the kernels and of the finest level at
    that radius. -/
theorem exists_unitLifts (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hm : 1 ≤ m) (hkm : k + m ≤ r) (hκ : 0 < κ) (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃)
    (hform : NearMat L F 1 κ (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
      fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ (fun j ↦ bSeq (r - 1 - j)) m 0 0 0 0 ϑ ρ δ n
      Rm R₁ t b₀ b₂) {x Rs ns η D : ℝ} (hx : x = 2 * greenNum amin amax m * t)
    (hRs : ∀ j, secondRate C x (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rs) (hRs0 : 0 ≤ Rs)
    (hRsm : Rs ≤ Rm) (hns : ns = nearNum κ ε (towerPow amin amax) 0 B₃ x)
    (hη : η = liftErr amin amax κ Rs (ns * (2 ^ 20 * 256)) D m) (ℓ₀ : Link4D (scaleBox4D k Nc))
    (hD : AtDepth S k m D ℓ₀) {U₁ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L}
    (hU₁ : ∀ j, frobNorm ((U₁ j).1.1 - 1) ≤ x) :
    ∃ (h v : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ)
      (χ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ)
      (c : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)),
      TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq (liftAmp amin amax)
        √(chainConst amin amax) (liftRate amin amax) ℓ₀ h v χ c ∧
      (∀ i, |chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m i| ≤
        tailNum amin amax m * chainPow (fun j ↦ scaleBox4D j Nc) k m
          (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) i) ∧
      ∀ a ∈ 𝔤, ‖a‖ ≤ 1 → ∃ Y : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
        LinkLift L (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) k m
          (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F (fun _ ↦ 1) U₁ (liftAmp amin amax)
          (√(chainConst amin amax) * (1 + 24 * m))
          (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) η
          (1 + tailNum amin amax m + η) (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (atLink ℓ₀ a) Y ∧
        ∀ j, ‖Y j - chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m j •
          a‖ ≤ η * chainPow (fun j ↦ scaleBox4D j Nc) k m
            (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hG := greenNum_nonneg h0 h01 m
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (mul_nonneg zero_le_two hG) hn.slope_nonneg
  have hball := hn.ball
  rw [← hx] at hball
  have hxδ : x ≤ δ := by
    have k1 := hn.ball_delta
    rw [← hx] at k1
    linarith [hn.ball_pos]
  have hδϑ : δ ≤ ϑ := by linarith [hn.size]
  have hδρ : δ ≤ ρ := by
    have k1 := hn.moved
    have e : (0 : ℝ) + 2 * (2 * 0 + 0) ^ 2 + δ = δ := by ring
    rwa [e] at k1
  have hxρ : x ≤ ρ := hxδ.trans hδρ
  have base := chainBase_one (L := L) (N := fun j ↦ scaleBox4D j Nc)
    (S := chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (fun _ _ ↦ rfl) hn.kernel hn.sharp hx0
    (by linarith [hn.radius]) hF.gauge hF.three hB₃ (lt_of_le_of_lt hxρ hn.moved_radius)
    (by linarith [hn.moved_level]) hκ.le (towerPow_nonneg h0 h01) hn.err_nonneg
    (abs_towerKernel_le_pairPow h0 hb (r - (k + m)) (scaleBox4D (k + m) Nc)) hform
  rw [← hns] at base
  have hns0 : 0 ≤ ns := by
    rw [hns]
    exact nearNum_nonneg hκ.le hn.err_nonneg (towerPow_nonneg h0 h01) le_rfl hB₃ hx0
  have hnsn : ns ≤ n := by
    refine le_trans ?_ hn.err
    rw [hns]
    have k1 := mul_le_mul_of_nonneg_left hxρ hB₃
    unfold nearNum
    linarith
  obtain ⟨hE1, -, hE'⟩ := lowMat_pair_sums (N := fun j ↦ scaleBox4D j Nc) hns0 (le_refl ns) k m
  have hgap : 88519680 * Rs * 3 ^ m + ns * 128 ≤ chainGap amin amax m * κ := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRsm (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right hnsn (by norm_num))) hn.gap
  have hwt : powGreen amin amax m / κ * (sizeNum m * Rs + ns * (2 ^ 20 * 256)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hRsm (sizeNum_pos m).le)
      (mul_le_mul_of_nonneg_right hnsn (by norm_num)))
        (div_nonneg (powGreen_nonneg h0 h01 m) hκ.le)).trans hn.weight
  have hns1 : 0 ≤ ns * (2 ^ 20 * 256) := mul_nonneg hns0 (by norm_num)
  obtain ⟨h, v, χ, c, tl, hsize, hlift⟩ := exists_lift_near_treeLift (L := L) h0 hb hS hkm
    (by omega) hκ base hRs hE1 hgap hns1 hE' hwt ℓ₀ hD
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact liftErr_nonneg h0 h01 hκ hRs0 hns1 D m
  refine ⟨h, v, χ, c, tl, hsize, fun a ha hna ↦ ?_⟩
  obtain ⟨Y, hY1, hY2⟩ := hlift (U := U₁) (fun j _ ↦ hU₁ j) ha
  rw [← hη] at hY2
  have hY3 : ∀ j, ‖Y.1 j - chainOf (fun j ↦ scaleBox4D j Nc) k
      (fun i ↦ v i + latticeGrad4D (χ i)) m j • a‖ ≤ η * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun j ↦ by
    have hp := (chainPow_pos (fun j ↦ scaleBox4D j Nc) k m
      (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j).le
    have k1 := hY2 j
    rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm] at k1
    exact k1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη0 hna) hp)
  exact ⟨Y.1, linkLift_of_treeLift (N := fun j ↦ scaleBox4D j Nc) (J := r - k)
    (Real.sqrt_nonneg _) (liftRate_pos h0 h01) (liftRate_le h0 h01) tl (by omega) hm
    (tailNum_nonneg h0 h01 m) hη0 hsize ha hna Y.2 (fun x hx ↦ hY1 ⟨x, hx⟩) hY3, hY3⟩

/-- **THE FORM OF THE NEXT LEVEL AT THE UNIT FIELD, AT ONE SHARPNESS.** The second derivative of the
    function `F` of the level `k + m` at the unit field is `κ` times the kernel of the exact tower
    plus `E`. Then at two coarse links at the depth `D` of the region the second derivative of the
    free energy of the finer fields at the unit field is `κ` times the kernel of the exact tower of
    the level `k` plus the form of `E` along the lifts of the two links, up to `formErr`, which
    reads the distance `η` of the lifts at the second order, and the fluctuation `secondRest`. -/
theorem exists_form_at_unit (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hm : 1 ≤ m) (hkm : k + m ≤ r) (hκ : 1 ≤ κ) (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃)
    (hMf : 0 ≤ Mf)
    (hform : NearMat L F 1 κ (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
      fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    {E : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ}
    (hE : ∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1)
    (hunit : ∀ y z : Link4D (scaleBox4D (k + m) Nc) → 𝓜, (∀ e, y e ∈ 𝔤) → (∀ e, z e ∈ 𝔤) →
      rightDers [y, z] F 1 = κ * matForm (frobBil L.repDim) (fun i j ↦
        towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc) i j + E i j) y z)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ B₃ (fun j ↦ bSeq (r - 1 - j)) m 0 0 0 0 ϑ ρ δ n
      Rm R₁ t b₀ b₂) (hb₂ : b₂ ≤ 1) {x Rs ns η D B : ℝ} (hx : x = 2 * greenNum amin amax m * t)
    (hRs : ∀ j, secondRate C x (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rs) (hRs0 : 0 ≤ Rs)
    (hRsm : Rs ≤ Rm) (hns : ns = nearNum κ ε (towerPow amin amax) 0 B₃ x)
    (hη : η = liftErr amin amax κ Rs (ns * (2 ^ 20 * 256)) D m)
    (hB : B = 1 + tailNum amin amax m + η) {e s W : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hW : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) *
        (smallBallConst L * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 +
          2 * (chainRow amin amax m + chainGap amin amax m)) +
      ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W) (hs : 0 ≤ s) (hsb : s ≤ b₂)
    (hs2 : 4 / ((chainFloor amin amax m - chainGap amin amax m) * κ) *
      (W + 1 ^ 2 / (chainFloor amin amax m - chainGap amin amax m)) ≤ s ^ 2)
    (hcost : regionFar L κ bSeq S r k m F (fun _ ↦ 1) (fun _ ↦ 1) b₀ ≤ e ^ 3 / 2) {R₀ : ℝ}
    {ℓ₁ ℓ₂ : Link4D (scaleBox4D k Nc)} (hD₁ : AtDepth S k m D ℓ₁) (hD₂ : AtDepth S k m D ℓ₂)
    (hR₀ : (siteInfDist ℓ₂.1 ℓ₁.1 : ℝ) ≤ R₀) :
    ∃ w₁ w₂ : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ,
      IsLinkLift amin amax bSeq Nc r k ℓ₁ w₁ ∧ IsLinkLift amin amax bSeq Nc r k ℓ₂ w₂ ∧
      ∀ a₁ ∈ 𝔤, ∀ a₂ ∈ 𝔤, ‖a₁‖ ≤ 1 → ‖a₂‖ ≤ 1 →
        |rightDers [atLink ℓ₂ a₂, atLink ℓ₁ a₁] (regionFree L κ bSeq S r k m F)
            (carrierMatField L fun _ ↦ 1) -
          κ * ((towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ + kerForm E (w₂ m) (w₁ m)) *
            frobInner a₂ a₁)| ≤
        (2 ^ 20 * formErr amin amax κ Rs (B₃ * (2 * x) * ((2 ^ 20 + 1) * 256)) ε η B m +
          secondRest (thirdNum C (κ * amax) B₃) (B * tailSum m)
            (crudeSum (traceSize L * (κ * amax)) (B * tailSum m) Mf) s e * (1 + R₀) ^ 20) *
          pairPow 20 ℓ₂.1 ℓ₁.1 := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hN : ∀ j μ, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ := fun _ _ ↦ rfl
  have hG := greenNum_nonneg h0 h01 m
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (mul_nonneg zero_le_two hG) hn.slope_nonneg
  have hxδ : x ≤ δ := by
    have k1 := hn.ball_delta
    rw [hn.ball, ← hx] at k1
    linarith [hn.ball_pos]
  have hxρ : x ≤ ρ := by
    have k1 := hn.moved
    have e' : (0 : ℝ) + 2 * (2 * 0 + 0) ^ 2 + δ = δ := by ring
    rw [e'] at k1
    exact hxδ.trans k1
  have hxb : 1920 * x ≤ b₁ := by linarith [hn.radius, hn.size]
  have hns0 : 0 ≤ ns := by
    rw [hns]
    exact nearNum_nonneg hκ0.le hn.err_nonneg (towerPow_nonneg h0 h01) le_rfl hB₃ hx0
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact liftErr_nonneg h0 h01 hκ0 hRs0 (mul_nonneg hns0 (by norm_num)) D m
  have hT0 := tailNum_nonneg h0 h01 m
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  obtain ⟨U₁, g, hU₁, hturn, hw⟩ := exists_unitPoint h0 hb hS hm hkm hκ hF hB₃ hform hn hb₂ he
    he1 hW hs hs2 hcost
  rw [← hx] at hU₁
  obtain ⟨h₁, v₁, χ₁, c₁, t₁, s₁, l₁⟩ := exists_unitLifts h0 hb hS hm hkm hκ0 hF hB₃ hform hn hx
    hRs hRs0 hRsm hns hη ℓ₁ hD₁ hU₁
  obtain ⟨h₂, v₂, χ₂, c₂, t₂, s₂, l₂⟩ := exists_unitLifts h0 hb hS hm hkm hκ0 hF hB₃ hform hn hx
    hRs hRs0 hRsm hns hη ℓ₂ hD₂ hU₁
  refine ⟨fun i ↦ v₁ i + latticeGrad4D (χ₁ i), fun i ↦ v₂ i + latticeGrad4D (χ₂ i),
    ⟨h₁, v₁, χ₁, c₁, t₁, fun _ ↦ rfl⟩, ⟨h₂, v₂, χ₂, c₂, t₂, fun _ ↦ rfl⟩,
    fun a₁ ha₁ a₂ ha₂ hn₁ hn₂ ↦ ?_⟩
  obtain ⟨Y₁, y₁, d₁⟩ := l₁ a₁ ha₁ hn₁
  obtain ⟨Y₂, y₂, d₂⟩ := l₂ a₂ ha₂ hn₂
  rw [← hB] at y₁ y₂
  have hU : NearUnit L (fun j ↦ scaleBox4D j Nc) x (fun _ ↦ 1)
      (heldField L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) U₁) :=
    ⟨fun _ ↦ by
      change frobNorm ((1 : 𝓜) - 1) ≤ x
      rw [sub_self, frobNorm_zero]
      exact hx0, frobNorm_held_sub_one_le L hx0 fun j _ ↦ hU₁ j⟩
  have hfine := nearMat_last_of_unit (N := fun j ↦ scaleBox4D j Nc) (k := k) (m := m) hF hB₃ hx0
    (lt_of_le_of_lt hxρ hn.moved_radius) (by linarith [hn.moved_level]) hunit hU
  have k1 := abs_second_paramFree_sub_le (N := fun j ↦ scaleBox4D j Nc) hN hturn hB₃ hMf hB0
    y₁ y₂ hn.ball_radius hs hsb hw
  have k2 := abs_second_near_lifts_le (S := chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
    hn.kernel h0 hb hkm hm hκ0 hn.sharp hx0 hxb hF.gauge.smooth hU hfine hn.err_nonneg
    (by positivity) hE hRs hRs0 hT0 hη0 t₁ t₂ s₁ s₂ ha₁ ha₂ hn₁ hn₂ y₁.free.1 y₂.free.1 d₁ d₂
  rw [← hB] at k2
  have hform0 : 0 ≤ formErr amin amax κ Rs (B₃ * (2 * x) * ((2 ^ 20 + 1) * 256)) ε η B m := by
    have m1 := matNum_nonneg h0 h01 m
    have m2 := errNum_nonneg m
    have m3 := hn.err_nonneg
    unfold formErr
    positivity
  have ham : 0 ≤ κ * amax := mul_nonneg hκ0.le (h0.le.trans h01)
  have hrest0 : 0 ≤ secondRest (thirdNum C (κ * amax) B₃) (B * tailSum m)
      (crudeSum (traceSize L * (κ * amax)) (B * tailSum m) Mf) s e := by
    have hT : 0 ≤ thirdNum C (κ * amax) B₃ := by
      have := mul_nonneg hn.kernel.nonneg ham
      unfold thirdNum
      positivity
    have hR : 0 ≤ B * tailSum m := mul_nonneg hB0 (zero_le_one.trans (one_le_tailSum m))
    have hM : 0 ≤ crudeSum (traceSize L * (κ * amax)) (B * tailSum m) Mf := by
      have := crudeNum_nonneg (mul_nonneg (traceSize_nonneg L) ham)
      unfold crudeSum
      positivity
    unfold secondRest
    positivity
  have k3 := mul_le_mul_of_nonneg_left (pairPow_topCorner_le (N := fun j ↦ scaleBox4D j Nc) hN k m
    ℓ₂.1 ℓ₁.1) hform0
  have k4 := mul_le_mul_of_nonneg_left (one_le_pow_mul_pairPow hR₀) hrest0
  refine (abs_sub_le _ (rightDers [(atLink ℓ₂ a₂, Y₂), (atLink ℓ₁ a₁, Y₁)]
    (chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L) k m F)
    (carrierMatField L fun _ ↦ 1,
      unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U₁)) _).trans ?_
  refine (add_le_add k1 (k2.trans k3)).trans ?_
  rw [mul_one] at k4
  refine (add_le_add k4 le_rfl).trans (le_of_eq ?_)
  ring

end Region

/-! ## Section 3. The errors of the form against the sharpness -/

section Errors

/-- The number of the distance of the lifts at the unit field. -/
def liftNum (amin amax : ℝ) (m : ℕ) : ℝ :=
  2 * powGreen amin amax m * (tailNum amin amax m * chainRow amin amax m + srcNum m +
    (sizeNum m + 2 ^ 20 * 256) * tailNum amin amax m) + tailNum amin amax m

theorem liftNum_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) (m : ℕ) :
    0 ≤ liftNum amin amax m := by
  have h1 := powGreen_nonneg h0 h01 m
  have h2 := tailNum_nonneg h0 h01 m
  have h3 := (chainRow_pos h0 h01 m).le
  have h4 := (sizeNum_pos m).le
  have h5 : 0 ≤ srcNum m := by
    unfold srcNum
    positivity
  unfold liftNum
  positivity

/-- **The distance of the lifts at the unit field is of the order of the error of the form, of the
    cut at the frozen links and of the small rates of the kernels.** -/
theorem liftErr_le_num {amin amax κ ε w ns D X : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax)
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hw : 0 ≤ w) (hns : ns ≤ κ * (ε + w)) (m : ℕ)
    (hX : X = Real.exp (-(treeRate amin amax m * D))) :
    liftErr amin amax κ (κ * w) (ns * (2 ^ 20 * 256)) D m ≤
      liftNum amin amax m * (ε + X + w) := by
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (Real.exp_pos _).le
  obtain ⟨H, hH⟩ : ∃ x, x = powGreen amin amax m := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x, x = tailNum amin amax m := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ x, x = chainRow amin amax m := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ x, x = sizeNum m := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x, x = srcNum m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ x : ℝ, x = 2 ^ 20 * 256 := ⟨_, rfl⟩
  have pH : 0 ≤ H := by rw [hH]; exact powGreen_nonneg h0 h01 m
  have pT : 0 ≤ T := by rw [hT]; exact tailNum_nonneg h0 h01 m
  have pR : 0 ≤ R := by rw [hR]; exact (chainRow_pos h0 h01 m).le
  have pZ : 0 ≤ Z := by rw [hZ]; exact (sizeNum_pos m).le
  have pY : 0 ≤ Y := by
    rw [hY]
    unfold srcNum
    positivity
  have pq : 0 ≤ q := by rw [hq]; norm_num
  have e1 : liftErr amin amax κ (κ * w) (ns * (2 ^ 20 * 256)) D m =
      2 * H * (T * R * X + Y * w + Z * w * T) * (κ / κ) + 2 * H * (q * T) * (ns / κ) + T * X := by
    rw [hH, hT, hR, hZ, hY, hq, hX]
    unfold liftErr
    ring
  have e2 : liftNum amin amax m = 2 * H * (T * R + Y + (Z + q) * T) + T := by
    rw [hH, hT, hR, hZ, hY, hq]
    rfl
  have k1 : ns / κ ≤ ε + w := by
    rw [div_le_iff₀ hκ]
    linarith [mul_comm κ (ε + w)]
  have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * H * (q * T))
  have k3 : 0 ≤ 2 * H * (T * R) * (ε + w) + 2 * H * Y * (ε + X) + 2 * H * (Z * T) * (ε + X) +
      2 * H * (q * T) * X + T * (ε + w) := by positivity
  rw [e1, e2, div_self hκ.ne', mul_one]
  have e3 : (2 * H * (T * R + Y + (Z + q) * T) + T) * (ε + X + w) =
      2 * H * (T * R * X + Y * w + Z * w * T) + 2 * H * (q * T) * (ε + w) + T * X +
        (2 * H * (T * R) * (ε + w) + 2 * H * Y * (ε + X) + 2 * H * (Z * T) * (ε + X) +
          2 * H * (q * T) * X + T * (ε + w)) := by ring
  rw [e3]
  linarith

/-- The number of the square of the error of the form at the next level. -/
def squareNum (amin amax : ℝ) (m : ℕ) : ℝ :=
  2 * matNum amin amax m * liftNum amin amax m ^ 2 +
    2 * (liftNum amin amax m * (2 + tailNum amin amax m)) * (2 ^ 20 * 256) ^ 2

/-- The number of the small rates in the error of the form at the next level. -/
def freshNum (amin amax : ℝ) (m : ℕ) : ℝ :=
  squareNum amin amax m + (2 + tailNum amin amax m) ^ 2 * (errNum m + (2 ^ 20 * 256) ^ 2)

theorem squareNum_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) (m : ℕ) :
    0 ≤ squareNum amin amax m := by
  have h1 := matNum_nonneg h0 h01 m
  have h2 := liftNum_nonneg h0 h01 m
  have h3 := tailNum_nonneg h0 h01 m
  unfold squareNum
  positivity

theorem freshNum_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) (m : ℕ) :
    0 ≤ freshNum amin amax m := by
  have h1 := squareNum_nonneg h0 h01 m
  have h2 := errNum_nonneg m
  unfold freshNum
  positivity

/-- **THE ERROR OF THE FORM IS A SQUARE PLUS THE SMALL RATES.** -/
theorem formErr_le_square {amin amax κ ε w nf η B X : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 0 ≤ X) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hnf : nf ≤ κ * w) (m : ℕ) (hη0 : 0 ≤ η) (hη : η ≤ liftNum amin amax m * (ε + X + w))
    (hη1 : η ≤ 1) (hB : B = 1 + tailNum amin amax m + η) :
    formErr amin amax κ (κ * w) nf ε η B m ≤
      κ * (squareNum amin amax m * (ε + X) ^ 2 + freshNum amin amax m * w) := by
  have pM := matNum_nonneg h0 h01 m
  have pE := errNum_nonneg m
  have pK := liftNum_nonneg h0 h01 m
  have pT := tailNum_nonneg h0 h01 m
  obtain ⟨M, hM⟩ : ∃ x, x = matNum amin amax m := ⟨_, rfl⟩
  obtain ⟨En, hEn⟩ : ∃ x, x = errNum m := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x, x = liftNum amin amax m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x, x = 2 + tailNum amin amax m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ x : ℝ, x = (2 ^ 20 * 256) ^ 2 := ⟨_, rfl⟩
  have pq : 0 ≤ q := by rw [hq]; positivity
  have pP : 0 ≤ P := by rw [hP]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBP : B ≤ P := by rw [hB, hP]; linarith
  rw [← hK] at pK hη
  rw [← hM] at pM
  rw [← hEn] at pE
  obtain ⟨u, hu⟩ : ∃ x, x = ε + X := ⟨_, rfl⟩
  have pu : 0 ≤ u := by rw [hu]; positivity
  have hεu : ε ≤ u := by rw [hu]; linarith
  rw [← hu] at hη ⊢
  -- the square of the distance of the lifts
  have a1 : η ^ 2 ≤ K ^ 2 * (2 * u ^ 2 + 2 * w) := by
    have b1 : η ^ 2 ≤ (K * (u + w)) ^ 2 := pow_le_pow_left₀ hη0 hη 2
    have b2 : (u + w) ^ 2 ≤ 2 * u ^ 2 + 2 * w := by nlinarith [sq_nonneg (u - w)]
    rw [mul_pow] at b1
    exact b1.trans (mul_le_mul_of_nonneg_left b2 (sq_nonneg K))
  -- the product with the error of the form
  have a2 : ε * (η * B) ≤ K * P * (u ^ 2 + w) := by
    have b1 : η * B ≤ K * (u + w) * P := mul_le_mul hη hBP hB0 (by positivity)
    have b2 : ε * (u + w) ≤ u ^ 2 + w := by
      have := mul_le_mul_of_nonneg_right hεu pu
      have := mul_le_mul_of_nonneg_right hε1 hw
      nlinarith
    calc ε * (η * B) ≤ ε * (K * (u + w) * P) := mul_le_mul_of_nonneg_left b1 hε
      _ = K * P * (ε * (u + w)) := by ring
      _ ≤ K * P * (u ^ 2 + w) := mul_le_mul_of_nonneg_left b2 (by positivity)
  have a3 : B * B ≤ P ^ 2 := by
    rw [sq]
    exact mul_le_mul hBP hBP hB0 pP
  have c1 := mul_le_mul_of_nonneg_left a1 pM
  have c2 := mul_le_mul_of_nonneg_right a2 pq
  have c3 : κ * w * (En * (B * B)) ≤ κ * w * (En * P ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a3 pE) (by positivity)
  have c4 : nf * (B * B) * q ≤ κ * w * P ^ 2 * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul hnf a3 (by positivity) (by positivity)) pq
  have c5 := mul_le_mul_of_nonneg_left (add_le_add c1 (mul_le_mul_of_nonneg_left c2 zero_le_two))
    hκ
  have e1 : formErr amin amax κ (κ * w) nf ε η B m =
      κ * (M * η ^ 2 + 2 * (ε * (η * B) * q)) + (κ * w * (En * (B * B)) + nf * (B * B) * q) := by
    rw [hM, hEn, hq]
    unfold formErr
    ring
  have e2 : squareNum amin amax m = 2 * M * K ^ 2 + 2 * (K * P) * q := by
    rw [hM, hK, hP, hq]
    rfl
  have e3 : freshNum amin amax m = 2 * M * K ^ 2 + 2 * (K * P) * q + P ^ 2 * (En + q) := by
    rw [← e2, hP, hEn, hq]
    rfl
  rw [e1, e2, e3]
  refine (add_le_add c5 (add_le_add c3 c4)).trans (le_of_eq ?_)
  ring

/-- The rest of the second order in the letters of the root of the sharpness. -/
theorem secondRest_le {T R M s e q ℓ Ka Kb : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (heM : e * M ≤ 1)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (h1 : T * R ^ 2 * s ≤ Ka * (q * ℓ)) (h2 : T * R * s ^ 2 ≤ Kb * ℓ) :
    secondRest T R M s e ≤ (2 * (2 * Kb + 2) ^ 2 + (2 * Ka + 2)) * (q * ℓ ^ 2) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have eM0 : 0 ≤ e * M := mul_nonneg he hM
  have qℓ : 1 ≤ q * ℓ := one_le_mul_of_one_le_of_one_le hq hℓ
  have a1 : 2 * (T * R ^ 2) * s + e * (2 * M) ≤ (2 * Ka + 2) * (q * ℓ) := by
    linarith [(by ring : (2 * Ka + 2) * (q * ℓ) = 2 * (Ka * (q * ℓ)) + 2 * (q * ℓ)),
      (by ring : 2 * (T * R ^ 2) * s + e * (2 * M) = 2 * (T * R ^ 2 * s) + 2 * (e * M))]
  have b0 : 0 ≤ 2 * (T * R) * s ^ 2 + e * (2 * M) := by positivity
  have b1 : 2 * (T * R) * s ^ 2 + e * (2 * M) ≤ (2 * Kb + 2) * ℓ := by
    linarith [(by ring : (2 * Kb + 2) * ℓ = 2 * (Kb * ℓ) + 2 * ℓ),
      (by ring : 2 * (T * R) * s ^ 2 + e * (2 * M) = 2 * (T * R * s ^ 2) + 2 * (e * M))]
  have b2 := pow_le_pow_left₀ b0 b1 2
  have l1 : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ two_ne_zero
  have x1 : (2 * Ka + 2) * (q * ℓ) ≤ (2 * Ka + 2) * (q * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 hq0) (by positivity)
  have x2 : ((2 * Kb + 2) * ℓ) ^ 2 ≤ (2 * Kb + 2) ^ 2 * (q * ℓ ^ 2) := by
    calc ((2 * Kb + 2) * ℓ) ^ 2 = (2 * Kb + 2) ^ 2 * (1 * ℓ ^ 2) := by ring
      _ ≤ (2 * Kb + 2) ^ 2 * (q * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
  unfold secondRest
  have e3 : (2 * (2 * Kb + 2) ^ 2 + (2 * Ka + 2)) * (q * ℓ ^ 2) =
      2 * ((2 * Kb + 2) ^ 2 * (q * ℓ ^ 2)) + (2 * Ka + 2) * (q * ℓ ^ 2) := by ring
  rw [e3]
  linarith

/-- **THE FLUCTUATION OF THE SECOND ORDER AGAINST THE SHARPNESS**: from some sharpness on, with the
    powers of the distances, at most any small part `w` of it. -/
theorem eventually_fluctuation_second {Sb La f bl KT KR KM : ℝ} (hSb : 0 ≤ Sb) (hLa : 0 ≤ La)
    (hf : 0 < f) (hbl : 0 < bl) (hbl1 : bl ≤ 1) (hKT : 0 ≤ KT) (hKR : 0 ≤ KR) (p A : ℕ) {w : ℝ}
    (hw : 0 < w) :
    ∀ᶠ κ : ℝ in Filter.atTop, ∀ nf b₂ T R M R₀ : ℝ, 0 ≤ nf → nf ≤ (1 + Real.log κ) ^ A →
      bl ≤ b₂ → 0 ≤ T → T ≤ κ * KT → 0 ≤ R → R ≤ KR → 0 ≤ M → M ≤ KM * κ ^ p → 0 ≤ 1 + R₀ →
      1 + R₀ ≤ (1 + Real.log κ) ^ A → ∃ e s W : ℝ, e = (κ ^ (p + 1))⁻¹ ∧ 0 < e ∧ e ≤ 1 ∧
        nf * (Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La) +
          ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W ∧ 0 ≤ s ∧ s ≤ b₂ ∧
        4 / (f * κ) * (W + 1 ^ 2 / f) ≤ s ^ 2 ∧
        secondRest T R M s e * (1 + R₀) ^ 20 ≤ κ * w := by
  obtain ⟨Ka, Kb, hKa0, hKb0, hev⟩ := eventually_fluctuation_sizes (Sb := Sb) (La := La)
    (KM := KM) hSb hLa hf hbl hbl1 hKT hKR p A
  obtain ⟨K₀, hK₀⟩ : ∃ x, x = 2 * (2 * Kb + 2) ^ 2 + (2 * Ka + 2) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  filter_upwards [hev, eventually_logPow_le (2 * (A + 1) + 20 * A) hK₀0 hw,
    Filter.eventually_ge_atTop (1 : ℝ)] with κ hf' k2 hκ
  intro nf b₂ T R M R₀ hnf hnf1 hb₂ hT hT1 hR hR1 hM hM1 hR₀ hR₀1
  obtain ⟨e, s, W, he, he0, he1, hW, hs0, hsb, hs2, heM, h1, h2⟩ := hf' nf b₂ T R M hnf hnf1 hb₂
    hT1 hR hR1 hM1
  refine ⟨e, s, W, he, he0, he1, hW, hs0, hsb, hs2, ?_⟩
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hlog := Real.log_nonneg hκ
  obtain ⟨g, hg⟩ : ∃ x, x = 1 + Real.log κ := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  rw [← hg] at k2 hR₀1 h1 h2
  obtain ⟨q, hq⟩ : ∃ x, x = Real.sqrt κ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hκ
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqq : q ^ 2 = κ := by rw [hq]; exact Real.sq_sqrt hκ0.le
  rw [← hq] at k2 h1
  obtain ⟨ℓ, hℓ⟩ : ∃ x, x = g ^ (A + 1) := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact one_le_pow₀ hg1
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
  rw [← hℓ] at h1 h2
  have hrest := secondRest_le hM he0.le heM hT hR hq1 hℓ1 hKa0 hKb0 h1 h2
  rw [← hK₀] at hrest
  have hpow : (1 + R₀) ^ 20 ≤ (g ^ A) ^ 20 := pow_le_pow_left₀ hR₀ hR₀1 20
  have e1 : ℓ ^ 2 * (g ^ A) ^ 20 = g ^ (2 * (A + 1) + 20 * A) := by
    rw [hℓ, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  calc secondRest T R M s e * (1 + R₀) ^ 20 ≤ K₀ * (q * ℓ ^ 2) * (g ^ A) ^ 20 :=
        mul_le_mul hrest hpow (by positivity) (by positivity)
    _ = q * (K₀ * (ℓ ^ 2 * (g ^ A) ^ 20)) := by ring
    _ = q * (K₀ * g ^ (2 * (A + 1) + 20 * A)) := by rw [e1]
    _ ≤ q * (w * q) := mul_le_mul_of_nonneg_left k2 hq0.le
    _ = κ * w := by rw [← hqq]; ring

end Errors

/-! ## Section 4. The form of the next level at the unit field, with its constants in order -/

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- The small numbers of a step at the unit field, in the order in which they are chosen: the rate
    `v` of the kernels, the radius `x` of the base point, the slope `z`. -/
theorem exists_unit_sizes {C C₃ amax Fr Gr θ θa w : ℝ} (hC : 0 ≤ C) (hC₃ : 0 ≤ C₃)
    (hamax : 0 ≤ amax) (hFr : 0 ≤ Fr) (hGr : 0 ≤ Gr) (hθ : 0 < θ) (hθa : 0 < θa) (hw : 0 < w) :
    ∃ v x z : ℝ, 0 < v ∧ v ≤ 1 ∧ v ≤ θ ∧ v ≤ θa ∧ Fr * v ≤ w ∧ 0 < x ∧ 2 * x ≤ 1 ∧
      C * (amax * (1921 * x)) ≤ v / 2 ∧ C₃ * (2 * x) * ((2 ^ 20 + 1) * 256) ≤ v ∧ 0 < z ∧
      2 * Gr * (15361 * z) ≤ x := by
  obtain ⟨v, hv0, hv1, hv⟩ := exists_factor_le (by linarith : 0 ≤ Fr + 1)
    (lt_min hw (lt_min hθ hθa))
  have k0 : 0 ≤ Fr * v := mul_nonneg hFr hv0.le
  have k1 : (Fr + 1) * v = Fr * v + v := by ring
  rw [k1] at hv
  obtain ⟨hv2, hv3⟩ := le_min_iff.mp hv
  obtain ⟨hv4, hv5⟩ := le_min_iff.mp hv3
  obtain ⟨a, ha⟩ : ∃ y, y = 2 * (C * (amax * 1921)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ y, y = C₃ * 2 * ((2 ^ 20 + 1) * 256) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨x, hx0, -, hx⟩ := exists_factor_le (by linarith : 0 ≤ a + b + 2) hv0
  have k2 := mul_nonneg ha0 hx0.le
  have k3 := mul_nonneg hb0 hx0.le
  have k4 : (a + b + 2) * x = a * x + b * x + 2 * x := by ring
  rw [k4] at hx
  obtain ⟨z, hz0, -, hz⟩ := exists_factor_le (by positivity : 0 ≤ 2 * Gr * 15361) hx0
  refine ⟨v, x, z, hv0, hv1, by linarith, by linarith, by linarith, hx0, by linarith, ?_, ?_,
    hz0, by linarith [(by ring : 2 * Gr * (15361 * z) = 2 * Gr * 15361 * z)]⟩
  · have e : C * (amax * (1921 * x)) = a * x / 2 := by
      rw [ha]
      ring
    rw [e]
    linarith
  · have e : C₃ * (2 * x) * ((2 ^ 20 + 1) * 256) = b * x := by
      rw [hb]
      ring
    rw [e]
    linarith

/-- The rates of the kernels at a radius below `x₀` are at most those at `x₀` and the largest
    sharpness. -/
theorem secondRate_le_of_sharp_le {C amax κ x x₀ y : ℝ} {b : ℕ → ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hb : ∀ j, b j ≤ amax) (h1 : ∀ j, 1 ≤ κ * b j) (hx : 0 ≤ x) (hx₀ : x ≤ x₀)
    (h : C * (κ * amax * (1921 * x₀) +
      Real.sqrt (κ * amax) * (1 + Real.log (κ * amax)) ^ 2) ≤ y) (j : ℕ) :
    secondRate C x (fun j ↦ κ * b j) j ≤ y := by
  have hle : κ * b j ≤ κ * amax := mul_le_mul_of_nonneg_left (hb j) hκ
  have hA : 0 ≤ κ * amax := (zero_le_one.trans (h1 j)).trans hle
  refine (secondRate_le (a := fun j ↦ κ * b j) (j := j) hC hx (h1 j) hle).trans (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx₀ (by norm_num)) hA) le_rfl) hC

/-- **THE FORM OF THE NEXT LEVEL AT THE UNIT FIELD IS THE FORM OF THE EXACT TOWER PLUS THE FORM OF
    THE ERROR ALONG THE LIFTS, UP TO A SQUARE AND A SMALL PART.** For a compact connected simple
    group and sharpnesses in an interval, the constants are chosen in this order: a number `m` of
    steps; the size `θ` of the error, the depth `D₀` of the region and the number `K` of the square;
    the constant `C₃` of the third order; the radius `r₀`; the powers `p` and `A` and the small part
    `w`; the sharpness `κ₀`. THEN at every sharpness from `κ₀` on, for every box, ladder, region and
    function `F` of the finer level in the sense of `RegionStep` whose second derivative at the unit
    field is `κ (Q + E)`, `Q` the kernel of the exact tower and `E` at most `ε` times the power
    weight: if under the law of the finer fields above the unit field the mean of the configurations
    with a free link farther than `r₀ / 32` from the unit is at most half of the third power of
    `1 / κ ^ (p + 4)`, then at two coarse links at the depth `D` of the region, within a power of
    the logarithm of the sharpness of each other, the second derivative of the free energy of the
    finer fields at the unit field is `κ` times the kernel of the exact tower of the coarser level
    plus the form of `E` along the lifts of the two links, up to
    `κ (K (ε + exp (- treeRate D)) ^ 2 + w)` times the power weight in the distance of the coarse
    lattice. -/
theorem exists_form_step {amin amax Λ : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ θ D₀ K : ℝ, 0 < θ ∧ 0 ≤ K ∧
      ∀ C₂ C₃ : ℝ, 0 ≤ C₃ → ∃ r₁ : ℝ, 0 < r₁ ∧
        ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∀ (p A : ℕ) (w : ℝ), 0 < w → ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
          ∀ κ : ℝ, κ₀ ≤ κ → ∀ ε : ℝ, ε ≤ θ → ∀ D : ℝ, D₀ ≤ D →
            ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (bSeq : ℕ → ℝ)
              (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (r k : ℕ)
              (F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ)
              (E : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ),
              RegionStep L Λ amin amax κ C₂ C₃ r₀ ε p A bSeq S r k m F →
              (∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1) →
              (∀ y z : Link4D (scaleBox4D (k + m) Nc) → 𝓜, (∀ e, y e ∈ 𝔤) → (∀ e, z e ∈ 𝔤) →
                rightDers [y, z] F 1 = κ * matForm (frobBil L.repDim) (fun i j ↦
                  towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc) i j + E i j) y z) →
              regionFar L κ bSeq S r k m F (fun _ ↦ 1) (fun _ ↦ 1) (r₀ / 32) ≤
                ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 2 →
              ∀ (R₀ : ℝ) (ℓ₁ ℓ₂ : Link4D (scaleBox4D k Nc)),
                1 + R₀ ≤ (1 + Real.log κ) ^ A → AtDepth S k m D ℓ₁ → AtDepth S k m D ℓ₂ →
                (siteInfDist ℓ₂.1 ℓ₁.1 : ℝ) ≤ R₀ →
                ∃ w₁ w₂ : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ,
                  IsLinkLift amin amax bSeq Nc r k ℓ₁ w₁ ∧ IsLinkLift amin amax bSeq Nc r k ℓ₂ w₂ ∧
                  ∀ a₁ ∈ 𝔤, ∀ a₂ ∈ 𝔤, ‖a₁‖ ≤ 1 → ‖a₂‖ ≤ 1 →
                    |rightDers [atLink ℓ₂ a₂, atLink ℓ₁ a₁] (regionFree L κ bSeq S r k m F)
                        (carrierMatField L fun _ ↦ 1) -
                      κ * ((towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ +
                        kerForm E (w₂ m) (w₁ m)) * frobInner a₂ a₁)| ≤
                    κ * (K * (ε + Real.exp (-(treeRate amin amax m * D))) ^ 2 + w) *
                      pairPow 20 ℓ₂.1 ℓ₁.1 := by
  have hCh : 0 ≤ √(chainConst amin amax) := Real.sqrt_nonneg _
  have hγ := liftRate_pos h0 h01
  have hamax : 0 < amax := h0.trans_le h01
  obtain ⟨C, b₁, a₀, hK⟩ := exists_kernelBounds L
  have hC := hK.nonneg
  obtain ⟨m₂, hm₂⟩ := exists_smoothNum_le hCh hγ (supNum_nonneg h0 h01)
    (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨max 1 m₂, fun m hm ↦ ?_⟩
  obtain ⟨hm1, hmm₂⟩ := max_le_iff.mp hm
  have hsm := hm₂ m hmm₂
  have hsup := supNum_nonneg h0 h01
  have hT := tailNum_nonneg h0 h01 m
  have hSN := siteNum_nonneg hCh (liftRate amin amax) m
  have hsn : 0 ≤ smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m := by
    unfold smoothNum
    positivity
  have hG := greenNum_nonneg h0 h01 m
  have hfl := chainFloor_pos h0 h01 m
  have hgap := chainGap_pos h0 h01 m
  have hgapf := chainGap_le_floor amin amax m
  have hrow := chainRow_pos h0 h01 m
  have hts : 0 ≤ tailSum m := zero_le_one.trans (one_le_tailSum m)
  have htr := traceSize_nonneg L
  have hrt := treeRate_pos h0 h01 m
  have hLN := liftNum_nonneg h0 h01 m
  have hSq := squareNum_nonneg h0 h01 m
  have hFr := freshNum_nonneg h0 h01 m
  obtain ⟨θ, D₀, hθ, hstep⟩ := exists_stepNumbers hK h0 h01 hsm one_pos
  obtain ⟨θa, hθa0, hθa1, hθa⟩ := exists_factor_le hLN (by norm_num : (0 : ℝ) < 1 / 3)
  refine ⟨min (θ / 2) θa, max D₀ (-Real.log θa / treeRate amin amax m),
    2 ^ 20 * squareNum amin amax m, lt_min (half_pos hθ) hθa0, by positivity, fun C₂ C₃ hC₃ ↦ ?_⟩
  obtain ⟨r₁, hr0, hr1, hr⟩ := hstep C₃ hC₃
  refine ⟨r₁, hr0, fun r₀ hr₀ hle p A w hw ↦ ?_⟩
  obtain ⟨-, z, hz⟩ := hr r₀ hr₀ hle
  obtain ⟨v, x₀, z₀, hv0, hv1, hvθ, hvθa, hvw, hx₀, hx₀1, hx₀C, hx₀3, hz₀, hz₀x⟩ :=
    exists_unit_sizes hC hC₃ hamax.le (by positivity : 0 ≤ 2 ^ 20 * freshNum amin amax m) hG hθ hθa0
      (half_pos hw)
  obtain ⟨KR, hKR⟩ : ∃ x, x = (2 + tailNum amin amax m) * tailSum m := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by
    rw [hKR]
    positivity
  have hfluct := eventually_fluctuation_second (Sb := smallBallConst L)
    (La := chainRow amin amax m + chainGap amin amax m)
    (f := chainFloor amin amax m - chainGap amin amax m) (bl := r₀ / 32)
    (KT := C * amax * 7681 ^ 3 + 49152 * C₃) (KR := KR)
    (KM := 2 * crudeNum (traceSize L * amax) * (15361 * (1 + KR)) ^ 3 + (1 + KR) ^ 3)
    (smallBallConst_nonneg L) (by positivity) (by linarith) (by positivity)
    (by linarith) (by positivity) hKR0 (p + 3) A (half_pos hw)
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    ((hz.and hfluct).and (eventually_rates_le hC hamax hv0 hz₀ hx₀C))
  refine ⟨max 1 κ₀, le_max_left _ _, ?_⟩
  intro κ hκ ε hε D hD Nc instNc bSeq S r k F E H hE hunit hfar R₀ ℓ₁ ℓ₂ hR₀ hD₁ hD₂ hd
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.mp hκ
  obtain ⟨hε1, hε2⟩ := le_min_iff.mp hε
  obtain ⟨hDa, hDb⟩ := max_le_iff.mp hD
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  obtain ⟨⟨hz', hfl'⟩, hrate2, hrate1⟩ := hκ₀ κ hκ2
  obtain ⟨t, b₂, -, hn, -⟩ := hz' (fun j ↦ bSeq (r - 1 - j)) (fun j ↦ H.sharp _) ε
    H.err_nonneg hε1 D hDa
  obtain ⟨t₂, b₃, -, hn', -⟩ := hz' (fun _ ↦ amax) (fun _ ↦ ⟨h01, le_rfl⟩) ε
    H.err_nonneg hε1 D hDa
  have hp1 : ∀ j, 1 ≤ κ * bSeq (r - 1 - j) := fun j ↦ hK.one_le.trans (hn.sharp j)
  have hpa : 1 ≤ κ * amax := hK.one_le.trans (hn'.sharp 0)
  -- the numbers of the step at the unit field
  obtain ⟨R, hR⟩ : ∃ y, y = C * (1 + Real.log (κ * amax)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    have := Real.log_nonneg hpa
    rw [hR]
    positivity
  have hRR : R ≤ κ * z := by
    rw [hR]
    exact hn'.first 0
  have hRj : ∀ j, C * (1 + Real.log (κ * bSeq (r - 1 - j))) ≤ R := fun j ↦ by
    have l := Real.log_le_log (zero_lt_one.trans_le (hp1 j))
      (mul_le_mul_of_nonneg_left (H.sharp (r - 1 - j)).2 hκ0.le)
    rw [hR]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have hn1 := stepNumbers_one hn h0 h01 hκ0 (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hR0 hRj hRR
  obtain ⟨x, hx⟩ : ∃ y, y = 2 * greenNum amin amax m * (15361 * R / κ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hxx : x ≤ x₀ := by
    have k1 : R / κ ≤ z₀ := by
      rw [div_le_iff₀ hκ0, hR, mul_comm z₀ κ]
      exact hrate1
    have k2 : x = 2 * greenNum amin amax m * (15361 * (R / κ)) := by
      rw [hx]
      ring
    rw [k2]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 (by norm_num))
      (by positivity)).trans hz₀x
  obtain ⟨b', hb'⟩ : ∃ y, y = r₀ / 32 + 2 * greenNum amin amax m * (15361 * R / κ) := ⟨_, rfl⟩
  rw [← hb'] at hn1
  rw [← hx] at hb'
  have hb'1 : b' ≤ 1 := by linarith
  have hb'2 : r₀ / 32 ≤ b' := by linarith
  -- the rates at the radius of the slope
  have hRs := secondRate_le_of_sharp_le (y := κ * v) hC hκ0.le (b := fun j ↦ bSeq (r - 1 - j))
    (fun j ↦ (H.sharp _).2) hp1 hx0 hxx hrate2
  have h3x : C₃ * (2 * x) * ((2 ^ 20 + 1) * 256) ≤ v := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₃)
      (by norm_num)) hx₀3
    linarith
  have hnf : κ * C₃ * (2 * x) * ((2 ^ 20 + 1) * 256) ≤ κ * v := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3x hκ0.le)
    ring
  obtain ⟨ns, hns⟩ : ∃ y, y = nearNum κ ε (towerPow amin amax) 0 (κ * C₃) x := ⟨_, rfl⟩
  have hns1 : ns ≤ κ * (ε + v) := by
    have e : ns = κ * ε + κ * C₃ * (2 * x) * ((2 ^ 20 + 1) * 256) := by
      rw [hns]
      unfold nearNum
      ring
    rw [e, mul_add]
    linarith
  have hns0 : 0 ≤ ns := by
    rw [hns]
    exact nearNum_nonneg hκ0.le H.err_nonneg (towerPow_nonneg h0 h01) le_rfl
      (mul_nonneg hκ0.le hC₃) hx0
  obtain ⟨X, hX⟩ : ∃ y, y = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (Real.exp_pos _).le
  have hXθ : X ≤ θa := by
    have k1 : -Real.log θa ≤ treeRate amin amax m * D := by
      have := (div_le_iff₀ hrt).mp hDb
      linarith [mul_comm D (treeRate amin amax m)]
    rw [hX, ← Real.exp_log hθa0]
    refine Real.exp_le_exp.mpr ?_
    linarith
  -- the distance of the lifts
  obtain ⟨η, hη⟩ : ∃ y, y = liftErr amin amax κ (κ * v) (ns * (2 ^ 20 * 256)) D m := ⟨_, rfl⟩
  have hηn : η ≤ liftNum amin amax m * (ε + X + v) := by
    rw [hη]
    exact liftErr_le_num h0 h01 hκ0 H.err_nonneg hv0.le hns1 m hX
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact liftErr_nonneg h0 h01 hκ0 (by positivity) (by positivity) D m
  have hη1 : η ≤ 1 := by
    have k1 : ε + X + v ≤ 3 * θa := by linarith
    have k2 := mul_le_mul_of_nonneg_left k1 hLN
    linarith [(by ring : liftNum amin amax m * (3 * θa) = 3 * (liftNum amin amax m * θa))]
  obtain ⟨B, hB⟩ : ∃ y, y = 1 + tailNum amin amax m + η := ⟨_, rfl⟩
  have hB0 : 0 ≤ B * tailSum m := by
    rw [hB]
    positivity
  have hB1 : B * tailSum m ≤ KR := by
    rw [hKR]
    refine mul_le_mul_of_nonneg_right ?_ hts
    rw [hB]
    linarith
  have hferr := formErr_le_square h0 h01 hκ0.le H.err_nonneg (hε2.trans hθa1) hX0 hv0.le hv1 hnf m
    hη0 hηn hη1 hB
  -- the fluctuation
  have hR₀0 : 0 ≤ 1 + R₀ := by
    have k1 : (0 : ℝ) ≤ (siteInfDist ℓ₂.1 ℓ₁.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hT1 : thirdNum C (κ * amax) (κ * C₃) = κ * (C * amax * 7681 ^ 3 + 49152 * C₃) := by
    unfold thirdNum
    ring
  have hM1 : crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p) ≤
      (2 * crudeNum (traceSize L * amax) * (15361 * (1 + KR)) ^ 3 + (1 + KR) ^ 3) *
        κ ^ (p + 3) := by
    have k1 : traceSize L * (κ * amax) = κ * (traceSize L * amax) := by ring
    rw [k1]
    exact crudeSum_le hκ1 (by positivity) hB0 hB1 p
  have hM0 : 0 ≤ crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p) := by
    have k1 := crudeNum_nonneg (by positivity : 0 ≤ traceSize L * (κ * amax))
    unfold crudeSum
    positivity
  obtain ⟨e, s, W, he, he0, he1, hW, hs0, hsb, hs2, hrest⟩ := hfl'
    (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) b'
    (thirdNum C (κ * amax) (κ * C₃)) (B * tailSum m)
    (crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p)) R₀ (Nat.cast_nonneg _) H.free
    hb'2 (by rw [hT1]; positivity) hT1.le hB0 hB1 hM0 hM1 hR₀0 hR₀
  rw [← he] at hfar
  obtain ⟨w₁, w₂, q₁, q₂, hq⟩ := exists_form_at_unit h0 H.sharp H.tree hm1 H.depth hκ1 H.level
    (mul_nonneg hκ0.le hC₃) (pow_nonneg hκ0.le p) H.form hE hunit hn1 hb'1 hx hRs
    (by positivity) (mul_le_mul_of_nonneg_left hvθ hκ0.le) hns hη hB he0 he1 hW hs0 hsb hs2 hfar
    hD₁ hD₂ hd
  refine ⟨w₁, w₂, q₁, q₂, fun a₁ ha₁ a₂ ha₂ hn₁ hn₂ ↦
    (hq a₁ ha₁ a₂ ha₂ hn₁ hn₂).trans (mul_le_mul_of_nonneg_right ?_ (pairPow_pos 20 _ _).le)⟩
  rw [← hX]
  have k1 := mul_le_mul_of_nonneg_left hferr (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have k3 := mul_le_mul_of_nonneg_left hvw hκ0.le
  refine (add_le_add k1 hrest).trans ?_
  calc 2 ^ 20 * (κ * (squareNum amin amax m * (ε + X) ^ 2 + freshNum amin amax m * v)) +
        κ * (w / 2) = κ * (2 ^ 20 * squareNum amin amax m * (ε + X) ^ 2) +
          κ * (2 ^ 20 * freshNum amin amax m * v) + κ * (w / 2) := by ring
    _ ≤ κ * (2 ^ 20 * squareNum amin amax m * (ε + X) ^ 2) + κ * (w / 2) + κ * (w / 2) :=
        add_le_add (add_le_add le_rfl k3) le_rfl
    _ = κ * (2 ^ 20 * squareNum amin amax m * (ε + X) ^ 2 + w) := by ring

end Step

end

end Aperanton.FormOfTheNextLevelAtTheUnitFieldFromTheFormOfTheLevelBelowWithASquaredError4D
