/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D

/-!
# The background of a coarse field with small plaquettes has plaquettes below any fraction of its
own

Namespace `Aperanton.BackgroundOfACleanCoarseFieldHasPlaquettesBelowAnyFractionOfItsOwn4D`.

## What it binds

A ladder of stapled block steps with the sharpnesses `bSeq j` in `[amin, amax]`, for the carrier
of a compact connected simple group, and a coarse field `V` on the level `k`. Every link of `V` is
within `ρ` of the unit and every plaquette of `V` is within `s` of the unit. The background of `V`
through `m` steps is a nearly critical point of the joint potential in the sense of `BackDir`
(root 2856): exponents on all the levels between, zero at the frozen links, with a gauge
function that turns the finest field close to the unit. `linPlaqCurl` is the curl of a link field
at a plaquette and `centredNorm` the sum of the four coordinates of a site of the torus in their
least absolute values.

## What it proves

1. A LINK FIELD ON A TORUS IS A GRADIENT PLUS A CONSTANT FIELD, UP TO ITS CURL TIMES THE DISTANCE
   (`exists_potential_add_const_at`). If the curl of `A` is at most `σ`, there are a function `φ`
   of the sites and four constants `c μ` with `|A (x, μ) - (φ (x + μ) - φ x) - c μ| ≤ 2 σ |x -
   x₀|` at every link, for any base point `x₀`. The sides of the torus do not enter.
2. A FUNCTIONAL THAT IS ZERO ON THE CLOSED FIELDS IS BOUNDED BY THE CURL
   (`norm_sum_smul_le_curl`): `|∑ T ℓ • A ℓ| ≤ 2 σ ∑ |T ℓ| |ℓ - x₀|`.
3. THE LIFTS OF A CLOSED COARSE FIELD ARE CLOSED AT EVERY LEVEL (`chain_closed`,
   `exists_treeLift_closed`): the currents of the chain are zero by the energy identity and the
   stapled average keeps the closed fields closed. The smooth lifts of all the coarse links are
   chosen linearly, so the curl of their sum is zero for every closed coarse field.
4. THE FIRST MOMENT (`sum_abs_smooth_mul_dist_le`, `exists_momentNum_le`). At one fine link the
   sum over the coarse links of the smooth lifts times the distance is at most `momentNum m`, a
   number that goes to zero as `m` grows.
5. THE PLAQUETTE OF A FIELD OF EXPONENTIALS is the unit plus the curl of the exponents up to `32 r
   ^ 2`, `r` their size (`norm_plaquette_exp_sub_le`).
6. THE BACKGROUND (`exists_clean_backDir`). It has the numbers of root 2856, and at every finest
   plaquette its curl is at most `8 momentNum m (s + 128 ρ ^ 2)` plus `1024 ρ tailNum exp (-
   treeRate D)`, the error of the cut at the frozen links at the distance `D`.
7. ANY FRACTION OF ITS OWN (`exists_background_fraction`). For every `ε` in `(0, 1]` there is a
   number `m₁` of `ε` and the interval of the sharpnesses, and for every `m ≥ m₁` a number `C`,
   both free of the sharpness `κ`, of the box and of the depth of the ladder, such that `C ρ ≤ 1`,
   `C ρ ^ 2 ≤ s` and `C ρ exp (- treeRate D) ≤ s` give a background all of whose finest plaquettes
   are within `ε s` of the unit.

## How the proof goes

Along one axis the primitive of `A` on each closed line, less the mean of the line, is a function
of the sites (`cyclePrim`, `lineGauge`); less its gradient the field is the mean of the line in
the direction of the axis, and in the other directions it moves by at most `2 σ` from one site of
the line to the next, because the mean of a line moves by at most `σ` from line to line: the
increments of a function on a cycle have the sum zero (`cycleMean_step`). After the four axes the
field reads no coordinate and is constant. The finest curl of the background is linear in the
exponents of `V` up to the cut at the frozen links, and by 3 it is zero on the gradients and on
the constant fields; so 2 and 4 bound it by the curl of `V`, not by the size of `V`. Statement 5
turns plaquettes into curls for `V` and curls into plaquettes for the background.

## From which hypotheses

The two sizes of `V`, and the distance `D` of its links other than the unit from the frozen links
off the trees. The closed coarse fields contain the constant fields of the torus, whose holonomies
round the torus may be as large as `ρ` allows.

## The constants at the values the hypotheses force

For `ε = 1 / 2` the proof asks `momentNum m ≤ 1 / 128`: at the sharpness one from `m = 340` on,
and there `C` is about `10 ^ 4815`; for the interval `[1 / 2, 2]` they are `350` and `10 ^ 4956`
(proofplan_1219/ro/mg/sh_num.out). They come from the typed rate `3 * 10 ^ (-12)` of the lifts.
With the exact lifts themselves twice the first moment of 2 is `2.06`, `0.53`, `0.11` for one, two
and three steps over a coarse box of side 4 at the sharpness one (ro/mg/ck/ck12_background.cjs):
it falls by about four with every step, as the curl of a smooth field does, and is below one half
at three steps.

## The controls

`V = 1`: the background is the unit field. A gauge transform of the unit has `s = 0`, while its
exponents have a curl of the order `ρ ^ 2` when they do not commute: so the hypothesis `C ρ ^ 2 ≤
s` is needed, and the forged claim leaves it out. A single link away from the unit has `s` of the
order of `ρ`, and the statement is then the smallness of root 2856.

## The field it works towards

The class of the levels on the domain of the coarse fields whose plaquettes are small, in the
place of the fields within a radius of the unit: the third derivative of the next level (root
2879) reads the level below at the finest fields of the configurations near the background
alone, and by statement 7 these have plaquettes within `s` again, also when the coarse field is
first turned to the unit far away at the price of a constant factor in its plaquettes. With the
far configurations of a region of root 2906 this is the step of the class once rough places are
rare, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
the end theorem of SU(2) (root 2769).

## The names it supplies

`cycleMean`; `cyclePrim`; `sum_range_cycle`; `cycleMean_sub`; `norm_cycleMean_le`;
`cycleMean_step`; `cyclePrim_zero`; `cyclePrim_add_one`; `norm_sub_zero_le_of_step`; `CurlLe`;
`CurlLe.nonneg`; `curlLe_of_plaquettes`; `update_shift_same`; `update_shift_ne`;
`shift_update_same`; `shift_add_site`; `lineMean`; `lineGauge`; `flatField`; `flatField_same`;
`flatField_ne`; `lineMean_congr`; `lineGauge_shift_same`; `norm_lineMean_shift_sub_le`;
`norm_sub_lineGauge_sub_le`; `norm_sub_grad_sub_flatField_le`; `curlLe_flatField`;
`flatField_update`; `exists_potential_add_const`; `exists_potential_add_const_at`;
`coarseCurlForm_const`; `sum_smul_grad_eq_zero`; `sum_smul_const_eq_zero`;
`norm_sum_smul_le_curl`; `linPlaqCurl_eq_zero_of_form`; `chain_closed`; `linPlaqCurl_map_eq_sum`;
`exists_treeLift_closed`; `momentNum`; `momentNum_nonneg`; `add_two_mul_exp_le`;
`sum_abs_smooth_mul_dist_le`; `exists_momentNum_le`; `exp_step`; `norm_plaquette_exp_sub_le`;
`norm_linPlaqCurl_le_four`; `linPlaqCurl_add_grad_real`; `norm_curl_sub_sum_le`;
`sum_abs_curl_mul_dist_le`; `exists_clean_backDir`; `norm_plaquette_backPoint_sub_one_le`;
`exists_background_fraction`.

## The domain of the statements

Statements 1 and 2: every normed space of values, every torus. Statements 3 and 4: every box,
every depth, every sequence of sharpnesses in an interval of positive numbers. Statements 5 to 7:
every compact connected simple group with its carrier.
-/

set_option autoImplicit false

namespace Aperanton.BackgroundOfACleanCoarseFieldHasPlaquettesBelowAnyFractionOfItsOwn4D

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
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
  (frobNorm_exp_sub_one_sub_self_le)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_shiftSite4D_le_one siteInfDist_symm
    siteInfDist_triangle)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDers hasDerivAt_rightMove rightDer_one_eq_zero)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun BoundThree atLink atLink_same atLink_ne sum_atLink)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet frobNorm_exp_sub_one_le_of_mem exists_log_of_near_unit
    perfectWith_carrier)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM siteInfDist_eq_zero_sub)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs rightDer_slice)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainKernel chainPotential contDiff_chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (liftAmp liftRate liftRate_pos liftRate_le)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (LevelChain chainConst)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (kernelSize coarseSize_nonneg)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (heldField point_eq_chainPoint ChainBase chainPow chainPow_pos topCorner matForm_frob_comm)
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_symm pairPow_pos sum_pairPow_le treeW)
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
  (StepLink rateOfStep rateOfStep_le sum_stepLink_succ dirSize dirSize_nonneg dirSum sum_dirSize_le
    sum_last_le sum_topCorner_le)
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
  (ExpSites inv_val_of_exp)
open Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
open Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
open Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
  (centredNorm_le_four_mul_siteInfDist)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (coarseCurlForm_latticeGrad_eq_zero)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (coarseCurlForm_stapAvg_le curlMapLin curlPair linkPair)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (curlPair_eq_sum exists_linear_levelChain linkPair_eq_sum)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D (gaugedPot linPlaqCurl_gaugedPot)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D (cornerSeq)
/-! ## Section 1. A function on a cycle: its mean, its primitive, and its steps -/

section Cycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [NeZero n]

/-- The mean of a function on a cycle. -/
def cycleMean (f : ZMod n → E) : E := (n : ℝ)⁻¹ • ∑ t, f t

/-- **(1) `cyclePrim`.** The primitive, zero at zero, of a function on a cycle less its mean. -/
def cyclePrim (f : ZMod n → E) (t : ZMod n) : E :=
  ∑ i ∈ Finset.range t.val, (f (i : ZMod n) - cycleMean f)

omit [NormedSpace ℝ E] in
theorem sum_range_cycle (f : ZMod n → E) :
    ∑ i ∈ Finset.range n, f (i : ZMod n) = ∑ t, f t :=
  Finset.sum_nbij' (fun i ↦ (i : ZMod n)) ZMod.val (fun _ _ ↦ Finset.mem_univ _)
    (fun t _ ↦ Finset.mem_range.mpr (ZMod.val_lt t))
    (fun _ hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
    (fun t _ ↦ ZMod.natCast_zmod_val t) fun _ _ ↦ rfl

theorem cycleMean_sub (f g : ZMod n → E) :
    cycleMean f - cycleMean g = cycleMean fun t ↦ f t - g t := by
  unfold cycleMean
  rw [← smul_sub, ← Finset.sum_sub_distrib]

theorem norm_cycleMean_le {f : ZMod n → E} {M : ℝ} (h : ∀ t, ‖f t‖ ≤ M) :
    ‖cycleMean f‖ ≤ M := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  unfold cycleMean
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦ h t).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

theorem cycleMean_step (q : ZMod n → E) : cycleMean (fun t ↦ q (t + 1) - q t) = 0 := by
  have h : ∑ t, q (t + 1) = ∑ t, q t := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) q
  unfold cycleMean
  rw [Finset.sum_sub_distrib, h, sub_self, smul_zero]

theorem cyclePrim_zero (f : ZMod n → E) : cyclePrim f 0 = 0 := by
  unfold cyclePrim
  rw [ZMod.val_zero, Finset.sum_range_zero]

/-- **(1) The primitive has the steps of the function less its mean at every point of the cycle**,
    the one where the cycle closes included. -/
theorem cyclePrim_add_one (f : ZMod n → E) (t : ZMod n) :
    cyclePrim f (t + 1) - cyclePrim f t = f t - cycleMean f := by
  have h1 : (t + 1).val = (t.val + 1) % n := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have h2 : ∑ i ∈ Finset.range (t.val + 1), (f (i : ZMod n) - cycleMean f) =
      cyclePrim f t + (f t - cycleMean f) := by
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
    rfl
  rcases (Nat.succ_le_of_lt (ZMod.val_lt t)).lt_or_eq with h | h
  · have h3 : cyclePrim f (t + 1) =
        ∑ i ∈ Finset.range (t.val + 1), (f (i : ZMod n) - cycleMean f) := by
      unfold cyclePrim
      rw [h1, Nat.mod_eq_of_lt h]
    rw [h3, h2, add_sub_cancel_left]
  · have h' : t.val + 1 = n := h
    have h3 : cyclePrim f (t + 1) = 0 := by
      unfold cyclePrim
      rw [h1, h', Nat.mod_self, Finset.sum_range_zero]
    have h4 : ∑ i ∈ Finset.range (t.val + 1), (f (i : ZMod n) - cycleMean f) = 0 := by
      rw [h', Finset.sum_sub_distrib, sum_range_cycle, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ]
      unfold cycleMean
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul, sub_self]
    rw [h3, zero_sub]
    exact neg_eq_of_add_eq_zero_right (h2.symm.trans h4)

omit [NormedSpace ℝ E] [NeZero n] in
/-- **(1) A function on a cycle with small steps** is close to its value at zero, in the distance
    of the cycle. -/
theorem norm_sub_zero_le_of_step {h : ZMod n → E} {M : ℝ} (hM : ∀ t, ‖h (t + 1) - h t‖ ≤ M)
    (t : ZMod n) : ‖h t - h 0‖ ≤ M * |centredCoord t| := by
  have up : ∀ i : ℕ, ‖h (i : ZMod n) - h 0‖ ≤ M * i := by
    intro i
    induction i with
    | zero => rw [Nat.cast_zero, sub_self, norm_zero, Nat.cast_zero, mul_zero]
    | succ i ih =>
      have e : h ((i + 1 : ℕ) : ZMod n) - h 0 =
          (h ((i : ZMod n) + 1) - h (i : ZMod n)) + (h (i : ZMod n) - h 0) := by
        rw [Nat.cast_succ, sub_add_sub_cancel]
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (hM _) ih).trans (le_of_eq ?_))
      push_cast
      ring
  have down : ∀ i : ℕ, ‖h (-(i : ZMod n)) - h 0‖ ≤ M * i := by
    intro i
    induction i with
    | zero => rw [Nat.cast_zero, neg_zero, sub_self, norm_zero, Nat.cast_zero, mul_zero]
    | succ i ih =>
      have e0 : -((i + 1 : ℕ) : ZMod n) + 1 = -(i : ZMod n) := by
        push_cast
        ring
      have e : h (-((i + 1 : ℕ) : ZMod n)) - h 0 =
          -(h (-((i + 1 : ℕ) : ZMod n) + 1) - h (-((i + 1 : ℕ) : ZMod n))) +
            (h (-(i : ZMod n)) - h 0) := by
        rw [e0]
        abel
      rw [e]
      refine (norm_add_le _ _).trans
        ((add_le_add ((norm_neg _).le.trans (hM _)) ih).trans (le_of_eq ?_))
      push_cast
      ring
  have ht := ZMod.coe_valMinAbs t
  unfold centredCoord
  rcases Int.eq_nat_or_neg t.valMinAbs with ⟨k, hk | hk⟩
  · have e1 : (k : ZMod n) = t := by
      rw [← ht, hk, Int.cast_natCast]
    have k1 := up k
    rw [e1] at k1
    rwa [hk, Int.cast_natCast, Nat.abs_cast]
  · have e1 : -(k : ZMod n) = t := by
      rw [← ht, hk, Int.cast_neg, Int.cast_natCast]
    have k1 := down k
    rw [e1] at k1
    rwa [hk, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]

end Cycle

/-! ## Section 2. A link field on a torus is a gradient plus a constant field, up to its curl -/

section Torus

variable {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}

/-- **(2) `CurlLe`.** The curl of a link field is at most `σ` at every site and every pair of
    axes. -/
def CurlLe (A : Link4D N → E) (σ : ℝ) : Prop := ∀ (x : Site4D N) (μ ν : Fin 4), μ ≠ ν →
  ‖A (x, μ) + A (shiftSite4D x μ, ν) - A (shiftSite4D x ν, μ) - A (x, ν)‖ ≤ σ

theorem CurlLe.nonneg {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ) : 0 ≤ σ :=
  (norm_nonneg _).trans (hA 0 0 1 (by decide))

/-- The curls at the plaquettes give the curls at every pair of axes. -/
theorem curlLe_of_plaquettes {A : Link4D N → E} {σ : ℝ}
    (h : ∀ P : Plaquette4D N, ‖linPlaqCurl A P‖ ≤ σ) : CurlLe A σ := fun x μ ν hμν ↦ by
  rcases lt_or_gt_of_ne hμν with hlt | hlt
  · exact h (x, ⟨(μ, ν), hlt⟩)
  · have h1 := h (x, ⟨(ν, μ), hlt⟩)
    rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) h1
    change _ = A (x, ν) + A (shiftSite4D x ν, μ) - A (shiftSite4D x μ, ν) - A (x, μ)
    abel

theorem update_shift_same (x : Site4D N) (ν : Fin 4) (t : ZMod (N ν)) :
    Function.update (shiftSite4D x ν) ν t = Function.update x ν t :=
  Function.update_idem _ _ _

theorem update_shift_ne (x : Site4D N) {μ ν : Fin 4} (h : μ ≠ ν) (t : ZMod (N ν)) :
    Function.update (shiftSite4D x μ) ν t = shiftSite4D (Function.update x ν t) μ := by
  unfold shiftSite4D
  rw [Function.update_of_ne h, Function.update_comm h]

theorem shift_update_same (x : Site4D N) (ν : Fin 4) (t : ZMod (N ν)) :
    shiftSite4D (Function.update x ν t) ν = Function.update x ν (t + 1) := by
  unfold shiftSite4D
  rw [Function.update_self, Function.update_idem]

theorem shift_add_site (x z : Site4D N) (μ : Fin 4) :
    shiftSite4D (x + z) μ = shiftSite4D x μ + z := by
  funext i
  unfold shiftSite4D
  by_cases h : i = μ
  · subst h
    rw [Function.update_self, Pi.add_apply, Pi.add_apply, Function.update_self]
    ring
  · rw [Function.update_of_ne h, Pi.add_apply, Pi.add_apply, Function.update_of_ne h]

variable [NormedSpace ℝ E] [∀ μ, NeZero (N μ)]

/-- **(2) `lineMean`.** The mean of a link field along the closed line through a site in the
    direction `ν`. -/
def lineMean (A : Link4D N → E) (ν : Fin 4) (x : Site4D N) : E :=
  cycleMean fun t : ZMod (N ν) ↦ A (Function.update x ν t, ν)

/-- **(2) `lineGauge`.** The primitive of a link field along the closed lines in the direction `ν`,
    zero on the sites with the coordinate zero in this direction. -/
def lineGauge (A : Link4D N → E) (ν : Fin 4) (x : Site4D N) : E :=
  cyclePrim (fun t : ZMod (N ν) ↦ A (Function.update x ν t, ν)) (x ν)

/-- **(2) `flatField`.** The field made flat along one axis: its mean on the lines of the axis, and
    its values at the coordinate zero in the other directions. -/
def flatField (A : Link4D N → E) (ν : Fin 4) : Link4D N → E :=
  fun e ↦ if e.2 = ν then lineMean A ν e.1 else A (Function.update e.1 ν 0, e.2)

theorem flatField_same (A : Link4D N → E) (ν : Fin 4) (x : Site4D N) :
    flatField A ν (x, ν) = lineMean A ν x := ite_eq_left rfl

theorem flatField_ne (A : Link4D N → E) {μ ν : Fin 4} (h : μ ≠ ν) (x : Site4D N) :
    flatField A ν (x, μ) = A (Function.update x ν 0, μ) := ite_eq_right h

theorem lineMean_congr (A : Link4D N → E) {ν : Fin 4} {x y : Site4D N}
    (h : ∀ t, A (Function.update x ν t, ν) = A (Function.update y ν t, ν)) :
    lineMean A ν x = lineMean A ν y := congrArg cycleMean (funext h)

theorem lineGauge_shift_same (A : Link4D N → E) (ν : Fin 4) (x : Site4D N) :
    lineGauge A ν (shiftSite4D x ν) - lineGauge A ν x = A (x, ν) - lineMean A ν x := by
  have e1 : (fun t : ZMod (N ν) ↦ A (Function.update (shiftSite4D x ν) ν t, ν)) =
      fun t ↦ A (Function.update x ν t, ν) := funext fun t ↦ by rw [update_shift_same]
  have e2 : shiftSite4D x ν ν = x ν + 1 := Function.update_self _ _ _
  have h1 : lineGauge A ν (shiftSite4D x ν) =
      cyclePrim (fun t : ZMod (N ν) ↦ A (Function.update x ν t, ν)) (x ν + 1) := by
    unfold lineGauge
    rw [e1, e2]
  rw [h1]
  refine (cyclePrim_add_one (fun t : ZMod (N ν) ↦ A (Function.update x ν t, ν)) (x ν)).trans ?_
  change A (Function.update x ν (x ν), ν) - lineMean A ν x = _
  rw [Function.update_eq_self]

/-- The mean along the lines moves by at most the curl from a line to the next one. -/
theorem norm_lineMean_shift_sub_le {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ) {μ ν : Fin 4}
    (h : μ ≠ ν) (x : Site4D N) : ‖lineMean A ν (shiftSite4D x μ) - lineMean A ν x‖ ≤ σ := by
  have e : lineMean A ν (shiftSite4D x μ) - lineMean A ν x =
      cycleMean fun t : ZMod (N ν) ↦ A (Function.update x ν t, μ) +
        A (shiftSite4D (Function.update x ν t) μ, ν) -
          A (shiftSite4D (Function.update x ν t) ν, μ) - A (Function.update x ν t, ν) := by
    have h1 : (fun t : ZMod (N ν) ↦ A (Function.update x ν t, μ) +
        A (shiftSite4D (Function.update x ν t) μ, ν) -
          A (shiftSite4D (Function.update x ν t) ν, μ) - A (Function.update x ν t, ν)) =
        fun t ↦ (A (Function.update (shiftSite4D x μ) ν t, ν) - A (Function.update x ν t, ν)) -
          (A (Function.update x ν (t + 1), μ) - A (Function.update x ν t, μ)) := by
      funext t
      rw [update_shift_ne x h t, shift_update_same x ν t]
      abel
    rw [h1, ← cycleMean_sub (fun t : ZMod (N ν) ↦ A (Function.update (shiftSite4D x μ) ν t, ν) -
      A (Function.update x ν t, ν)) fun t ↦ A (Function.update x ν (t + 1), μ) -
        A (Function.update x ν t, μ), cycleMean_step fun t ↦ A (Function.update x ν t, μ), sub_zero]
    exact cycleMean_sub _ _
  rw [e]
  exact norm_cycleMean_le fun t ↦ hA (Function.update x ν t) μ ν h

/-- **(2) The field less the gradient of its primitive, against the field made flat**, in a
    direction other than the one of the lines. -/
theorem norm_sub_lineGauge_sub_le {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ) {μ ν : Fin 4}
    (h : μ ≠ ν) (x : Site4D N) :
    ‖A (x, μ) - (lineGauge A ν (shiftSite4D x μ) - lineGauge A ν x) -
      A (Function.update x ν 0, μ)‖ ≤ 2 * σ * |centredCoord (x ν)| := by
  obtain ⟨f, hf⟩ : ∃ f : ZMod (N ν) → E, f = fun t ↦ A (Function.update x ν t, ν) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ZMod (N ν) → E,
    f' = fun t ↦ A (Function.update (shiftSite4D x μ) ν t, ν) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ZMod (N ν) → E, ∀ t, H t =
    A (Function.update x ν t, μ) - (cyclePrim f' t - cyclePrim f t) := ⟨_, fun _ ↦ rfl⟩
  have hstep : ∀ t, ‖H (t + 1) - H t‖ ≤ 2 * σ := fun t ↦ by
    have k1 := cyclePrim_add_one f t
    have k2 := cyclePrim_add_one f' t
    have k3 := hA (Function.update x ν t) μ ν h
    have k4 := norm_lineMean_shift_sub_le hA h x
    have e1 : f t = A (Function.update x ν t, ν) := congrFun hf t
    have e2 : f' t = A (shiftSite4D (Function.update x ν t) μ, ν) := by
      rw [← update_shift_ne x h t]
      exact congrFun hf' t
    have e3 : cycleMean f = lineMean A ν x := by
      rw [hf]
      rfl
    have e4 : cycleMean f' = lineMean A ν (shiftSite4D x μ) := by
      rw [hf']
      rfl
    rw [shift_update_same x ν t] at k3
    have e : H (t + 1) - H t = (lineMean A ν (shiftSite4D x μ) - lineMean A ν x) -
        (A (Function.update x ν t, μ) + A (shiftSite4D (Function.update x ν t) μ, ν) -
          A (Function.update x ν (t + 1), μ) - A (Function.update x ν t, ν)) := by
      have e6 : H (t + 1) - H t = A (Function.update x ν (t + 1), μ) -
          A (Function.update x ν t, μ) - ((cyclePrim f' (t + 1) - cyclePrim f' t) -
            (cyclePrim f (t + 1) - cyclePrim f t)) := by
        rw [hH, hH]
        abel
      rw [e6, k1, k2, e1, e2, e3, e4]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have k := norm_sub_zero_le_of_step hstep (x ν)
  have e0 : H 0 = A (Function.update x ν 0, μ) := by
    rw [hH, cyclePrim_zero, cyclePrim_zero, sub_self, sub_zero]
  have e1 : H (x ν) = A (x, μ) - (lineGauge A ν (shiftSite4D x μ) - lineGauge A ν x) := by
    have e2 : lineGauge A ν (shiftSite4D x μ) = cyclePrim f' (x ν) := by
      have e3 : shiftSite4D x μ ν = x ν := Function.update_of_ne h.symm _ _
      rw [hf']
      unfold lineGauge
      rw [e3]
    have e4 : lineGauge A ν x = cyclePrim f (x ν) := by
      rw [hf]
      rfl
    rw [hH, Function.update_eq_self, e2, e4]
  rwa [e1, e0] at k

/-- The field made flat along one axis differs from the field less a gradient by at most
    `2 σ` times the coordinate of the axis. -/
theorem norm_sub_grad_sub_flatField_le {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ) (ν : Fin 4)
    (x : Site4D N) (μ : Fin 4) :
    ‖A (x, μ) - (lineGauge A ν (shiftSite4D x μ) - lineGauge A ν x) - flatField A ν (x, μ)‖ ≤
      2 * σ * |centredCoord (x ν)| := by
  by_cases h : μ = ν
  · subst h
    have e : A (x, μ) - (A (x, μ) - lineMean A μ x) - lineMean A μ x = 0 := by abel
    rw [lineGauge_shift_same, flatField_same, e, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hA.nonneg) (abs_nonneg _)
  · rw [flatField_ne A h]
    exact norm_sub_lineGauge_sub_le hA h x

/-- The field made flat has the curl of the field. -/
theorem curlLe_flatField {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ) (ν : Fin 4) :
    CurlLe (flatField A ν) σ := fun x μ ρ hμρ ↦ by
  by_cases h1 : μ = ν
  · subst h1
    have e : lineMean A μ x + A (Function.update x μ 0, ρ) - lineMean A μ (shiftSite4D x ρ) -
        A (Function.update x μ 0, ρ) = -(lineMean A μ (shiftSite4D x ρ) - lineMean A μ x) := by
      abel
    rw [flatField_same, flatField_same, flatField_ne A hμρ.symm, flatField_ne A hμρ.symm,
      update_shift_same, e, norm_neg]
    exact norm_lineMean_shift_sub_le hA hμρ.symm x
  by_cases h2 : ρ = ν
  · subst h2
    have e : A (Function.update x ρ 0, μ) + lineMean A ρ (shiftSite4D x μ) -
        A (Function.update x ρ 0, μ) - lineMean A ρ x =
          lineMean A ρ (shiftSite4D x μ) - lineMean A ρ x := by abel
    rw [flatField_same, flatField_same, flatField_ne A hμρ, flatField_ne A hμρ,
      update_shift_same, e]
    exact norm_lineMean_shift_sub_le hA hμρ x
  · rw [flatField_ne A h1, flatField_ne A h2, flatField_ne A h1, flatField_ne A h2,
      update_shift_ne x h1, update_shift_ne x h2]
    exact hA (Function.update x ν 0) μ ρ hμρ

/-- The field made flat does not read the coordinate of the axis, nor any coordinate that the
    field does not read. -/
theorem flatField_update (A : Link4D N → E) (ν ρ : Fin 4) (hρ : ρ = ν ∨
      ∀ (x : Site4D N) (t : ZMod (N ρ)) (μ : Fin 4), A (Function.update x ρ t, μ) = A (x, μ))
    (x : Site4D N) (t : ZMod (N ρ)) (μ : Fin 4) :
    flatField A ν (Function.update x ρ t, μ) = flatField A ν (x, μ) := by
  have key : ∀ (s : ZMod (N ν)) (κ : Fin 4),
      A (Function.update (Function.update x ρ t) ν s, κ) = A (Function.update x ν s, κ) := by
    intro s κ
    by_cases h : ρ = ν
    · subst h
      rw [Function.update_idem]
    · rw [Function.update_comm h]
      exact (hρ.resolve_left h) _ _ _
  by_cases hμ : μ = ν
  · subst hμ
    rw [flatField_same, flatField_same]
    exact lineMean_congr A fun s ↦ key s μ
  · rw [flatField_ne A hμ, flatField_ne A hμ]
    exact key 0 μ

/-- **(2) A LINK FIELD ON A TORUS IS A GRADIENT PLUS A CONSTANT FIELD, UP TO ITS CURL TIMES THE
    DISTANCE FROM A BASE POINT**: if the curl is at most `σ`, there are a function `φ` of the sites
    and a constant field `c` with `|A - grad φ - c| ≤ 2 σ |x|` at every link of the site `x`. -/
theorem exists_potential_add_const {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ) :
    ∃ (φ : Site4D N → E) (c : Fin 4 → E), ∀ (x : Site4D N) (μ : Fin 4),
      ‖A (x, μ) - (φ (shiftSite4D x μ) - φ x) - c μ‖ ≤ 2 * σ * centredNorm x := by
  obtain ⟨A₁, h₁⟩ : ∃ B, B = flatField A 0 := ⟨_, rfl⟩
  obtain ⟨A₂, h₂⟩ : ∃ B, B = flatField A₁ 1 := ⟨_, rfl⟩
  obtain ⟨A₃, h₃⟩ : ∃ B, B = flatField A₂ 2 := ⟨_, rfl⟩
  obtain ⟨A₄, h₄⟩ : ∃ B, B = flatField A₃ 3 := ⟨_, rfl⟩
  have c1 : CurlLe A₁ σ := h₁ ▸ curlLe_flatField hA 0
  have c2 : CurlLe A₂ σ := h₂ ▸ curlLe_flatField c1 1
  have c3 : CurlLe A₃ σ := h₃ ▸ curlLe_flatField c2 2
  have b1 := norm_sub_grad_sub_flatField_le hA 0
  have b2 := norm_sub_grad_sub_flatField_le c1 1
  have b3 := norm_sub_grad_sub_flatField_le c2 2
  have b4 := norm_sub_grad_sub_flatField_le c3 3
  have u1 := flatField_update A 0
  have u2 := flatField_update A₁ 1
  have u3 := flatField_update A₂ 2
  have u4 := flatField_update A₃ 3
  rw [← h₁] at b1 u1
  rw [← h₂] at b2 u2
  rw [← h₃] at b3 u3
  rw [← h₄] at b4 u4
  have i0 := u4 0 (Or.inr (u3 0 (Or.inr (u2 0 (Or.inr (u1 0 (Or.inl rfl)))))))
  have i1 := u4 1 (Or.inr (u3 1 (Or.inr (u2 1 (Or.inl rfl)))))
  have i2 := u4 2 (Or.inr (u3 2 (Or.inl rfl)))
  have i3 := u4 3 (Or.inl rfl)
  have hconst : ∀ (x : Site4D N) (μ : Fin 4), A₄ (x, μ) = A₄ (0, μ) := by
    intro x μ
    have e : Function.update (Function.update (Function.update (Function.update
        (0 : Site4D N) 0 (x 0)) 1 (x 1)) 2 (x 2)) 3 (x 3) = x := by
      funext i
      fin_cases i <;> rfl
    have k := (((i3 _ (x 3) μ).trans (i2 _ (x 2) μ)).trans (i1 _ (x 1) μ)).trans
      (i0 (0 : Site4D N) (x 0) μ)
    rwa [e] at k
  refine ⟨fun x ↦ lineGauge A 0 x + lineGauge A₁ 1 x + lineGauge A₂ 2 x + lineGauge A₃ 3 x,
    fun μ ↦ A₄ (0, μ), fun x μ ↦ ?_⟩
  have e : A (x, μ) - ((lineGauge A 0 (shiftSite4D x μ) + lineGauge A₁ 1 (shiftSite4D x μ) +
      lineGauge A₂ 2 (shiftSite4D x μ) + lineGauge A₃ 3 (shiftSite4D x μ)) -
      (lineGauge A 0 x + lineGauge A₁ 1 x + lineGauge A₂ 2 x + lineGauge A₃ 3 x)) - A₄ (0, μ) =
      (A (x, μ) - (lineGauge A 0 (shiftSite4D x μ) - lineGauge A 0 x) - A₁ (x, μ)) +
      (A₁ (x, μ) - (lineGauge A₁ 1 (shiftSite4D x μ) - lineGauge A₁ 1 x) - A₂ (x, μ)) +
      (A₂ (x, μ) - (lineGauge A₂ 2 (shiftSite4D x μ) - lineGauge A₂ 2 x) - A₃ (x, μ)) +
      (A₃ (x, μ) - (lineGauge A₃ 3 (shiftSite4D x μ) - lineGauge A₃ 3 x) - A₄ (x, μ)) := by
    rw [← hconst x μ]
    abel
  change ‖A (x, μ) - ((lineGauge A 0 (shiftSite4D x μ) + lineGauge A₁ 1 (shiftSite4D x μ) +
      lineGauge A₂ 2 (shiftSite4D x μ) + lineGauge A₃ 3 (shiftSite4D x μ)) -
      (lineGauge A 0 x + lineGauge A₁ 1 x + lineGauge A₂ 2 x + lineGauge A₃ 3 x)) -
        A₄ (0, μ)‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (b1 x μ) (b2 x μ))) (b3 x μ))) (b4 x μ)).trans
      (le_of_eq ?_))
  unfold centredNorm
  rw [Fin.sum_univ_four]
  ring

/-- **(2) The same with the distance from any base point.** -/
theorem exists_potential_add_const_at {A : Link4D N → E} {σ : ℝ} (hA : CurlLe A σ)
    (x₀ : Site4D N) : ∃ (φ : Site4D N → E) (c : Fin 4 → E), ∀ (x : Site4D N) (μ : Fin 4),
      ‖A (x, μ) - (φ (shiftSite4D x μ) - φ x) - c μ‖ ≤ 2 * σ * centredNorm (x - x₀) := by
  have hA' : CurlLe (fun e : Link4D N ↦ A (e.1 + x₀, e.2)) σ := fun x μ ν h ↦ by
    have k := hA (x + x₀) μ ν h
    rwa [shift_add_site, shift_add_site] at k
  obtain ⟨φ, c, h⟩ := exists_potential_add_const hA'
  refine ⟨fun x ↦ φ (x - x₀), c, fun x μ ↦ ?_⟩
  have k := h (x - x₀) μ
  have e : shiftSite4D (x - x₀) μ = shiftSite4D x μ - x₀ := by
    rw [sub_eq_add_neg, shift_add_site, ← sub_eq_add_neg]
  change ‖A (x - x₀ + x₀, μ) - (φ (shiftSite4D (x - x₀) μ) - φ (x - x₀)) - c μ‖ ≤ _ at k
  rwa [sub_add_cancel, e] at k

end Torus

/-! ## Section 3. A functional of the link fields that is zero on the closed fields -/

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Fin 4 → ℕ}
  [∀ μ, NeZero (N μ)]

/-- A constant link field is closed. -/
theorem coarseCurlForm_const (c : Fin 4 → ℝ) :
    coarseCurlForm (fun ℓ : Link4D N ↦ c ℓ.2) = 0 := by
  unfold coarseCurlForm
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  have h : linPlaqCurl (fun ℓ : Link4D N ↦ c ℓ.2) P = 0 := by
    change c P.2.1.1 + c P.2.1.2 - c P.2.1.1 - c P.2.1.2 = 0
    ring
  rw [h, norm_zero, zero_pow two_ne_zero]

/-- A functional that is zero on the closed real fields is zero on the gradients with values in a
    normed space. -/
theorem sum_smul_grad_eq_zero {T : Link4D N → ℝ}
    (hT : ∀ X : Link4D N → ℝ, coarseCurlForm X = 0 → ∑ ℓ, T ℓ * X ℓ = 0) (φ : Site4D N → E) :
    ∑ ℓ : Link4D N, T ℓ • (φ (shiftSite4D ℓ.1 ℓ.2) - φ ℓ.1) = 0 := by
  have e : ∀ y : Site4D N, φ y = ∑ z, (if y = z then (1 : ℝ) else 0) • φ z := fun y ↦ by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have k : ∀ ℓ : Link4D N, T ℓ • (φ (shiftSite4D ℓ.1 ℓ.2) - φ ℓ.1) =
      ∑ z, (T ℓ * latticeGrad4D (fun y : Site4D N ↦ if y = z then (1 : ℝ) else 0) ℓ) • φ z := by
    intro ℓ
    have e1 : ∀ z, (T ℓ * latticeGrad4D (fun y : Site4D N ↦ if y = z then (1 : ℝ) else 0) ℓ) •
        φ z = T ℓ • ((if shiftSite4D ℓ.1 ℓ.2 = z then (1 : ℝ) else 0) • φ z -
          (if ℓ.1 = z then (1 : ℝ) else 0) • φ z) := fun z ↦ by
      rw [mul_smul, ← sub_smul]
      rfl
    rw [Finset.sum_congr rfl fun z _ ↦ e1 z, ← Finset.smul_sum, Finset.sum_sub_distrib,
      ← e (shiftSite4D ℓ.1 ℓ.2), ← e ℓ.1]
  rw [Finset.sum_congr rfl fun ℓ _ ↦ k ℓ, Finset.sum_comm]
  exact Finset.sum_eq_zero fun z _ ↦ by
    rw [← Finset.sum_smul, hT _ (coarseCurlForm_latticeGrad_eq_zero _), zero_smul]

/-- The same on the constant fields. -/
theorem sum_smul_const_eq_zero {T : Link4D N → ℝ}
    (hT : ∀ X : Link4D N → ℝ, coarseCurlForm X = 0 → ∑ ℓ, T ℓ * X ℓ = 0) (c : Fin 4 → E) :
    ∑ ℓ : Link4D N, T ℓ • c ℓ.2 = 0 := by
  have k : ∀ ℓ : Link4D N, T ℓ • c ℓ.2 =
      ∑ μ, (T ℓ * (if ℓ.2 = μ then (1 : ℝ) else 0)) • c μ := fun ℓ ↦ by
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun ℓ _ ↦ k ℓ, Finset.sum_comm]
  exact Finset.sum_eq_zero fun μ _ ↦ by
    rw [← Finset.sum_smul, hT _ (coarseCurlForm_const fun ν ↦ if ν = μ then (1 : ℝ) else 0),
      zero_smul]

/-- **(3) A FUNCTIONAL THAT IS ZERO ON THE CLOSED FIELDS IS BOUNDED BY THE CURL** and the first
    moment of the distance of its coefficients from any base point. -/
theorem norm_sum_smul_le_curl {T : Link4D N → ℝ}
    (hT : ∀ X : Link4D N → ℝ, coarseCurlForm X = 0 → ∑ ℓ, T ℓ * X ℓ = 0) {A : Link4D N → E}
    {σ : ℝ} (hA : CurlLe A σ) (x₀ : Site4D N) :
    ‖∑ ℓ, T ℓ • A ℓ‖ ≤ 2 * σ * ∑ ℓ, |T ℓ| * centredNorm (ℓ.1 - x₀) := by
  obtain ⟨φ, c, h⟩ := exists_potential_add_const_at hA x₀
  have e : ∑ ℓ, T ℓ • A ℓ =
      ∑ ℓ : Link4D N, T ℓ • (A ℓ - (φ (shiftSite4D ℓ.1 ℓ.2) - φ ℓ.1) - c ℓ.2) := by
    have e1 : ∀ ℓ : Link4D N, T ℓ • (A ℓ - (φ (shiftSite4D ℓ.1 ℓ.2) - φ ℓ.1) - c ℓ.2) =
        T ℓ • A ℓ - T ℓ • (φ (shiftSite4D ℓ.1 ℓ.2) - φ ℓ.1) - T ℓ • c ℓ.2 := fun ℓ ↦ by
      simp only [smul_sub]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ e1 ℓ, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_smul_grad_eq_zero hT φ, sum_smul_const_eq_zero hT c, sub_zero, sub_zero]
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h ℓ.1 ℓ.2) (abs_nonneg _)).trans (le_of_eq ?_)
  ring

end Functional

/-! ## Section 4. The exact lifts of a closed coarse field are closed at every level -/

section Closed

/-- A field with curl form zero has curl zero at every plaquette. -/
theorem linPlaqCurl_eq_zero_of_form {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {X : Link4D N → ℝ}
    (hX : coarseCurlForm X = 0) (P : Plaquette4D N) : linPlaqCurl X P = 0 := by
  unfold coarseCurlForm at hX
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hX P (Finset.mem_univ P)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

/-- **(3) A CHAIN OF BLOCK AVERAGES ABOVE A CLOSED COARSE FIELD HAS CLOSED POTENTIALS AT EVERY
    LEVEL**: its currents are zero by the energy identity, and the stapled average keeps the closed
    fields closed. -/
theorem chain_closed {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u)
    (ha : ∀ i, i < J → 0 < aSeq i) (h0 : coarseCurlForm (u 0) = 0) :
    ∀ i, i ≤ J → coarseCurlForm (u i) = 0 := by
  have sqn : ∀ i, 0 ≤ ∑ e, h i e ^ 2 := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have step : ∀ i, i < J → linkPair (h i) (u i) =
      linkPair (h (i + 1)) (u (i + 1)) + (aSeq i)⁻¹ * ∑ e, h i e ^ 2 := fun i hi ↦ by
    rw [hc.pull i hi (u (i + 1)), linkPair_eq_sum, linkPair_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have k2 : u i e = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) e + (aSeq i)⁻¹ * h i e :=
      congrFun (hc.rel i hi) e
    rw [k2]
    ring
  have top : linkPair (h J) (u J) = coarseCurlForm (u J) := by
    rw [hc.top, curlPair_eq_sum]
    unfold coarseCurlForm
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have formn : ∀ i, 0 ≤ coarseCurlForm (u i) := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have nonneg : ∀ k i, i + k = J → 0 ≤ linkPair (h i) (u i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = J := by simpa using hi
      rw [top]
      exact formn i
    | succ k ih =>
      intro i hi
      rw [step i (by omega)]
      exact add_nonneg (ih (i + 1) (by omega))
        (mul_nonneg (inv_nonneg.mpr (ha i (by omega)).le) (sqn i))
  have zero : ∀ i, i ≤ J → linkPair (h i) (u i) = 0 := by
    intro i
    induction i with
    | zero => exact fun _ ↦ hc.null _ h0
    | succ i ih =>
      intro hi
      have k1 := step i (by omega)
      rw [ih (by omega)] at k1
      have k2 := nonneg (J - (i + 1)) (i + 1) (by omega)
      have k3 := mul_nonneg (inv_nonneg.mpr (ha i (by omega)).le) (sqn i)
      linarith
  have cur : ∀ i, i < J → h i = 0 := fun i hi ↦ by
    have k1 := step i hi
    rw [zero i hi.le, zero (i + 1) hi, zero_add] at k1
    have k2 : ∑ e, h i e ^ 2 = 0 :=
      (mul_eq_zero.mp k1.symm).resolve_left (inv_ne_zero (ha i hi).ne')
    funext e
    exact (pow_eq_zero_iff two_ne_zero).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp k2 e (Finset.mem_univ e))
  have down : ∀ k i, i + k = J → coarseCurlForm (u i) = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = J := by simpa using hi
      rw [← top]
      exact zero i le_rfl
    | succ k ih =>
      intro i hi
      have k1 := ih (i + 1) (by omega)
      have k2 : u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) := by
        have k3 := hc.rel i (by omega)
        rwa [cur i (by omega), smul_zero, add_zero] at k3
      have k4 := coarseCurlForm_stapAvg_le (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (u (i + 1))
      rw [k1, mul_zero, ← k2] at k4
      exact le_antisymm k4 (formn i)
  exact fun i hi ↦ down (J - i) i (by omega)

/-- The curl of a linear image of a link field is the sum over the links of the field of the curls
    of the images of the unit fields. -/
theorem linPlaqCurl_map_eq_sum {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)]
    (U : (Link4D N → ℝ) →ₗ[ℝ] (Link4D N' → ℝ)) (X : Link4D N → ℝ) (P : Plaquette4D N') :
    linPlaqCurl (U X) P = ∑ e₀, linPlaqCurl (U (Pi.single e₀ (1 : ℝ))) P * X e₀ := by
  have k3 : X = ∑ e₀, X e₀ • Pi.single e₀ (1 : ℝ) := by
    funext ℓ
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have k4 : (curlMapLin ℝ N') (U X) =
      ∑ e₀, X e₀ • (curlMapLin ℝ N') (U (Pi.single e₀ (1 : ℝ))) := by
    conv_lhs => rw [k3]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    rw [map_smul, map_smul]
  have k5 := congrFun k4 P
  rw [Finset.sum_apply] at k5
  refine k5.trans (Finset.sum_congr rfl fun e₀ _ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- **(3) THE LIFTS OF ALL THE COARSE LINKS, WITH THE CURL OF THEIR SUM ZERO ON THE CLOSED COARSE
    FIELDS**: the lifts in the tree gauge with the pointwise bound of their smooth parts, chosen
    linearly. -/
theorem exists_treeLift_closed {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A : ℕ → Fin 4 → ℕ}
    [∀ i μ, NeZero (A i μ)] (hA : A = fun i ↦ scaleBox4D i Nc) {J : ℕ} (hJ : 1 ≤ J)
    {bSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) :
    ∃ (h v : Link4D (A 0) → ∀ i : ℕ, Link4D (A i) → ℝ)
      (χ : Link4D (A 0) → ∀ i : ℕ, Site4D (A i) → ℝ) (c : Link4D (A 0) → ∀ i : ℕ, Site4D (A i)),
      (∀ e₀, TreeLift A J bSeq (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax)
        e₀ (h e₀) (v e₀) (χ e₀) (c e₀)) ∧
      (∀ e₀ i, i ≤ J → ∀ ℓ, |v e₀ i ℓ| ≤ (1 + i * supNum amin amax) * (1 / 2) ^ i) ∧
      ∀ X : Link4D (A 0) → ℝ, coarseCurlForm X = 0 → ∀ i, i ≤ J → ∀ P : Plaquette4D (A i),
        ∑ e₀, linPlaqCurl (v e₀ i) P * X e₀ = 0 := by
  subst hA
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun i ↦ bSeq (J - 1 - i))
    (fun i ↦ h0.trans_le (hb _).1) J
  refine ⟨fun e₀ i ↦ H i (Pi.single e₀ (1 : ℝ)),
    fun e₀ ↦ gaugedPot Nc fun i ↦ U i (Pi.single e₀ (1 : ℝ)),
    fun e₀ ↦ treeSeq (gaugedPot Nc fun i ↦ U i (Pi.single e₀ (1 : ℝ))),
    fun e₀ ↦ cornerSeq Nc e₀.1,
    fun e₀ ↦ treeLift_of_levelChain Nc hJ h0 hb e₀ (hHU _).2 (hHU _).1,
    fun e₀ ↦ abs_gaugedPot_link_le Nc hJ (hHU _).2 h0 (fun _ _ ↦ hb _) (hHU _).1,
    fun X hX i hi P ↦ ?_⟩
  change ∑ e₀, linPlaqCurl (gaugedPot Nc (fun i ↦ U i (Pi.single e₀ (1 : ℝ))) i) P * X e₀ = 0
  have k1 : coarseCurlForm (U i X) = 0 :=
    chain_closed (hHU X).2 (fun i _ ↦ h0.trans_le (hb _).1)
      ((congrArg coarseCurlForm (hHU X).1).trans hX) i hi
  have k4 := linPlaqCurl_map_eq_sum (U i) X P
  have k5 : linPlaqCurl (U i X) P = 0 := linPlaqCurl_eq_zero_of_form k1 P
  refine Eq.trans ?_ (k4.symm.trans k5)
  exact Finset.sum_congr rfl fun e₀ _ ↦ by rw [linPlaqCurl_gaugedPot]

end Closed

/-! ## Section 5. The first moment of the distance in the sum of the smooth lifts -/

section Moment

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **(4) `momentNum`.** The number of the first moment of the distance in the sum of the smooth
    lifts over the coarse links, `m` levels down. -/
def momentNum (S₀ γ s : ℝ) (m : ℕ) : ℝ :=
  (S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m)) *
    (24 * (m / γ + 1) * (12 * (16 * (2 * (m / γ + 1))) ^ 4))

theorem momentNum_nonneg {S₀ γ s : ℝ} (hS : 0 ≤ S₀) (hγ : 0 < γ) (hs : 0 ≤ s) (m : ℕ) :
    0 ≤ momentNum S₀ γ s m := by
  unfold momentNum
  positivity

/-- A distance times an exponential against the exponential with half of the rate. -/
theorem add_two_mul_exp_le {D d : ℝ} (hD : 1 ≤ D) :
    (d + 2) * Real.exp (-(D⁻¹ * d)) ≤ 6 * D * Real.exp (-((2 * D)⁻¹ * d)) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp ((2 * D)⁻¹ * d) := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]
    exact Real.exp_pos _
  have k1 : (d + 2) * (2 * D)⁻¹ ≤ X * 3 := by
    have k2 : (d + 2) * (2 * D)⁻¹ = (2 * D)⁻¹ * d + D⁻¹ := by
      rw [mul_inv]
      ring
    have k3 : Real.exp (D⁻¹) ≤ 3 := (Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ hD)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
    have k4 := Real.add_one_le_exp ((2 * D)⁻¹ * d + D⁻¹)
    rw [Real.exp_add, ← hX] at k4
    rw [k2]
    have k5 := mul_le_mul_of_nonneg_left k3 hX0.le
    linarith
  have k6 : d + 2 ≤ 6 * D * X := by
    have k7 : d + 2 = 2 * D * ((d + 2) * (2 * D)⁻¹) := by
      rw [mul_comm (d + 2), mul_inv_cancel_left₀ (mul_pos two_pos hD0).ne']
    rw [k7]
    refine (mul_le_mul_of_nonneg_left k1 (mul_pos two_pos hD0).le).trans (le_of_eq ?_)
    ring
  have k8 : Real.exp (-((2 * D)⁻¹ * d)) = X⁻¹ := by rw [Real.exp_neg, hX]
  have k9 : Real.exp (-(D⁻¹ * d)) = X⁻¹ * X⁻¹ := by
    rw [← k8, ← Real.exp_add]
    congr 1
    rw [mul_inv]
    ring
  rw [k8, k9]
  refine (mul_le_mul_of_nonneg_right k6 (mul_pos (inv_pos.mpr hX0) (inv_pos.mpr hX0)).le).trans
    (le_of_eq ?_)
  rw [mul_assoc (6 * D), mul_inv_cancel_left₀ hX0.ne']

variable {N}

/-- **(4) THE FIRST MOMENT OF THE DISTANCE IN THE SUM OF THE SMOOTH LIFTS OF ALL THE COARSE LINKS**
    at one fine link: the distance is the one from the coarse block of a fine site at most one step
    from the link. -/
theorem sum_abs_smooth_mul_dist_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {k m : ℕ} (hm : 1 ≤ m)
    {S₀ γ s : ℝ} (hS : 0 ≤ S₀) (hγ : 0 < γ) (hs : 0 ≤ s) {f : Link4D (N k) → ℝ}
    {x y : Site4D (N (k + m))} (hxy : siteInfDist y x ≤ 1)
    (h1 : ∀ ℓ, |f ℓ| ≤ (1 + m * s) * (1 / 2) ^ m)
    (h2 : ∀ ℓ, |f ℓ| ≤ 2 ^ m * S₀ * Real.exp (-(4 * γ *
      ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m)))) :
    ∑ ℓ, |f ℓ| * centredNorm (ℓ.1 - topBlock N hN k m y) ≤ momentNum S₀ γ s m := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (m : ℝ) / γ + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have : 0 ≤ (m : ℝ) / γ := by positivity
    linarith
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have one : ∀ ℓ, |f ℓ| * centredNorm (ℓ.1 - topBlock N hN k m y) ≤
      C * (24 * D) * Real.exp (-((2 * D)⁻¹ *
        ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m))) := fun ℓ ↦ by
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by
      rw [hd]
      positivity
    have a1 : |f ℓ| ≤ C * Real.exp (-(D⁻¹ * d)) := by
      rw [hC, hD, hd]
      exact abs_le_smooth_exp hm hS hγ hs (by positivity) (h1 ℓ) (h2 ℓ)
    have a2 : centredNorm (ℓ.1 - topBlock N hN k m y) ≤ 4 * (d + 2) := by
      have b1 := centredNorm_le_four_mul_siteInfDist (ℓ.1 - topBlock N hN k m y)
      rw [← siteInfDist_eq_zero_sub] at b1
      have b2 := siteInfDist_topBlock_le N hN k m y ℓ.1
      have b3 := siteInfDist_triangle y x (topCorner N k m ℓ.1)
      have b4 : (siteInfDist y (topCorner N k m ℓ.1) : ℝ) ≤
          1 + (siteInfDist x (topCorner N k m ℓ.1) : ℝ) := by
        exact_mod_cast b3.trans (Nat.add_le_add_right hxy _)
      have b5 := div_le_div_of_nonneg_right b4 hp.le
      rw [add_div, ← hd] at b5
      linarith
    rw [← hd]
    calc |f ℓ| * centredNorm (ℓ.1 - topBlock N hN k m y)
        ≤ C * Real.exp (-(D⁻¹ * d)) * (4 * (d + 2)) :=
          mul_le_mul a1 a2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = 4 * C * ((d + 2) * Real.exp (-(D⁻¹ * d))) := by ring
      _ ≤ 4 * C * (6 * D * Real.exp (-((2 * D)⁻¹ * d))) :=
          mul_le_mul_of_nonneg_left (add_two_mul_exp_le hD1) (by positivity)
      _ = C * (24 * D) * Real.exp (-((2 * D)⁻¹ * d)) := by ring
  refine (Finset.sum_le_sum fun ℓ _ ↦ one ℓ).trans ?_
  rw [← Finset.mul_sum]
  have h2D : 1 ≤ 2 * D := by linarith
  refine (mul_le_mul_of_nonneg_left (sum_topCorner_exp_le N hN k m
    (inv_pos.mpr (zero_lt_one.trans_le h2D)) (inv_le_one_of_one_le₀ h2D) x)
      (mul_nonneg hC0 (by positivity))).trans (le_of_eq ?_)
  unfold momentNum
  rw [div_inv_eq_mul, ← hD, ← hC]
  ring

/-- **(4) THE NUMBER OF THE FIRST MOMENT GOES TO ZERO AS THE NUMBER OF THE LEVELS GROWS.** -/
theorem exists_momentNum_le {S₀ γ s ε : ℝ} (hS : 0 ≤ S₀) (hγ : 0 < γ) (hs : 0 ≤ s)
    (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → momentNum S₀ γ s m ≤ ε := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / γ := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact one_div_pos.mpr hγ
  obtain ⟨C, hC⟩ : ∃ C, C = (S₀ + 3 * (1 + s)) * (24 * (g + 1) * (12 * (32 * (g + 1)) ^ 4)) :=
    ⟨_, rfl⟩
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 6 * (1 / 2) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (n : ℝ) ^ 6 * (1 / 2) ^ n) 1).mpr
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num))
  have h2 := h1.const_mul (2 * C)
  rw [mul_zero] at h2
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  refine ⟨m₀, fun m hm ↦ le_trans ?_ (hm₀ m hm).le⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hD : (m : ℝ) / γ + 1 ≤ (g + 1) * (1 + m) := by
    have e1 : (m : ℝ) / γ = m * g := by rw [hg, mul_one_div]
    rw [e1]
    linarith
  have hD0 : 0 ≤ (m : ℝ) / γ + 1 := by positivity
  have b1 : S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m) ≤
      (S₀ + 3 * (1 + s)) * ((1 + m) * (1 / 2) ^ m) := by
    have k1 : S₀ + 3 * (1 + m * s) ≤ (S₀ + 3 * (1 + s)) * (1 + m) := by
      have t1 := mul_nonneg hS hm0
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 hq.le
    linarith
  have b2 : 24 * ((m : ℝ) / γ + 1) * (12 * (16 * (2 * ((m : ℝ) / γ + 1))) ^ 4) ≤
      24 * ((g + 1) * (1 + m)) * (12 * (32 * ((g + 1) * (1 + m))) ^ 4) := by
    have k3 : (16 * (2 * ((m : ℝ) / γ + 1))) ^ 4 ≤ (32 * ((g + 1) * (1 + m))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left k3 (by norm_num)) (by positivity)
      (by positivity)
  unfold momentNum
  calc (S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m)) *
        (24 * (m / γ + 1) * (12 * (16 * (2 * (m / γ + 1))) ^ 4))
      ≤ (S₀ + 3 * (1 + s)) * ((1 + m) * (1 / 2) ^ m) *
          (24 * ((g + 1) * (1 + m)) * (12 * (32 * ((g + 1) * (1 + m))) ^ 4)) :=
        mul_le_mul b1 b2 (by positivity) (by positivity)
    _ = 2 * C * (((m + 1 : ℕ) : ℝ) ^ 6 * (1 / 2) ^ (m + 1)) := by
        rw [hC, pow_succ (1 / 2 : ℝ) m]
        push_cast
        ring

end Moment

/-! ## Section 6. The plaquette of a field of exponentials is the unit plus its curl -/

section Exponentials

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- One more exponential in a product that is the unit plus a small matrix, up to the square of
    the sizes. -/
theorem exp_step {P p x : 𝓜} {s r : ℝ} (h1 : ‖P - 1 - p‖ ≤ 2 * s ^ 2) (h2 : ‖p‖ ≤ s)
    (hx : x ∈ 𝔤) (hr : ‖x‖ ≤ r) (h : s + r ≤ 1 / 2) :
    ‖P * NormedSpace.exp x - 1 - (p + x)‖ ≤ 2 * (s + r) ^ 2 ∧ ‖p + x‖ ≤ s + r := by
  have hs : 0 ≤ s := (norm_nonneg _).trans h2
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have r1 : ‖NormedSpace.exp x - 1 - x‖ ≤ 2 * r ^ 2 := by
    have k1 : ‖NormedSpace.exp x - 1 - x‖ ≤ 2 * ‖x‖ ^ 2 := by
      have k2 : frobNorm x ≤ 1 / 2 := by
        rw [← ringNorm_eq_frobNorm]
        linarith
      rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
      exact frobNorm_exp_sub_one_sub_self_le k2
    exact k1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) zero_le_two)
  have r2 : ‖NormedSpace.exp x - 1‖ ≤ r := by
    refine le_trans ?_ hr
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_exp_sub_one_le_of_mem L hx
  obtain ⟨B, hB⟩ : ∃ B : 𝓜, B = NormedSpace.exp x := ⟨_, rfl⟩
  rw [← hB] at r1 r2 ⊢
  have r3 : ‖P - 1‖ ≤ 2 * s := by
    have e : P - 1 = (P - 1 - p) + p := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith
  refine ⟨?_, (norm_add_le _ _).trans (add_le_add h2 hr)⟩
  have e : P * B - 1 - (p + x) = (P - 1 - p) + (B - 1 - x) + (P - 1) * (B - 1) := by
    noncomm_ring
  have r4 : ‖(P - 1) * (B - 1)‖ ≤ 2 * s * r :=
    (norm_mul_le _ _).trans (mul_le_mul r3 r2 (norm_nonneg _) (by linarith))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 r1))
    r4).trans ?_)
  nlinarith [mul_nonneg hs hr0]

variable {L}

/-- **(5) THE PLAQUETTE OF A FIELD OF EXPONENTIALS** is the unit plus the curl of the exponents, up
    to 32 times the square of their size. -/
theorem norm_plaquette_exp_sub_le {N : Fin 4 → ℕ} {U : Link4D N → carrierRange L}
    {Y : Link4D N → 𝓜} (hY : ∀ e, Y e ∈ 𝔤) (hU : ∀ e, (U e).1.1 = NormedSpace.exp (Y e)) {r : ℝ}
    (hr : ∀ e, ‖Y e‖ ≤ r) (hr8 : r ≤ 1 / 8) (P : Plaquette4D N) :
    ‖(plaquetteHolonomy4D U P).1.1 - 1 - linPlaqCurl Y P‖ ≤ 32 * r ^ 2 := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := P
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (x, μ))
  have i3 := inv_val_of_exp L (hY (shiftSite4D x ν, μ)) (hU _)
  have i4 := inv_val_of_exp L (hY (x, ν)) (hU _)
  have e : (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩)).1.1 =
      NormedSpace.exp (Y (x, μ)) * NormedSpace.exp (Y (shiftSite4D x μ, ν)) *
        NormedSpace.exp (-Y (shiftSite4D x ν, μ)) * NormedSpace.exp (-Y (x, ν)) := by
    rw [← hU, ← hU, ← i3, ← i4]
    rfl
  have s0 : ‖NormedSpace.exp (Y (x, μ)) - 1 - Y (x, μ)‖ ≤ 2 * r ^ 2 := by
    have k := (exp_step L (P := 1) (p := 0) (s := 0) (r := r) (x := Y (x, μ)) (by
      rw [sub_self, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero]) norm_zero.le
        (hY _) (hr _) (by linarith)).1
    rwa [one_mul, zero_add, zero_add] at k
  have s1 := exp_step L s0 (hr _) (hY (shiftSite4D x μ, ν)) (hr _) (by linarith)
  have n3 : ‖-Y (shiftSite4D x ν, μ)‖ ≤ r := (norm_neg _).trans_le (hr _)
  have n4 : ‖-Y (x, ν)‖ ≤ r := (norm_neg _).trans_le (hr _)
  have s2 := exp_step L s1.1 s1.2 (Submodule.neg_mem _ (hY (shiftSite4D x ν, μ))) n3 (by linarith)
  have s3 := (exp_step L s2.1 s2.2 (Submodule.neg_mem _ (hY (x, ν))) n4 (by linarith)).1
  have c : linPlaqCurl Y (x, ⟨(μ, ν), hlt⟩) = Y (x, μ) + Y (shiftSite4D x μ, ν) +
      -Y (shiftSite4D x ν, μ) + -Y (x, ν) := by
    change Y (x, μ) + Y (shiftSite4D x μ, ν) - Y (shiftSite4D x ν, μ) - Y (x, ν) = _
    abel
  rw [e, c]
  refine s3.trans (le_of_eq ?_)
  ring

end Exponentials

/-! ## Section 7. The background of a coarse field with small plaquettes -/

section Existence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- The curl of a field is at most four times its largest value. -/
theorem norm_linPlaqCurl_le_four {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    {Y : Link4D N → E} {B : ℝ} (h : ∀ e, ‖Y e‖ ≤ B) (P : Plaquette4D N) :
    ‖linPlaqCurl Y P‖ ≤ 4 * B := by
  change ‖Y (P.1, P.2.1.1) + Y (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
    Y (shiftSite4D P.1 P.2.1.2, P.2.1.1) - Y (P.1, P.2.1.2)‖ ≤ 4 * B
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h _) (h _))) (h _))) (h _)).trans (le_of_eq ?_))
  ring

/-- The curl does not change when a gradient is added. -/
theorem linPlaqCurl_add_grad_real {N : Fin 4 → ℕ} (v : Link4D N → ℝ) (φ : Site4D N → ℝ)
    (P : Plaquette4D N) : linPlaqCurl (v + latticeGrad4D φ) P = linPlaqCurl v P := by
  have h := linPlaqCurl_sub_grad (v + latticeGrad4D φ) φ P
  rw [add_sub_cancel_right] at h
  exact h.symm

/-- The curl of a field that is a sum of lifts with their gradients, up to an error, is the sum of
    the curls of the lifts up to four times the error. -/
theorem norm_curl_sub_sum_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {N : Fin 4 → ℕ} {W : Link4D N → E} {v : ι → Link4D N → ℝ} {χ : ι → Site4D N → ℝ} {A : ι → E}
    {B : ℝ} (h : ∀ e, ‖W e - ∑ i, (v i e + latticeGrad4D (χ i) e) • A i‖ ≤ B)
    (P : Plaquette4D N) : ‖linPlaqCurl W P - ∑ i, linPlaqCurl (v i) P • A i‖ ≤ 4 * B := by
  have e : linPlaqCurl W P - ∑ i, linPlaqCurl (v i) P • A i =
      linPlaqCurl (fun e ↦ W e - ∑ i, (v i e + latticeGrad4D (χ i) e) • A i) P := by
    have k1 : ∀ i, linPlaqCurl (v i) P • A i =
        (v i (P.1, P.2.1.1) + latticeGrad4D (χ i) (P.1, P.2.1.1)) • A i +
          (v i (shiftSite4D P.1 P.2.1.1, P.2.1.2) +
            latticeGrad4D (χ i) (shiftSite4D P.1 P.2.1.1, P.2.1.2)) • A i -
          (v i (shiftSite4D P.1 P.2.1.2, P.2.1.1) +
            latticeGrad4D (χ i) (shiftSite4D P.1 P.2.1.2, P.2.1.1)) • A i -
          (v i (P.1, P.2.1.2) + latticeGrad4D (χ i) (P.1, P.2.1.2)) • A i := fun i ↦ by
      rw [← linPlaqCurl_add_grad_real (v i) (χ i) P, ← add_smul, ← sub_smul, ← sub_smul]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ k1 i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    change W (P.1, P.2.1.1) + W (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      W (shiftSite4D P.1 P.2.1.2, P.2.1.1) - W (P.1, P.2.1.2) - _ = _ - _ + (_ - _) - (_ - _) -
        (_ - _)
    abel
  rw [e]
  exact norm_linPlaqCurl_le_four h P

/-- The first moment of the distance in the curls of the smooth lifts at one fine plaquette. -/
theorem sum_abs_curl_mul_dist_le {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {k m : ℕ} (hm : 1 ≤ m) {S₀ γ s : ℝ} (hS : 0 ≤ S₀)
    (hγ : 0 < γ) (hs : 0 ≤ s) {v : Link4D (N k) → Link4D (N (k + m)) → ℝ}
    (h1 : ∀ ℓ e, |v ℓ e| ≤ (1 + m * s) * (1 / 2) ^ m)
    (h2 : ∀ ℓ e, |v ℓ e| ≤ 2 ^ m * S₀ * Real.exp (-(4 * γ *
      ((siteInfDist e.1 (topCorner N k m ℓ.1) : ℝ) / 2 ^ m)))) (P : Plaquette4D (N (k + m))) :
    ∑ ℓ, |linPlaqCurl (v ℓ) P| * centredNorm (ℓ.1 - topBlock N hN k m P.1) ≤
      4 * momentNum S₀ γ s m := by
  have one : ∀ (x : Site4D (N (k + m))) (μ : Fin 4), siteInfDist P.1 x ≤ 1 →
      ∑ ℓ, |v ℓ (x, μ)| * centredNorm (ℓ.1 - topBlock N hN k m P.1) ≤ momentNum S₀ γ s m :=
    fun x μ hx ↦ sum_abs_smooth_mul_dist_le hN hm hS hγ hs hx (fun ℓ ↦ h1 ℓ (x, μ))
      fun ℓ ↦ h2 ℓ (x, μ)
  have s0 : siteInfDist P.1 P.1 ≤ 1 := by
    rw [siteInfDist_self]
    exact Nat.zero_le 1
  have b1 := one P.1 P.2.1.1 s0
  have b2 := one (shiftSite4D P.1 P.2.1.1) P.2.1.2 (siteInfDist_shiftSite4D_le_one _ _)
  have b3 := one (shiftSite4D P.1 P.2.1.2) P.2.1.1 (siteInfDist_shiftSite4D_le_one _ _)
  have b4 := one P.1 P.2.1.2 s0
  have pt : ∀ ℓ, |linPlaqCurl (v ℓ) P| * centredNorm (ℓ.1 - topBlock N hN k m P.1) ≤
      |v ℓ (P.1, P.2.1.1)| * centredNorm (ℓ.1 - topBlock N hN k m P.1) +
        |v ℓ (shiftSite4D P.1 P.2.1.1, P.2.1.2)| * centredNorm (ℓ.1 - topBlock N hN k m P.1) +
        |v ℓ (shiftSite4D P.1 P.2.1.2, P.2.1.1)| * centredNorm (ℓ.1 - topBlock N hN k m P.1) +
        |v ℓ (P.1, P.2.1.2)| * centredNorm (ℓ.1 - topBlock N hN k m P.1) := fun ℓ ↦ by
    rw [← add_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    change |v ℓ (P.1, P.2.1.1) + v ℓ (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      v ℓ (shiftSite4D P.1 P.2.1.2, P.2.1.1) - v ℓ (P.1, P.2.1.2)| ≤ _
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine (Finset.sum_le_sum fun ℓ _ ↦ pt ℓ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- **(6) A COARSE FIELD WITH SMALL PLAQUETTES HAS A BACKGROUND WHOSE FINEST CURLS ARE SMALLER.**
    `V` is within `ρ` of the unit, all its plaquettes are within `s` of the unit, and the links
    where it is not the unit have their corners at the distance `D` of the frozen links off the
    trees. Through `m` block steps there is a background in the sense of `BackDir`, with the numbers
    of `exists_backDir`, whose finest field has at every plaquette a curl of at most
    `8 momentNum m (s + 128 ρ ^ 2)` plus the error of the cut at the frozen links; `momentNum m`
    goes to zero as `m` grows. The sum over the coarse links is bounded by the curl of `V` alone,
    not by its size: the lifts are linear, and exact on the gradients and the constant fields. -/
theorem exists_clean_backDir {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax : ℝ} {bSeq : ℕ → ℝ}
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m : ℕ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) (hm : 1 ≤ m) (hkm : k + m ≤ r) {κ : ℝ}
    (hκ : 0 < κ) {V : Link4D (scaleBox4D k Nc) → carrierRange L} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < expSurjDelta L) (hρ16 : ρ ≤ 1 / 16) (hV : ∀ ℓ, ‖(V ℓ).1.1 - 1‖ ≤ ρ) {s : ℝ}
    (hs : ∀ P, ‖(plaquetteHolonomy4D V P).1.1 - 1‖ ≤ s) {D : ℝ}
    (hD : ∀ ℓ₀, V ℓ₀ ≠ 1 → ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
        D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)) :
    ∃ (X : (Link4D (scaleBox4D k Nc) → 𝓜) × (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜))
      (ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜),
      BackDir L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) V X ψ
        (2 * ρ * (1 + 128 * tailNum amin amax m))
        (2 * ρ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
        (2 * ρ * (smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m +
          128 * (tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)))))
        (2 * ρ * (128 * (tailNum amin amax m * chainRow amin amax m *
          Real.exp (-(treeRate amin amax m * D))))) ∧
      ∀ P : Plaquette4D (scaleBox4D (k + m) Nc),
        ‖linPlaqCurl (lastCLM (fun j ↦ scaleBox4D j Nc) k m X) P‖ ≤
          8 * momentNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m *
            (s + 128 * ρ ^ 2) + 4 * (2 * ρ * (128 * (tailNum amin amax m *
              Real.exp (-(treeRate amin amax m * D))))) := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hT0 := tailNum_nonneg h0 h01 m
  have hr0 : 0 ≤ chainRow amin amax m := (chainRow_pos h0 h01 m).le
  have hS0 := Real.sqrt_nonneg (chainConst amin amax)
  have hγ := liftRate_pos h0 h01
  have hγ1 := liftRate_le h0 h01
  have hN : ∀ j μ, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ := fun _ _ ↦ rfl
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have ha0 : 0 ≤ 2 * ρ := mul_nonneg zero_le_two hρ0
  -- the logarithm of the coarse field
  obtain ⟨A, hA, hAρ, hA0, hAe⟩ := exists_log_of_near_unit L (U := V) (B := {ℓ | V ℓ ≠ 1}) hρ0 hρ
    (fun ℓ _ ↦ by
      rw [← ringNorm_eq_frobNorm]
      exact hV ℓ) fun ℓ hℓ ↦ by_contra fun hne ↦ hℓ hne
  have hAn : ∀ ℓ, ‖A ℓ‖ ≤ 2 * ρ := fun ℓ ↦ by
    rw [ringNorm_eq_frobNorm]
    exact hAρ ℓ
  have hA1 : ∀ ℓ, A ℓ ≠ 0 → V ℓ ≠ 1 := fun ℓ hℓ hv ↦ hℓ (hA0 ℓ fun hmem ↦ hmem hv)
  -- the lifts of the coarse links
  obtain ⟨hh, v, χ, cc, t, hsup, hcl⟩ : ∃ (h v : Link4D (scaleBox4D k Nc) → ∀ i : ℕ,
      Link4D (scaleBox4D (k + i) Nc) → ℝ)
      (χ : Link4D (scaleBox4D k Nc) → ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ)
      (c : Link4D (scaleBox4D k Nc) → ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)),
      (∀ e₀, TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq (liftAmp amin amax)
        √(chainConst amin amax) (liftRate amin amax) e₀ (h e₀) (v e₀) (χ e₀) (c e₀)) ∧
      (∀ e₀ i, i ≤ r - k → ∀ ℓ, |v e₀ i ℓ| ≤ (1 + i * supNum amin amax) * (1 / 2) ^ i) ∧
      ∀ X : Link4D (scaleBox4D k Nc) → ℝ, coarseCurlForm X = 0 → ∀ i, i ≤ r - k →
        ∀ P : Plaquette4D (scaleBox4D (k + i) Nc), ∑ e₀, linPlaqCurl (v e₀ i) P * X e₀ = 0 :=
    exists_treeLift_closed (scaleBox4D_add Nc k) (J := r - k) (by omega) h0 hb
  have hcc : ∀ ℓ₀, cc ℓ₀ m = topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1 := fun ℓ₀ ↦
    corner_eq_topCorner (N := fun j ↦ scaleBox4D j Nc) (t ℓ₀) m
  obtain ⟨w, hw⟩ : ∃ w : Link4D (scaleBox4D k Nc) →
      ChainIdx (fun j ↦ scaleBox4D j Nc) k m → ℝ, w = fun ℓ₀ ↦
    chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v ℓ₀ i + latticeGrad4D (χ ℓ₀ i)) m := ⟨_, rfl⟩
  -- the bounds of the lifts on the links of the chain
  have w1 : ∀ ℓ₀ j, |w ℓ₀ j| ≤ tailNum amin amax m * chainPow (fun j ↦ scaleBox4D j Nc) k m
      (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun ℓ₀ j ↦ by
    rw [hw]
    exact (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ (t ℓ₀) (D := 0)
      (fun i _ _ ↦ Nat.cast_nonneg _) (A ℓ₀)).1 j
  have w2 : ∀ ℓ₀, A ℓ₀ ≠ 0 → ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, |w ℓ₀ j| ≤
      tailNum amin amax m * E * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun ℓ₀ hℓ j hj ↦ by
    rw [hw, hE]
    exact (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ (t ℓ₀)
      (hD ℓ₀ (hA1 ℓ₀ hℓ)) (A ℓ₀)).2.1 j hj
  have sumPow : ∀ (Q : ℝ), 0 ≤ Q → ∀ j, ∑ ℓ₀ : Link4D (scaleBox4D k Nc),
      Q * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j ≤ 128 * Q := fun Q hQ j ↦ by
    rw [← Finset.mul_sum, mul_comm 128 Q]
    exact mul_le_mul_of_nonneg_left
      (sum_chainPow_topCorner_le (fun j ↦ scaleBox4D j Nc) hN k m j) hQ
  have pow0 : ∀ (ℓ₀ : Link4D (scaleBox4D k Nc)) j, 0 ≤ chainPow (fun j ↦ scaleBox4D j Nc) k m
      (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun ℓ₀ j ↦
    (chainPow_pos (fun j ↦ scaleBox4D j Nc) k m _ j).le
  -- the direction and the site field
  obtain ⟨Z, hZ⟩ : ∃ Z : Link4D (scaleBox4D k Nc) → ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
    Z = fun ℓ₀ j ↦ if j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m then 0 else
      w ℓ₀ j • A ℓ₀ := ⟨_, rfl⟩
  have Zin : ∀ ℓ₀, ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, Z ℓ₀ j = 0 :=
    fun ℓ₀ j hj ↦ by
      rw [hZ]
      change (if j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m then (0 : 𝓜) else
        w ℓ₀ j • A ℓ₀) = 0
      simp only [hj, ↓reduceIte]
  have Zout : ∀ ℓ₀, ∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, Z ℓ₀ j = w ℓ₀ j • A ℓ₀ :=
    fun ℓ₀ j hj ↦ by
      rw [hZ]
      change (if j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m then (0 : 𝓜) else
        w ℓ₀ j • A ℓ₀) = w ℓ₀ j • A ℓ₀
      simp only [hj, ↓reduceIte]
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
    X₂ = fun j ↦ ∑ ℓ₀, Z ℓ₀ j := ⟨_, rfl⟩
  have Xin : ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, X₂ j = 0 := fun j hj ↦ by
    rw [hX₂]
    exact Finset.sum_eq_zero fun ℓ₀ _ ↦ Zin ℓ₀ j hj
  have Xout : ∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      X₂ j = ∑ ℓ₀, w ℓ₀ j • A ℓ₀ := fun j hj ↦ by
    rw [hX₂]
    exact Finset.sum_congr rfl fun ℓ₀ _ ↦ Zout ℓ₀ j hj
  have hwA : ∀ j, ‖∑ ℓ₀, w ℓ₀ j • A ℓ₀‖ ≤ 2 * ρ * (128 * tailNum amin amax m) := fun j ↦
    norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ Or.inr (w1 ℓ₀ j))
      (fun ℓ₀ ↦ mul_nonneg hT0 (pow0 ℓ₀ j)) (sumPow _ hT0 j)
  have hcutA : ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      ‖∑ ℓ₀, w ℓ₀ j • A ℓ₀‖ ≤ 2 * ρ * (128 * (tailNum amin amax m * E)) := fun j hj ↦
    norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ by
      by_cases hℓ : A ℓ₀ = 0
      · exact Or.inl hℓ
      · exact Or.inr (w2 ℓ₀ hℓ j hj))
      (fun ℓ₀ ↦ mul_nonneg (mul_nonneg hT0 hE0.le) (pow0 ℓ₀ j))
      (sumPow _ (mul_nonneg hT0 hE0.le) j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜,
    ψ = fun y ↦ ∑ ℓ₀, χ ℓ₀ m y • A ℓ₀ := ⟨_, rfl⟩
  have hmJ : m ≤ r - k := by omega
  -- the sum of the smooth parts of the lifts
  have hsm : ∀ e : Link4D (scaleBox4D (k + m) Nc), ‖∑ ℓ₀, v ℓ₀ m e • A ℓ₀‖ ≤
      2 * ρ * smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m :=
    fun e ↦ norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ Or.inr le_rfl) (fun ℓ₀ ↦ abs_nonneg _)
      (sum_abs_smooth_le (fun j ↦ scaleBox4D j Nc) hN hm hS0 hγ (supNum_nonneg h0 h01)
        (x := e.1) (fun ℓ₀ ↦ hsup ℓ₀ m hmJ e) fun ℓ₀ ↦ by
          have k1 := (t ℓ₀).tail m hmJ e
          rwa [hcc] at k1)
  -- the finest field of the direction against the sum of the lifts
  have hlast : ∀ e : Link4D (scaleBox4D (k + m) Nc),
      ‖lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂) e -
        ∑ ℓ₀, (v ℓ₀ m e + latticeGrad4D (χ ℓ₀ m) e) • A ℓ₀‖ ≤
          2 * ρ * (128 * (tailNum amin amax m * E)) := by
    clear hψ hsm hmJ Zin Zout hZ hX₂ w1 w2 sumPow pow0 hcc hwA hcl
    cases m with
    | zero => exact absurd hm (by omega)
    | succ m =>
      intro e
      have k1 : ∑ ℓ₀, (v ℓ₀ (m + 1) e + latticeGrad4D (χ ℓ₀ (m + 1)) e) • A ℓ₀ =
          ∑ ℓ₀, w ℓ₀ (Sum.inr e) • A ℓ₀ := by
        rw [hw]
        rfl
      rw [k1]
      change ‖X₂ (Sum.inr e) - ∑ ℓ₀, w ℓ₀ (Sum.inr e) • A ℓ₀‖ ≤ _
      by_cases hj : (Sum.inr e : ChainIdx (fun j ↦ scaleBox4D j Nc) k (m + 1)) ∈
          chainFrozen (fun j ↦ scaleBox4D j Nc) S k (m + 1)
      · rw [Xin _ hj, zero_sub, norm_neg]
        exact hcutA _ hj
      · rw [Xout _ hj, sub_self, norm_zero]
        exact mul_nonneg ha0 (mul_nonneg (by norm_num) (mul_nonneg hT0 hE0.le))
  -- the curl of the coarse exponents
  have cA : CurlLe A (s + 128 * ρ ^ 2) := curlLe_of_plaquettes fun P ↦ by
    have k1 := norm_plaquette_exp_sub_le (U := V) hA (fun e ↦ congrFun hAe e) hAn
      (by linarith : 2 * ρ ≤ 1 / 8) P
    have k2 : linPlaqCurl A P = ((plaquetteHolonomy4D V P).1.1 - 1) -
        ((plaquetteHolonomy4D V P).1.1 - 1 - linPlaqCurl A P) := by abel
    rw [k2]
    refine (norm_sub_le _ _).trans ((add_le_add (hs P) k1).trans (le_of_eq ?_))
    ring
  -- the curl of the finest field of the direction
  have curls : ∀ P : Plaquette4D (scaleBox4D (k + m) Nc),
      ‖linPlaqCurl (lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂)) P‖ ≤
        8 * momentNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m *
          (s + 128 * ρ ^ 2) + 4 * (2 * ρ * (128 * (tailNum amin amax m * E))) := fun P ↦ by
    have mom := sum_abs_curl_mul_dist_le (N := fun j ↦ scaleBox4D j Nc) hN hm hS0 hγ
      (supNum_nonneg h0 h01) (v := fun ℓ₀ ↦ v ℓ₀ m) (fun ℓ₀ ↦ hsup ℓ₀ m hmJ) (fun ℓ₀ e ↦ by
        have k1 := (t ℓ₀).tail m hmJ e
        rwa [hcc] at k1) P
    have main := norm_sum_smul_le_curl (T := fun ℓ₀ ↦ linPlaqCurl (v ℓ₀ m) P)
      (fun X hX ↦ hcl X hX m hmJ P) cA (topBlock (fun j ↦ scaleBox4D j Nc) hN k m P.1)
    have k1 := norm_curl_sub_sum_le (χ := fun ℓ₀ ↦ χ ℓ₀ m) (v := fun ℓ₀ ↦ v ℓ₀ m) hlast P
    have k2 := mul_le_mul_of_nonneg_left mom (mul_nonneg zero_le_two cA.nonneg)
    have k3 := norm_add_le (linPlaqCurl (lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂)) P -
      ∑ ℓ₀, linPlaqCurl (v ℓ₀ m) P • A ℓ₀) (∑ ℓ₀, linPlaqCurl (v ℓ₀ m) P • A ℓ₀)
    rw [sub_add_cancel] at k3
    refine (k3.trans (add_le_add k1 (main.trans k2))).trans (le_of_eq ?_)
    ring
  rw [← hE]
  refine ⟨(A, X₂), ψ, ?_, curls⟩
  exact
    { dir := ⟨hA, fun j ↦ by
        by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
        · change X₂ j ∈ 𝔤
          rw [Xin j hj]
          exact Submodule.zero_mem _
        · change X₂ j ∈ 𝔤
          rw [Xout j hj]
          exact Submodule.sum_mem _ fun ℓ₀ _ ↦ Submodule.smul_mem _ _ (hA ℓ₀)⟩
      siteDir := fun x ↦ by
        rw [hψ]
        exact Submodule.sum_mem _ fun ℓ₀ _ ↦ Submodule.smul_mem _ _ (hA ℓ₀)
      sizeNonneg := by positivity
      siteNonneg := mul_nonneg ha0 (siteNum_nonneg hS0 _ m)
      nearNonneg := by
        have k1 := (norm_nonneg _).trans (hsm (Classical.arbitrary _))
        have k2 : 0 ≤ 2 * ρ * (128 * (tailNum amin amax m * E)) := by positivity
        rw [mul_add]
        exact add_nonneg k1 k2
      coarse := fun ℓ ↦ congrFun hAe ℓ
      held := Xin
      sizeCoarse := fun ℓ ↦ (hAn ℓ).trans (by
        have k1 : 0 ≤ 2 * ρ * (128 * tailNum amin amax m) := by positivity
        linarith)
      sizeFine := fun j ↦ by
        have k1 : 0 ≤ 2 * ρ * (128 * tailNum amin amax m) := by positivity
        change ‖X₂ j‖ ≤ _
        by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
        · rw [Xin j hj, norm_zero]
          linarith
        · rw [Xout j hj]
          linarith [hwA j]
      site := fun x ↦ by
        rw [hψ]
        refine norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ Or.inr le_rfl) (fun ℓ₀ ↦ abs_nonneg _) ?_
        refine sum_abs_tail_le (fun j ↦ scaleBox4D j Nc) hN hγ hγ1 (by positivity) (x := x)
          fun ℓ₀ ↦ ?_
        have k1 := (t ℓ₀).gauge m hmJ x
        rwa [hcc] at k1
      near := fun e ↦ by
        have k1 : ψ e.1 + lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂) e -
            ψ (shiftSite4D e.1 e.2) = ∑ ℓ₀, v ℓ₀ m e • A ℓ₀ +
              (lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂) e -
                ∑ ℓ₀, (v ℓ₀ m e + latticeGrad4D (χ ℓ₀ m) e) • A ℓ₀) := by
          have k2 : ∑ ℓ₀, (v ℓ₀ m e + latticeGrad4D (χ ℓ₀ m) e) • A ℓ₀ =
              ∑ ℓ₀, v ℓ₀ m e • A ℓ₀ + (ψ (shiftSite4D e.1 e.2) - ψ e.1) := by
            rw [hψ]
            change _ = _ + (∑ ℓ₀, χ ℓ₀ m (shiftSite4D e.1 e.2) • A ℓ₀ -
              ∑ ℓ₀, χ ℓ₀ m e.1 • A ℓ₀)
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ℓ₀ _ ↦ ?_
            rw [add_smul, ← sub_smul]
            rfl
          rw [k2]
          abel
        rw [k1]
        refine (norm_add_le _ _).trans ((add_le_add (hsm e) (hlast e)).trans (le_of_eq ?_))
        ring
      model := fun y hy ↦ by
        have hX : ((A, X₂) : (Link4D (scaleBox4D k Nc) → 𝓜) ×
            (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜)) =
              ∑ ℓ₀, (atLink ℓ₀ (A ℓ₀), Z ℓ₀) := by
          refine Prod.ext ?_ ?_
          · rw [Prod.fst_sum]
            exact (sum_atLink A).symm
          · rw [Prod.snd_sum]
            funext j
            rw [Finset.sum_apply]
            change X₂ j = _
            rw [hX₂]
        rw [hX, map_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hQ0 : 0 ≤ κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ)) := by
          positivity
        have one : ∀ ℓ₀, |chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
            (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
            ((0 : Link4D (scaleBox4D k Nc) → 𝓜), y) (atLink ℓ₀ (A ℓ₀), Z ℓ₀)| ≤
              ∑ j, κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ)) *
                chainPow (fun j ↦ scaleBox4D j Nc) k m
                  (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j * ‖y j‖ := fun ℓ₀ ↦ by
          by_cases hℓ : A ℓ₀ = 0
          · have k1 : ((atLink ℓ₀ (A ℓ₀), Z ℓ₀) : (Link4D (scaleBox4D k Nc) → 𝓜) ×
                (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜)) = 0 := by
              refine Prod.ext ?_ (funext fun j ↦ ?_)
              · rw [hℓ]
                exact Pi.single_zero ℓ₀
              · by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
                · exact Zin ℓ₀ j hj
                · refine (Zout ℓ₀ j hj).trans ?_
                  rw [hℓ, smul_zero]
                  rfl
            rw [k1, map_zero, abs_zero]
            exact Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg hQ0 (pow0 ℓ₀ j)) (norm_nonneg _)
          · have k1 := (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ (t ℓ₀)
              (hD ℓ₀ (hA1 ℓ₀ hℓ)) (A ℓ₀)).2.2 (Z ℓ₀) (Zin ℓ₀) (fun i hi ↦ by
                rw [Zout ℓ₀ i hi, hw]) y
            rw [← hE] at k1
            refine k1.trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAn ℓ₀) ?_) hκ.le)
                (pow0 ℓ₀ j)) (norm_nonneg _)
            positivity
        refine (Finset.sum_le_sum fun ℓ₀ _ ↦ one ℓ₀).trans ?_
        rw [Finset.sum_comm]
        have col : ∀ j, ∑ ℓ₀ : Link4D (scaleBox4D k Nc),
            κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ)) *
              chainPow (fun j ↦ scaleBox4D j Nc) k m
                (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j * ‖y j‖ ≤
                128 * (κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ))) *
                  ‖y j‖ := fun j ↦ by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sumPow _ hQ0 j) (norm_nonneg _)
        refine (Finset.sum_le_sum fun j _ ↦ col j).trans (le_of_eq ?_)
        rw [← Finset.mul_sum]
        ring }

variable {L}

/-- **(6) The plaquettes of the finest field of a background** from the curls of its direction. -/
theorem norm_plaquette_backPoint_sub_one_le {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {κ : ℝ}
    {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
    {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} {V : Link4D (N k) → carrierRange L}
    {X : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)} {ψ : Site4D (N (k + m)) → 𝓜}
    {c σ τ ν : ℝ} (h : BackDir L N κ b k m S q V X ψ c σ τ ν) (hc : c ≤ 1 / 8)
    (P : Plaquette4D (N (k + m))) :
    ‖(plaquetteHolonomy4D (lastGroup L N k m V (backPoint h)) P).1.1 - 1‖ ≤
      ‖linPlaqCurl (lastCLM N k m X) P‖ + 32 * c ^ 2 := by
  have hY : ∀ e, lastCLM N k m X e ∈ 𝔤 := fun e ↦ by
    cases m with
    | zero => exact h.dir.coarse e
    | succ m => exact h.dir.fine (Sum.inr e)
  have hU : ∀ e, (lastGroup L N k m V (backPoint h) e).1.1 =
      NormedSpace.exp (lastCLM N k m X e) := fun e ↦ by
    cases m with
    | zero => exact h.coarse e
    | succ m => rfl
  have k1 := norm_plaquette_exp_sub_le hY hU (norm_last_le h) hc P
  have k2 : (plaquetteHolonomy4D (lastGroup L N k m V (backPoint h)) P).1.1 - 1 =
      linPlaqCurl (lastCLM N k m X) P +
        ((plaquetteHolonomy4D (lastGroup L N k m V (backPoint h)) P).1.1 - 1 -
          linPlaqCurl (lastCLM N k m X) P) := by abel
  rw [k2]
  exact (norm_add_le _ _).trans (add_le_add le_rfl k1)

variable (L)

/-- **(7) THE BACKGROUND OF A CLEAN COARSE FIELD HAS PLAQUETTES BELOW ANY FRACTION OF ITS OWN.**
    For a compact connected simple group, sharpnesses in an interval and `ε` in `(0, 1]` there is a
    number `m₁` of steps such that for every `m` from `m₁` on there is a number `C` of the group,
    the interval, `ε` and `m` alone with: every coarse field `V` within `ρ` of the unit, whose
    plaquettes are all within `s` of the unit, with `C ρ ≤ 1`, `C ρ ^ 2 ≤ s` and
    `C ρ exp (- treeRate D) ≤ s`, has a background through `m` block steps, with the numbers of
    `exists_backDir`, all plaquettes of whose finest field are within `ε s` of the unit. The box,
    its size and the depth of the ladder are free. -/
theorem exists_background_fraction {amin amax ε : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (bSeq : ℕ → ℝ)
        (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (r k : ℕ) (κ ρ s D : ℝ)
        (V : Link4D (scaleBox4D k Nc) → carrierRange L),
        (∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) → k + m ≤ r → 0 < κ → 0 ≤ ρ → C * ρ ≤ 1 →
        C * ρ ^ 2 ≤ s → C * (ρ * Real.exp (-(treeRate amin amax m * D))) ≤ s →
        (∀ ℓ, ‖(V ℓ).1.1 - 1‖ ≤ ρ) → (∀ P, ‖(plaquetteHolonomy4D V P).1.1 - 1‖ ≤ s) →
        (∀ ℓ₀, V ℓ₀ ≠ 1 → ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
          i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
            D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
              (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)) →
        ∃ (X : (Link4D (scaleBox4D k Nc) → 𝓜) × (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜))
          (ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜)
          (h : BackDir L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
            (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
            (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) V X ψ
            (2 * ρ * (1 + 128 * tailNum amin amax m))
            (2 * ρ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
            (2 * ρ * (smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m +
              128 * (tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)))))
            (2 * ρ * (128 * (tailNum amin amax m * chainRow amin amax m *
              Real.exp (-(treeRate amin amax m * D)))))),
          ∀ P : Plaquette4D (scaleBox4D (k + m) Nc), ‖(plaquetteHolonomy4D
            (lastGroup L (fun j ↦ scaleBox4D j Nc) k m V (backPoint h)) P).1.1 - 1‖ ≤ ε * s := by
  obtain ⟨m₀, hm₀⟩ := exists_momentNum_le (Real.sqrt_nonneg (chainConst amin amax))
    (liftRate_pos h0 h01) (supNum_nonneg h0 h01) (by positivity : (0 : ℝ) < ε / 64)
  refine ⟨max 1 m₀, fun m hm ↦ ?_⟩
  obtain ⟨hm1, hm2⟩ := max_le_iff.mp hm
  have hmom := hm₀ m hm2
  obtain ⟨T, hT⟩ : ∃ T, T = tailNum amin amax m := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact tailNum_nonneg h0 h01 m
  have hδ := expSurjDelta_pos L
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * (16 + 128 * (1 + 128 * T) ^ 2) + 8192 * T := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ε⁻¹ * K + 16 * (1 + 128 * T) + (expSurjDelta L)⁻¹ + 1 := ⟨_, rfl⟩
  have hδ' : 0 < (expSurjDelta L)⁻¹ := inv_pos.mpr hδ
  have hsq : 0 ≤ (1 + 128 * T) ^ 2 := sq_nonneg _
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have hεK : 0 ≤ ε⁻¹ * K := mul_nonneg (inv_pos.mpr hε).le hK0
  have hC1 : 1 ≤ C := by
    rw [hC]
    linarith
  refine ⟨C, hC1, ?_⟩
  intro Nc inst bSeq S r k κ ρ s D V hb hkm hκ hρ0 h1 h2 h3 hV hs hD
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  rw [← hE] at h3
  have part : ∀ {c x y : ℝ}, 0 ≤ x → c ≤ C → C * x ≤ y → c * x ≤ y := fun hx hc hy ↦
    (mul_le_mul_of_nonneg_right hc hx).trans hy
  have c16 : 16 * ρ ≤ 1 := part hρ0 (by rw [hC]; linarith) h1
  have cδ : ρ < expSurjDelta L := by
    have k1 : ((expSurjDelta L)⁻¹ + 1) * ρ ≤ 1 := part hρ0 (by rw [hC]; linarith) h1
    rcases hρ0.lt_or_eq with hpos | hzero
    · have k2 : (expSurjDelta L)⁻¹ * ρ < 1 := by linarith
      rwa [inv_mul_lt_iff₀ hδ, mul_one] at k2
    · rw [← hzero]
      exact hδ
  have cc : 2 * ρ * (1 + 128 * T) ≤ 1 / 8 := by
    have k1 : 16 * (1 + 128 * T) * ρ ≤ 1 := part hρ0 (by rw [hC]; linarith) h1
    linarith
  have c2 : K * ρ ^ 2 ≤ ε * s := by
    have k1 : ε⁻¹ * K * ρ ^ 2 ≤ s := part (sq_nonneg ρ) (by rw [hC]; linarith) h2
    rwa [mul_assoc, inv_mul_le_iff₀ hε] at k1
  have c3 : K * (ρ * E) ≤ ε * s := by
    have k1 : ε⁻¹ * K * (ρ * E) ≤ s :=
      part (mul_nonneg hρ0 hE0.le) (by rw [hC]; linarith) h3
    rwa [mul_assoc, inv_mul_le_iff₀ hε] at k1
  obtain ⟨X, ψ, h, hX⟩ := exists_clean_backDir L h0 hb hm1 hkm hκ hρ0 cδ (by linarith) hV hs hD
  refine ⟨X, ψ, h, fun P ↦ ?_⟩
  have k1 : ‖(plaquetteHolonomy4D
      (lastGroup L (fun j ↦ scaleBox4D j Nc) k m V (backPoint h)) P).1.1 - 1‖ ≤
      ‖linPlaqCurl (lastCLM (fun j ↦ scaleBox4D j Nc) k m X) P‖ +
        32 * (2 * ρ * (1 + 128 * T)) ^ 2 := by
    rw [hT]
    exact norm_plaquette_backPoint_sub_one_le h (by rw [← hT]; exact cc) P
  have k2 := hX P
  rw [← hT, ← hE] at k2
  have s0 : 0 ≤ s := (norm_nonneg _).trans (hs (0, ⟨(0, 1), by decide⟩))
  have k3 : 8 * momentNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m *
      (s + 128 * ρ ^ 2) ≤ ε / 8 * (s + 128 * ρ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine k1.trans ((add_le_add (k2.trans (add_le_add k3 le_rfl)) le_rfl).trans ?_)
  have e1 : 32 * (2 * ρ * (1 + 128 * T)) ^ 2 = 128 * (1 + 128 * T) ^ 2 * ρ ^ 2 := by ring
  have e2 : 4 * (2 * ρ * (128 * (T * E))) = 1024 * T * (ρ * E) := by ring
  have k4 : 8 * (16 + 128 * (1 + 128 * T) ^ 2) * ρ ^ 2 ≤ ε * s :=
    (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (sq_nonneg ρ)).trans c2
  have k5 : 8192 * T * (ρ * E) ≤ ε * s :=
    (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (mul_nonneg hρ0 hE0.le)).trans c3
  have k6 : ε * ρ ^ 2 ≤ ρ ^ 2 := mul_le_of_le_one_left (sq_nonneg ρ) hε1
  have k7 : 0 ≤ ε * s := mul_nonneg hε.le s0
  rw [e1, e2]
  linarith

end Existence

end

end Aperanton.BackgroundOfACleanCoarseFieldHasPlaquettesBelowAnyFractionOfItsOwn4D
