/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
import Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
/-!
# The kernel of a coarse link near the unit field at the order of its sharpness

Namespace `Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linkExponent`, `linkFree`, `jointPotential` (root 2741): the exponent of the kernel of a coarse
link (`a / 192` times the sum over the 192 stapled paths of the real traces of the coarse variable
against the path), the logarithm of its normaliser with the sign minus, the potential of a block
step; `linStapledAvg`: the stapled average; `NearMinimum`, `NearLift`, `NearFlat`,
`abs_second_sub_le`, `abs_third_sub_mean_le` (root 2759) and `exists_nearMinimum` (root 2760): the
derivatives of a free energy at a point near a minimum of its potential.

## What it proves

1. `rightDers_two_wordFun_one`: THE SECOND DERIVATIVE OF THE TRACE OF A WORD AT THE UNIT FIELD,
   along two skew directions, is the trace of the product of the two first orders of the word
   (`wordSum`); `norm_fieldWordVal_sub_one_le`, `abs_rightDers_wordFun_sub_one_le`: a word and its
   derivatives at a field near the unit against the unit.
2. `coarseSize`, `pathCov`: the size of a fine field at a coarse link, summed along the 192 paths,
   and the covariance of two fields over the paths; `rightDers_two_linkExponent_one`: the second
   derivative of the exponent at the unit field, exactly: minus `a` times the inner product of the
   two differences to the stapled average, and `a` times the covariance;
   `abs_rightDers_linkExponent_sub_one_le`: near the unit, one more factor of the size of the field
   less the unit, at every order.
3. `linkFree_eq_paramFree`: THE NORMALISER OF A COARSE LINK IS A FREE ENERGY WITH ONE FREE GROUP
   VARIABLE, so the statements of roots 2759 and 2760 read it.
4. `exists_nearMinimum_varPot`, `exists_lift_varPot`, `nearLift_varPot`, `nearFlat_varPot`: its
   point near a minimum within `2 A D` of the unit (`D` the size of the fine field less the unit,
   `A = traceSize`), exact lifts, and their bounds.
5. `exists_linkFree_bounds`: THE NORMALISER AT THE ORDERS ONE, TWO AND THREE: numbers `C`, `b₁`,
   `a₀` of the group alone such that for `a ≥ a₀` and `D ≤ b₁`, along directions of the sizes `Sᵢ`:
   the first derivative is at most `C (a D + 1 + log a) S`; the second is minus `a` times the
   covariance over the paths up to `C (a D + √a (1 + log a)²) S₂ S₁`; the third is at most
   `C a S₃ S₂ S₁`.
6. `kernelLog`, `jointPotential_eq_sub_kernelLog`: the logarithm of the kernel of a coarse link; the
   potential of a block step is the fine potential less their sum.
7. `exists_kernelLog_bounds`: THE KERNEL OF ONE COARSE LINK. With `d` the distance of the coarse
   variable to the unit, the second derivative of the logarithm of the kernel is

       - a ⟪Z₂ ℓ - avg X₂ ℓ, Z₁ ℓ - avg X₁ ℓ⟫ + O (a (D + d) + √a (1 + log a)²) S₂ S₁ ,

   the covariance over the paths of the exponent and the one of the normaliser cancel; the first
   derivative is at most `C (a (D + d) + 1 + log a) S`, the third at most `C a S₃ S₂ S₁`.

## The row

Root 2741 writes the weight of a level as the exponential of minus a smooth free energy, with crude
bounds in powers of the sharpness; root 2786 has the model of a chain of block steps, the square of
the difference to the stapled average at every step. This module has the kernel of one coarse link
against that square, with an error of the order of the square root of the sharpness at the unit
field and one more factor of the distance near it.

## The constants at the values the hypotheses force

For SU(2): `traceSize = 2`, `liftSize = 5`, `varConst = 250`, the radius `b₀` at most `1 / 30`,
`b₁` at most `1 / 270`, `awayConst` at least `23`, `C` at least `3.5 · 10 ^ 18`, `a₀` at least
`1.1 · 10 ^ 11` (`pr_const.cjs` beside the module's text in the working folder). AGAINST THE
QUANTITY THEY ARE USED WITH: the error `C √a (1 + log a)²` stands against `a` times a number of the
model of a chain; the quotient at one link is below `1 / 100` from `a = 4 · 10 ^ 49` on, and `a`,
the sharpness, is chosen last.

## The controls

At the unit fields and along a constant direction, `Z₂ ℓ = avg X₂ ℓ`: the main term is zero, as the
gauge invariance asks. The covariance over the paths is `a` times a number of the order one for
fields that differ along the paths: each of the two parts of the kernel alone carries it, their sum
is free of it. One path in the place of 192: the covariance is zero and the kernel is the one of
the Wilson weight of a single variable.

## The field it works towards

The second derivative of the potential of a chain of block steps near the unit field against its
model (`towerChain_model`, root 2786), for its point near a minimum and its exact lifts (root 2760)
and the local bounds of a level at the next level (`LevelBounds`, root 2727; the plan page of the
wall, section 24.83, point 8): the chart modulus of the weight of every level (the ingredient
(iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`contractiveField_one`; `norm_fieldWordVal_sub_one_le`; `abs_rightDers_wordFun_sub_one_le`;
`VarWord`; `wordSum`; `varWord_append`; `varWord_starWord`; `wordSum_append`;
`wordSum_starWord`; `unitSum`; `unitSum_cons`; `unitSum_append`; `unitSum_map_cons`;
`unitSum_map_link`; `unitSum_map_starLink`; `fieldWordVal_one_link`;
`fieldWordVal_one_starLink`; `fieldWordVal_one_of_var`; `unitSum_wordDers_link`;
`unitSum_wordDers_starLink`; `unitSum_wordDers_fixed`; `unitSum_wordDers`;
`unitSum_flatMap_cons`; `unitSum_flatMap_link`; `unitSum_flatMap_starLink`; `trace_unitSum_two`;
`rightDers_two_wordFun_one`; `rightDer_wordFun_one`; `varWord_pathWord`; `wordSum_pathWord`;
`wordCount_pathWord_at`; `fieldWordVal_pathWord_at`; `coarseSize`; `linkSize`;
`coarseSize_nonneg`; `linkSize_nonneg`; `wordCount_path_le`; `linkWord`; `varWord_linkWord`;
`wordSum_linkWord`; `wordCount_linkWord`; `fixedSize_linkWord`; `star_wordSum`;
`wordCount_smul`; `coarseSize_smul`; `linStapledAvg_eq_pathTerms`; `pathCov`; `mean_mul_sub`;
`linkExponent_neg`; `sum_pathTerms_le`; `abs_rightDers_linkExponent_le_size`;
`abs_rightDers_linkExponent_sub_one_le`; `rightDers_two_linkExponent_one`;
`rightDer_linkExponent_one`; `varPot`; `contDiff_varPot`; `rightDers_varPot`;
`linkFree_eq_paramFree`; `wordSum_mem`; `wordSum_smul`; `linStapledAvg_mem`;
`linStapledPath_smul_real`; `linStapledAvg_smul_real`; `pathCov_smul`; `coarseSize_zero`;
`linStapledAvg_zero_field`; `pathCov_zero_left`; `varSize`; `varSize_nonneg`; `joinCLM_one`;
`rightDers_smul_list`; `rightDers_slice_two`; `reTrace_mul_swap`; `reTrace_mul_of_skew`;
`reTrace_of_skew`; `traceSize`; `traceSize_nonneg`; `contractiveField_carrier`; `unitOn_unit`;
`joinCLM_carrier`; `varSize_point`; `varSize_eq`; `varSize_zero_left`;
`abs_rightDers_varPot_le`; `abs_rightDers_varPot_sub_one_le`; `star_join`;
`rightDers_two_varPot_one`; `rightDer_varPot_one`; `varPot_eq_sum`; `varPot_ge`;
`fieldRoot_unit`; `kernelModel_unit`; `modelForm_unit`; `zero_dir_mem`;
`abs_second_varPot_sub_le`; `exists_nearMinimum_varPot`; `exists_lift_varPot`;
`nearLift_varPot`; `nearFlat_varPot`; `abs_le_mul_of_scaled`; `one_add_log_le`;
`exists_sharp_log`; `remainders_le`; `combine_le`; `abs_add_le_of_parts`; `abs_le_of_sub`;
`abs_first_sub_le`; `liftSize`; `varConst`; `awayConst`; `linkConst`; `one_le_liftSize`;
`varConst_nonneg`; `ten_le_awayConst`; `trace_mul_liftSize_le`; `exists_point_varPot`;
`exists_dir_lift`; `linkConst_parts`; `LinkSetting`; `abs_varPot_point_sub_one_le`;
`linkFree_first_le`; `linkFree_second_le`; `linkFree_third_le`; `kernelLog`;
`jointPotential_eq_sub_kernelLog`; `kernelSize`; `exists_linkRadius`; `exists_linkFree_bounds`;
`rightDers_kernelLog`; `joinCLM_carrier_pair`; `kernelSize_point`; `kernelSize_nonneg`;
`coarseSize_le_kernelSize`; `abs_rightDers_pairExponent_le`;
`abs_rightDers_pairExponent_sub_one_le`; `exists_kernelLog_bounds`.

## The domain of the statements

Sections 1 and 2: every real normed algebra with a star, every trace functional; sections 3 to 8:
every compact connected simple Lie group with its carrier of matrices, every pair of four-
dimensional tori, every coarse link, every sharpness `a ≥ a₀`.
-/

set_option autoImplicit false

namespace Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D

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

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer_const_mul_fun rightField rightDer rightDers rightDers_cons contDiff_rightDer
    contDiff_rightDers rightDer_smul_dir)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas potMean potFree)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramFree paramMean bddMeas_param unitOn continuous_unitOn)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
  (SmallWeight smallWeight_mono abs_potMean_sub_le_of_nearTo)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (FieldLetter fieldLetterVal fieldWordVal wordDers wordDersList fixedSize wordCount
    wordCount_nonneg wordCount_of_mem_wordDersList sum_fixedSize_wordDersList ContractiveField
    norm_fieldWordVal_le wordFun contDiff_wordFun rightDer_wordFun rightDers_wordFun wordsFun
    rightDers_wordsFun)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField fieldRoot fieldRoot_nonneg)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (fieldWordVal_append fixedSize_append wordCount_append starLetter starWord fieldWordVal_starWord
    fixedSize_starWord wordCount_starWord stepWord fwdWord pathWord fixedSize_pathWord
    rightDers_comp_hom rightDers_add_fun joinCLM joinCLM_mul contDiff_join endCLM
    abs_potMean_le_of_abs_le UnitaryHom pathTerms card_pathTerms linkExponent
    contDiff_linkExponent contDiff_linkExponent_join abs_rightDers_linkExponent_le linkFree
    contDiff_linkFree jointPotential matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs offDist NearMinimum smallBallConst smallBallConst_nonneg smallWeight_of_sharp NearLift
    NearFlat nearTo_lift liftRule_right abs_second_sub_le abs_third_sub_mean_le contDiff_slice
    rightDer_slice)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (matForm frobBil_apply kernelModel kernelModel_apply)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos)
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)

/-! ## Section 1. A word at a field near the unit, against its value at the unit -/

section Words

variable {J M : Type*} [NormedRing M] [StarRing M]

/-- The unit field does not raise a norm. -/
theorem contractiveField_one : ContractiveField (1 : J → M) := fun e a ↦ by
  rw [Pi.one_apply, star_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- **THE VALUE OF A WORD AT A CONTRACTIVE FIELD AGAINST ITS VALUE AT THE UNIT FIELD**: the
    difference is at most the size of the field less one along the word, times the size of the
    word. -/
theorem norm_fieldWordVal_sub_one_le [NormedStarGroup M] {U : J → M} (hU : ContractiveField U)
    (w : List (FieldLetter J M)) :
    ‖fieldWordVal U w - fieldWordVal 1 w‖ ≤
      wordCount (U - 1) w * (fixedSize w * ‖(1 : M)‖) := by
  induction w with
  | nil =>
    change ‖(1 : M) - 1‖ ≤ 0 * _
    rw [sub_self, norm_zero, zero_mul]
  | cons l w ih =>
    have hv := norm_fieldWordVal_le (contractiveField_one (J := J) (M := M)) w
    have key : ∀ u : M, (∀ a : M, ‖u * a‖ ≤ ‖a‖) →
        ‖u * fieldWordVal U w - fieldWordVal 1 w‖ ≤
          (‖u - 1‖ + wordCount (U - 1) w) * (fixedSize w * ‖(1 : M)‖) := fun u hu ↦ by
      have e : u * fieldWordVal U w - fieldWordVal 1 w =
          (u - 1) * fieldWordVal 1 w + u * (fieldWordVal U w - fieldWordVal 1 w) := by
        noncomm_ring
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((hu _).trans ih))
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    cases l with
    | link e =>
      change ‖U e * fieldWordVal U w - (1 : M) * fieldWordVal 1 w‖ ≤
        (‖U e - 1‖ + wordCount (U - 1) w) * (fixedSize w * ‖(1 : M)‖)
      rw [one_mul (fieldWordVal 1 w)]
      exact key (U e) fun a ↦ (hU e a).1
    | starLink e =>
      change ‖star (U e) * fieldWordVal U w - star (1 : M) * fieldWordVal 1 w‖ ≤
        (‖U e - 1‖ + wordCount (U - 1) w) * (fixedSize w * ‖(1 : M)‖)
      have e1 : star (U e) - 1 = star (U e - 1) := by rw [star_sub, star_one]
      rw [star_one, one_mul (fieldWordVal 1 w), ← norm_star (U e - 1), ← e1]
      exact key (star (U e)) fun a ↦ (hU e a).2
    | fixed c =>
      change ‖c * fieldWordVal U w - c * fieldWordVal 1 w‖ ≤
        wordCount (U - 1) w * (‖c‖ * fixedSize w * ‖(1 : M)‖)
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ih (norm_nonneg c)).trans
        (le_of_eq ?_))
      ring

/-- **THE ITERATED DERIVATIVES OF A WORD AT A CONTRACTIVE FIELD AGAINST THOSE AT THE UNIT FIELD**:
    one more factor, the size of the field less one along the word. -/
theorem abs_rightDers_wordFun_sub_one_le [Fintype J] [NormedAlgebra ℝ M] [NormedStarGroup M]
    [StarModule ℝ M] (φ : M →L[ℝ] ℝ) (w : List (FieldLetter J M)) (l : List (J → M)) {U : J → M}
    (hU : ContractiveField U) :
    |rightDers l (wordFun φ w) U - rightDers l (wordFun φ w) 1| ≤ ‖φ‖ * ‖(1 : M)‖ *
      (wordCount (U - 1) w * ((l.map fun X ↦ wordCount X w).prod * fixedSize w)) := by
  have h1 : ∀ L : List (List (FieldLetter J M)),
      (∀ v ∈ L, wordCount (U - 1) v = wordCount (U - 1) w) →
      |(L.map fun v ↦ wordFun φ v U).sum - (L.map fun v ↦ wordFun φ v 1).sum| ≤
        ‖φ‖ * ‖(1 : M)‖ * (wordCount (U - 1) w * (L.map fixedSize).sum) := by
    intro L
    induction L with
    | nil =>
      intro _
      change |(0 : ℝ) - 0| ≤ ‖φ‖ * ‖(1 : M)‖ * (wordCount (U - 1) w * 0)
      rw [sub_self, abs_zero, mul_zero, mul_zero]
    | cons v L ih =>
      intro hL
      have k1 := ih fun v' hv' ↦ hL v' (List.mem_cons_of_mem v hv')
      have k2 : |wordFun φ v U - wordFun φ v 1| ≤
          ‖φ‖ * ‖(1 : M)‖ * (wordCount (U - 1) w * fixedSize v) := by
        unfold wordFun
        rw [← map_sub]
        have k3 : |φ (fieldWordVal U v - fieldWordVal 1 v)| ≤
            ‖φ‖ * ‖fieldWordVal U v - fieldWordVal 1 v‖ := φ.le_opNorm _
        have k4 := norm_fieldWordVal_sub_one_le hU v
        rw [hL v List.mem_cons_self] at k4
        refine k3.trans ((mul_le_mul_of_nonneg_left k4 (norm_nonneg φ)).trans (le_of_eq ?_))
        ring
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        List.sum_cons, add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add k2 k1).trans (le_of_eq ?_))
      ring
  rw [rightDers_wordFun]
  refine (h1 _ fun v hv ↦ wordCount_of_mem_wordDersList _ l w v hv).trans (le_of_eq ?_)
  rw [sum_fixedSize_wordDersList]

/-- A word of variables and of stars of variables. -/
def VarWord : List (FieldLetter J M) → Prop
  | [] => True
  | .link _ :: w => VarWord w
  | .starLink _ :: w => VarWord w
  | .fixed _ :: _ => False

/-- **The first order of a word at the unit field along a skew direction**: the sum of the direction
    over the variables, with the sign minus at the stars. -/
def wordSum (X : J → M) : List (FieldLetter J M) → M
  | [] => 0
  | .link e :: w => X e + wordSum X w
  | .starLink e :: w => -X e + wordSum X w
  | .fixed _ :: w => wordSum X w

omit [NormedRing M] [StarRing M] in
theorem varWord_append {w w' : List (FieldLetter J M)} (h : VarWord w) (h' : VarWord w') :
    VarWord (w ++ w') := by
  induction w with
  | nil => exact h'
  | cons l w ih =>
    cases l with
    | link e => exact ih h
    | starLink e => exact ih h
    | fixed c => exact False.elim h

theorem varWord_starWord {w : List (FieldLetter J M)} (h : VarWord w) : VarWord (starWord w) := by
  induction w with
  | nil => exact True.intro
  | cons l w ih =>
    change VarWord (starWord w ++ [starLetter l])
    cases l with
    | link e => exact varWord_append (ih h) True.intro
    | starLink e => exact varWord_append (ih h) True.intro
    | fixed c => exact False.elim h

omit [StarRing M] in
theorem wordSum_append (X : J → M) (w w' : List (FieldLetter J M)) :
    wordSum X (w ++ w') = wordSum X w + wordSum X w' := by
  induction w with
  | nil => exact (zero_add _).symm
  | cons l w ih =>
    cases l with
    | link e =>
      change X e + wordSum X (w ++ w') = X e + wordSum X w + wordSum X w'
      rw [ih, add_assoc]
    | starLink e =>
      change -X e + wordSum X (w ++ w') = -X e + wordSum X w + wordSum X w'
      rw [ih, add_assoc]
    | fixed c => exact ih

theorem wordSum_starWord (X : J → M) (w : List (FieldLetter J M)) :
    wordSum X (starWord w) = -wordSum X w := by
  induction w with
  | nil => exact neg_zero.symm
  | cons l w ih =>
    change wordSum X (starWord w ++ [starLetter l]) = _
    rw [wordSum_append, ih]
    cases l with
    | link e =>
      change -wordSum X w + (-X e + 0) = -(X e + wordSum X w)
      abel
    | starLink e =>
      change -wordSum X w + (X e + 0) = -(-X e + wordSum X w)
      abel
    | fixed c => exact add_zero _

/-- The sum of the values at the unit field of a list of words. -/
def unitSum (L : List (List (FieldLetter J M))) : M := (L.map (fieldWordVal 1)).sum

theorem unitSum_cons (v : List (FieldLetter J M)) (L : List (List (FieldLetter J M))) :
    unitSum (v :: L) = fieldWordVal 1 v + unitSum L := by
  unfold unitSum
  rw [List.map_cons, List.sum_cons]

theorem unitSum_append (L L' : List (List (FieldLetter J M))) :
    unitSum (L ++ L') = unitSum L + unitSum L' := by
  unfold unitSum
  rw [List.map_append, List.sum_append]

theorem unitSum_map_cons (l : FieldLetter J M) (L : List (List (FieldLetter J M))) :
    unitSum (L.map (l :: ·)) = fieldLetterVal 1 l * unitSum L := by
  induction L with
  | nil => exact (mul_zero _).symm
  | cons v L ih =>
    rw [List.map_cons, unitSum_cons, unitSum_cons, ih, mul_add]
    rfl

theorem unitSum_map_link (e : J) (L : List (List (FieldLetter J M))) :
    unitSum (L.map (FieldLetter.link e :: ·)) = unitSum L :=
  (unitSum_map_cons _ L).trans (one_mul _)

theorem unitSum_map_starLink (e : J) (L : List (List (FieldLetter J M))) :
    unitSum (L.map (FieldLetter.starLink e :: ·)) = unitSum L := by
  refine (unitSum_map_cons _ L).trans ?_
  change star (1 : M) * unitSum L = unitSum L
  rw [star_one, one_mul]

theorem fieldWordVal_one_link (e : J) (w : List (FieldLetter J M)) :
    fieldWordVal (1 : J → M) (.link e :: w) = fieldWordVal 1 w := one_mul _

theorem fieldWordVal_one_starLink (e : J) (w : List (FieldLetter J M)) :
    fieldWordVal (1 : J → M) (.starLink e :: w) = fieldWordVal 1 w := by
  change star (1 : M) * fieldWordVal 1 w = _
  rw [star_one, one_mul]

/-- The value of a word of variables at the unit field is one. -/
theorem fieldWordVal_one_of_var {w : List (FieldLetter J M)} (h : VarWord w) :
    fieldWordVal (1 : J → M) w = 1 := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | link e => exact (fieldWordVal_one_link e w).trans (ih h)
    | starLink e => exact (fieldWordVal_one_starLink e w).trans (ih h)
    | fixed c => exact False.elim h

theorem unitSum_wordDers_link (X : J → M) (e : J) (w : List (FieldLetter J M)) :
    unitSum (wordDers X (.link e :: w)) = X e * fieldWordVal 1 w + unitSum (wordDers X w) := by
  change unitSum ((.link e :: .fixed (X e) :: w) :: (wordDers X w).map (FieldLetter.link e :: ·)) =
    _
  rw [unitSum_cons, unitSum_map_link, fieldWordVal_one_link]
  rfl

theorem unitSum_wordDers_starLink (X : J → M) (e : J) (w : List (FieldLetter J M)) :
    unitSum (wordDers X (.starLink e :: w)) =
      star (X e) * fieldWordVal 1 w + unitSum (wordDers X w) := by
  change unitSum ((.fixed (star (X e)) :: .starLink e :: w) ::
    (wordDers X w).map (FieldLetter.starLink e :: ·)) = _
  rw [unitSum_cons, unitSum_map_starLink]
  change star (X e) * fieldWordVal 1 (.starLink e :: w) + _ = _
  rw [fieldWordVal_one_starLink]

theorem unitSum_wordDers_fixed (X : J → M) (c : M) (w : List (FieldLetter J M)) :
    unitSum (wordDers X (.fixed c :: w)) = c * unitSum (wordDers X w) :=
  unitSum_map_cons (FieldLetter.fixed c) (wordDers X w)

/-- **The first order of a word of variables at the unit field.** -/
theorem unitSum_wordDers {X : J → M} (hX : ∀ e, star (X e) = -X e) {w : List (FieldLetter J M)}
    (h : VarWord w) : unitSum (wordDers X w) = wordSum X w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | link e =>
      rw [unitSum_wordDers_link, ih h, fieldWordVal_one_of_var (w := w) h, mul_one]
      rfl
    | starLink e =>
      rw [unitSum_wordDers_starLink, ih h, fieldWordVal_one_of_var (w := w) h, mul_one, hX]
      rfl
    | fixed c => exact False.elim h

theorem unitSum_flatMap_cons (X : J → M) (v : List (FieldLetter J M))
    (L : List (List (FieldLetter J M))) :
    unitSum ((v :: L).flatMap (wordDers X)) =
      unitSum (wordDers X v) + unitSum (L.flatMap (wordDers X)) := by
  rw [List.flatMap_cons, unitSum_append]

theorem unitSum_flatMap_link (X : J → M) (e : J) (L : List (List (FieldLetter J M))) :
    unitSum ((L.map (FieldLetter.link e :: ·)).flatMap (wordDers X)) =
      X e * unitSum L + unitSum (L.flatMap (wordDers X)) := by
  induction L with
  | nil =>
    change (0 : M) = X e * 0 + 0
    rw [mul_zero, add_zero]
  | cons v L ih =>
    rw [List.map_cons, unitSum_flatMap_cons, unitSum_flatMap_cons, ih, unitSum_wordDers_link,
      unitSum_cons, mul_add]
    abel

theorem unitSum_flatMap_starLink (X : J → M) (e : J) (L : List (List (FieldLetter J M))) :
    unitSum ((L.map (FieldLetter.starLink e :: ·)).flatMap (wordDers X)) =
      star (X e) * unitSum L + unitSum (L.flatMap (wordDers X)) := by
  induction L with
  | nil =>
    change (0 : M) = star (X e) * 0 + 0
    rw [mul_zero, add_zero]
  | cons v L ih =>
    rw [List.map_cons, unitSum_flatMap_cons, unitSum_flatMap_cons, ih, unitSum_wordDers_starLink,
      unitSum_cons, mul_add]
    abel

variable [NormedAlgebra ℝ M]

/-- **THE SECOND ORDER OF A WORD OF VARIABLES AT THE UNIT FIELD, THROUGH A TRACE**: for two skew
    directions it is the value of the product of the two first orders. -/
theorem trace_unitSum_two {φ : M →L[ℝ] ℝ} (hφ : ∀ a b, φ (a * b) = φ (b * a)) {X Y : J → M}
    (hX : ∀ e, star (X e) = -X e) (hY : ∀ e, star (Y e) = -Y e) {w : List (FieldLetter J M)}
    (h : VarWord w) :
    φ (unitSum ((wordDers Y w).flatMap (wordDers X))) = φ (wordSum X w * wordSum Y w) := by
  induction w with
  | nil =>
    change φ 0 = φ (0 * 0)
    rw [mul_zero]
  | cons l w ih =>
    cases l with
    | link e =>
      have i := ih h
      change φ (unitSum (((.link e :: .fixed (Y e) :: w) ::
        (wordDers Y w).map (FieldLetter.link e :: ·)).flatMap (wordDers X))) =
          φ ((X e + wordSum X w) * (Y e + wordSum Y w))
      rw [unitSum_flatMap_cons, unitSum_wordDers_link, unitSum_wordDers_fixed,
        unitSum_flatMap_link, unitSum_wordDers hX (w := w) h, unitSum_wordDers hY (w := w) h]
      change φ (X e * (Y e * fieldWordVal 1 w) + Y e * wordSum X w +
        (X e * wordSum Y w + unitSum ((wordDers Y w).flatMap (wordDers X)))) = _
      rw [fieldWordVal_one_of_var (w := w) h, mul_one, add_mul, mul_add, mul_add]
      simp only [map_add]
      rw [i, hφ (Y e) (wordSum X w)]
      ring
    | starLink e =>
      have i := ih h
      change φ (unitSum (((.fixed (star (Y e)) :: .starLink e :: w) ::
        (wordDers Y w).map (FieldLetter.starLink e :: ·)).flatMap (wordDers X))) =
          φ ((-X e + wordSum X w) * (-Y e + wordSum Y w))
      rw [unitSum_flatMap_cons, unitSum_wordDers_fixed, unitSum_wordDers_starLink,
        unitSum_flatMap_starLink, unitSum_wordDers hX (w := w) h, unitSum_wordDers hY (w := w) h,
        fieldWordVal_one_of_var (w := w) h, mul_one, hX, hY]
      have e1 : -Y e * (-X e + wordSum X w) = Y e * X e - Y e * wordSum X w := by noncomm_ring
      have e2 : (-X e + wordSum X w) * (-Y e + wordSum Y w) =
          X e * Y e - X e * wordSum Y w - wordSum X w * Y e + wordSum X w * wordSum Y w := by
        noncomm_ring
      rw [e1, e2, neg_mul]
      simp only [map_add, map_sub, map_neg]
      rw [i, hφ (Y e) (wordSum X w), hφ (Y e) (X e)]
      ring
    | fixed c => exact False.elim h

variable [Fintype J] [NormedStarGroup M] [StarModule ℝ M]

/-- **THE SECOND DERIVATIVE OF A WORD OF VARIABLES AT THE UNIT FIELD** along two skew directions. -/
theorem rightDers_two_wordFun_one {φ : M →L[ℝ] ℝ} (hφ : ∀ a b, φ (a * b) = φ (b * a))
    {X Y : J → M} (hX : ∀ e, star (X e) = -X e) (hY : ∀ e, star (Y e) = -Y e)
    {w : List (FieldLetter J M)} (h : VarWord w) :
    rightDers [X, Y] (wordFun φ w) 1 = φ (wordSum X w * wordSum Y w) := by
  rw [rightDers_wordFun, ← trace_unitSum_two hφ hX hY h]
  have e : wordDersList [X, Y] w = (wordDers Y w).flatMap (wordDers X) := by
    change (([w].flatMap (wordDers Y)).flatMap (wordDers X)) = _
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change ((wordDersList [X, Y] w).map fun v ↦ wordFun φ v 1).sum = _
  rw [e]
  unfold unitSum
  rw [map_list_sum, List.map_map]
  rfl

/-- The first derivative of a word of variables at the unit field along a skew direction. -/
theorem rightDer_wordFun_one (φ : M →L[ℝ] ℝ) {X : J → M} (hX : ∀ e, star (X e) = -X e)
    {w : List (FieldLetter J M)} (h : VarWord w) :
    rightDer X (wordFun φ w) 1 = φ (wordSum X w) := by
  rw [rightDer_wordFun, ← unitSum_wordDers hX h]
  unfold unitSum
  rw [map_list_sum, List.map_map]
  rfl

end Words

/-! ## Section 2. The exponent of a coarse link near the unit field -/

section Exponent

variable {Nc Nf : Fin 4 → ℕ} {J M : Type*} [NormedRing M] [StarRing M]

theorem varWord_pathWord (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : VarWord (pathWord (M := M) j ℓ t) := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), VarWord (stepWord (M := M) j y ν b) :=
    fun y ν b ↦ by cases b <;> exact True.intro
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      VarWord (fwdWord (M := M) j z η σ) := fun z η σ ↦
    varWord_append (varWord_append (varWord_append (h1 _ _ _) (h1 _ _ _)) (h1 _ _ _)) (h1 _ _ _)
  exact varWord_append (varWord_append (h2 _ _ _) True.intro) (varWord_starWord (h2 _ _ _))

/-- **The first order of the word of a stapled path** is the linear stapled path of the
    direction. -/
theorem wordSum_pathWord (X : J → M) (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    wordSum X (pathWord j ℓ t) = linStapledPath (fun e ↦ X (j e)) ℓ t.1 t.2 := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      wordSum X (stepWord j y ν b) = linCondStep (fun e ↦ X (j e)) y ν b := fun y ν b ↦ by
    cases b with
    | false => rfl
    | true => exact add_zero _
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      wordSum X (fwdWord j z η σ) = linFwdTrans (fun e ↦ X (j e)) z η σ := fun z η σ ↦ by
    have e : wordSum X (fwdWord j z η σ) =
        linCondStep (fun e ↦ X (j e)) z (σ 0) (η (σ 0)) +
          linCondStep (fun e ↦ X (j e)) (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) +
          linCondStep (fun e ↦ X (j e)) (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1)
            (η (σ 1))) (σ 2) (η (σ 2)) +
          linCondStep (fun e ↦ X (j e)) (condStepSite (condStepSite (condStepSite z (σ 0)
            (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) := by
      unfold fwdWord
      rw [wordSum_append, wordSum_append, wordSum_append, h1, h1, h1, h1]
    exact e
  have h3 : ∀ e e' : Link4D Nf, wordSum X ([.link (j e), .link (j e')] : List (FieldLetter J M)) =
      X (j e) + X (j e') := fun e e' ↦ by
    change X (j e) + (X (j e') + 0) = _
    rw [add_zero]
  unfold pathWord linStapledPath linLongTwoStep
  rw [wordSum_append, wordSum_append, wordSum_starWord, h2, h2, h3, sub_eq_add_neg]

/-- The size of a direction along a path, read at the fine links. -/
theorem wordCount_pathWord_at (X : J → M) (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    wordCount X (pathWord j ℓ t) = wordCount (fun e ↦ X (j e)) (pathWord id ℓ t) := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      wordCount X (stepWord j y ν b) = wordCount (fun e ↦ X (j e)) (stepWord id y ν b) :=
    fun y ν b ↦ by cases b <;> rfl
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      wordCount X (fwdWord j z η σ) = wordCount (fun e ↦ X (j e)) (fwdWord id z η σ) :=
    fun z η σ ↦ by
      unfold fwdWord
      simp only [wordCount_append, h1]
  unfold pathWord
  rw [wordCount_append, wordCount_append, wordCount_starWord, wordCount_append, wordCount_append,
    wordCount_starWord, h2, h2]
  rfl

/-- The value of the word of a path, read at the fine links. -/
theorem fieldWordVal_pathWord_at (U : J → M) (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    fieldWordVal U (pathWord j ℓ t) = fieldWordVal (fun e ↦ U (j e)) (pathWord id ℓ t) := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      fieldWordVal U (stepWord j y ν b) = fieldWordVal (fun e ↦ U (j e)) (stepWord id y ν b) :=
    fun y ν b ↦ by cases b <;> rfl
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fieldWordVal U (fwdWord j z η σ) = fieldWordVal (fun e ↦ U (j e)) (fwdWord id z η σ) :=
    fun z η σ ↦ by
      unfold fwdWord
      simp only [fieldWordVal_append, h1]
  unfold pathWord
  rw [fieldWordVal_append, fieldWordVal_append, fieldWordVal_starWord, fieldWordVal_append,
    fieldWordVal_append, fieldWordVal_starWord, h2, h2]
  rfl

/-- **The size of a field of the fine links at a coarse link**: the sum of its sizes along the 192
    stapled paths. -/
def coarseSize (X : Link4D Nf → M) (ℓ : Link4D Nc) : ℝ :=
  ∑ t ∈ pathTerms ℓ.2, wordCount X (pathWord id ℓ t)

/-- The size with the one of the coarse variable at the index `i`. -/
def linkSize (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) (X : J → M) : ℝ :=
  coarseSize (fun e ↦ X (j e)) ℓ + ‖X i‖

theorem coarseSize_nonneg (X : Link4D Nf → M) (ℓ : Link4D Nc) : 0 ≤ coarseSize X ℓ :=
  Finset.sum_nonneg fun _ _ ↦ wordCount_nonneg _ _

theorem linkSize_nonneg (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) (X : J → M) :
    0 ≤ linkSize j i ℓ X := add_nonneg (coarseSize_nonneg _ _) (norm_nonneg _)

theorem wordCount_path_le (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) (X : J → M)
    {t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)} (ht : t ∈ pathTerms ℓ.2) :
    wordCount X (pathWord j ℓ t) + ‖X i‖ ≤ linkSize j i ℓ X := by
  unfold linkSize coarseSize
  rw [wordCount_pathWord_at]
  exact add_le_add (Finset.single_le_sum
    (f := fun t ↦ wordCount (fun e ↦ X (j e)) (pathWord id ℓ t))
    (fun _ _ ↦ wordCount_nonneg _ _) ht) le_rfl

/-- The word of the exponent at a path: the path backwards, then the coarse variable. -/
def linkWord (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : List (FieldLetter J M) :=
  starWord (pathWord j ℓ t) ++ [.link i]

theorem varWord_linkWord (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : VarWord (linkWord (M := M) j i ℓ t) :=
  varWord_append (varWord_starWord (varWord_pathWord j ℓ t)) True.intro

theorem wordSum_linkWord (X : J → M) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    wordSum X (linkWord j i ℓ t) = X i - linStapledPath (fun e ↦ X (j e)) ℓ t.1 t.2 := by
  unfold linkWord
  rw [wordSum_append, wordSum_starWord, wordSum_pathWord]
  change -linStapledPath (fun e ↦ X (j e)) ℓ t.1 t.2 + (X i + 0) = _
  rw [add_zero, neg_add_eq_sub]

theorem wordCount_linkWord (X : J → M) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    wordCount X (linkWord j i ℓ t) = wordCount X (pathWord j ℓ t) + ‖X i‖ := by
  unfold linkWord
  rw [wordCount_append, wordCount_starWord]
  exact congrArg (wordCount X (pathWord j ℓ t) + ·) (add_zero _)

theorem fixedSize_linkWord [NormedStarGroup M] (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : fixedSize (linkWord (M := M) j i ℓ t) = 1 := by
  unfold linkWord
  rw [fixedSize_append, fixedSize_starWord, fixedSize_pathWord, one_mul]
  rfl

/-- The first order of a word along a skew direction is skew. -/
theorem star_wordSum {X : J → M} (hX : ∀ e, star (X e) = -X e) (w : List (FieldLetter J M)) :
    star (wordSum X w) = -wordSum X w := by
  induction w with
  | nil =>
    change star (0 : M) = -0
    rw [star_zero, neg_zero]
  | cons l w ih =>
    cases l with
    | link e =>
      change star (X e + wordSum X w) = -(X e + wordSum X w)
      rw [star_add, hX, ih, neg_add]
    | starLink e =>
      change star (-X e + wordSum X w) = -(-X e + wordSum X w)
      rw [star_add, star_neg, hX, ih, neg_add]
    | fixed c => exact ih

variable [NormedAlgebra ℝ M]

omit [StarRing M] in
theorem wordCount_smul (c : ℝ) (X : J → M) (w : List (FieldLetter J M)) :
    wordCount (c • X) w = |c| * wordCount X w := by
  have h : ∀ e, ‖(c • X) e‖ = |c| * ‖X e‖ := fun e ↦ by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  induction w with
  | nil => exact (mul_zero _).symm
  | cons l w ih =>
    cases l with
    | link e =>
      change ‖(c • X) e‖ + wordCount (c • X) w = |c| * (‖X e‖ + wordCount X w)
      rw [h, ih, mul_add]
    | starLink e =>
      change ‖(c • X) e‖ + wordCount (c • X) w = |c| * (‖X e‖ + wordCount X w)
      rw [h, ih, mul_add]
    | fixed d => exact ih

theorem coarseSize_smul (c : ℝ) (X : Link4D Nf → M) (ℓ : Link4D Nc) :
    coarseSize (c • X) ℓ = |c| * coarseSize X ℓ := by
  unfold coarseSize
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ wordCount_smul c X _

omit [StarRing M] in
/-- The linear stapled average over the terms of the exponent. -/
theorem linStapledAvg_eq_pathTerms (X : Link4D Nf → M) (ℓ : Link4D Nc) :
    linStapledAvg X ℓ = (1 / 192 : ℝ) • ∑ t ∈ pathTerms ℓ.2, linStapledPath X ℓ t.1 t.2 := by
  unfold linStapledAvg pathTerms
  rw [Finset.sum_product]

/-- **The covariance of two directions over the 192 stapled paths** of a coarse link, through a
    linear function of the products. -/
def pathCov (φ : M →L[ℝ] ℝ) (X Y : Link4D Nf → M) (ℓ : Link4D Nc) : ℝ :=
  1 / 192 * ∑ t ∈ pathTerms ℓ.2, φ (linStapledPath X ℓ t.1 t.2 * linStapledPath Y ℓ t.1 t.2) -
    φ (linStapledAvg X ℓ * linStapledAvg Y ℓ)

omit [StarRing M] in
/-- The mean of a product of differences: the product of the differences to the means, plus the
    covariance. -/
theorem mean_mul_sub {ι : Type*} (s : Finset ι) {n : ℝ} (hn : (s.card : ℝ) = n) (hn0 : n ≠ 0)
    (φ : M →L[ℝ] ℝ) (x y : M) (p q : ι → M) :
    1 / n * ∑ t ∈ s, φ ((x - p t) * (y - q t)) =
      φ ((x - (1 / n) • ∑ t ∈ s, p t) * (y - (1 / n) • ∑ t ∈ s, q t)) +
        (1 / n * ∑ t ∈ s, φ (p t * q t) -
          φ (((1 / n) • ∑ t ∈ s, p t) * ((1 / n) • ∑ t ∈ s, q t))) := by
  have e1 : ∀ t ∈ s, φ ((x - p t) * (y - q t)) =
      φ (x * y) - φ (x * q t) - φ (p t * y) + φ (p t * q t) := fun t _ ↦ by
    rw [← map_sub, ← map_sub, ← map_add]
    congr 1
    noncomm_ring
  have e2 : ∑ t ∈ s, φ (x * q t) = φ (x * ∑ t ∈ s, q t) := by rw [Finset.mul_sum, map_sum]
  have e3 : ∑ t ∈ s, φ (p t * y) = φ ((∑ t ∈ s, p t) * y) := by rw [Finset.sum_mul, map_sum]
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hn, e2, e3]
  generalize ∑ t ∈ s, p t = P
  generalize ∑ t ∈ s, q t = Q
  have e4 : (x - (1 / n) • P) * (y - (1 / n) • Q) =
      x * y - x * ((1 / n) • Q) - ((1 / n) • P) * y + ((1 / n) • P) * ((1 / n) • Q) := by
    generalize (1 / n) • P = P'
    generalize (1 / n) • Q = Q'
    noncomm_ring
  have e5 : φ (x * ((1 / n) • Q)) = 1 / n * φ (x * Q) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have e6 : φ (((1 / n) • P) * y) = 1 / n * φ (P * y) := by
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  rw [e4, map_add, map_sub, map_sub, e5, e6]
  field_simp
  ring

theorem linkExponent_neg (a : ℝ) (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc)
    (U : J → M) : linkExponent (-a) φ j i ℓ U = -linkExponent a φ j i ℓ U := by
  unfold linkExponent wordsFun
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- A sum over the 192 terms with the coefficient `a / 192`. -/
theorem sum_pathTerms_le (μ : Fin 4) (a : ℝ) {p : (Fin 4 → Bool) × Equiv.Perm (Fin 4) → ℝ} {q : ℝ}
    (h : ∀ t ∈ pathTerms μ, p t ≤ q) : ∑ t ∈ pathTerms μ, |a / 192| * p t ≤ |a| * q := by
  refine (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (h t ht)
    (abs_nonneg _)).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_pathTerms, nsmul_eq_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  push_cast
  ring

variable [Fintype J] [NormedStarGroup M] [StarModule ℝ M]

/-- **THE DERIVATIVES OF THE EXPONENT OF A COARSE LINK AT EVERY ORDER**, in the sizes of the
    directions at the coarse link. -/
theorem abs_rightDers_linkExponent_le_size (a : ℝ) (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J)
    (ℓ : Link4D Nc) (l : List (J → M)) {U : J → M} (hU : ContractiveField U) :
    |rightDers l (linkExponent a φ j i ℓ) U| ≤
      ‖φ‖ * ‖(1 : M)‖ * (|a| * (l.map (linkSize j i ℓ)).prod) := by
  refine (abs_rightDers_linkExponent_le a φ j i ℓ l hU).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_pathTerms_le ℓ.2 a fun t ht ↦ ?_) (by positivity)
  exact List.prod_map_le_prod_map₀ _ _
    (fun X _ ↦ add_nonneg (wordCount_nonneg _ _) (norm_nonneg _))
    fun X _ ↦ wordCount_path_le j i ℓ X ht

/-- **THE DERIVATIVES OF THE EXPONENT AT A CONTRACTIVE FIELD AGAINST THOSE AT THE UNIT FIELD**: one
    more factor, the size of the field less one at the coarse link. -/
theorem abs_rightDers_linkExponent_sub_one_le (a : ℝ) (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J)
    (ℓ : Link4D Nc) (l : List (J → M)) {U : J → M} (hU : ContractiveField U) :
    |rightDers l (linkExponent a φ j i ℓ) U - rightDers l (linkExponent a φ j i ℓ) 1| ≤
      ‖φ‖ * ‖(1 : M)‖ * (|a| * (linkSize j i ℓ (U - 1) * (l.map (linkSize j i ℓ)).prod)) := by
  have e : ∀ V : J → M, rightDers l (linkExponent a φ j i ℓ) V =
      ∑ t ∈ pathTerms ℓ.2, a / 192 * rightDers l (wordFun φ (linkWord j i ℓ t)) V := fun V ↦
    congrFun (rightDers_wordsFun (pathTerms ℓ.2) (fun _ ↦ a / 192) φ (linkWord j i ℓ) l) V
  rw [e, e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ t ∈ pathTerms ℓ.2,
      |a / 192 * rightDers l (wordFun φ (linkWord j i ℓ t)) U -
        a / 192 * rightDers l (wordFun φ (linkWord j i ℓ t)) 1| ≤
      |a / 192| * (‖φ‖ * ‖(1 : M)‖ *
        (linkSize j i ℓ (U - 1) * (l.map (linkSize j i ℓ)).prod)) := fun t ht ↦ by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_rightDers_wordFun_sub_one_le φ _ l hU).trans ?_)
      (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [fixedSize_linkWord, mul_one, wordCount_linkWord]
    simp only [wordCount_linkWord]
    refine mul_le_mul (wordCount_path_le j i ℓ _ ht) (List.prod_map_le_prod_map₀ _ _
      (fun X _ ↦ add_nonneg (wordCount_nonneg _ _) (norm_nonneg _))
      fun X _ ↦ wordCount_path_le j i ℓ X ht) ?_ (linkSize_nonneg _ _ _ _)
    exact List.prod_nonneg fun x hx ↦ by
      obtain ⟨X, -, hX⟩ := List.mem_map.mp hx
      rw [← hX]
      exact add_nonneg (wordCount_nonneg _ _) (norm_nonneg _)
  refine (Finset.sum_le_sum h1).trans ((sum_pathTerms_le ℓ.2 a fun _ _ ↦ le_rfl).trans
    (le_of_eq ?_))
  ring

/-- **THE SECOND DERIVATIVE OF THE EXPONENT AT THE UNIT FIELD**: the product of the two differences
    of the coarse direction to the stapled average, and the covariance over the paths. -/
theorem rightDers_two_linkExponent_one {φ : M →L[ℝ] ℝ} (hφ : ∀ a b, φ (a * b) = φ (b * a))
    {X Y : J → M} (hX : ∀ e, star (X e) = -X e) (hY : ∀ e, star (Y e) = -Y e) (a : ℝ)
    (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) :
    rightDers [X, Y] (linkExponent a φ j i ℓ) 1 =
      a * φ ((X i - linStapledAvg (fun e ↦ X (j e)) ℓ) *
        (Y i - linStapledAvg (fun e ↦ Y (j e)) ℓ)) +
        a * pathCov φ (fun e ↦ X (j e)) (fun e ↦ Y (j e)) ℓ := by
  have e : rightDers [X, Y] (linkExponent a φ j i ℓ) 1 =
      ∑ t ∈ pathTerms ℓ.2, a / 192 * rightDers [X, Y] (wordFun φ (linkWord j i ℓ t)) 1 :=
    congrFun (rightDers_wordsFun (pathTerms ℓ.2) (fun _ ↦ a / 192) φ (linkWord j i ℓ) [X, Y]) 1
  have h1 : ∀ t ∈ pathTerms ℓ.2, a / 192 * rightDers [X, Y] (wordFun φ (linkWord j i ℓ t)) 1 =
      a / 192 * φ ((X i - linStapledPath (fun e ↦ X (j e)) ℓ t.1 t.2) *
        (Y i - linStapledPath (fun e ↦ Y (j e)) ℓ t.1 t.2)) := fun t _ ↦ by
    rw [rightDers_two_wordFun_one hφ hX hY (varWord_linkWord j i ℓ t), wordSum_linkWord,
      wordSum_linkWord]
  have h2 := mean_mul_sub (pathTerms ℓ.2) (n := 192) (by rw [card_pathTerms]; norm_num)
    (by norm_num) φ (X i) (Y i) (fun t ↦ linStapledPath (fun e ↦ X (j e)) ℓ t.1 t.2)
    fun t ↦ linStapledPath (fun e ↦ Y (j e)) ℓ t.1 t.2
  rw [e, Finset.sum_congr rfl h1, ← Finset.mul_sum, ← mul_add]
  unfold pathCov
  rw [linStapledAvg_eq_pathTerms, linStapledAvg_eq_pathTerms, ← h2]
  ring

/-- At the unit field the first derivative of the exponent along a skew direction is zero, for a
    linear function that vanishes at the skew elements. -/
theorem rightDer_linkExponent_one {φ : M →L[ℝ] ℝ} (hφ : ∀ x, star x = -x → φ x = 0) {X : J → M}
    (hX : ∀ e, star (X e) = -X e) (a : ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) :
    rightDer X (linkExponent a φ j i ℓ) 1 = 0 := by
  have e : rightDer X (linkExponent a φ j i ℓ) 1 =
      ∑ t ∈ pathTerms ℓ.2, a / 192 * rightDer X (wordFun φ (linkWord j i ℓ t)) 1 :=
    congrFun (rightDers_wordsFun (pathTerms ℓ.2) (fun _ ↦ a / 192) φ (linkWord j i ℓ) [X]) 1
  rw [e]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [rightDer_wordFun_one φ hX (varWord_linkWord j i ℓ t), hφ _ (star_wordSum hX _), mul_zero]

end Exponent

/-! ## Section 3. The normaliser as the free energy of one free variable -/

section FreeVariable

variable {Nc Nf : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

/-- **The potential of the coarse variable of one coarse link**: minus the exponent of its kernel,
    as a function of the fine field and of the variable. -/
def varPot (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) (z : (Link4D Nf → M) × (Unit → M)) : ℝ :=
  linkExponent (-a) φ Sum.inl (Sum.inr ()) ℓ (joinCLM z)

theorem contDiff_varPot [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) : ContDiff ℝ ∞ (varPot (Nf := Nf) a φ ℓ) :=
  ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nf ⊕ Unit) (-a) φ Sum.inl
    (Sum.inr ()) ℓ) (contDiff_linkExponent (-a) φ _ _ ℓ) contDiff_join

theorem rightDers_varPot [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) (l : List ((Link4D Nf → M) × (Unit → M)))
    (z : (Link4D Nf → M) × (Unit → M)) :
    rightDers l (varPot a φ ℓ) z =
      rightDers (l.map joinCLM) (linkExponent (-a) φ Sum.inl (Sum.inr ()) ℓ) (joinCLM z) :=
  congrFun (rightDers_comp_hom (contDiff_linkExponent (-a) φ Sum.inl (Sum.inr ()) ℓ)
    (joinCLM (I := Link4D Nf) (J := Unit) (M := M)) joinCLM_mul l) z

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Minus the logarithm of the normaliser is the free energy of the potential of the coarse
    variable over one link of the group.** -/
theorem linkFree_eq_paramFree (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc) :
    linkFree (Nf := Nf) a φ ρ ℓ =
      paramFree (Measure.pi fun _ : Unit ↦ probHaar G) (unitOn ∅ ρ) (varPot a φ ℓ) := by
  funext U
  have h1 : ∀ w : Unit → G, varPot a φ ℓ (U, unitOn ∅ ρ w) =
      -linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM (U, ρ (w ()))) := fun w ↦ by
    have e : (joinCLM (U, unitOn ∅ ρ w) : Link4D Nf ⊕ Unit → M) = endCLM (U, ρ (w ())) := by
      funext k
      cases k with
      | inl e => rfl
      | inr u =>
        change unitOn ∅ ρ w u = ρ (w ())
        unfold unitOn
        simp only [Finset.notMem_empty, ↓reduceIte]
    unfold varPot
    rw [e, linkExponent_neg]
  have h2 := (measurePreserving_funUnique (probHaar G) Unit).integral_comp' fun v : G ↦
    Real.exp (- -linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM (U, ρ v)))
  change -Real.log (∫ v : G, Real.exp (- -linkExponent a φ Sum.inl (Sum.inr ()) ℓ
      (endCLM (U, ρ v))) ∂(probHaar G)) =
    -Real.log (∫ w : Unit → G, Real.exp (-varPot a φ ℓ (U, unitOn ∅ ρ w))
      ∂(Measure.pi fun _ : Unit ↦ probHaar G))
  simp only [h1]
  rw [← h2]
  rfl

end FreeVariable

/-! ## Section 4. The potential of the coarse variable at the fields of a carrier -/

section Linear

variable {Nc Nf : Fin 4 → ℕ} {J M : Type*} [NormedRing M] [StarRing M] [NormedAlgebra ℝ M]

omit [StarRing M] in
theorem wordSum_mem (S : Submodule ℝ M) {X : J → M} (hX : ∀ e, X e ∈ S)
    (w : List (FieldLetter J M)) : wordSum X w ∈ S := by
  induction w with
  | nil => exact S.zero_mem
  | cons l w ih =>
    cases l with
    | link e => exact S.add_mem (hX e) ih
    | starLink e => exact S.add_mem (S.neg_mem (hX e)) ih
    | fixed c => exact ih

omit [StarRing M] in
theorem wordSum_smul (c : ℝ) (X : J → M) (w : List (FieldLetter J M)) :
    wordSum (c • X) w = c • wordSum X w := by
  induction w with
  | nil => exact (smul_zero c).symm
  | cons l w ih =>
    cases l with
    | link e =>
      change c • X e + wordSum (c • X) w = c • (X e + wordSum X w)
      rw [ih, smul_add]
    | starLink e =>
      change -(c • X e) + wordSum (c • X) w = c • (-X e + wordSum X w)
      rw [ih, smul_add, smul_neg]
    | fixed d => exact ih

/-- The linear stapled average of a field of directions of a subspace is one of them. -/
theorem linStapledAvg_mem (S : Submodule ℝ M) {X : Link4D Nf → M} (hX : ∀ e, X e ∈ S)
    (ℓ : Link4D Nc) : linStapledAvg X ℓ ∈ S := by
  rw [linStapledAvg_eq_pathTerms]
  refine S.smul_mem _ (S.sum_mem fun t _ ↦ ?_)
  have h := wordSum_mem S hX (pathWord id ℓ t)
  rwa [wordSum_pathWord] at h

theorem linStapledPath_smul_real (c : ℝ) (X : Link4D Nf → M) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    linStapledPath (c • X) ℓ t.1 t.2 = c • linStapledPath X ℓ t.1 t.2 := by
  have h := wordSum_smul c X (pathWord id ℓ t)
  rwa [wordSum_pathWord, wordSum_pathWord] at h

theorem linStapledAvg_smul_real (c : ℝ) (X : Link4D Nf → M) (ℓ : Link4D Nc) :
    linStapledAvg (c • X) ℓ = c • linStapledAvg X ℓ := by
  rw [linStapledAvg_eq_pathTerms, linStapledAvg_eq_pathTerms]
  simp only [linStapledPath_smul_real]
  rw [← Finset.smul_sum, smul_comm]

theorem pathCov_smul (φ : M →L[ℝ] ℝ) (c d : ℝ) (X Y : Link4D Nf → M) (ℓ : Link4D Nc) :
    pathCov φ (c • X) (d • Y) ℓ = c * d * pathCov φ X Y ℓ := by
  have h : ∀ x y : M, φ ((c • x) * (d • y)) = c * d * φ (x * y) := fun x y ↦ by
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  unfold pathCov
  simp only [linStapledPath_smul_real, linStapledAvg_smul_real, h]
  rw [← Finset.mul_sum]
  ring

theorem coarseSize_zero (ℓ : Link4D Nc) : coarseSize (0 : Link4D Nf → M) ℓ = 0 := by
  have h := coarseSize_smul (0 : ℝ) (0 : Link4D Nf → M) ℓ
  rwa [zero_smul, abs_zero, zero_mul] at h

theorem linStapledAvg_zero_field (ℓ : Link4D Nc) :
    linStapledAvg (0 : Link4D Nf → M) ℓ = 0 := by
  have h := linStapledAvg_smul_real (0 : ℝ) (0 : Link4D Nf → M) ℓ
  rwa [zero_smul, zero_smul] at h

theorem pathCov_zero_left (φ : M →L[ℝ] ℝ) (Y : Link4D Nf → M) (ℓ : Link4D Nc) :
    pathCov φ 0 Y ℓ = 0 := by
  have h := pathCov_smul φ (0 : ℝ) 1 (0 : Link4D Nf → M) Y ℓ
  rwa [zero_smul, one_smul, zero_mul, zero_mul] at h

/-- The size of a pair, a field of the fine links and a coarse variable, at a coarse link. -/
def varSize (ℓ : Link4D Nc) (z : (Link4D Nf → M) × (Unit → M)) : ℝ :=
  coarseSize z.1 ℓ + ‖z.2 ()‖

omit [NormedAlgebra ℝ M] in
theorem varSize_nonneg (ℓ : Link4D Nc) (z : (Link4D Nf → M) × (Unit → M)) :
    0 ≤ varSize ℓ z := add_nonneg (coarseSize_nonneg _ _) (norm_nonneg _)

omit [StarRing M] in
theorem joinCLM_one {I K : Type*} : (joinCLM (1 : (I → M) × (K → M)) : I ⊕ K → M) = 1 := by
  funext k
  cases k <;> rfl

/-- **The iterated derivatives of a function along multiples of the directions.** -/
theorem rightDers_smul_list {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) (l : List (ℝ × A)) (U : A) :
    rightDers (l.map fun p ↦ p.1 • p.2) F U =
      (l.map Prod.fst).prod * rightDers (l.map Prod.snd) F U := by
  induction l generalizing U with
  | nil => exact (one_mul _).symm
  | cons p l ih =>
    have e : rightDers (l.map fun p ↦ p.1 • p.2) F =
        fun V ↦ (l.map Prod.fst).prod * rightDers (l.map Prod.snd) F V := funext ih
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, rightDers_cons,
      rightDers_cons, e, rightDer_smul_dir]
    have h : rightDer p.2 (fun V ↦ (l.map Prod.fst).prod * rightDers (l.map Prod.snd) F V) U =
        (l.map Prod.fst).prod * rightDer p.2 (rightDers (l.map Prod.snd) F) U :=
      linDer_const_mul_fun (contDiff_rightDers hF _) _ _ _
    rw [h, mul_assoc]

/-- The second derivative of a slice of a function of a pair. -/
theorem rightDers_slice_two {E F : Type*} [NormedRing E] [NormedAlgebra ℝ E] [NormedRing F]
    [NormedAlgebra ℝ F] {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (v : E) (x y U : F) :
    rightDers [x, y] (fun U ↦ Q (v, U)) U = rightDers [((0 : E), x), (0, y)] Q (v, U) := by
  change rightDer x (rightDer y fun U ↦ Q (v, U)) U = _
  rw [rightDer_slice hQ, rightDer_slice (contDiff_rightDer hQ _)]
  rfl

end Linear

section Carrier

theorem reTrace_mul_swap {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ) :
    reTraceCLM d (x * y) = reTraceCLM d (y * x) := by
  rw [reTraceCLM_apply, reTraceCLM_apply, Matrix.trace_mul_comm]

/-- The real trace of a product with a skew matrix is minus the inner product. -/
theorem reTrace_mul_of_skew {d : ℕ} {x : Matrix (Fin d) (Fin d) ℂ} (hx : star x = -x)
    (y : Matrix (Fin d) (Fin d) ℂ) : reTraceCLM d (x * y) = -frobInner x y := by
  have h : xᴴ = -x := hx
  rw [reTraceCLM_apply]
  unfold frobInner
  rw [h, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]

/-- The real trace of a skew matrix is zero. -/
theorem reTrace_of_skew {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) (hx : star x = -x) :
    reTraceCLM d x = 0 := by
  have h : xᴴ = -x := hx
  have h1 : (Matrix.trace xᴴ).re = (Matrix.trace x).re := by
    rw [Matrix.trace_conjTranspose]
    exact Complex.conj_re _
  rw [h, Matrix.trace_neg, Complex.neg_re] at h1
  rw [reTraceCLM_apply]
  linarith

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- The number of the real trace: its norm times the norm of the unit. -/
def traceSize : ℝ := ‖Rt‖ * ‖(1 : 𝓜)‖

theorem traceSize_nonneg : 0 ≤ traceSize L := by
  unfold traceSize
  positivity

/-- A field with values in the carrier does not raise a norm. -/
theorem contractiveField_carrier {K : Type*} (U : K → carrierRange L) :
    ContractiveField fun k ↦ (U k).1.1 := fun k x ↦
  ⟨(unitaryHom_matrixHom L).contr (U k) x, by
    have h := (unitaryHom_matrixHom L).contr (U k)⁻¹ x
    rw [(unitaryHom_matrixHom L).inv] at h
    exact h⟩

theorem unitOn_unit (V : Unit → carrierRange L) (u : Unit) :
    unitOn ∅ (matrixHom L) V u = (V ()).1.1 := by
  unfold unitOn
  simp only [Finset.notMem_empty, ↓reduceIte]
  rfl

variable {Nc Nf : Fin 4 → ℕ}

theorem joinCLM_carrier (U : Link4D Nf → carrierRange L) (V : Unit → carrierRange L) :
    (joinCLM (carrierMatField L U, unitOn ∅ (matrixHom L) V) : Link4D Nf ⊕ Unit → 𝓜) =
      fun k ↦ (Sum.elim U V k).1.1 := by
  funext k
  cases k with
  | inl e => rfl
  | inr u => exact unitOn_unit L V u

/-- The size of a point less the unit. -/
theorem varSize_point (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (V : Unit → carrierRange L) :
    varSize ℓ ((carrierMatField L U, unitOn ∅ (matrixHom L) V) - 1) =
      coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ()).1.1 - 1) := by
  have h : ((carrierMatField L U, unitOn ∅ (matrixHom L) V) - 1 :
      (Link4D Nf → 𝓜) × (Unit → 𝓜)).2 () = (V ()).1.1 - 1 := by
    change unitOn ∅ (matrixHom L) V () - 1 = _
    rw [unitOn_unit]
  unfold varSize
  rw [h, ringNorm_eq_frobNorm]
  rfl

theorem varSize_eq (ℓ : Link4D Nc) (X : Link4D Nf → 𝓜) (x : Unit → 𝓜) :
    varSize ℓ (X, x) = coarseSize X ℓ + frobNorm (x ()) := by
  unfold varSize
  rw [ringNorm_eq_frobNorm]

theorem varSize_zero_left (ℓ : Link4D Nc) (x : Unit → 𝓜) :
    varSize ℓ ((0 : Link4D Nf → 𝓜), x) = frobNorm (x ()) := by
  rw [varSize_eq, coarseSize_zero, zero_add]

variable [∀ μ, NeZero (Nf μ)]

/-- **The derivatives of the potential of the coarse variable at every order.** -/
theorem abs_rightDers_varPot_le {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (l : List ((Link4D Nf → 𝓜) × (Unit → 𝓜))) (U : Link4D Nf → carrierRange L)
    (V : Unit → carrierRange L) :
    |rightDers l (varPot a Rt ℓ) (carrierMatField L U, unitOn ∅ (matrixHom L) V)| ≤
      traceSize L * (a * (l.map (varSize ℓ)).prod) := by
  rw [rightDers_varPot, joinCLM_carrier]
  refine (abs_rightDers_linkExponent_le_size (-a) Rt _ _ ℓ _
    (contractiveField_carrier L _)).trans (le_of_eq ?_)
  rw [abs_neg, abs_of_nonneg ha, List.map_map]
  rfl

/-- **The derivatives of the potential of the coarse variable at a point against those at the
    unit.** -/
theorem abs_rightDers_varPot_sub_one_le {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (l : List ((Link4D Nf → 𝓜) × (Unit → 𝓜))) (U : Link4D Nf → carrierRange L)
    (V : Unit → carrierRange L) :
    |rightDers l (varPot a Rt ℓ) (carrierMatField L U, unitOn ∅ (matrixHom L) V) -
        rightDers l (varPot a Rt ℓ) 1| ≤
      traceSize L * (a * ((coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ()).1.1 - 1)) *
        (l.map (varSize ℓ)).prod)) := by
  have h0 : ContractiveField (joinCLM (carrierMatField L U, unitOn ∅ (matrixHom L) V) :
      Link4D Nf ⊕ Unit → 𝓜) := by
    rw [joinCLM_carrier]
    exact contractiveField_carrier L _
  have h1 : (joinCLM (carrierMatField L U, unitOn ∅ (matrixHom L) V) - 1 :
      Link4D Nf ⊕ Unit → 𝓜) = joinCLM ((carrierMatField L U, unitOn ∅ (matrixHom L) V) - 1) := by
    rw [map_sub, joinCLM_one]
  rw [rightDers_varPot, rightDers_varPot, joinCLM_one, ← varSize_point]
  refine (abs_rightDers_linkExponent_sub_one_le (-a) Rt _ _ ℓ _ h0).trans (le_of_eq ?_)
  rw [abs_neg, abs_of_nonneg ha, List.map_map, h1]
  rfl

theorem star_join {I K : Type*} {z : (I → 𝓜) × (K → 𝓜)} (h1 : ∀ e, z.1 e ∈ 𝔤)
    (h2 : ∀ u, z.2 u ∈ 𝔤) (k : I ⊕ K) : star (joinCLM z k) = -joinCLM z k := by
  cases k with
  | inl e => exact (h1 e).1
  | inr u => exact (h2 u).1

/-- **THE SECOND DERIVATIVE OF THE POTENTIAL OF THE COARSE VARIABLE AT THE UNIT.** -/
theorem rightDers_two_varPot_one (a : ℝ) (ℓ : Link4D Nc)
    {z y : (Link4D Nf → 𝓜) × (Unit → 𝓜)} (hz1 : ∀ e, z.1 e ∈ 𝔤) (hz2 : ∀ u, z.2 u ∈ 𝔤)
    (hy1 : ∀ e, y.1 e ∈ 𝔤) (hy2 : ∀ u, y.2 u ∈ 𝔤) :
    rightDers [z, y] (varPot a Rt ℓ) 1 =
      a * frobInner (z.2 () - linStapledAvg z.1 ℓ) (y.2 () - linStapledAvg y.1 ℓ) -
        a * pathCov Rt z.1 y.1 ℓ := by
  have h := rightDers_two_linkExponent_one (φ := Rt) reTrace_mul_swap (star_join L hz1 hz2)
    (star_join L hy1 hy2) (-a) Sum.inl (Sum.inr ()) ℓ
  have hs : star (z.2 () - linStapledAvg z.1 ℓ) = -(z.2 () - linStapledAvg z.1 ℓ) :=
    (Submodule.sub_mem _ (hz2 ()) (linStapledAvg_mem _ hz1 ℓ)).1
  rw [rightDers_varPot, joinCLM_one]
  refine h.trans ?_
  change -a * Rt ((z.2 () - linStapledAvg z.1 ℓ) * (y.2 () - linStapledAvg y.1 ℓ)) +
    -a * pathCov Rt z.1 y.1 ℓ = _
  rw [reTrace_mul_of_skew hs]
  ring

/-- The unit is a critical point of the potential of the coarse variable. -/
theorem rightDer_varPot_one (a : ℝ) (ℓ : Link4D Nc) {z : (Link4D Nf → 𝓜) × (Unit → 𝓜)}
    (hz1 : ∀ e, z.1 e ∈ 𝔤) (hz2 : ∀ u, z.2 u ∈ 𝔤) : rightDers [z] (varPot a Rt ℓ) 1 = 0 := by
  rw [rightDers_varPot, joinCLM_one]
  exact rightDer_linkExponent_one (φ := Rt) reTrace_of_skew (star_join L hz1 hz2) (-a) Sum.inl
    (Sum.inr ()) ℓ

omit [∀ μ, NeZero (Nf μ)] in
theorem varPot_eq_sum (a : ℝ) (ℓ : Link4D Nc) (z : (Link4D Nf → 𝓜) × (Unit → 𝓜)) :
    varPot a Rt ℓ z = ∑ t ∈ pathTerms ℓ.2,
      -a / 192 * Rt (star (fieldWordVal z.1 (pathWord id ℓ t)) * z.2 ()) := by
  unfold varPot linkExponent wordsFun
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold wordFun
  have h : fieldWordVal (joinCLM z)
      ([.link (Sum.inr ())] : List (FieldLetter (Link4D Nf ⊕ Unit) 𝓜)) = z.2 () := mul_one _
  rw [fieldWordVal_append, fieldWordVal_starWord, fieldWordVal_pathWord_at, h]
  rfl

omit [∀ μ, NeZero (Nf μ)] in
/-- **THE POTENTIAL OF THE COARSE VARIABLE FROM BELOW** at every element of the carrier: a quarter
    and more of the sharpness times the square of its distance to the unit, less the size of the
    fine field times the distance. -/
theorem varPot_ge {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (V : Unit → carrierRange L) :
    varPot a Rt ℓ (carrierMatField L U, unitOn ∅ (matrixHom L) fun _ ↦ 1) +
        a * (frobNorm ((V ()).1.1 - 1) ^ 2 / 2 - traceSize L *
          coarseSize (carrierMatField L U - 1) ℓ * frobNorm ((V ()).1.1 - 1)) ≤
      varPot a Rt ℓ (carrierMatField L U, unitOn ∅ (matrixHom L) V) := by
  obtain ⟨D, hD⟩ : ∃ D, D = coarseSize (carrierMatField L U - 1) ℓ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = frobNorm ((V ()).1.1 - 1) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact frobNorm_nonneg _
  have hterm : ∀ t ∈ pathTerms ℓ.2, a / 192 * (v ^ 2 / 2 - traceSize L * D * v) ≤
      -a / 192 * Rt (star (fieldWordVal (carrierMatField L U) (pathWord id ℓ t)) * (V ()).1.1) -
        -a / 192 * Rt (star (fieldWordVal (carrierMatField L U) (pathWord id ℓ t)) * 1) :=
    fun t ht ↦ by
      obtain ⟨m, hm⟩ : ∃ m, m = fieldWordVal (carrierMatField L U) (pathWord id ℓ t) := ⟨_, rfl⟩
      have h1 : ‖star m - 1‖ ≤ D * ‖(1 : 𝓜)‖ := by
        have k := norm_fieldWordVal_sub_one_le (contractiveField_carrier L U) (pathWord id ℓ t)
        rw [fieldWordVal_one_of_var (varWord_pathWord id ℓ t), fixedSize_pathWord, one_mul] at k
        have e : star m - 1 = star (m - 1) := by rw [star_sub, star_one]
        rw [e, norm_star, hm]
        refine k.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [hD]
        exact Finset.single_le_sum (f := fun t ↦ wordCount (carrierMatField L U - 1)
          (pathWord id ℓ t)) (fun _ _ ↦ wordCount_nonneg _ _) ht
      have h2 : Rt (1 - (V ()).1.1) = v ^ 2 / 2 := by
        have k := unitaryDefect_eq_half_frobNorm_sub_sq (V ()).1
        unfold unitaryDefect at k
        rw [reTraceCLM_apply, Matrix.trace_sub, Complex.sub_re, hv, frobNorm_sub_rev]
        have e : (Matrix.trace (1 : 𝓜)).re = (L.repDim : ℝ) := by
          rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
        rw [e, k]
        ring
      have h3 : |Rt ((star m - 1) * (1 - (V ()).1.1))| ≤ traceSize L * D * v := by
        have k1 : |Rt ((star m - 1) * (1 - (V ()).1.1))| ≤
            ‖Rt‖ * ‖(star m - 1) * (1 - (V ()).1.1)‖ := (Rt).le_opNorm _
        have k2 : ‖(star m - 1) * (1 - (V ()).1.1)‖ ≤ D * ‖(1 : 𝓜)‖ * v := by
          refine (norm_mul_le _ _).trans ?_
          have e : ‖(1 : 𝓜) - (V ()).1.1‖ = v := by
            rw [ringNorm_eq_frobNorm, hv, frobNorm_sub_rev]
          rw [e]
          exact mul_le_mul_of_nonneg_right h1 hv0
        refine k1.trans ((mul_le_mul_of_nonneg_left k2 (norm_nonneg _)).trans (le_of_eq ?_))
        unfold traceSize
        ring
      have h4 : Rt (star m * 1) - Rt (star m * (V ()).1.1) =
          Rt (1 - (V ()).1.1) + Rt ((star m - 1) * (1 - (V ()).1.1)) := by
        rw [← map_sub, ← map_add]
        congr 1
        noncomm_ring
      have h5 := (abs_le.mp h3).1
      have h6 : v ^ 2 / 2 - traceSize L * D * v ≤
          Rt (star m * 1) - Rt (star m * (V ()).1.1) := by
        rw [h4, h2]
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ a / 192)
      rw [← hm]
      refine h7.trans (le_of_eq ?_)
      ring
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, card_pathTerms, nsmul_eq_mul, Finset.sum_sub_distrib] at hs
  rw [varPot_eq_sum, varPot_eq_sum, ← hD, ← hv]
  simp only [unitOn_unit]
  have e1 : (((1 : carrierRange L)).1.1 : 𝓜) = 1 := rfl
  rw [e1]
  have e2 : ((192 : ℕ) : ℝ) * (a / 192 * (v ^ 2 / 2 - traceSize L * D * v)) =
      a * (v ^ 2 / 2 - traceSize L * D * v) := by
    push_cast
    ring
  rw [e2] at hs
  linarith

end Carrier

/-! ## Section 5. The coarse variable near its minimum, and its lifts -/

section Point

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- Over one link the square norm is the norm at the link. -/
theorem fieldRoot_unit {d : ℕ} (x : Unit → Matrix (Fin d) (Fin d) ℂ) :
    fieldRoot x = frobNorm (x ()) := by
  unfold fieldRoot
  rw [Fintype.sum_unique]
  exact Real.sqrt_sq (frobNorm_nonneg _)

theorem kernelModel_unit (a : ℝ) (z y : freeDirs L (∅ : Finset Unit)) :
    kernelModel L ∅ (fun _ _ ↦ a) z y = a * frobInner (z.1 ()) (y.1 ()) := by
  rw [kernelModel_apply]
  unfold matForm
  rw [Fintype.sum_unique, Fintype.sum_unique]
  rfl

/-- The multiple `a` of the inner product is a model over one link, with the solutions `1 / a`. -/
theorem modelForm_unit {a : ℝ} (ha : 0 < a) :
    ModelForm L (∅ : Finset Unit) (kernelModel L ∅ fun _ _ ↦ a) fun _ _ ↦ 1 / a := by
  refine ⟨fun _ _ ↦ by positivity, fun z l hl hz j ↦ ?_⟩
  have h := hz z
  rw [kernelModel_unit, frobInner_self_eq_frobNorm_sq, Fintype.sum_unique] at h
  have h1 : a * frobNorm (z.1 ()) ^ 2 ≤ l () * frobNorm (z.1 ()) := (le_abs_self _).trans h
  have h0 := frobNorm_nonneg (z.1 ())
  have h3 : rowVal (fun _ _ ↦ 1 / a) l j = 1 / a * l () := by
    unfold rowVal
    rw [Fintype.sum_unique]
  rw [h3, one_div, ← div_eq_inv_mul, le_div_iff₀ ha]
  change frobNorm (z.1 ()) * a ≤ l ()
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2, zero_mul]
    exact hl ()
  · exact le_of_mul_le_mul_right ((le_of_eq (by ring)).trans h1) h2

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nf μ)] in
theorem zero_dir_mem (e : Link4D Nf) : (0 : Link4D Nf → 𝓜) e ∈ 𝔤 := Submodule.zero_mem _

/-- **The second derivative of the potential of the coarse variable along the variable** is `a`
    times the inner product, up to the sizes of the fine field and of the variable less the
    unit. -/
theorem abs_second_varPot_sub_le {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (U : Link4D Nf → carrierRange L) (V : Unit → carrierRange L) {x y : Unit → 𝓜}
    (hx : ∀ u, x u ∈ 𝔤) (hy : ∀ u, y u ∈ 𝔤) :
    |rightDers [((0 : Link4D Nf → 𝓜), x), (0, y)] (varPot a Rt ℓ)
        (carrierMatField L U, unitOn ∅ (matrixHom L) V) - a * frobInner (x ()) (y ())| ≤
      traceSize L * (a * ((coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ()).1.1 - 1)) *
        (frobNorm (x ()) * frobNorm (y ())))) := by
  have k := abs_rightDers_varPot_sub_one_le L ha ℓ [((0 : Link4D Nf → 𝓜), x), (0, y)] U V
  have k0 := rightDers_two_varPot_one L a ℓ (z := ((0 : Link4D Nf → 𝓜), x))
    (y := ((0 : Link4D Nf → 𝓜), y)) (zero_dir_mem L) hx (zero_dir_mem L) hy
  change _ = a * frobInner (x () - linStapledAvg (0 : Link4D Nf → 𝓜) ℓ)
    (y () - linStapledAvg (0 : Link4D Nf → 𝓜) ℓ) -
      a * pathCov Rt (0 : Link4D Nf → 𝓜) (0 : Link4D Nf → 𝓜) ℓ at k0
  rw [linStapledAvg_zero_field, pathCov_zero_left, sub_zero, sub_zero, mul_zero, sub_zero] at k0
  rw [k0, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, varSize_zero_left, varSize_zero_left] at k
  exact k

/-- **THE COARSE VARIABLE HAS A POINT NEAR A MINIMUM OF ITS POTENTIAL**, within twice the number of
    the trace times the size of the fine field at the coarse link; there the second derivative lies
    between a half and three halves of the sharpness, and farther than `b₀` the potential is larger
    by `a b₀² / 8 - 2`. -/
theorem exists_nearMinimum_varPot {a b₀ : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀)
    (hL : 10 * b₀ ≤ expSurjDelta L) (hb1 : 10 * b₀ ≤ 1) (hA : 10 * (traceSize L * b₀) ≤ 1)
    (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (hD : 4 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ≤ b₀) :
    ∃ V : Unit → carrierRange L, frobNorm ((V ()).1.1 - 1) ≤
        2 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ∧
      NearMinimum L ∅ (fun w ↦ varPot a Rt ℓ (carrierMatField L U, w)) V b₀ (1 * Real.sqrt a)
        (1 / 2 * a) (3 / 2 * a) (a * b₀ ^ 2 / 8 - 2) := by
  have hdir : ∀ (y : freeDirs L (∅ : Finset Unit)) (u : Unit), y.1 u ∈ 𝔤 := fun y u ↦ y.2.1 u
  have hP := contDiff_varPot (Nf := Nf) a Rt ℓ
  have hsec := fun (V : Unit → carrierRange L) (z y : freeDirs L (∅ : Finset Unit)) ↦
    abs_second_varPot_sub_le L ha.le ℓ U V (hdir z) (hdir y)
  have hge := varPot_ge L ha.le ℓ U
  have hA0 := traceSize_nonneg L
  have hD0 := coarseSize_nonneg (carrierMatField L U - 1) ℓ
  have hs0 : ∀ y : freeDirs L (∅ : Finset Unit),
      |rightDer y.1 (fun w ↦ varPot a Rt ℓ (carrierMatField L U, w))
          (unitOn ∅ (matrixHom L) fun _ ↦ 1)| ≤
        traceSize L * (a * coarseSize (carrierMatField L U - 1) ℓ) * ∑ j, frobNorm (y.1 j) :=
    fun y ↦ by
      rw [rightDer_slice hP]
      have k := abs_rightDers_varPot_sub_one_le L ha.le ℓ [((0 : Link4D Nf → 𝓜), y.1)] U fun _ ↦ 1
      have k0 : rightDers [((0 : Link4D Nf → 𝓜), y.1)] (varPot a Rt ℓ) 1 = 0 :=
        rightDer_varPot_one L a ℓ (zero_dir_mem L) (hdir y)
      have e1 : frobNorm ((1 : carrierRange L).1.1 - 1 : 𝓜) = 0 := by
        have e : ((1 : carrierRange L).1.1 : 𝓜) = 1 := rfl
        rw [e, sub_self, frobNorm_zero]
      rw [k0, sub_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        varSize_zero_left] at k
      refine k.trans (le_of_eq ?_)
      rw [Fintype.sum_unique]
      change traceSize L * (a * ((coarseSize (carrierMatField L U - 1) ℓ +
        frobNorm ((1 : carrierRange L).1.1 - 1 : 𝓜)) * frobNorm (y.1 ()))) =
          traceSize L * (a * coarseSize (carrierMatField L U - 1) ℓ) * frobNorm (y.1 ())
      rw [e1]
      ring
  generalize coarseSize (carrierMatField L U - 1) ℓ = D at *
  generalize traceSize L = A at *
  have hAD : 0 ≤ A * D := mul_nonneg hA0 hD0
  have hsmall : A * (a * (D + 4 * b₀)) ≤ 1 / 2 * a := by
    have h1 : A * D + 4 * (A * b₀) ≤ 1 / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    linarith
  have hdev : ∀ V : Unit → carrierRange L,
      (∀ j ∉ (∅ : Finset Unit), frobNorm ((V j).1.1 - (1 : carrierRange L).1.1) ≤ 4 * b₀) →
      ∃ e : Unit → Unit → ℝ, (∀ i j, 0 ≤ e i j) ∧ (∀ j, ∑ i, e i j ≤ 1 / 2 * a) ∧
        (∀ i, ∑ j, e i j ≤ 1 / 2 * a) ∧ ∀ z y : freeDirs L (∅ : Finset Unit),
          |rightDers [z.1, y.1] (fun w ↦ varPot a Rt ℓ (carrierMatField L U, w))
              (unitOn ∅ (matrixHom L) V) - kernelModel L ∅ (fun _ _ ↦ a) z y| ≤
            ∑ i, ∑ j, e i j * (frobNorm (z.1 i) * frobNorm (y.1 j)) := fun V hV ↦ by
    have hv : frobNorm ((V ()).1.1 - 1) ≤ 4 * b₀ := hV () (Finset.notMem_empty _)
    refine ⟨fun _ _ ↦ A * (a * (D + 4 * b₀)), fun _ _ ↦ by positivity,
      fun _ ↦ (Fintype.sum_unique _).le.trans hsmall,
      fun _ ↦ (Fintype.sum_unique _).le.trans hsmall, fun z y ↦ ?_⟩
    rw [rightDers_slice_two hP, kernelModel_unit, Fintype.sum_unique, Fintype.sum_unique]
    refine (hsec V z y).trans ?_
    have h5 : 0 ≤ frobNorm (z.1 ()) * frobNorm (y.1 ()) :=
      mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
    have h6 := mul_le_mul_of_nonneg_right (add_le_add (le_refl D) hv) h5
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 ha.le) hA0).trans
      (le_of_eq ?_)
    change A * (a * ((D + 4 * b₀) * (frobNorm (z.1 ()) * frobNorm (y.1 ())))) =
      A * (a * (D + 4 * b₀)) * (frobNorm (z.1 ()) * frobNorm (y.1 ()))
    ring
  have hfar : ∀ V : Unit → carrierRange L, (∃ j ∉ (∅ : Finset Unit),
      b₀ < frobNorm ((V j).1.1 - (1 : carrierRange L).1.1)) →
      varPot a Rt ℓ (carrierMatField L U, unitOn ∅ (matrixHom L) fun _ ↦ 1) + a * b₀ ^ 2 / 4 ≤
        varPot a Rt ℓ (carrierMatField L U, unitOn ∅ (matrixHom L) V) := fun V hV ↦ by
    obtain ⟨j, -, hj⟩ := hV
    have hv : b₀ < frobNorm ((V ()).1.1 - 1) := hj
    refine le_trans (add_le_add le_rfl ?_) (hge V)
    generalize frobNorm ((V ()).1.1 - 1) = v at hv
    have t1 : A * D * v ≤ b₀ / 4 * v :=
      mul_le_mul_of_nonneg_right (by linarith) (hb₀.le.trans hv.le)
    have t2 : b₀ * v ≤ v * v := mul_le_mul_of_nonneg_right hv.le (hb₀.le.trans hv.le)
    have t3 : b₀ * b₀ ≤ v * v := mul_le_mul hv.le hv.le hb₀.le (hb₀.le.trans hv.le)
    have t4 : b₀ ^ 2 / 4 ≤ v ^ 2 / 2 - A * D * v := by
      rw [pow_two, pow_two]
      linarith
    refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left t4 ha.le)
  have e5 : 2 * (1 / a) * (A * (a * D)) = 2 * (A * D) := by
    field_simp
  have e6 : (1 * Real.sqrt a) ^ 2 / (a - 1 / 2 * a) = 2 := by
    have e : a - 1 / 2 * a = a / 2 := by ring
    rw [one_mul, Real.sq_sqrt ha.le, e]
    field_simp
  have e7 : a - 1 / 2 * a = 1 / 2 * a := by ring
  have e8 : a + 1 / 2 * a = 3 / 2 * a := by ring
  have hquad : ∀ x : freeDirs L (∅ : Finset Unit),
      kernelModel L ∅ (fun _ _ ↦ a) x x = a * fieldRoot x.1 ^ 2 := fun x ↦ by
    rw [kernelModel_unit, frobInner_self_eq_frobNorm_sq, fieldRoot_unit]
  obtain ⟨V, hV1, hV2⟩ := exists_nearMinimum L (∅ : Finset Unit)
    (contDiff_slice hP (carrierMatField L U)) (modelForm_unit L ha) (c := a) (C := a)
    (fun x ↦ (hquad x).ge) (fun x ↦ (hquad x).le) (U₀ := fun _ ↦ 1) (γ := 1 / a)
    (ε := 1 / 2 * a) (r := A * (a * D)) (δ := 4 * b₀) (b₀ := b₀) (b := b₀)
    (h₀ := a * b₀ ^ 2 / 4) (η := 1 * Real.sqrt a) (h := a * b₀ ^ 2 / 8 - 2)
    (by positivity) (by positivity) (fun _ ↦ (Fintype.sum_unique _).le)
    (le_of_eq (by field_simp)) (by positivity) (by linarith) hs0 hdev hb₀.le
    (by rw [e5]; linarith) (by rw [e5]; linarith) hb₀.le (by rw [e5]; linarith) hfar
    (by rw [one_mul]; exact Real.sqrt_pos.mpr ha)
    (by rw [e6]; nlinarith [mul_pos ha (pow_pos hb₀ 2)]) (by rw [e6]; exact le_of_eq (by ring))
  rw [e7, e8] at hV2
  refine ⟨V, ?_, hV2⟩
  have h := hV1 ()
  rw [e5] at h
  exact h

/-- **EXACT LIFTS OF A DIRECTION OF THE FINE FIELD TO THE COARSE VARIABLE**, of a norm at most
    twice the number of the trace times the size of the direction at the coarse link. -/
theorem exists_lift_varPot {a b₀ : ℝ} (ha : 0 < a) (hb1 : 10 * b₀ ≤ 1)
    (hA : 10 * (traceSize L * b₀) ≤ 1) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (hD : 4 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ≤ b₀)
    (V : Unit → carrierRange L) (hV : frobNorm ((V ()).1.1 - 1) ≤
      2 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ)) (X : Link4D Nf → 𝓜) :
    ∃ Y : freeDirs L (∅ : Finset Unit),
      frobNorm (Y.1 ()) ≤ 2 * (traceSize L * coarseSize X ℓ) ∧
        ∀ x ∈ freeDirs L (∅ : Finset Unit),
          rightDers [((0 : Link4D Nf → 𝓜), x), (X, Y.1)] (varPot a Rt ℓ)
            (carrierMatField L U, unitOn ∅ (matrixHom L) V) = 0 := by
  have hdir : ∀ (y : freeDirs L (∅ : Finset Unit)) (u : Unit), y.1 u ∈ 𝔤 := fun y u ↦ y.2.1 u
  have hA0 := traceSize_nonneg L
  have hsec := fun (z y : freeDirs L (∅ : Finset Unit)) ↦
    abs_second_varPot_sub_le L ha.le ℓ U V (hdir z) (hdir y)
  have hAD : 0 ≤ traceSize L * coarseSize (carrierMatField L U - 1) ℓ :=
    mul_nonneg hA0 (coarseSize_nonneg _ _)
  have hsmall : traceSize L * (a * (coarseSize (carrierMatField L U - 1) ℓ +
      frobNorm ((V ()).1.1 - 1))) ≤ 1 / 2 * a := by
    have h1 := mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ b₀)) hA0
    have h2 : traceSize L * coarseSize (carrierMatField L U - 1) ℓ +
        traceSize L * frobNorm ((V ()).1.1 - 1) ≤ 1 / 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 ha.le
    refine (le_of_eq (by ring)).trans (h3.trans (le_of_eq (by ring)))
  obtain ⟨Y, hY1, hY2⟩ := exists_exact_lift L (∅ : Finset Unit) (contDiff_varPot (Nf := Nf) a Rt ℓ)
    (modelForm_unit L ha) (carrierMatField L U, unitOn ∅ (matrixHom L) V) (γ := 1 / a)
    (ε := 1 / 2 * a) (fun _ ↦ (Fintype.sum_unique _).le) (le_of_eq (by field_simp))
    (e := fun _ _ ↦ 1 / 2 * a) (fun _ _ ↦ by positivity) (fun _ ↦ (Fintype.sum_unique _).le)
    (fun Y x ↦ by
      rw [kernelModel_unit, frobInner_symm, Fintype.sum_unique, Fintype.sum_unique]
      refine (hsec x Y).trans ?_
      have h5 : 0 ≤ frobNorm (Y.1 ()) * frobNorm (x.1 ()) :=
        mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hsmall h5)
      ring) X
  refine ⟨Y, ?_, fun x hx ↦ hY1 ⟨x, hx⟩⟩
  have hS0 := coarseSize_nonneg X ℓ
  have k := hY2 (fun _ ↦ traceSize L * (a * coarseSize X ℓ)) (fun _ ↦ by positivity) (fun x ↦ by
    refine (abs_rightDers_varPot_le L ha.le ℓ [((0 : Link4D Nf → 𝓜), x.1), (X, 0)] U V).trans ?_
    have e0 : varSize ℓ (X, (0 : Unit → 𝓜)) = coarseSize X ℓ := by
      rw [varSize_eq, Pi.zero_apply, frobNorm_zero, add_zero]
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
      mul_one, varSize_zero_left, e0, Fintype.sum_unique]
    refine le_of_eq ?_
    change traceSize L * (a * (frobNorm (x.1 ()) * coarseSize X ℓ)) =
      traceSize L * (a * coarseSize X ℓ) * frobNorm (x.1 ())
    ring) ()
  have h6 : rowVal (fun _ _ ↦ 1 / a) (fun i ↦ traceSize L * (a * coarseSize X ℓ) +
      colVal (fun _ _ ↦ 1 / 2 * a) (fun k ↦ frobNorm (Y.1 k)) i) () =
      traceSize L * coarseSize X ℓ + 1 / 2 * frobNorm (Y.1 ()) := by
    unfold rowVal colVal
    simp only [Fintype.sum_unique]
    change 1 / a * (traceSize L * (a * coarseSize X ℓ) + 1 / 2 * a * frobNorm (Y.1 ())) = _
    field_simp
  rw [h6] at k
  linarith

/-- **A lift of a bounded size is nearly exact in the sense of `NearLift`**, with the constants
    `q a`. -/
theorem nearLift_varPot {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (V : Unit → carrierRange L) {b₀ B q : ℝ} (hq : traceSize L * B ≤ q) {X : Link4D Nf → 𝓜}
    {Y : Unit → 𝓜} (hY : Y ∈ freeDirs L (∅ : Finset Unit)) (hB : varSize ℓ (X, Y) ≤ B)
    (h0 : ∀ x ∈ freeDirs L (∅ : Finset Unit),
      rightDers [((0 : Link4D Nf → 𝓜), x), (X, Y)] (varPot a Rt ℓ)
        (carrierMatField L U, unitOn ∅ (matrixHom L) V) = 0) :
    NearLift L ∅ (varPot a Rt ℓ) (carrierMatField L U) V b₀ 0 (q * a) (q * a) X Y := by
  have hA0 := traceSize_nonneg L
  have h1 : traceSize L * varSize ℓ (X, Y) ≤ q := (mul_le_mul_of_nonneg_left hB hA0).trans hq
  refine ⟨hY, fun x hx ↦ ?_, fun W _ x _ ↦ ?_, fun W ↦ ?_⟩
  · rw [h0 x hx, abs_zero, zero_mul]
  · refine (abs_rightDers_varPot_le L ha ℓ [((0 : Link4D Nf → 𝓜), x), (0, x), (X, Y)] U W).trans ?_
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one, varSize_zero_left, fieldRoot_unit]
    have h2 : 0 ≤ a * frobNorm (x ()) ^ 2 := by positivity
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right h1 h2).trans (le_of_eq ?_))
    · ring
    · ring
  · refine (abs_rightDers_varPot_le L ha ℓ [(X, Y)] U W).trans ?_
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h1 ha)

theorem nearFlat_varPot {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (V : Unit → carrierRange L) {b₀ B q : ℝ} (hB0 : 0 ≤ B) (hq : traceSize L * B ^ 2 ≤ q)
    {X₁ X₂ : Link4D Nf → 𝓜} {Y₁ Y₂ : Unit → 𝓜} (h₁ : varSize ℓ (X₁, Y₁) ≤ B)
    (h₂ : varSize ℓ (X₂, Y₂) ≤ B) :
    NearFlat L ∅ (rightDers [(X₂, Y₂), (X₁, Y₁)] (varPot a Rt ℓ)) (carrierMatField L U) V b₀
      (q * a) (q * a) := by
  have hA0 := traceSize_nonneg L
  have h1 : traceSize L * (varSize ℓ (X₂, Y₂) * varSize ℓ (X₁, Y₁)) ≤ q := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (varSize_nonneg _ _) hB0) hA0).trans ?_
    rwa [← pow_two]
  refine ⟨fun W _ x _ ↦ ?_, fun W ↦ ?_⟩
  · refine (abs_rightDers_varPot_le L ha ℓ [((0 : Link4D Nf → 𝓜), x), (X₂, Y₂), (X₁, Y₁)]
      U W).trans ?_
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one, varSize_zero_left, fieldRoot_unit]
    have h2 : 0 ≤ a * frobNorm (x ()) := mul_nonneg ha (frobNorm_nonneg _)
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right h1 h2).trans (le_of_eq ?_))
    · ring
    · ring
  · refine (abs_rightDers_varPot_le L ha ℓ [(X₂, Y₂), (X₁, Y₁)] U W).trans ?_
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
      mul_one]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h1 ha)

end Point

/-! ## Section 6. The normaliser of a coarse link near the unit field -/

section Numbers

/-- A bound at every scaling into the unit ball is a bound by the size. -/
theorem abs_le_mul_of_scaled {y s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (h : ∀ c : ℝ, 0 < c → c * s ≤ 1 → |c * y| ≤ K) : |y| ≤ K * s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = s + ε / (K + 1) := ⟨_, rfl⟩
  have hd : 0 < ε / (K + 1) := div_pos hε hK1
  have ht0 : 0 < t := by
    rw [ht]
    linarith
  have h1 := h (1 / t) (by positivity) (by
    rw [one_div, inv_mul_le_iff₀ ht0, mul_one, ht]
    linarith)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / t), one_div, inv_mul_le_iff₀ ht0] at h1
  refine h1.trans ?_
  have h2 : K * (ε / (K + 1)) ≤ ε := by
    have h3 : K * (ε / (K + 1)) = ε * (K / (K + 1)) := by ring
    rw [h3]
    exact mul_le_of_le_one_right hε.le ((div_le_one hK1).mpr (by linarith))
  rw [ht]
  linarith

/-- The logarithm against the square root. -/
theorem one_add_log_le {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ 1 + Real.log a ∧ 1 + Real.log a ≤ 2 * Real.sqrt a ∧
      (1 + Real.log a) ^ 3 ≤ 512 * Real.sqrt a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt a := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt v := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.mpr ha
  have hv1 : 1 ≤ v := by
    rw [hv]
    exact Real.one_le_sqrt.mpr hr1
  have hu1 : 1 ≤ u := by
    rw [hu]
    exact Real.one_le_sqrt.mpr hv1
  have lr : Real.log r = Real.log a / 2 := by rw [hr, Real.log_sqrt ha0.le]
  have lv : Real.log v = Real.log r / 2 := by rw [hv, Real.log_sqrt (by linarith)]
  have lu : Real.log u = Real.log v / 2 := by rw [hu, Real.log_sqrt (by linarith)]
  have b1 := Real.log_le_sub_one_of_pos (by linarith : 0 < r)
  have b2 := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
  have hl : 0 ≤ Real.log a := Real.log_nonneg ha
  have huv : u ^ 2 = v := by rw [hu, Real.sq_sqrt (by linarith)]
  have hvr : v ^ 2 = r := by rw [hv, Real.sq_sqrt (by linarith)]
  refine ⟨by linarith, by rw [← hr]; linarith, ?_⟩
  have h1 : 1 + Real.log a ≤ 8 * u := by linarith
  have h2 : (1 + Real.log a) ^ 3 ≤ (8 * u) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
  have h3 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have h4 : u ^ 4 = r := by
    rw [← hvr, ← huv]
    ring
  rw [← hr, ← h4]
  refine h2.trans ?_
  have h5 : (8 * u) ^ 3 = 512 * u ^ 3 := by ring
  rw [h5]
  linarith

/-- The sharpnesses at which the logarithm is small against the sharpness. -/
theorem exists_sharp_log (K : ℝ) (hK : 0 ≤ K) {d : ℝ} (hd : 0 < d) :
    ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a : ℝ, a₀ ≤ a → 8 * (K * (1 + Real.log a)) ≤ a * d := by
  refine ⟨(16 * K / d + 1) ^ 2, one_le_pow₀ (le_add_of_nonneg_left (by positivity)), fun a ha ↦ ?_⟩
  have h0 : 0 ≤ 16 * K / d := by positivity
  have h1 : (1 : ℝ) ≤ a := le_trans (one_le_pow₀ (le_add_of_nonneg_left h0)) ha
  have h2 := (one_add_log_le h1).2.1
  have h3 : 16 * K / d ≤ Real.sqrt a := by
    refine le_trans (by linarith : 16 * K / d ≤ 16 * K / d + 1) ?_
    exact Real.le_sqrt_of_sq_le ha
  have h4 : 16 * K ≤ Real.sqrt a * d := (div_le_iff₀ hd).mp h3
  have hr : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have h5 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * K)
  have h7 := mul_le_mul_of_nonneg_left h4 hr
  calc 8 * (K * (1 + Real.log a)) = 8 * K * (1 + Real.log a) := by ring
    _ ≤ 8 * K * (2 * Real.sqrt a) := h6
    _ = Real.sqrt a * (16 * K) := by ring
    _ ≤ Real.sqrt a * (Real.sqrt a * d) := h7
    _ = Real.sqrt a * Real.sqrt a * d := by ring
    _ = a * d := by rw [h5]

/-- The remainders of the orders one, two and three at the distance `s` with `a s² = 8 K λ`, `λ` the
    logarithm of the sharpness plus one, in the units `λ`, `√a λ²` and `a`. -/
theorem remainders_le {a q K s : ℝ} (ha : 1 ≤ a) (hq : 0 ≤ q) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hs2 : a * s ^ 2 = 8 * (K * (1 + Real.log a))) :
    (2 * 0 * s + 2 * (q * a) * s ^ 2) + 1 / a * (2 * (q * a)) ≤
        18 * (q * K) * (1 + Real.log a) ∧
      (2 * (q * a) * s + 1 / a * (2 * (q * a))) +
          2 * ((2 * 0 * s + 2 * (q * a) * s ^ 2) + 1 / a * (2 * (q * a))) ^ 2 ≤
        (8 * (q * K) + 648 * (q * K) ^ 2) * (Real.sqrt a * (1 + Real.log a) ^ 2) ∧
      6 * ((2 * (q * a) * s + 1 / a * (2 * (q * a))) *
          ((2 * 0 * s + 2 * (q * a) * s ^ 2) + 1 / a * (2 * (q * a)))) +
          6 * ((2 * 0 * s + 2 * (q * a) * s ^ 2) + 1 / a * (2 * (q * a))) ^ 3 ≤
        (442368 * (q * K) ^ 2 + 17915904 * (q * K) ^ 3) * a := by
  obtain ⟨g1, -, g3⟩ := one_add_log_le ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  generalize 1 + Real.log a = l at *
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt a := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.mpr ha
  have hrr : r * r = a := by rw [hr, Real.mul_self_sqrt ha0.le]
  rw [← hr] at g3 ⊢
  have hKl : 1 ≤ K * l := one_le_mul_of_one_le_of_one_le hK g1
  obtain ⟨p, hp⟩ : ∃ p, p = q * K := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    positivity
  have hqp : q ≤ p * l := by
    rw [hp, mul_assoc]
    exact le_mul_of_one_le_right hq hKl
  have e1 : 1 / a * (2 * (q * a)) = 2 * q := by field_simp
  have e2 : (2 * 0 * s + 2 * (q * a) * s ^ 2) + 2 * q = 16 * (p * l) + 2 * q := by
    rw [hp]
    linear_combination (2 * q) * hs2
  have has : a * s ≤ 3 * (K * l) * r := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have h1 : (a * s) ^ 2 = a * (8 * (K * l)) := by
      rw [← hs2]
      ring
    have h2 : (3 * (K * l) * r) ^ 2 = 9 * (K * l) ^ 2 * a := by
      rw [← hrr]
      ring
    rw [h1, h2]
    have h3 : K * l ≤ (K * l) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (by linarith) hKl
    have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
    have h5 : 0 ≤ a * (K * l) ^ 2 := by positivity
    linarith
  rw [e1, e2, ← hp]
  have m1 : 16 * (p * l) + 2 * q ≤ 18 * (p * l) := by linarith
  have m2 : 2 * (q * a) * s + 2 * q ≤ 8 * (p * l) * r := by
    have h1 := mul_le_mul_of_nonneg_left has (by positivity : 0 ≤ 2 * q)
    have h2 : p * l ≤ p * l * r := le_mul_of_one_le_right (by positivity) hr1
    have h3 : 2 * q * (3 * (K * l) * r) = 6 * (p * l * r) := by
      rw [hp]
      ring
    rw [h3] at h1
    linarith
  have m0 : 0 ≤ 16 * (p * l) + 2 * q := by positivity
  have m3 : 0 ≤ 2 * (q * a) * s + 2 * q := by positivity
  have hl2 : l ≤ l ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (by linarith) g1
  have hl3 : l ^ 2 ≤ l ^ 3 := pow_le_pow_right₀ g1 (by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 := pow_le_pow_left₀ m0 m1 2
    have h2 : 8 * (p * l) * r ≤ 8 * p * (r * l ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 8 * p * r)
      linarith
    have h3 : (18 * (p * l)) ^ 2 ≤ 324 * p ^ 2 * (r * l ^ 2) := by
      have h := le_mul_of_one_le_left (by positivity : 0 ≤ p ^ 2 * l ^ 2) hr1
      have e : (18 * (p * l)) ^ 2 = 324 * (p ^ 2 * l ^ 2) := by ring
      rw [e]
      linarith
    linarith
  · have h1 := mul_le_mul m2 m1 m0 (by positivity)
    have h2 := pow_le_pow_left₀ m0 m1 3
    have h3 : 8 * (p * l) * r * (18 * (p * l)) ≤ 73728 * p ^ 2 * a := by
      have h4 : l ^ 2 ≤ 512 * r := hl3.trans g3
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 144 * p ^ 2 * r)
      have e : 8 * (p * l) * r * (18 * (p * l)) = 144 * p ^ 2 * r * l ^ 2 := by ring
      rw [e, ← hrr]
      linarith
    have h6 : (18 * (p * l)) ^ 3 ≤ 2985984 * p ^ 3 * a := by
      have h7 : 512 * r ≤ 512 * a := by
        rw [← hrr]
        have := le_mul_of_one_le_left (by linarith : 0 ≤ r) hr1
        linarith
      have h8 := mul_le_mul_of_nonneg_left (g3.trans h7) (by positivity : 0 ≤ 5832 * p ^ 3)
      have e : (18 * (p * l)) ^ 3 = 5832 * p ^ 3 * l ^ 3 := by ring
      rw [e]
      linarith
    linarith

/-- The sum of two bounds in two units. -/
theorem combine_le {c₁ c₂ C E T : ℝ} (hC : c₁ + c₂ ≤ C) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hE : 0 ≤ E)
    (hT : 0 ≤ T) : c₁ * T + c₂ * E ≤ C * (E + T) := by
  have h := mul_le_mul_of_nonneg_right hC (add_nonneg hE hT)
  have h3 := mul_nonneg h₁ hE
  have h4 := mul_nonneg h₂ hT
  linarith

/-- A second derivative against its value at another point and its two parts there. -/
theorem abs_add_le_of_parts {S P Q R r₁ r₂ r₃ : ℝ} (h₁ : |S - P| ≤ r₁) (h₂ : |P - (Q - R)| ≤ r₂)
    (h₃ : |Q| ≤ r₃) : |S + R| ≤ r₁ + (r₂ + r₃) := by
  have k₁ := abs_le.mp h₁
  have k₂ := abs_le.mp h₂
  have k₃ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith [k₁.1, k₂.1, k₃.1], by linarith [k₁.2, k₂.2, k₃.2]⟩

/-- A value against its value at another point. -/
theorem abs_le_of_sub {S P r₁ r₂ : ℝ} (h₁ : |S - P| ≤ r₁) (h₂ : |P| ≤ r₂) : |S| ≤ r₁ + r₂ := by
  have k := abs_add_le (S - P) P
  rw [sub_add_cancel] at k
  exact k.trans (add_le_add h₁ h₂)

end Numbers

section Normaliser

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- **The first derivative of the free energy of a step at a point near a minimum** is the force at
    the point, up to its change near the point and `2 e M` for the farther configurations. -/
theorem abs_first_sub_le {J : Type} [Fintype J] [DecidableEq J] {E : Type} [NormedRing E]
    [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {b ρ K M s e : ℝ} (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ P (v, unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e 1)
    {X : E} {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (l : NearLift L S P v U₀ b ρ K M X Y) :
    |rightDers [X] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (unitOn S (matrixHom L)) P) v - rightDer (X, Y) P (v, unitOn S (matrixHom L) U₀)| ≤
      (2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M) := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have h : rightDers [X] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) P) v =
      paramMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
        (rightDer (X, Y) P) v := (liftRule_right L S hP X l.free).free v
  rw [h]
  exact abs_potMean_sub_le_of_nearTo _ (bddMeas_param hι hP.continuous v)
    (bddMeas_param hι (contDiff_rightDer hP _).continuous v) hw (by positivity) (by positivity)
    (nearTo_lift L hP l hbL hρ hK hs hsb)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- The size of a direction of size one together with its lift. -/
def liftSize : ℝ := 1 + 2 * traceSize L

/-- The number of the derivatives of the potential of the coarse variable along lifts. -/
def varConst : ℝ := traceSize L * liftSize L ^ 3

/-- The number of the values of the coarse variable far from the point near the minimum. -/
def awayConst (b : ℝ) : ℝ := smallBallConst L * (1 + Real.log (1 / b)) + 10

/-- The number of the bounds of the normaliser of a coarse link. -/
def linkConst (b : ℝ) : ℝ :=
  varConst L + varConst L ^ 2 + 26 * (varConst L * awayConst L b) +
    443016 * (varConst L * awayConst L b) ^ 2 + 17915904 * (varConst L * awayConst L b) ^ 3

theorem one_le_liftSize : 1 ≤ liftSize L := by
  have h := traceSize_nonneg L
  unfold liftSize
  linarith

theorem varConst_nonneg : 0 ≤ varConst L :=
  mul_nonneg (traceSize_nonneg L) (pow_nonneg (zero_le_one.trans (one_le_liftSize L)) 3)

theorem ten_le_awayConst {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : 10 ≤ awayConst L b := by
  have h1 : 0 ≤ Real.log (1 / b) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hb).mpr hb1)
  have h2 := mul_nonneg (smallBallConst_nonneg L) (by linarith : 0 ≤ 1 + Real.log (1 / b))
  unfold awayConst
  linarith

theorem trace_mul_liftSize_le {n : ℕ} (hn : n ≤ 3) : traceSize L * liftSize L ^ n ≤ varConst L :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_liftSize L) hn) (traceSize_nonneg L)

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- **The point near the minimum with the weight of the farther values of the coarse variable.** -/
theorem exists_point_varPot {a b₀ : ℝ} (ha : 1 ≤ a) (hb₀ : 0 < b₀)
    (hL : 10 * b₀ ≤ expSurjDelta L) (hb1 : 10 * b₀ ≤ 1) (hA : 10 * (traceSize L * b₀) ≤ 1)
    (hK : 8 * (awayConst L b₀ * (1 + Real.log a)) ≤ a * b₀ ^ 2)
    (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (hD : 4 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ≤ b₀) :
    ∃ (V : Unit → carrierRange L) (s : ℝ), frobNorm ((V ()).1.1 - 1) ≤
        2 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ∧ 0 ≤ s ∧ s ≤ b₀ ∧
      a * s ^ 2 = 8 * (awayConst L b₀ * (1 + Real.log a)) ∧
      SmallWeight (Measure.pi fun _ : Unit ↦ probHaar (carrierRange L))
        (fun W ↦ varPot a Rt ℓ (carrierMatField L U, unitOn ∅ (matrixHom L) W))
        ({W : Unit → carrierRange L | offDist L ∅ V W ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ))
        (1 / a) 3 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb11 : b₀ ≤ 1 := by linarith
  have hK10 := ten_le_awayConst L hb₀ hb11
  obtain ⟨V, hV1, hV2⟩ := exists_nearMinimum_varPot L ha0 hb₀ hL hb1 hA ℓ U hD
  have hl := (one_add_log_le ha).1
  have hpos : 0 ≤ 8 * (awayConst L b₀ * (1 + Real.log a)) / a := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (8 * (awayConst L b₀ * (1 + Real.log a)) / a) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 8 * (awayConst L b₀ * (1 + Real.log a)) / a := by rw [hs, Real.sq_sqrt hpos]
  have hsb : s ≤ b₀ := by
    refine (pow_le_pow_iff_left₀ hs0 hb₀.le two_ne_zero).mp ?_
    rw [hs2, div_le_iff₀ ha0]
    linarith
  refine ⟨V, s, hV1, hs0, hsb, ?_, ?_⟩
  · rw [hs2]
    field_simp
  · refine smallWeight_of_sharp L
      (contDiff_slice (contDiff_varPot (Nf := Nf) a Rt ℓ) (carrierMatField L U)) hb₀ hb11
      (by linarith) zero_le_one (by norm_num) (by norm_num) ha hV2 (by positivity)
      ((div_le_one ha0).mpr ha) 3 (W := awayConst L b₀ * (1 + Real.log a) - 2) ?_ (by linarith)
      hs0 ?_
    · have h1 : 0 ≤ Real.log (1 / b₀) :=
        Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hb₀).mpr hb11)
      have h2 : 0 ≤ Real.log a := Real.log_nonneg ha
      have h3 := mul_nonneg (mul_nonneg (smallBallConst_nonneg L) h1) h2
      have h4 : (((∅ : Finset Unit)ᶜ.card : ℕ) : ℝ) = 1 := by
        rw [Finset.compl_empty, Finset.card_univ, Fintype.card_unit, Nat.cast_one]
      rw [h4, one_div_one_div]
      unfold awayConst
      push_cast
      nlinarith
    · rw [hs2]
      refine le_of_eq ?_
      field_simp
      ring

/-- **A direction of size at most one with its exact lift**, whose distance to the stapled average
    of the direction is at most the number of the lifts times the size of the fine field less
    one. -/
theorem exists_dir_lift {a b₀ : ℝ} (ha : 0 < a) (hb1 : 10 * b₀ ≤ 1)
    (hA : 10 * (traceSize L * b₀) ≤ 1) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L)
    (hD : 4 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ≤ b₀)
    (V : Unit → carrierRange L) (hV : frobNorm ((V ()).1.1 - 1) ≤
      2 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ)) {X : Link4D Nf → 𝓜}
    (hX : ∀ e, X e ∈ 𝔤) (hS : coarseSize X ℓ ≤ 1) :
    ∃ Y ∈ freeDirs L (∅ : Finset Unit), varSize ℓ (X, Y) ≤ liftSize L ∧
      NearLift L ∅ (varPot a Rt ℓ) (carrierMatField L U) V b₀ 0 (varConst L * a) (varConst L * a)
        X Y ∧
      frobNorm (Y () - linStapledAvg X ℓ) ≤
        varConst L * coarseSize (carrierMatField L U - 1) ℓ := by
  have hA0 := traceSize_nonneg L
  have hB1 := one_le_liftSize L
  have hB0 : 0 ≤ liftSize L := zero_le_one.trans hB1
  have hD0 := coarseSize_nonneg (carrierMatField L U - 1) ℓ
  obtain ⟨Y, hY1, hY2⟩ := exists_lift_varPot L ha hb1 hA ℓ U hD V hV X
  have hsize : varSize ℓ (X, Y.1) ≤ liftSize L := by
    have h1 := mul_le_mul_of_nonneg_left hS hA0
    rw [varSize_eq]
    unfold liftSize
    linarith
  refine ⟨Y.1, Y.2, hsize, nearLift_varPot L ha.le ℓ U V (B := liftSize L)
    (by simpa only [pow_one] using trace_mul_liftSize_le L (n := 1) (by norm_num)) Y.2 hsize hY2,
    ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝓜, x = Y.1 () - linStapledAvg X ℓ := ⟨_, rfl⟩
  have hxm : x ∈ 𝔤 := by
    rw [hx]
    exact Submodule.sub_mem _ (Y.2.1 ()) (linStapledAvg_mem _ hX ℓ)
  have hxf : (fun _ : Unit ↦ x) ∈ freeDirs L (∅ : Finset Unit) :=
    ⟨fun _ ↦ hxm, fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
  have k := abs_rightDers_varPot_sub_one_le L ha.le ℓ
    [((0 : Link4D Nf → 𝓜), fun _ ↦ x), (X, Y.1)] U V
  have k0 := rightDers_two_varPot_one L a ℓ (z := ((0 : Link4D Nf → 𝓜), fun _ ↦ x))
    (y := (X, Y.1)) (zero_dir_mem L) (fun _ ↦ hxm) hX Y.2.1
  change _ = a * frobInner (x - linStapledAvg (0 : Link4D Nf → 𝓜) ℓ)
    (Y.1 () - linStapledAvg X ℓ) - a * pathCov Rt (0 : Link4D Nf → 𝓜) X ℓ at k0
  rw [linStapledAvg_zero_field, pathCov_zero_left, sub_zero, mul_zero, sub_zero, ← hx,
    frobInner_self_eq_frobNorm_sq] at k0
  rw [hY2 _ hxf, k0, zero_sub, abs_neg, List.map_cons, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one, varSize_zero_left] at k
  have hx0 := frobNorm_nonneg x
  rw [← hx]
  have h1 : a * frobNorm x ^ 2 ≤ varConst L * coarseSize (carrierMatField L U - 1) ℓ *
      (a * frobNorm x) := by
    refine (le_abs_self _).trans (k.trans ?_)
    change traceSize L * (a * ((coarseSize (carrierMatField L U - 1) ℓ +
      frobNorm ((V ()).1.1 - 1)) * (frobNorm x * varSize ℓ (X, Y.1)))) ≤ _
    have h2 : coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ()).1.1 - 1) ≤
        liftSize L * coarseSize (carrierMatField L U - 1) ℓ := by
      unfold liftSize
      linarith
    have h3 : (coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ()).1.1 - 1)) *
        varSize ℓ (X, Y.1) ≤ liftSize L * coarseSize (carrierMatField L U - 1) ℓ * liftSize L :=
      mul_le_mul h2 hsize (varSize_nonneg _ _) (mul_nonneg hB0 hD0)
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg hA0 (mul_nonneg ha.le hx0) : 0 ≤ traceSize L * (a * frobNorm x))
    have h5 := mul_le_mul_of_nonneg_right (trace_mul_liftSize_le L (n := 2) (by norm_num))
      (mul_nonneg hD0 (mul_nonneg ha.le hx0))
    refine (le_of_eq (by ring)).trans (h4.trans ((le_of_eq (by ring)).trans
      (h5.trans (le_of_eq (by ring)))))
  rcases hx0.eq_or_lt with h2 | h2
  · rw [← h2]
    exact mul_nonneg (varConst_nonneg L) hD0
  · exact le_of_mul_le_mul_right ((le_of_eq (by ring)).trans h1) (mul_pos ha h2)


/-- The three parts of the number of the bounds. -/
theorem linkConst_parts {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    18 * (varConst L * awayConst L b) + varConst L ≤ linkConst L b ∧
      (8 * (varConst L * awayConst L b) + 648 * (varConst L * awayConst L b) ^ 2) +
          (varConst L + varConst L ^ 2) ≤ linkConst L b ∧
        (442368 * (varConst L * awayConst L b) ^ 2 +
          17915904 * (varConst L * awayConst L b) ^ 3) + varConst L ≤ linkConst L b := by
  have hq := varConst_nonneg L
  have hp : 0 ≤ varConst L * awayConst L b :=
    mul_nonneg hq (le_trans (by norm_num) (ten_le_awayConst L hb hb1))
  unfold linkConst
  generalize varConst L * awayConst L b = p at hp ⊢
  generalize varConst L = q at hq ⊢
  have h2 := pow_nonneg hp 2
  have h3 := pow_nonneg hp 3
  have h4 := pow_nonneg hq 2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The setting of one coarse link**: a sharpness, a radius of the group, and a fine field near
    the unit along the paths of the link. -/
structure LinkSetting (a b₀ : ℝ) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L) : Prop where
  sharp : 1 ≤ a
  pos : 0 < b₀
  inj : 10 * b₀ ≤ expSurjDelta L
  small : 10 * b₀ ≤ 1
  trace : 10 * (traceSize L * b₀) ≤ 1
  log : 8 * (awayConst L b₀ * (1 + Real.log a)) ≤ a * b₀ ^ 2
  size : 4 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ) ≤ b₀
  one : coarseSize (carrierMatField L U - 1) ℓ ≤ 1

/-- The change of the derivatives of the potential of the coarse variable between the point near the
    minimum and the unit. -/
theorem abs_varPot_point_sub_one_le {a b₀ : ℝ} {ℓ : Link4D Nc} {U : Link4D Nf → carrierRange L}
    (H : LinkSetting L a b₀ ℓ U) {V : Unit → carrierRange L}
    (hV : frobNorm ((V ()).1.1 - 1) ≤
      2 * (traceSize L * coarseSize (carrierMatField L U - 1) ℓ)) {n : ℕ} (hn : n ≤ 2)
    (l : List ((Link4D Nf → 𝓜) × (Unit → 𝓜))) (hl : (l.map (varSize ℓ)).prod ≤ liftSize L ^ n)
    (hl0 : 0 ≤ (l.map (varSize ℓ)).prod) :
    |rightDers l (varPot a Rt ℓ) (carrierMatField L U, unitOn ∅ (matrixHom L) V) -
        rightDers l (varPot a Rt ℓ) 1| ≤
      varConst L * (a * coarseSize (carrierMatField L U - 1) ℓ) := by
  have ha0 : 0 ≤ a := zero_le_one.trans H.sharp
  have hA0 := traceSize_nonneg L
  have hB0 : 0 ≤ liftSize L := zero_le_one.trans (one_le_liftSize L)
  have k := abs_rightDers_varPot_sub_one_le L ha0 ℓ l U V
  have hD0 := coarseSize_nonneg (carrierMatField L U - 1) ℓ
  have hDV : coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ()).1.1 - 1) ≤
      liftSize L * coarseSize (carrierMatField L U - 1) ℓ := by
    unfold liftSize
    linarith
  refine k.trans ?_
  generalize coarseSize (carrierMatField L U - 1) ℓ = D at hDV hD0 ⊢
  have h3 := mul_le_mul hDV hl hl0 (mul_nonneg hB0 hD0)
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hA0 ha0)
  have h5 := mul_le_mul_of_nonneg_right (trace_mul_liftSize_le L (n := n + 1) (by omega))
    (mul_nonneg ha0 hD0)
  refine (le_of_eq (by ring)).trans (h4.trans ((le_of_eq ?_).trans h5))
  rw [pow_succ]
  ring

/-- **THE FIRST DERIVATIVE OF THE NORMALISER** along a direction of size at most one. -/
theorem linkFree_first_le {a b₀ : ℝ} {ℓ : Link4D Nc} {U : Link4D Nf → carrierRange L}
    (H : LinkSetting L a b₀ ℓ U) {X : Link4D Nf → 𝓜} (hX : ∀ e, X e ∈ 𝔤)
    (hS : coarseSize X ℓ ≤ 1) :
    |rightDers [X] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤ linkConst L b₀ *
      (a * coarseSize (carrierMatField L U - 1) ℓ + (1 + Real.log a)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le H.sharp
  have hq0 := varConst_nonneg L
  have hqa : 0 ≤ varConst L * a := mul_nonneg hq0 ha0.le
  have hsm := H.small
  have hinj := H.inj
  have hpos := H.pos
  have hK1 : 1 ≤ awayConst L b₀ := le_trans (by norm_num) (ten_le_awayConst L hpos (by linarith))
  have hbL : b₀ < expSurjDelta L := by linarith
  have hP := contDiff_varPot (Nf := Nf) a Rt ℓ
  obtain ⟨V, s, hV, hs, hsb, hs2, hw⟩ :=
    exists_point_varPot L H.sharp hpos hinj hsm H.trace H.log ℓ U H.size
  obtain ⟨Y, hY, hB, hN, -⟩ := exists_dir_lift L ha0 hsm H.trace ℓ U H.size V hV hX hS
  have k1 := (abs_first_sub_le L hP hbL le_rfl hqa hqa hs hsb
    (smallWeight_mono hw (by norm_num)) hN).trans (remainders_le H.sharp hq0 hK1 hs hs2).1
  have e0 : ([(X, Y)].map (varSize ℓ)).prod = varSize ℓ (X, Y) := mul_one _
  have k2 := abs_varPot_point_sub_one_le L H hV (n := 1) (by norm_num) [(X, Y)]
    (by rw [e0, pow_one]; exact hB) (by rw [e0]; exact varSize_nonneg _ _)
  rw [rightDer_varPot_one L a ℓ (z := (X, Y)) hX hY.1, sub_zero] at k2
  rw [linkFree_eq_paramFree]
  refine (abs_le_of_sub k1 k2).trans ?_
  exact combine_le (linkConst_parts L hpos (by linarith)).1
    (mul_nonneg (by norm_num) (mul_nonneg hq0 (zero_le_one.trans hK1))) hq0
    (mul_nonneg ha0.le (coarseSize_nonneg _ _)) (zero_le_one.trans (one_add_log_le H.sharp).1)

/-- **THE SECOND DERIVATIVE OF THE NORMALISER** along two directions of size at most one: minus the
    sharpness times their covariance over the 192 paths. -/
theorem linkFree_second_le {a b₀ : ℝ} {ℓ : Link4D Nc} {U : Link4D Nf → carrierRange L}
    (H : LinkSetting L a b₀ ℓ U) {X₂ X₁ : Link4D Nf → 𝓜} (hX₂ : ∀ e, X₂ e ∈ 𝔤)
    (hX₁ : ∀ e, X₁ e ∈ 𝔤) (hS₂ : coarseSize X₂ ℓ ≤ 1) (hS₁ : coarseSize X₁ ℓ ≤ 1) :
    |rightDers [X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U) +
        a * pathCov Rt X₂ X₁ ℓ| ≤ linkConst L b₀ *
      (a * coarseSize (carrierMatField L U - 1) ℓ + Real.sqrt a * (1 + Real.log a) ^ 2) := by
  have ha0 : 0 < a := zero_lt_one.trans_le H.sharp
  have hq0 := varConst_nonneg L
  have hqa : 0 ≤ varConst L * a := mul_nonneg hq0 ha0.le
  have hB0 : 0 ≤ liftSize L := zero_le_one.trans (one_le_liftSize L)
  have hsm := H.small
  have hinj := H.inj
  have hpos := H.pos
  have hK1 : 1 ≤ awayConst L b₀ := le_trans (by norm_num) (ten_le_awayConst L hpos (by linarith))
  have hbL : b₀ < expSurjDelta L := by linarith
  have hP := contDiff_varPot (Nf := Nf) a Rt ℓ
  have hD0 := coarseSize_nonneg (carrierMatField L U - 1) ℓ
  obtain ⟨V, s, hV, hs, hsb, hs2, hw⟩ :=
    exists_point_varPot L H.sharp hpos hinj hsm H.trace H.log ℓ U H.size
  obtain ⟨Y₁, hY₁, hB₁, hN₁, hd₁⟩ := exists_dir_lift L ha0 hsm H.trace ℓ U H.size V hV hX₁ hS₁
  obtain ⟨Y₂, hY₂, hB₂, hN₂, hd₂⟩ := exists_dir_lift L ha0 hsm H.trace ℓ U H.size V hV hX₂ hS₂
  have k1 := (abs_second_sub_le L hP hbL le_rfl hqa hqa hqa hs hsb
    (smallWeight_mono hw (by norm_num)) hN₁ hN₂ (nearFlat_varPot L ha0.le ℓ U V (b₀ := b₀) hB0
      (trace_mul_liftSize_le L (n := 2) (by norm_num)) hB₁ hB₂)).trans
    (remainders_le H.sharp hq0 hK1 hs hs2).2.1
  have e0 : ([(X₂, Y₂), (X₁, Y₁)].map (varSize ℓ)).prod =
      varSize ℓ (X₂, Y₂) * varSize ℓ (X₁, Y₁) := congrArg (varSize ℓ (X₂, Y₂) * ·) (mul_one _)
  have k2 := abs_varPot_point_sub_one_le L H hV (n := 2) le_rfl [(X₂, Y₂), (X₁, Y₁)]
    (by rw [e0, pow_two]; exact mul_le_mul hB₂ hB₁ (varSize_nonneg _ _) hB0)
    (by rw [e0]; exact mul_nonneg (varSize_nonneg _ _) (varSize_nonneg _ _))
  have k0 : rightDers [(X₂, Y₂), (X₁, Y₁)] (varPot a Rt ℓ) 1 =
      a * frobInner (Y₂ () - linStapledAvg X₂ ℓ) (Y₁ () - linStapledAvg X₁ ℓ) -
        a * pathCov Rt X₂ X₁ ℓ :=
    rightDers_two_varPot_one L a ℓ (z := (X₂, Y₂)) (y := (X₁, Y₁)) hX₂ hY₂.1 hX₁ hY₁.1
  rw [k0] at k2
  have k5 : |a * frobInner (Y₂ () - linStapledAvg X₂ ℓ) (Y₁ () - linStapledAvg X₁ ℓ)| ≤
      varConst L ^ 2 * (a * coarseSize (carrierMatField L U - 1) ℓ) := by
    rw [abs_mul, abs_of_pos ha0]
    have h1 := (abs_frobInner_le_frobNorm_mul (Y₂ () - linStapledAvg X₂ ℓ)
      (Y₁ () - linStapledAvg X₁ ℓ)).trans
      (mul_le_mul hd₂ hd₁ (frobNorm_nonneg _) (mul_nonneg hq0 hD0))
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 := mul_le_of_le_one_right hD0 H.one
    refine h2.trans ?_
    generalize coarseSize (carrierMatField L U - 1) ℓ = D at h3 ⊢
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (sq_nonneg (varConst L)) ha0.le : 0 ≤ varConst L ^ 2 * a)
    exact (le_of_eq (by ring)).trans (h4.trans (le_of_eq (by ring)))
  rw [linkFree_eq_paramFree]
  refine (abs_add_le_of_parts k1 k2 k5).trans ?_
  rw [← add_mul]
  have hp0 := mul_nonneg hq0 (zero_le_one.trans hK1)
  exact combine_le (linkConst_parts L hpos (by linarith)).2.1 (by positivity) (by positivity)
    (mul_nonneg ha0.le hD0) (by positivity)

/-- **THE THIRD DERIVATIVE OF THE NORMALISER** along three directions of size at most one. -/
theorem linkFree_third_le {a b₀ : ℝ} {ℓ : Link4D Nc} {U : Link4D Nf → carrierRange L}
    (H : LinkSetting L a b₀ ℓ U) {X₃ X₂ X₁ : Link4D Nf → 𝓜} (hX₃ : ∀ e, X₃ e ∈ 𝔤)
    (hX₂ : ∀ e, X₂ e ∈ 𝔤) (hX₁ : ∀ e, X₁ e ∈ 𝔤) (hS₃ : coarseSize X₃ ℓ ≤ 1)
    (hS₂ : coarseSize X₂ ℓ ≤ 1) (hS₁ : coarseSize X₁ ℓ ≤ 1) :
    |rightDers [X₃, X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
      linkConst L b₀ * a := by
  have ha0 : 0 < a := zero_lt_one.trans_le H.sharp
  have hq0 := varConst_nonneg L
  have hqa : 0 ≤ varConst L * a := mul_nonneg hq0 ha0.le
  have hA0 := traceSize_nonneg L
  have hB0 : 0 ≤ liftSize L := zero_le_one.trans (one_le_liftSize L)
  have hsm := H.small
  have hinj := H.inj
  have hpos := H.pos
  have hK1 : 1 ≤ awayConst L b₀ := le_trans (by norm_num) (ten_le_awayConst L hpos (by linarith))
  have hbL : b₀ < expSurjDelta L := by linarith
  have hP := contDiff_varPot (Nf := Nf) a Rt ℓ
  obtain ⟨V, s, hV, hs, hsb, hs2, hw⟩ :=
    exists_point_varPot L H.sharp hpos hinj hsm H.trace H.log ℓ U H.size
  obtain ⟨Y₁, hY₁, hB₁, hN₁, -⟩ := exists_dir_lift L ha0 hsm H.trace ℓ U H.size V hV hX₁ hS₁
  obtain ⟨Y₂, hY₂, hB₂, hN₂, -⟩ := exists_dir_lift L ha0 hsm H.trace ℓ U H.size V hV hX₂ hS₂
  obtain ⟨Y₃, hY₃, hB₃, hN₃, -⟩ := exists_dir_lift L ha0 hsm H.trace ℓ U H.size V hV hX₃ hS₃
  have hq2 := trace_mul_liftSize_le L (n := 2) (by norm_num)
  have k1 := (abs_third_sub_mean_le L hP hbL le_rfl hqa hqa hqa hs hsb hw hN₁ hN₂ hN₃
    (nearFlat_varPot L ha0.le ℓ U V (b₀ := b₀) hB0 hq2 hB₁ hB₂)
    (nearFlat_varPot L ha0.le ℓ U V (b₀ := b₀) hB0 hq2 hB₁ hB₃)
    (nearFlat_varPot L ha0.le ℓ U V (b₀ := b₀) hB0 hq2 hB₂ hB₃)).trans
    (remainders_le H.sharp hq0 hK1 hs hs2).2.2
  have hι := continuous_unitOn (∅ : Finset Unit) (unitaryHom_matrixHom L).cont
  have k2 : |paramMean (Measure.pi fun _ : Unit ↦ probHaar (carrierRange L))
      (unitOn ∅ (matrixHom L)) (varPot a Rt ℓ)
        (rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] (varPot a Rt ℓ)) (carrierMatField L U)| ≤
      varConst L * a := by
    refine abs_potMean_le_of_abs_le _ (bddMeas_param hι hP.continuous _)
      (bddMeas_param hι (contDiff_rightDers hP _).continuous _) fun W ↦ ?_
    refine (abs_rightDers_varPot_le L ha0.le ℓ [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] U W).trans ?_
    have e0 : ([(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)].map (varSize ℓ)).prod =
        varSize ℓ (X₃, Y₃) * (varSize ℓ (X₂, Y₂) * varSize ℓ (X₁, Y₁)) :=
      congrArg (fun x ↦ varSize ℓ (X₃, Y₃) * (varSize ℓ (X₂, Y₂) * x)) (mul_one _)
    rw [e0]
    have h3 := mul_le_mul hB₃ (mul_le_mul hB₂ hB₁ (varSize_nonneg _ _) hB0)
      (mul_nonneg (varSize_nonneg _ _) (varSize_nonneg _ _)) hB0
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hA0 ha0.le)
    refine (le_of_eq (by ring)).trans (h4.trans (le_of_eq ?_))
    unfold varConst
    ring
  rw [linkFree_eq_paramFree]
  refine (abs_le_of_sub k1 k2).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (linkConst_parts L hpos (by linarith)).2.2 ha0.le

end Normaliser

/-! ## Section 7. The normaliser and the logarithm of the kernel of a coarse link at every size -/

section Kernel

/-- **The logarithm of the kernel of one coarse link**, as a function of the coarse and of the fine
    field: the exponent less the logarithm of the normaliser. -/
def kernelLog {Nc Nf : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) : ℝ :=
  linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) + linkFree a φ ρ ℓ z.2

/-- The joint potential of a step is the fine potential less the logarithms of the kernels. -/
theorem jointPotential_eq_sub_kernelLog {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {M : Type}
    [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) :
    jointPotential a φ ρ F z = F z.2 - ∑ ℓ : Link4D Nc, kernelLog a φ ρ ℓ z := rfl

/-- The size of a coarse and a fine field at a coarse link. -/
def kernelSize {Nc Nf : Fin 4 → ℕ} {M : Type*} [NormedRing M] [StarRing M] (ℓ : Link4D Nc)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) : ℝ := coarseSize z.2 ℓ + ‖z.1 ℓ‖

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- A radius of the group at which the statements of the coarse variable hold. -/
theorem exists_linkRadius : ∃ b₀ : ℝ, 0 < b₀ ∧ 10 * b₀ ≤ expSurjDelta L ∧ 10 * b₀ ≤ 1 ∧
    10 * (traceSize L * b₀) ≤ 1 := by
  have hA0 := traceSize_nonneg L
  have hd := expSurjDelta_pos L
  have hc : (0 : ℝ) < 10 * (traceSize L + 1) := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = min (expSurjDelta L / 10) (1 / (10 * (traceSize L + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (div_pos hd (by norm_num)) (by positivity)
  have h1 : m ≤ expSurjDelta L / 10 := by
    rw [hm]
    exact min_le_left _ _
  have h2 : m ≤ 1 / (10 * (traceSize L + 1)) := by
    rw [hm]
    exact min_le_right _ _
  have h3 : m * (10 * (traceSize L + 1)) ≤ 1 := (le_div_iff₀ hc).mp h2
  have h4 : 0 ≤ traceSize L * m := mul_nonneg hA0 hm0.le
  exact ⟨m, hm0, by linarith, by linarith, by linarith⟩

/-- **THE NORMALISER OF ONE COARSE LINK NEAR THE UNIT FIELD AT THE ORDER OF ITS SHARPNESS.** There
    are numbers `C`, `b₁`, `a₀` of the group alone such that at every sharpness `a ≥ a₀`, at every
    coarse link and at every fine field whose size less the unit along the 192 paths of the link is
    `D ≤ b₁`, for directions with values in the Lie algebra and of the sizes `Sᵢ` at the link:
    the first derivative is at most `C (a D + 1 + log a) S`; the second is minus `a` times the
    covariance of the two directions over the paths, up to `C (a D + √a (1 + log a)²) S₂ S₁`; the
    third is at most `C a S₃ S₂ S₁`. -/
theorem exists_linkFree_bounds : ∃ C b₁ a₀ : ℝ, 0 ≤ C ∧ 0 < b₁ ∧ 1 ≤ a₀ ∧
    ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a : ℝ), a₀ ≤ a → ∀ (ℓ : Link4D Nc)
      (U : Link4D Nf → carrierRange L), coarseSize (carrierMatField L U - 1) ℓ ≤ b₁ →
    (∀ X : Link4D Nf → 𝓜, (∀ e, X e ∈ 𝔤) →
      |rightDers [X] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
        C * (a * coarseSize (carrierMatField L U - 1) ℓ + (1 + Real.log a)) * coarseSize X ℓ) ∧
    (∀ X₂ X₁ : Link4D Nf → 𝓜, (∀ e, X₂ e ∈ 𝔤) → (∀ e, X₁ e ∈ 𝔤) →
      |rightDers [X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U) +
          a * pathCov Rt X₂ X₁ ℓ| ≤
        C * (a * coarseSize (carrierMatField L U - 1) ℓ + Real.sqrt a * (1 + Real.log a) ^ 2) *
          (coarseSize X₂ ℓ * coarseSize X₁ ℓ)) ∧
    (∀ X₃ X₂ X₁ : Link4D Nf → 𝓜, (∀ e, X₃ e ∈ 𝔤) → (∀ e, X₂ e ∈ 𝔤) → (∀ e, X₁ e ∈ 𝔤) →
      |rightDers [X₃, X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
        C * a * (coarseSize X₃ ℓ * (coarseSize X₂ ℓ * coarseSize X₁ ℓ))) := by
  obtain ⟨b₀, hb₀, hL, hb1, hA⟩ := exists_linkRadius L
  have hA0 := traceSize_nonneg L
  have hK10 := ten_le_awayConst L hb₀ (by linarith)
  obtain ⟨a₀, ha₀, hsharp⟩ := exists_sharp_log (awayConst L b₀) (by linarith)
    (pow_pos hb₀ 2 : 0 < b₀ ^ 2)
  have hC : 0 ≤ linkConst L b₀ := by
    have h1 := varConst_nonneg L
    have h2 : 0 ≤ varConst L * awayConst L b₀ := mul_nonneg h1 (by linarith)
    unfold linkConst
    positivity
  refine ⟨linkConst L b₀, b₀ / (4 * traceSize L + 1), a₀, hC, by positivity, ha₀, ?_⟩
  intro Nc Nf _ a haa ℓ U hU
  have ha : 1 ≤ a := ha₀.trans haa
  have hD0 := coarseSize_nonneg (carrierMatField L U - 1) ℓ
  have hD2 := (le_div_iff₀ (by positivity : 0 < 4 * traceSize L + 1)).mp hU
  have hAD : 0 ≤ traceSize L * coarseSize (carrierMatField L U - 1) ℓ := mul_nonneg hA0 hD0
  have H : LinkSetting L a b₀ ℓ U :=
    ⟨ha, hb₀, hL, hb1, hA, hsharp a haa, by linarith, by linarith⟩
  have hF := contDiff_linkFree (Nf := Nf) (unitaryHom_matrixHom L).cont a Rt ℓ
  have hmem : ∀ (c : ℝ) {X : Link4D Nf → 𝓜}, (∀ e, X e ∈ 𝔤) → ∀ e, (c • X) e ∈ 𝔤 :=
    fun c X hX e ↦ Submodule.smul_mem _ c (hX e)
  have hsize : ∀ {c : ℝ} {X : Link4D Nf → 𝓜}, 0 < c → c * coarseSize X ℓ ≤ 1 →
      coarseSize (c • X) ℓ ≤ 1 := fun {c X} hc h ↦ by
    rw [coarseSize_smul, abs_of_pos hc]
    exact h
  have hl := (one_add_log_le ha).1
  have g1 : 0 ≤ linkConst L b₀ * (a * coarseSize (carrierMatField L U - 1) ℓ +
      (1 + Real.log a)) := by positivity
  have g2 : 0 ≤ linkConst L b₀ * (a * coarseSize (carrierMatField L U - 1) ℓ +
      Real.sqrt a * (1 + Real.log a) ^ 2) := by positivity
  have g3 : 0 ≤ linkConst L b₀ * a := by positivity
  refine ⟨fun X hX ↦ ?_, fun X₂ X₁ hX₂ hX₁ ↦ ?_, fun X₃ X₂ X₁ hX₃ hX₂ hX₁ ↦ ?_⟩
  · refine abs_le_mul_of_scaled (coarseSize_nonneg _ _) g1 fun c hc h ↦ ?_
    have e := rightDers_smul_list hF [(c, X)] (carrierMatField L U)
    change rightDers [c • X] _ _ = c * 1 * rightDers [X] _ _ at e
    rw [mul_one] at e
    rw [← e]
    exact linkFree_first_le L H (hmem c hX) (hsize hc h)
  · have k : ∀ c₁ : ℝ, 0 < c₁ → c₁ * coarseSize X₁ ℓ ≤ 1 →
        |c₁ * (rightDers [X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U) +
          a * pathCov Rt X₂ X₁ ℓ)| ≤ linkConst L b₀ *
        (a * coarseSize (carrierMatField L U - 1) ℓ + Real.sqrt a * (1 + Real.log a) ^ 2) *
          coarseSize X₂ ℓ := fun c₁ hc₁ h₁ ↦ by
      refine abs_le_mul_of_scaled (coarseSize_nonneg _ _) g2 fun c₂ hc₂ h₂ ↦ ?_
      have e := rightDers_smul_list hF [(c₂, X₂), (c₁, X₁)] (carrierMatField L U)
      change rightDers [c₂ • X₂, c₁ • X₁] _ _ = c₂ * (c₁ * 1) * rightDers [X₂, X₁] _ _ at e
      rw [mul_one] at e
      have e' : c₂ * (c₁ * (rightDers [X₂, X₁] (linkFree a Rt (matrixHom L) ℓ)
          (carrierMatField L U) + a * pathCov Rt X₂ X₁ ℓ)) =
          rightDers [c₂ • X₂, c₁ • X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U) +
            a * pathCov Rt (c₂ • X₂) (c₁ • X₁) ℓ := by
        rw [e, pathCov_smul]
        ring
      rw [e']
      exact linkFree_second_le L H (hmem c₂ hX₂) (hmem c₁ hX₁) (hsize hc₂ h₂) (hsize hc₁ h₁)
    refine (abs_le_mul_of_scaled (coarseSize_nonneg X₁ ℓ)
      (mul_nonneg g2 (coarseSize_nonneg _ _)) k).trans (le_of_eq (mul_assoc _ _ _))
  · have k : ∀ c₁ : ℝ, 0 < c₁ → c₁ * coarseSize X₁ ℓ ≤ 1 → ∀ c₂ : ℝ, 0 < c₂ →
        c₂ * coarseSize X₂ ℓ ≤ 1 →
        |c₂ * (c₁ * rightDers [X₃, X₂, X₁] (linkFree a Rt (matrixHom L) ℓ)
          (carrierMatField L U))| ≤ linkConst L b₀ * a * coarseSize X₃ ℓ :=
      fun c₁ hc₁ h₁ c₂ hc₂ h₂ ↦ by
        refine abs_le_mul_of_scaled (coarseSize_nonneg _ _) g3 fun c₃ hc₃ h₃ ↦ ?_
        have e := rightDers_smul_list hF [(c₃, X₃), (c₂, X₂), (c₁, X₁)] (carrierMatField L U)
        change rightDers [c₃ • X₃, c₂ • X₂, c₁ • X₁] _ _ =
          c₃ * (c₂ * (c₁ * 1)) * rightDers [X₃, X₂, X₁] _ _ at e
        have e' : c₃ * (c₂ * (c₁ * rightDers [X₃, X₂, X₁] (linkFree a Rt (matrixHom L) ℓ)
            (carrierMatField L U))) = rightDers [c₃ • X₃, c₂ • X₂, c₁ • X₁]
              (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U) := by
          rw [e]
          ring
        rw [e']
        exact linkFree_third_le L H (hmem c₃ hX₃) (hmem c₂ hX₂) (hmem c₁ hX₁) (hsize hc₃ h₃)
          (hsize hc₂ h₂) (hsize hc₁ h₁)
    have k2 : ∀ c₁ : ℝ, 0 < c₁ → c₁ * coarseSize X₁ ℓ ≤ 1 →
        |c₁ * rightDers [X₃, X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
          linkConst L b₀ * a * coarseSize X₃ ℓ * coarseSize X₂ ℓ := fun c₁ hc₁ h₁ ↦
      abs_le_mul_of_scaled (coarseSize_nonneg _ _) (mul_nonneg g3 (coarseSize_nonneg _ _))
        (k c₁ hc₁ h₁)
    refine (abs_le_mul_of_scaled (coarseSize_nonneg X₁ ℓ) (mul_nonneg
      (mul_nonneg g3 (coarseSize_nonneg _ _)) (coarseSize_nonneg _ _)) k2).trans (le_of_eq ?_)
    ring

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

theorem rightDers_kernelLog (a : ℝ) (ℓ : Link4D Nc)
    (l : List ((Link4D Nc → 𝓜) × (Link4D Nf → 𝓜))) (z : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜)) :
    rightDers l (kernelLog a Rt (matrixHom L) ℓ) z =
      rightDers (l.map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ) (joinCLM z) +
        rightDers (l.map Prod.snd) (linkFree a Rt (matrixHom L) ℓ) z.2 := by
  have h1 := contDiff_linkExponent_join (Nc := Nc) (Nf := Nf) a Rt ℓ
  have hF := contDiff_linkFree (Nf := Nf) (unitaryHom_matrixHom L).cont a Rt ℓ
  have h2 : ContDiff ℝ ∞ fun z : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜) ↦
      linkFree a Rt (matrixHom L) ℓ z.2 := hF.comp contDiff_snd
  have e1 := congrFun (rightDers_add_fun h1 h2 l) z
  have e2 := congrFun (rightDers_comp_hom (contDiff_linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ)
    (joinCLM (I := Link4D Nc) (J := Link4D Nf) (M := 𝓜)) joinCLM_mul l) z
  have e3 := congrFun (rightDers_comp_hom hF
    (ContinuousLinearMap.snd ℝ (Link4D Nc → 𝓜) (Link4D Nf → 𝓜)) (fun _ _ ↦ rfl) l) z
  exact e1.trans (congrArg₂ (· + ·) e2 e3)

end Kernel

section KernelBounds

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem joinCLM_carrier_pair (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L) :
    (joinCLM (carrierMatField L V, carrierMatField L U) : Link4D Nc ⊕ Link4D Nf → 𝓜) =
      fun k ↦ (Sum.elim V U k).1.1 := by
  funext k
  cases k <;> rfl

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem kernelSize_point (ℓ : Link4D Nc) (V : Link4D Nc → carrierRange L)
    (U : Link4D Nf → carrierRange L) :
    kernelSize ℓ ((carrierMatField L V, carrierMatField L U) - 1) =
      coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ℓ).1.1 - 1) := by
  unfold kernelSize
  rw [ringNorm_eq_frobNorm]
  rfl

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem kernelSize_nonneg {M : Type*} [NormedRing M] [StarRing M] (ℓ : Link4D Nc)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) : 0 ≤ kernelSize ℓ z :=
  add_nonneg (coarseSize_nonneg _ _) (norm_nonneg _)

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem coarseSize_le_kernelSize {M : Type*} [NormedRing M] [StarRing M] (ℓ : Link4D Nc)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) : coarseSize z.2 ℓ ≤ kernelSize ℓ z :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The derivatives of the exponent of a coarse link at a pair of configurations. -/
theorem abs_rightDers_pairExponent_le {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (l : List ((Link4D Nc → 𝓜) × (Link4D Nf → 𝓜))) (V : Link4D Nc → carrierRange L)
    (U : Link4D Nf → carrierRange L) :
    |rightDers (l.map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ)
        (joinCLM (carrierMatField L V, carrierMatField L U))| ≤
      traceSize L * (a * (l.map (kernelSize ℓ)).prod) := by
  rw [joinCLM_carrier_pair]
  refine (abs_rightDers_linkExponent_le_size a Rt _ _ ℓ _
    (contractiveField_carrier L _)).trans (le_of_eq ?_)
  rw [abs_of_nonneg ha, List.map_map]
  rfl

theorem abs_rightDers_pairExponent_sub_one_le {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (l : List ((Link4D Nc → 𝓜) × (Link4D Nf → 𝓜))) (V : Link4D Nc → carrierRange L)
    (U : Link4D Nf → carrierRange L) :
    |rightDers (l.map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ)
          (joinCLM (carrierMatField L V, carrierMatField L U)) -
        rightDers (l.map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ) 1| ≤
      traceSize L * (a * ((coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ℓ).1.1 - 1)) *
        (l.map (kernelSize ℓ)).prod)) := by
  have h0 : ContractiveField (joinCLM (carrierMatField L V, carrierMatField L U) :
      Link4D Nc ⊕ Link4D Nf → 𝓜) := by
    rw [joinCLM_carrier_pair]
    exact contractiveField_carrier L _
  have h1 : (joinCLM (carrierMatField L V, carrierMatField L U) - 1 :
      Link4D Nc ⊕ Link4D Nf → 𝓜) =
        joinCLM ((carrierMatField L V, carrierMatField L U) - 1) := by
    rw [map_sub, joinCLM_one]
  rw [← kernelSize_point]
  refine (abs_rightDers_linkExponent_sub_one_le a Rt _ _ ℓ _ h0).trans (le_of_eq ?_)
  rw [abs_of_nonneg ha, List.map_map, h1]
  rfl

/-- **THE KERNEL OF ONE COARSE LINK NEAR THE UNIT FIELD AT THE ORDER OF ITS SHARPNESS.** There are
    numbers `C`, `b₁`, `a₀` of the group alone such that at every sharpness `a ≥ a₀`, at every
    coarse link `ℓ`, at every coarse field `V` and at every fine field `U` whose size less the unit
    along the 192 paths of the link is `D ≤ b₁`, with `d` the distance of `V ℓ` to the unit, for
    directions `(Zᵢ, Xᵢ)` with values in the Lie algebra and of the sizes `Sᵢ` at the link: the
    first derivative of the logarithm of the kernel is at most `C (a (D + d) + 1 + log a) S`; the
    second is `- a` times the inner product of the two differences of the coarse direction at the
    link to the stapled average of the fine one, up to
    `C (a (D + d) + √a (1 + log a)²) S₂ S₁`; the third is at most `C a S₃ S₂ S₁`. -/
theorem exists_kernelLog_bounds : ∃ C b₁ a₀ : ℝ, 0 ≤ C ∧ 0 < b₁ ∧ 1 ≤ a₀ ∧
    ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a : ℝ), a₀ ≤ a →
      ∀ (ℓ : Link4D Nc) (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L),
      coarseSize (carrierMatField L U - 1) ℓ ≤ b₁ →
    (∀ z : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜), (∀ e, z.1 e ∈ 𝔤) → (∀ e, z.2 e ∈ 𝔤) →
      |rightDers [z] (kernelLog a Rt (matrixHom L) ℓ)
          (carrierMatField L V, carrierMatField L U)| ≤
        C * (a * (coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ℓ).1.1 - 1)) +
          (1 + Real.log a)) * kernelSize ℓ z) ∧
    (∀ z₂ z₁ : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜), (∀ e, z₂.1 e ∈ 𝔤) → (∀ e, z₂.2 e ∈ 𝔤) →
      (∀ e, z₁.1 e ∈ 𝔤) → (∀ e, z₁.2 e ∈ 𝔤) →
      |rightDers [z₂, z₁] (kernelLog a Rt (matrixHom L) ℓ)
            (carrierMatField L V, carrierMatField L U) +
          a * frobInner (z₂.1 ℓ - linStapledAvg z₂.2 ℓ) (z₁.1 ℓ - linStapledAvg z₁.2 ℓ)| ≤
        C * (a * (coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ℓ).1.1 - 1)) +
          Real.sqrt a * (1 + Real.log a) ^ 2) * (kernelSize ℓ z₂ * kernelSize ℓ z₁)) ∧
    (∀ z₃ z₂ z₁ : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜), (∀ e, z₃.2 e ∈ 𝔤) → (∀ e, z₂.2 e ∈ 𝔤) →
      (∀ e, z₁.2 e ∈ 𝔤) →
      |rightDers [z₃, z₂, z₁] (kernelLog a Rt (matrixHom L) ℓ)
          (carrierMatField L V, carrierMatField L U)| ≤
        C * a * (kernelSize ℓ z₃ * (kernelSize ℓ z₂ * kernelSize ℓ z₁))) := by
  obtain ⟨C, b₁, a₀, hC, hb₁, ha₀, hB⟩ := exists_linkFree_bounds L
  have hA0 := traceSize_nonneg L
  refine ⟨traceSize L + C, b₁, a₀, add_nonneg hA0 hC, hb₁, ha₀, ?_⟩
  intro Nc Nf _ _ a haa ℓ V U hU
  have ha : 1 ≤ a := ha₀.trans haa
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  obtain ⟨t1, t2, t3⟩ := hB Nc Nf a haa ℓ U hU
  have hl := (one_add_log_le ha).1
  have hD0 := coarseSize_nonneg (carrierMatField L U - 1) ℓ
  have hd0 := frobNorm_nonneg ((V ℓ).1.1 - 1)
  have hsr : 0 ≤ Real.sqrt a * (1 + Real.log a) ^ 2 := by positivity
  refine ⟨fun z hz1 hz2 ↦ ?_, fun z₂ z₁ h21 h22 h11 h12 ↦ ?_, fun z₃ z₂ z₁ h3 h2 h1 ↦ ?_⟩
  · have k1 := abs_rightDers_pairExponent_sub_one_le L ha0 ℓ [z] V U
    have k0 : rightDers ([z].map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ) 1 = 0 :=
      rightDer_linkExponent_one (φ := Rt) reTrace_of_skew (star_join L hz1 hz2) a Sum.inr
        (Sum.inl ℓ) ℓ
    rw [k0, sub_zero, List.map_cons (f := kernelSize ℓ), List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at k1
    have k2 : |rightDers ([z].map Prod.snd) (linkFree a Rt (matrixHom L) ℓ)
        (carrierMatField L U)| ≤ _ := t1 z.2 hz2
    have hS := kernelSize_nonneg ℓ z
    have hS' := coarseSize_le_kernelSize ℓ z
    have hS0 := coarseSize_nonneg z.2 ℓ
    rw [rightDers_kernelLog]
    refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
    generalize coarseSize (carrierMatField L U - 1) ℓ = D at *
    generalize frobNorm ((V ℓ).1.1 - 1) = d at *
    generalize 1 + Real.log a = lam at *
    have m1 : C * (a * D + lam) * coarseSize z.2 ℓ ≤ C * (a * (D + d) + lam) * kernelSize ℓ z := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC) hS' hS0 (by positivity)
      have := mul_nonneg ha0 hd0
      linarith
    have m2 : traceSize L * (a * ((D + d) * kernelSize ℓ z)) ≤
        traceSize L * (a * (D + d) + lam) * kernelSize ℓ z := by
      have := mul_nonneg (mul_nonneg hA0 (zero_le_one.trans hl)) hS
      linarith
    linarith
  · have k1 := abs_rightDers_pairExponent_sub_one_le L ha0 ℓ [z₂, z₁] V U
    have k0 : rightDers ([z₂, z₁].map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ) 1 =
        a * Rt ((z₂.1 ℓ - linStapledAvg z₂.2 ℓ) * (z₁.1 ℓ - linStapledAvg z₁.2 ℓ)) +
          a * pathCov Rt z₂.2 z₁.2 ℓ :=
      rightDers_two_linkExponent_one (φ := Rt) reTrace_mul_swap (star_join L h21 h22)
        (star_join L h11 h12) a Sum.inr (Sum.inl ℓ) ℓ
    have hs : star (z₂.1 ℓ - linStapledAvg z₂.2 ℓ) = -(z₂.1 ℓ - linStapledAvg z₂.2 ℓ) :=
      (Submodule.sub_mem _ (h21 ℓ) (linStapledAvg_mem _ h22 ℓ)).1
    rw [reTrace_mul_of_skew hs] at k0
    rw [k0, List.map_cons (f := kernelSize ℓ), List.map_cons (f := kernelSize ℓ), List.map_nil,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at k1
    have k2 : |rightDers ([z₂, z₁].map Prod.snd) (linkFree a Rt (matrixHom L) ℓ)
        (carrierMatField L U) + a * pathCov Rt z₂.2 z₁.2 ℓ| ≤ _ := t2 z₂.2 z₁.2 h22 h12
    have hS₁ := kernelSize_nonneg ℓ z₁
    have hS₂ := kernelSize_nonneg ℓ z₂
    have hS := mul_le_mul (coarseSize_le_kernelSize ℓ z₂) (coarseSize_le_kernelSize ℓ z₁)
      (coarseSize_nonneg z₁.2 ℓ) hS₂
    have hS0 := mul_nonneg (coarseSize_nonneg z₂.2 ℓ) (coarseSize_nonneg z₁.2 ℓ)
    have hP := mul_nonneg hS₂ hS₁
    rw [rightDers_kernelLog]
    have k3 := (abs_add_le _ _).trans (add_le_add k1 k2)
    refine le_trans (le_of_eq (congrArg _ ?_)) (k3.trans ?_)
    · ring
    generalize coarseSize (carrierMatField L U - 1) ℓ = D at *
    generalize frobNorm ((V ℓ).1.1 - 1) = d at *
    generalize Real.sqrt a * (1 + Real.log a) ^ 2 = lam at *
    have m1 : C * (a * D + lam) * (coarseSize z₂.2 ℓ * coarseSize z₁.2 ℓ) ≤
        C * (a * (D + d) + lam) * (kernelSize ℓ z₂ * kernelSize ℓ z₁) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC) hS hS0 (by positivity)
      have := mul_nonneg ha0 hd0
      linarith
    have m2 : traceSize L * (a * ((D + d) * (kernelSize ℓ z₂ * kernelSize ℓ z₁))) ≤
        traceSize L * (a * (D + d) + lam) * (kernelSize ℓ z₂ * kernelSize ℓ z₁) := by
      have := mul_nonneg (mul_nonneg hA0 hsr) hP
      linarith
    linarith
  · have k1 := abs_rightDers_pairExponent_le L ha0 ℓ [z₃, z₂, z₁] V U
    rw [List.map_cons (f := kernelSize ℓ), List.map_cons (f := kernelSize ℓ),
      List.map_cons (f := kernelSize ℓ), List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one] at k1
    have k2 : |rightDers ([z₃, z₂, z₁].map Prod.snd) (linkFree a Rt (matrixHom L) ℓ)
        (carrierMatField L U)| ≤ _ := t3 z₃.2 z₂.2 z₁.2 h3 h2 h1
    have hS₁ := kernelSize_nonneg ℓ z₁
    have hS₂ := kernelSize_nonneg ℓ z₂
    have hS₃ := kernelSize_nonneg ℓ z₃
    have hS := mul_le_mul (coarseSize_le_kernelSize ℓ z₃)
      (mul_le_mul (coarseSize_le_kernelSize ℓ z₂) (coarseSize_le_kernelSize ℓ z₁)
        (coarseSize_nonneg z₁.2 ℓ) hS₂)
      (mul_nonneg (coarseSize_nonneg z₂.2 ℓ) (coarseSize_nonneg z₁.2 ℓ)) hS₃
    rw [rightDers_kernelLog]
    refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
    have m1 := mul_le_mul_of_nonneg_left hS (mul_nonneg hC ha0)
    linarith

end KernelBounds

end

end Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
