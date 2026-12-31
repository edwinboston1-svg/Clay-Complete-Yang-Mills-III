/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
import Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
import Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
import Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D

/-!
# One-step laws of the reflected and the mixed block averages in weighted norms

Namespace
`Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D`.

## What it binds

`stapAvg`, `stapMapLin`, `stapCoeff`, `IsPull`, `ClosedNull`, `linkPair`, `curlPair`,
`latticeGrad4D`, `linPlaqCurl`: the linear stapled average of real link fields, its pull, currents
that vanish on the fields without curl, the pairings, gradients and curls; `wNormSq`, `wLongSq`
(root 2628) and `wCurlSq` (root 2644): the squared norm, the longitudinal differences and the curl
form under a weight of the sites; `ShortAverage` (root 2786); `stapledMean` (root 2792),
`flipMean`, `symMean`, `mixMean`, `flipField` (root 2799): the averages of matrix fields.

## What it proves

1. THE REFLECTIONS OF THE REAL LINK FIELDS (`linFlip`). A set of axes reflects the sites, the links
   and the plaquettes about the planes of the sites; curls, gradients, the pairing, the shifts and
   the longitudinal differences turn with it, a current that vanishes on the fields without curl
   goes to one of the same kind (`closedNull_linFlip`), and the weighted functionals change by a
   factor of the weight at neighbouring sites.
2. `NearWeights`: a weight of the coarse sites and one of the fine sites within the factor `Λ` of
   each other at distance at most three from the corner of a block; such a pair keeps the property
   under a reflection of both.
3. THE LAWS OF ONE BLOCK AVERAGE (`StepLaws S p`), for a linear map `S` of the real link fields and
   a power `p` of the factor `Λ`:

       S (grad g) = grad (g at the corners);   S turns with the shifts of the coarse lattice;
       |S A - (the two links at the corner)|² ≤ 256 Λ^p |curl A|²;
       |S A + grad χ|² ≤ (17/36) Λ^p |A|²  for one function χ of the coarse sites, |χ| ≤ 4 sup |A|;
       the pull of a current h with zero pairing on the fields without curl:
         |pull h|² + 4 |its longitudinal differences|² ≤ (Λ^p / 4) (the same of h);
       rows of the coefficients at most 10, columns at most 80, range at most three;

   in every pair of near weights with the factor `Λ`.
4. THE STAPLED AVERAGE HAS THE LAWS with the power three (`stepLaws_stapLin`), a REFLECTED average
   has them when the average has them, with four more powers (`StepLaws.flip`), and A CONVEX
   COMBINATION of averages with the laws has them (`StepLaws.sum`). So THE MEAN OVER THE SIXTEEN
   REFLECTIONS AND EVERY AVERAGE BETWEEN IT AND THE STAPLED ONE HAVE THE LAWS WITH THE POWER SEVEN,
   the same numbers at every share (`stepLaws_symLin`, `stepLaws_mixLin`), and such averages are
   short in the sense of root 2786 (`shortAverage_of_stepLaws`).
5. THE AVERAGES OF MATRIX FIELDS AT THE UNIT FIELD (`LinearPart`): along skew directions the
   derivative of `mixMean a t` at the unit field is `a` times `mixLin t` (`linearPart_mixMean`);
   the averages move with the share at the rate of the difference of the two ends
   (`hasDerivAt_mixMean`), and at a field within `r` of the unit at every link this rate is at most
   `20 a r ‖1‖` (`norm_stapledMean_sub_symMean_le`).

## The proof

The reflections are changes of the summation variables. For the stapled average the law `contract`
is the reading of a field centred at the mean of a cell (root 2660), the law `near` the difference
to the two links at the corner (root 2670), the law `pull` the exact law of the pull in weighted
norms (root 2628), the laws `row`, `col` and `range` those of root 2786. A reflected average is the
average between two reflections, at weights reflected with it; the corner of the reflected block is
a neighbour of the corner of the block, which is what the four powers pay. A convex combination:
convexity of the square, the functions of the gradients combined with the same shares.
The derivative at the unit field: the sum of the first orders of the 192 stapled paths, reflected
and combined.

## The row

Roots 2628, 2660, 2670 and 2786 have these estimates for the stapled average, and roots 2771 to 2775
build the chain of block steps on them; here they are laws of one average, and the averages that
keep the symmetries of the lattice have them.

## The constants at the values the hypotheses force

`17/36` is below one, `Λ^p / 4` is a quarter at weights equal to one. The factor `Λ^7` is read with
weights `exp (γ 2^(-i) distance)` of the level `i` of a chain, whose factors multiply to a number
free of the depth.

## The controls

At weights equal to one the factor is `1`. At the share `0` the average is the mean over the
reflections, at the share `1` the stapled one (`mixLin_zero`, `mixLin_one`). The forged claim states
the contraction without the function `χ`: the gradient of a function that is one at one corner and
zero elsewhere has the squared norm `8`, and its average is a coarse gradient of the squared norm
`8`.

## The field it works towards

The lifts of a coarse field through a chain of block steps with the averages between the two ends,
their sizes and their decay at a rate free of the depth and of the share, for the class of the
levels at every share; from it the second invariant `margAniso` (root 2782) of the quadratic form of
a level, of the member `form` of `LevelBounds` (root 2727); through `su2_chartModulusOfLevelWeights`
(root 2727) for the chart modulus of the weight of every level (the ingredient (iii-a) of root 845),
for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of root 2769,
the end theorem of SU(2).

## The names it supplies

`shift_eq_add`; `back_eq_sub`; `flipSite_zero`; `flipSite_add`; `flipSite_single`; `backVec`;
`flipSign`; `flipSign_mul_self`; `abs_flipSign`; `flipLink_eq`; `flipSite_backVec`;
`flipLink_flipLink`; `flipSiteEquiv`; `flipLinkEquiv`; `sum_flipLink`; `linFlip`; `linFlip_apply`;
`linFlip_at`; `linFlip_linFlip`; `abs_linFlip`; `linFlip_step`; `flipPlaq`; `flipPlaq_flipPlaq`;
`flipPlaqEquiv`; `linPlaqCurl_linFlip`; `linFlip_latticeGrad`; `linkPair_linFlip`;
`linFlip_shiftField`; `backDiff_linFlip`; `wNormSq_linFlip_le`; `wCurlSq_linFlip_le`;
`wLongSq_linFlip`; `coarseCurlForm_linFlip_eq_zero`; `closedNull_linFlip`; `pullSize`;
`pullSize_linFlip_le`; `siteInfDist_flipSite`; `siteInfDist_sub_backVec_le`;
`siteInfDist_flipLink_le`; `siteInfDist_flipPlaq_le`; `NearWeights`; `nearWeights_one`;
`NearWeights.nonneg`; `siteInfDist_dbl_block_le`; `NearWeights.block`; `NearWeights.coarse`;
`NearWeights.fine`; `NearWeights.flip`; `cornerLin`; `dbl_zero`; `dbl_single`; `dbl_sub`;
`dbl_backVec`; `cornerLin_linFlip`; `avgCoeff`; `avg_eq_sum`; `pullOf`; `linkPair_pullOf`;
`StepLaws`; `wNormSq_nn`; `wCurlSq_nn`; `pullSize_nn`; `StepLaws.mono`; `StepLaws.at_one`;
`flipConj`; `flipConj_apply`; `linFlip_single`; `avgCoeff_flipConj`; `abs_avgCoeff_flipConj`;
`pullOf_flipConj`; `StepLaws.flip`; `linFwdTrans_map_lin`; `cellCentre`; `abs_add_four_le`;
`abs_cellCentre_le`; `reEntry_cellLin`; `stapAvg_add_grad_centre`; `siteInfDist_stepBack_le`;
`siteInfDist_step_le`; `stapled_contract`; `wNormEnd_le`; `stapLin`; `stapLin_apply`;
`avgCoeff_stapLin`; `isPull_pullOf`; `stapled_pull`; `stepLaws_stapLin`;
`torusCoordDist_le_of_eq_add`; `backNum`; `backVec_coord`; `stapCoeff_window`;
`range_flipConj_stapLin`; `sq_sum_le`; `wNormSq_sum_le`; `backLin`; `wLongSq_eq`;
`pullSize_sum_le`; `avgCoeff_sum`; `pullOf_sum`; `StepLaws.sum`; `symLin`; `mixLin`;
`mixLin_zero`; `mixLin_one`; `stepLaws_symLin`; `stepLaws_mixLin`; `shortAverage_of_stepLaws`;
`LinearPart`; `linearPart_stapledMean`; `flipCLM`; `flipCLM_apply`; `flipField_one`;
`flipField_skew`; `LinearPart.flip`; `LinearPart.sum`; `LinearPart.between`; `linearPart_symMean`;
`linearPart_mixMean`; `hasDerivAt_mixMean`; `wordCount_pathWord_le`; `norm_stapledMean_sub_le`;
`norm_symMean_sub_le`; `norm_stapledMean_sub_symMean_le`.

## The domain of the statements

Every box `Nc` and the box with twice its sides; the matrix fields of section 9 with values in a
normed algebra with an involution of norm one.
-/

set_option autoImplicit false

namespace Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.LatticeGroup4D (backSite shiftSite4D_backSite)
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D (dblSite4D_add_even)
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (dblSite4D_shift_shift)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg stapAvg_latticeGrad)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
  (stepEquiv centredReading centredReading_eq centreTransport)
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D (stapledReading)
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
  (centredReadR centredReading_re)
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D (cellLin pathAvg)
open Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D (cellLin_sub_eq)
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
  (linStapledAvg_map_lin)
open Aperanton.WeightedContractionOfTheCentredReading4D (sum_weight_centredReadR_sq_le)
open Aperanton.WeightedContractionOfTheStapledAverage4D (sum_block_links_eq_blockLinkSq)
open Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D
  (blockLinkSq sum_weight_blockLinkSq_eq)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
  (backDiff backDiff_apply)
open Aperanton.ExactLawOfThePullInWeightedNorms4D
  (wNormSq wLongSq wFlux wNormEnd wNormEnd_eq wNormSq_one wNormSq_pull_eq wLongSq_pull_eq)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D (wCurlSq wCurlSq_one)
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D (wNormSq_eq_sum_links)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
  (wNormSq_le_of_weight_le wCurlSq_le_of_weight_le)
open Aperanton.SixteenOffsetAverageInWeightedNorms4D (sum_weight_stapAvg_sub_corner_sq_le)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair ClosedNull IsPull stapMapLin)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum)
open Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
  (shiftField stapAvg_shiftField)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (stapCoeff linStapledAvg_eq_sum_coeff sum_abs_stapCoeff_row_le sum_abs_stapCoeff_col_le
    stapCoeff_eq_zero siteInfDist_dbl_dbl_le siteInfDist_dbl_le_of_stapCoeff_ne_zero ShortAverage)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (fieldWordVal wordCount ContractiveField exists_hasFDerivAt_word)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (stepWord fwdWord pathWord wordCount_append wordCount_starWord fixedSize_pathWord pathTerms
    card_pathTerms)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (norm_fieldWordVal_sub_one_le varWord_pathWord wordSum_pathWord unitSum_wordDers
    fieldWordVal_one_of_var linStapledAvg_eq_pathTerms)
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
  (stapledMean betweenAverages)
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
  (flipSite flipSite_flipSite flipSite_sub flipSite_shift flipLink dblSite4D_flipSite flipField
    flipMean symMean mixMean)

noncomputable section

open scoped BigOperators

/-! ## Section 1. The reflections of the sites, the links, the plaquettes and the real fields -/

section Flip

variable {N : Fin 4 → ℕ}

theorem shift_eq_add (x : Site4D N) (μ : Fin 4) : shiftSite4D x μ = x + Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h
    rw [Pi.add_apply, Pi.single_eq_same]
    exact Function.update_self _ _ _
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    exact Function.update_of_ne h _ _

theorem back_eq_sub (x : Site4D N) (μ : Fin 4) : backSite x μ = x - Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact Function.update_self _ _ _
  · rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]
    exact Function.update_of_ne h _ _

theorem flipSite_zero (f : Fin 4 → Bool) : flipSite f (0 : Site4D N) = 0 := by
  have h := flipSite_sub f (0 : Site4D N) 0
  rwa [sub_self, sub_self] at h

theorem flipSite_add (f : Fin 4 → Bool) (x y : Site4D N) :
    flipSite f (x + y) = flipSite f x + flipSite f y := by
  have h := flipSite_sub f (x + y) y
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

/-- The step along an axis under a reflection. -/
theorem flipSite_single (f : Fin 4 → Bool) (μ : Fin 4) :
    flipSite f (Pi.single μ 1 : Site4D N) = bif f μ then -Pi.single μ 1 else Pi.single μ 1 := by
  have h := flipSite_shift f (0 : Site4D N) μ
  rw [flipSite_zero, back_eq_sub, zero_sub, shift_eq_add, zero_add] at h
  exact h

/-- The step along an axis that the reflection turns round, and zero along the other axes. -/
def backVec (f : Fin 4 → Bool) (μ : Fin 4) : Site4D N := bif f μ then Pi.single μ 1 else 0

/-- The sign of a component under a reflection. -/
def flipSign (f : Fin 4 → Bool) (μ : Fin 4) : ℝ := bif f μ then -1 else 1

theorem flipSign_mul_self (f : Fin 4 → Bool) (μ : Fin 4) : flipSign f μ * flipSign f μ = 1 := by
  unfold flipSign
  cases f μ
  · exact mul_one 1
  · change (-1 : ℝ) * -1 = 1
    norm_num

theorem abs_flipSign (f : Fin 4 → Bool) (μ : Fin 4) : |flipSign f μ| = 1 := by
  unfold flipSign
  cases f μ
  · exact abs_one
  · change |(-1 : ℝ)| = 1
    rw [abs_neg, abs_one]

theorem flipLink_eq (f : Fin 4 → Bool) (ℓ : Link4D N) :
    flipLink f ℓ = (flipSite f ℓ.1 - backVec f ℓ.2, ℓ.2) := by
  unfold flipLink backVec
  cases f ℓ.2
  · simp only [Bool.cond_false, sub_zero]
  · simp only [Bool.cond_true, back_eq_sub]

theorem flipSite_backVec (f : Fin 4 → Bool) (μ : Fin 4) :
    flipSite f (backVec f μ : Site4D N) = -backVec f μ := by
  have h := flipSite_single (N := N) f μ
  unfold backVec
  cases hf : f μ
  · simp only [Bool.cond_false, flipSite_zero, neg_zero]
  · rw [hf] at h
    exact h

theorem flipLink_flipLink (f : Fin 4 → Bool) (ℓ : Link4D N) : flipLink f (flipLink f ℓ) = ℓ := by
  have h1 : flipLink f (flipLink f ℓ) =
      (flipSite f (flipSite f ℓ.1 - backVec f ℓ.2) - backVec f ℓ.2, ℓ.2) := by
    rw [flipLink_eq f ℓ, flipLink_eq]
  rw [h1, flipSite_sub, flipSite_flipSite, flipSite_backVec, sub_neg_eq_add,
    add_sub_cancel_right]

/-- The reflection of the sites as a permutation. -/
def flipSiteEquiv (f : Fin 4 → Bool) : Site4D N ≃ Site4D N :=
  Function.Involutive.toPerm (flipSite f) (flipSite_flipSite f)

/-- The reflection of the links as a permutation. -/
def flipLinkEquiv (f : Fin 4 → Bool) : Link4D N ≃ Link4D N :=
  Function.Involutive.toPerm (flipLink f) (flipLink_flipLink f)

theorem sum_flipLink [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool) (F : Link4D N → ℝ) :
    ∑ ℓ, F (flipLink f ℓ) = ∑ ℓ, F ℓ := Equiv.sum_comp (flipLinkEquiv f) F

/-- **THE REFLECTION OF A REAL LINK FIELD**: the component along an axis that is turned round
    changes its sign. -/
def linFlip (f : Fin 4 → Bool) : (Link4D N → ℝ) →ₗ[ℝ] (Link4D N → ℝ) where
  toFun A ℓ := flipSign f ℓ.2 * A (flipLink f ℓ)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' c A := by
    funext ℓ
    change flipSign f ℓ.2 * (c * A (flipLink f ℓ)) = c * (flipSign f ℓ.2 * A (flipLink f ℓ))
    ring

theorem linFlip_apply (f : Fin 4 → Bool) (A : Link4D N → ℝ) (ℓ : Link4D N) :
    linFlip f A ℓ = flipSign f ℓ.2 * A (flipLink f ℓ) := rfl

theorem linFlip_at (f : Fin 4 → Bool) (A : Link4D N → ℝ) (x : Site4D N) (μ : Fin 4) :
    linFlip f A (x, μ) = flipSign f μ * A (flipSite f x - backVec f μ, μ) := by
  rw [linFlip_apply, flipLink_eq]

theorem linFlip_linFlip (f : Fin 4 → Bool) (A : Link4D N → ℝ) :
    linFlip f (linFlip f A) = A := by
  funext ℓ
  change flipSign f ℓ.2 * (flipSign f ℓ.2 * A (flipLink f (flipLink f ℓ))) = A ℓ
  rw [flipLink_flipLink, ← mul_assoc, flipSign_mul_self, one_mul]

theorem abs_linFlip (f : Fin 4 → Bool) (A : Link4D N → ℝ) (ℓ : Link4D N) :
    |linFlip f A ℓ| = |A (flipLink f ℓ)| := by
  rw [linFlip_apply, abs_mul, abs_flipSign, one_mul]

/-- The difference of a component across a step along an axis, under a reflection. -/
theorem linFlip_step (f : Fin 4 → Bool) (A : Link4D N → ℝ) (x : Site4D N) (p q : Fin 4) :
    linFlip f A (shiftSite4D x p, q) - linFlip f A (x, q) = flipSign f p * flipSign f q *
      (A (shiftSite4D (flipSite f x - backVec f p - backVec f q) p, q) -
        A (flipSite f x - backVec f p - backVec f q, q)) := by
  have hs := flipSite_single (N := N) f p
  rw [linFlip_at, linFlip_at, shift_eq_add x p, shift_eq_add _ p, flipSite_add]
  cases h : f p with
  | false =>
    have hb : (backVec f p : Site4D N) = 0 := by
      unfold backVec
      rw [h]
      rfl
    have hg : flipSign f p = 1 := by
      unfold flipSign
      rw [h]
      rfl
    rw [h] at hs
    change flipSite f (Pi.single p 1 : Site4D N) = Pi.single p 1 at hs
    rw [hs, hb, hg, sub_zero, add_sub_right_comm]
    ring
  | true =>
    have hb : (backVec f p : Site4D N) = Pi.single p 1 := by
      unfold backVec
      rw [h]
      rfl
    have hg : flipSign f p = -1 := by
      unfold flipSign
      rw [h]
      rfl
    rw [h] at hs
    change flipSite f (Pi.single p 1 : Site4D N) = -Pi.single p 1 at hs
    have e3 : flipSite f x - Pi.single p 1 - backVec f q + Pi.single p 1 =
        flipSite f x - backVec f q := by abel
    rw [hs, hb, hg, ← sub_eq_add_neg, e3]
    ring

/-- The plaquette that the reflection carries to `P`. -/
def flipPlaq (f : Fin 4 → Bool) (P : Plaquette4D N) : Plaquette4D N :=
  (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2, P.2)

theorem flipPlaq_flipPlaq (f : Fin 4 → Bool) (P : Plaquette4D N) :
    flipPlaq f (flipPlaq f P) = P := by
  refine Prod.ext ?_ rfl
  change flipSite f (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2) -
    backVec f P.2.1.1 - backVec f P.2.1.2 = P.1
  rw [flipSite_sub, flipSite_sub, flipSite_flipSite, flipSite_backVec, flipSite_backVec]
  abel

/-- The reflection of the plaquettes as a permutation. -/
def flipPlaqEquiv (f : Fin 4 → Bool) : Plaquette4D N ≃ Plaquette4D N :=
  Function.Involutive.toPerm (flipPlaq f) (flipPlaq_flipPlaq f)

/-- **The curl of a reflected field** is the curl of the field at the reflected plaquette, with the
    signs of the two axes. -/
theorem linPlaqCurl_linFlip (f : Fin 4 → Bool) (A : Link4D N → ℝ) (P : Plaquette4D N) :
    linPlaqCurl (linFlip f A) P =
      flipSign f P.2.1.1 * flipSign f P.2.1.2 * linPlaqCurl A (flipPlaq f P) := by
  have h1 := linFlip_step f A P.1 P.2.1.1 P.2.1.2
  have h2 := linFlip_step f A P.1 P.2.1.2 P.2.1.1
  rw [sub_right_comm (flipSite f P.1) (backVec f P.2.1.2) (backVec f P.2.1.1)] at h2
  change linFlip f A (P.1, P.2.1.1) + linFlip f A (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      linFlip f A (shiftSite4D P.1 P.2.1.2, P.2.1.1) - linFlip f A (P.1, P.2.1.2) =
    flipSign f P.2.1.1 * flipSign f P.2.1.2 *
      (A (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2, P.2.1.1) +
        A (shiftSite4D (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2) P.2.1.1, P.2.1.2) -
        A (shiftSite4D (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2) P.2.1.2, P.2.1.1) -
        A (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2, P.2.1.2))
  linear_combination h1 - h2

/-- The reflection of a gradient is the gradient of the reflected function. -/
theorem linFlip_latticeGrad (f : Fin 4 → Bool) (g : Site4D N → ℝ) :
    linFlip f (latticeGrad4D g) = latticeGrad4D fun x ↦ g (flipSite f x) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  rw [linFlip_at]
  change flipSign f μ * (g (shiftSite4D (flipSite f x - backVec f μ) μ) -
    g (flipSite f x - backVec f μ)) = g (flipSite f (shiftSite4D x μ)) - g (flipSite f x)
  rw [flipSite_shift]
  unfold flipSign backVec
  cases f μ
  · simp only [Bool.cond_false, sub_zero, one_mul]
  · simp only [Bool.cond_true, back_eq_sub, shift_eq_add, sub_add_cancel]
    ring

theorem linkPair_linFlip [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool) (A B : Link4D N → ℝ) :
    linkPair (linFlip f A) B = linkPair A (linFlip f B) := by
  rw [linkPair_eq_sum, linkPair_eq_sum, ← sum_flipLink f fun ℓ ↦ linFlip f A ℓ * B ℓ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change flipSign f ℓ.2 * A (flipLink f (flipLink f ℓ)) * B (flipLink f ℓ) =
    A ℓ * (flipSign f ℓ.2 * B (flipLink f ℓ))
  rw [flipLink_flipLink]
  ring

theorem linFlip_shiftField (f : Fin 4 → Bool) (w : Site4D N) (A : Link4D N → ℝ) :
    linFlip f (shiftField w A) = shiftField (flipSite f w) (linFlip f A) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  rw [linFlip_at]
  change flipSign f μ * A (flipSite f x - backVec f μ + w, μ) =
    linFlip f A (x + flipSite f w, μ)
  rw [linFlip_at, flipSite_add, flipSite_flipSite, add_sub_right_comm]

theorem backDiff_linFlip [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool) (g : Link4D N → ℝ)
    (x : Site4D N) (μ : Fin 4) :
    backDiff (linFlip f g) x μ = backDiff g (flipSite f x) μ := by
  have e1 : ∀ y : Site4D N, (stepEquiv μ).symm y = y - Pi.single μ 1 := fun y ↦ back_eq_sub y μ
  rw [backDiff_apply, backDiff_apply, e1, e1, linFlip_at, linFlip_at, flipSite_sub,
    flipSite_single]
  unfold flipSign backVec
  cases f μ
  · simp only [Bool.cond_false, sub_zero, one_mul]
  · simp only [Bool.cond_true, sub_neg_eq_add, add_sub_cancel_right]
    ring

end Flip

/-! ## Section 2. The weighted functionals under the reflections -/

section Norms

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem wNormSq_linFlip_le (f : Fin 4 → Bool) {ω ω₂ : Site4D N → ℝ} {c : ℝ}
    (h : ∀ ℓ : Link4D N, ω (flipLink f ℓ).1 ≤ c * ω₂ ℓ.1) (g : Link4D N → ℝ) :
    wNormSq ω (linFlip f g) ≤ c * wNormSq ω₂ g := by
  have e : ∀ ℓ : Link4D N, linFlip f g (flipLink f ℓ) ^ 2 = g ℓ ^ 2 := fun ℓ ↦ by
    rw [← sq_abs, abs_linFlip, flipLink_flipLink, sq_abs]
  calc wNormSq ω (linFlip f g) = ∑ ℓ : Link4D N, ω ℓ.1 * linFlip f g ℓ ^ 2 :=
        wNormSq_eq_sum_links _ _
    _ = ∑ ℓ : Link4D N, ω (flipLink f ℓ).1 * linFlip f g (flipLink f ℓ) ^ 2 :=
        (sum_flipLink f fun ℓ ↦ ω ℓ.1 * linFlip f g ℓ ^ 2).symm
    _ ≤ ∑ ℓ : Link4D N, c * (ω₂ ℓ.1 * g ℓ ^ 2) := Finset.sum_le_sum fun ℓ _ ↦ by
        rw [e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h ℓ) (sq_nonneg _)
    _ = c * wNormSq ω₂ g := by rw [← Finset.mul_sum, ← wNormSq_eq_sum_links]

theorem wCurlSq_linFlip_le (f : Fin 4 → Bool) {ω ω₂ : Site4D N → ℝ} {c : ℝ}
    (h : ∀ P : Plaquette4D N, ω (flipPlaq f P).1 ≤ c * ω₂ P.1) (u : Link4D N → ℝ) :
    wCurlSq ω (linFlip f u) ≤ c * wCurlSq ω₂ u := by
  have e : ∀ P : Plaquette4D N, linPlaqCurl (linFlip f u) (flipPlaq f P) ^ 2 =
      linPlaqCurl u P ^ 2 := fun P ↦ by
    rw [linPlaqCurl_linFlip, flipPlaq_flipPlaq, ← sq_abs, abs_mul, abs_mul, abs_flipSign,
      abs_flipSign, one_mul, one_mul, sq_abs]
  unfold wCurlSq
  rw [← Equiv.sum_comp (flipPlaqEquiv f), Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  change ω (flipPlaq f P).1 * linPlaqCurl (linFlip f u) (flipPlaq f P) ^ 2 ≤ _
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h P) (sq_nonneg _)

/-- The weighted squared differences are those of the field, with the reflected weight. -/
theorem wLongSq_linFlip (f : Fin 4 → Bool) (ω : Site4D N → ℝ) (g : Link4D N → ℝ) :
    wLongSq ω (linFlip f g) = wLongSq (fun x ↦ ω (flipSite f x)) g := by
  have h := Equiv.sum_comp (flipSiteEquiv f)
    fun x ↦ ω x * ∑ μ : Fin 4, backDiff (linFlip f g) x μ ^ 2
  unfold wLongSq
  rw [← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ω (flipSite f x) * ∑ μ : Fin 4, backDiff (linFlip f g) (flipSite f x) μ ^ 2 = _
  simp only [backDiff_linFlip, flipSite_flipSite]

theorem coarseCurlForm_linFlip_eq_zero (f : Fin 4 → Bool) {Y : Link4D N → ℝ}
    (hY : coarseCurlForm Y = 0) : coarseCurlForm (linFlip f Y) = 0 := by
  have h := wCurlSq_linFlip_le f (ω := fun _ : Site4D N ↦ (1 : ℝ)) (ω₂ := fun _ ↦ 1) (c := 1)
    (fun _ ↦ (mul_one (1 : ℝ)).ge) Y
  rw [wCurlSq_one, wCurlSq_one, hY, mul_zero] at h
  exact le_antisymm h (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A current that annihilates the closed fields does so after a reflection. -/
theorem closedNull_linFlip (f : Fin 4 → Bool) {h : Link4D N → ℝ} (hh : ClosedNull h) :
    ClosedNull (linFlip f h) := fun Y hY ↦ by
  rw [linkPair_linFlip]
  exact hh _ (coarseCurlForm_linFlip_eq_zero f hY)

/-- **THE SIZE OF A CURRENT UNDER THE PULLS**: its weighted squared norm plus four times its
    weighted squared differences along the axes. -/
def pullSize (ω : Site4D N → ℝ) (h : Link4D N → ℝ) : ℝ := wNormSq ω h + 4 * wLongSq ω h

theorem pullSize_linFlip_le (f : Fin 4 → Bool) {ω : Site4D N → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hω : ∀ x, 0 ≤ ω x) (h : ∀ ℓ : Link4D N, ω (flipLink f ℓ).1 ≤ c * ω (flipSite f ℓ.1))
    (g : Link4D N → ℝ) :
    pullSize ω (linFlip f g) ≤ c * pullSize (fun x ↦ ω (flipSite f x)) g := by
  have h1 := wNormSq_linFlip_le f (ω₂ := fun x ↦ ω (flipSite f x)) h g
  have h2 : 0 ≤ wLongSq (fun x ↦ ω (flipSite f x)) g :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hω _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold pullSize
  rw [wLongSq_linFlip]
  nlinarith

end Norms

/-! ## Section 3. Weights of the two lattices of a block step that are near each other -/

section Near

theorem siteInfDist_flipSite {N : Fin 4 → ℕ} (f : Fin 4 → Bool) (x y : Site4D N) :
    siteInfDist (flipSite f x) (flipSite f y) = siteInfDist x y := by
  unfold siteInfDist
  refine Finset.sup_congr rfl fun μ _ ↦ ?_
  change torusCoordDist (N μ) (bif f μ then -x μ else x μ) (bif f μ then -y μ else y μ) =
    torusCoordDist (N μ) (x μ) (y μ)
  cases f μ
  · rfl
  · change min (-x μ - -y μ).val (-y μ - -x μ).val = min (x μ - y μ).val (y μ - x μ).val
    rw [neg_sub_neg, neg_sub_neg, min_comm]

theorem siteInfDist_sub_backVec_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool)
    (x : Site4D N) (μ : Fin 4) : siteInfDist (x - backVec f μ) x ≤ 1 := by
  unfold backVec
  cases f μ
  · rw [Bool.cond_false, sub_zero, siteInfDist_self]
    exact zero_le_one
  · have h := siteInfDist_shiftSite4D_le_one (backSite x μ) μ
    rw [shiftSite4D_backSite, back_eq_sub] at h
    exact h

theorem siteInfDist_flipLink_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool)
    (ℓ : Link4D N) : siteInfDist (flipLink f ℓ).1 (flipSite f ℓ.1) ≤ 1 := by
  rw [flipLink_eq]
  exact siteInfDist_sub_backVec_le f _ _

theorem siteInfDist_flipPlaq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool)
    (P : Plaquette4D N) : siteInfDist (flipPlaq f P).1 (flipSite f P.1) ≤ 2 := by
  have h1 := siteInfDist_sub_backVec_le f (flipSite f P.1 - backVec f P.2.1.1) P.2.1.2
  have h2 := siteInfDist_sub_backVec_le f (flipSite f P.1) P.2.1.1
  have h3 := siteInfDist_triangle (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2)
    (flipSite f P.1 - backVec f P.2.1.1) (flipSite f P.1)
  change siteInfDist (flipSite f P.1 - backVec f P.2.1.1 - backVec f P.2.1.2) (flipSite f P.1) ≤ 2
  omega

variable {Nc Nf : Fin 4 → ℕ}

/-- **WEIGHTS OF THE TWO LATTICES OF A BLOCK STEP THAT ARE NEAR EACH OTHER**: positive functions of
    the coarse and of the fine sites whose values at a coarse site and at every fine site within
    three steps of its corner differ by a factor at most `Λ`. -/
structure NearWeights (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ) : Prop where
  pos : ∀ x, 0 < ω x
  pos' : ∀ y, 0 < ω' y
  one_le : 1 ≤ Λ
  near : ∀ (x : Site4D Nc) (y : Site4D Nf), siteInfDist y (dblSite4D (Nf := Nf) x) ≤ 3 →
    ω x ≤ Λ * ω' y ∧ ω' y ≤ Λ * ω x

/-- The weights equal to one. -/
theorem nearWeights_one : NearWeights (fun _ : Site4D Nc ↦ (1 : ℝ)) (fun _ : Site4D Nf ↦ 1) 1 where
  pos _ := one_pos
  pos' _ := one_pos
  one_le := le_refl 1
  near _ _ _ := ⟨(mul_one (1 : ℝ)).ge, (mul_one (1 : ℝ)).ge⟩

variable {ω : Site4D Nc → ℝ} {ω' : Site4D Nf → ℝ} {Λ : ℝ}

theorem NearWeights.nonneg (h : NearWeights ω ω' Λ) : 0 ≤ Λ := zero_le_one.trans h.one_le

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

theorem siteInfDist_dbl_block_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) (y : Site4D Nf) :
    siteInfDist y (dblSite4D (Nf := Nf) (fineBlock4D hNf y)) ≤ 1 := by
  have h := siteInfDist_le_two_mul_fineBlock4D_add_one hNf y
    (dblSite4D (Nf := Nf) (fineBlock4D hNf y))
  rw [fineBlock4D_dblSite4D hNf, siteInfDist_self] at h
  omega

/-- The weight of a fine site against that of its block. -/
theorem NearWeights.block (h : NearWeights ω ω' Λ) (hNf : ∀ μ, Nf μ = 2 * Nc μ) (y : Site4D Nf) :
    ω (fineBlock4D hNf y) ≤ Λ * ω' y ∧ ω' y ≤ Λ * ω (fineBlock4D hNf y) :=
  h.near _ y ((siteInfDist_dbl_block_le hNf y).trans (by norm_num))

/-- The weights of two coarse sites at a distance at most one. -/
theorem NearWeights.coarse (h : NearWeights ω ω' Λ) (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    {x x' : Site4D Nc} (hx : siteInfDist x x' ≤ 1) : ω x ≤ Λ ^ 2 * ω x' := by
  have h1 := (h.near x (dblSite4D x) (by
    rw [siteInfDist_self]
    exact Nat.zero_le 3)).1
  have h2 := (h.near x' (dblSite4D x)
    ((siteInfDist_dbl_dbl_le hNf x x').trans (by omega))).2
  calc ω x ≤ Λ * ω' (dblSite4D x) := h1
    _ ≤ Λ * (Λ * ω x') := mul_le_mul_of_nonneg_left h2 h.nonneg
    _ = Λ ^ 2 * ω x' := by ring

/-- The weights of two fine sites at a distance at most two. -/
theorem NearWeights.fine (h : NearWeights ω ω' Λ) (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    {y y' : Site4D Nf} (hy : siteInfDist y y' ≤ 2) : ω' y ≤ Λ ^ 2 * ω' y' := by
  have b1 := siteInfDist_dbl_block_le hNf y'
  have b2 := siteInfDist_triangle y y' (dblSite4D (Nf := Nf) (fineBlock4D hNf y'))
  have h1 := (h.near (fineBlock4D hNf y') y (b2.trans (by omega))).2
  have h2 := (h.block hNf y').1
  calc ω' y ≤ Λ * ω (fineBlock4D hNf y') := h1
    _ ≤ Λ * (Λ * ω' y') := mul_le_mul_of_nonneg_left h2 h.nonneg
    _ = Λ ^ 2 * ω' y' := by ring

omit [∀ μ, NeZero (Nf μ)] in
/-- The reflected weights are near with the same factor. -/
theorem NearWeights.flip (h : NearWeights ω ω' Λ) (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (f : Fin 4 → Bool) :
    NearWeights (fun x ↦ ω (flipSite f x)) (fun y ↦ ω' (flipSite f y)) Λ where
  pos _ := h.pos _
  pos' _ := h.pos' _
  one_le := h.one_le
  near x y hxy := h.near (flipSite f x) (flipSite f y) (by
    rw [dblSite4D_flipSite hNf, siteInfDist_flipSite]
    exact hxy)

end Near

/-! ## Section 4. The laws of one block average -/

section Laws

variable {Nc Nf : Fin 4 → ℕ}

/-- The two links along a coarse link that start at the corner of its block. -/
def cornerLin (A : Link4D Nf → ℝ) (ℓ : Link4D Nc) : ℝ :=
  linLongTwoStep A (dblSite4D ℓ.1) ℓ.2

section Doubled

variable [∀ μ, NeZero (Nc μ)]

theorem dbl_zero (hNf : ∀ μ, Nf μ = 2 * Nc μ) : dblSite4D (Nf := Nf) (0 : Site4D Nc) = 0 := by
  have h := dblSite4D_add_even hNf (0 : Site4D Nc) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem dbl_single (hNf : ∀ μ, Nf μ = 2 * Nc μ) (μ : Fin 4) :
    dblSite4D (Nf := Nf) (Pi.single μ 1 : Site4D Nc) = Pi.single μ 1 + Pi.single μ 1 := by
  have h := dblSite4D_shift_shift hNf (0 : Site4D Nc) μ
  rw [shift_eq_add (0 : Site4D Nc) μ, zero_add, shift_eq_add, shift_eq_add, dbl_zero hNf,
    zero_add] at h
  exact h.symm

theorem dbl_sub (hNf : ∀ μ, Nf μ = 2 * Nc μ) (x y : Site4D Nc) :
    dblSite4D (Nf := Nf) (x - y) = dblSite4D x - dblSite4D y := by
  have h := dblSite4D_add_even hNf (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem dbl_backVec (hNf : ∀ μ, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool) (μ : Fin 4) :
    dblSite4D (Nf := Nf) (backVec f μ : Site4D Nc) = backVec f μ + backVec f μ := by
  unfold backVec
  cases f μ
  · rw [Bool.cond_false, Bool.cond_false, add_zero]
    exact dbl_zero hNf
  · exact dbl_single hNf μ

/-- The two links at the corner, for a reflected field. -/
theorem cornerLin_linFlip (hNf : ∀ μ, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool) (A : Link4D Nf → ℝ) :
    (cornerLin (linFlip f A) : Link4D Nc → ℝ) = linFlip f (cornerLin A) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  rw [linFlip_at]
  change linFlip f A (dblSite4D x, μ) + linFlip f A (shiftSite4D (dblSite4D x) μ, μ) =
    flipSign f μ * (A (dblSite4D (flipSite f x - backVec f μ), μ) +
      A (shiftSite4D (dblSite4D (flipSite f x - backVec f μ)) μ, μ))
  rw [dbl_sub hNf, dbl_backVec hNf, dblSite4D_flipSite hNf, linFlip_at, linFlip_at, shift_eq_add,
    shift_eq_add, flipSite_add, flipSite_single]
  unfold flipSign backVec
  cases f μ
  · simp only [Bool.cond_false, sub_zero, add_zero, one_mul]
  · have e1 : ∀ d : Site4D Nf, d - (Pi.single μ 1 + Pi.single μ 1) + Pi.single μ 1 =
        d - Pi.single μ 1 := fun d ↦ by abel
    have e2 : ∀ d : Site4D Nf, d + -Pi.single μ 1 - Pi.single μ 1 =
        d - (Pi.single μ 1 + Pi.single μ 1) := fun d ↦ by abel
    simp only [Bool.cond_true, e1, e2]
    ring

end Doubled

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- The coefficient of the fine link `e` in the value of a linear average at the coarse link
    `ℓ`. -/
def avgCoeff (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (ℓ : Link4D Nc) (e : Link4D Nf) : ℝ :=
  S (Pi.single e 1) ℓ

omit [∀ μ, NeZero (Nc μ)] in
/-- A linear average through its coefficients. -/
theorem avg_eq_sum (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (A : Link4D Nf → ℝ)
    (ℓ : Link4D Nc) : S A ℓ = ∑ e, avgCoeff S ℓ e * A e := by
  have h1 : ∀ e, (Pi.single e (A e) : Link4D Nf → ℝ) = A e • Pi.single e 1 := fun e ↦ by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  calc S A ℓ = S (∑ e, Pi.single e (A e)) ℓ := by rw [Finset.univ_sum_single]
    _ = ∑ e, avgCoeff S ℓ e * A e := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [h1, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rfl

/-- **THE PULL OF A CURRENT THROUGH A LINEAR AVERAGE.** -/
def pullOf (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (h : Link4D Nc → ℝ) (e : Link4D Nf) : ℝ :=
  linkPair h (S (Pi.single e 1))

/-- The pull pairs with a fine field as the current with the average of the field. -/
theorem linkPair_pullOf (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (h : Link4D Nc → ℝ)
    (A : Link4D Nf → ℝ) : linkPair (pullOf S h) A = linkPair h (S A) := by
  have h1 : ∀ ℓ, h ℓ * S A ℓ = ∑ e, h ℓ * avgCoeff S ℓ e * A e := fun ℓ ↦ by
    rw [avg_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ (mul_assoc _ _ _).symm
  rw [linkPair_eq_sum, linkPair_eq_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  exact linkPair_eq_sum _ _

/-- **THE LAWS OF ONE BLOCK AVERAGE**, for a linear map `S` from the real link fields of the fine
    lattice to those of the coarse one, with the power `p` of the factor `Λ` of the weights:
    `grad`: the average of a gradient is the gradient of its function at the corners;
    `shift`: the average turns with the shifts of the coarse lattice;
    `near`: up to the curls the average reads the two links at the corner of the block;
    `contract`: modulo the gradient of a function of the coarse sites the average contracts the
    squared norm by `17 / 36`, and the function is at most four times the field;
    `pull`: the pull divides the size of a current by four;
    `row`, `col`, `range`: the coefficients are short. -/
structure StepLaws (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (p : ℕ) : Prop where
  grad : ∀ g : Site4D Nf → ℝ, S (latticeGrad4D g) = latticeGrad4D fun x ↦ g (dblSite4D x)
  shift : ∀ (v : Site4D Nc) (A : Link4D Nf → ℝ),
    S (shiftField (dblSite4D v) A) = shiftField v (S A)
  near : ∀ (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ), NearWeights ω ω' Λ →
    ∀ A : Link4D Nf → ℝ, wNormSq ω (S A - cornerLin A) ≤ 256 * Λ ^ p * wCurlSq ω' A
  contract : ∀ A : Link4D Nf → ℝ, ∃ χ : Site4D Nc → ℝ,
    (∀ B, (∀ e, |A e| ≤ B) → ∀ x, |χ x| ≤ 4 * B) ∧
    ∀ (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ), NearWeights ω ω' Λ →
      wNormSq ω (S A + latticeGrad4D χ) ≤ 17 / 36 * Λ ^ p * wNormSq ω' A
  pull : ∀ h : Link4D Nc → ℝ, ClosedNull h →
    ∀ (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ), NearWeights ω ω' Λ →
      pullSize ω' (pullOf S h) ≤ Λ ^ p / 4 * pullSize ω h
  row : ∀ ℓ, ∑ e, |avgCoeff S ℓ e| ≤ 10
  col : ∀ e, ∑ ℓ, |avgCoeff S ℓ e| ≤ 80
  range : ∀ ℓ e, avgCoeff S ℓ e ≠ 0 → siteInfDist e.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3

theorem wNormSq_nn {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ω : Site4D N → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (g : Link4D N → ℝ) : 0 ≤ wNormSq ω g :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hω x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem wCurlSq_nn {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ω : Site4D N → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (u : Link4D N → ℝ) : 0 ≤ wCurlSq ω u :=
  Finset.sum_nonneg fun P _ ↦ mul_nonneg (hω P.1) (sq_nonneg _)

theorem pullSize_nn {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ω : Site4D N → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (g : Link4D N → ℝ) : 0 ≤ pullSize ω g := by
  have h1 := wNormSq_nn hω g
  have h2 : 0 ≤ wLongSq ω g :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hω x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold pullSize
  linarith

/-- The laws with a larger power. -/
theorem StepLaws.mono {S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} {p q : ℕ} (h : StepLaws S p)
    (hpq : p ≤ q) : StepLaws S q where
  grad := h.grad
  shift := h.shift
  near ω ω' Λ hw A := by
    refine (h.near ω ω' Λ hw A).trans (mul_le_mul_of_nonneg_right ?_
      (wCurlSq_nn (fun y ↦ (hw.pos' y).le) A))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw.one_le hpq) (by norm_num)
  contract A := by
    obtain ⟨χ, h1, h2⟩ := h.contract A
    refine ⟨χ, h1, fun ω ω' Λ hw ↦ (h2 ω ω' Λ hw).trans (mul_le_mul_of_nonneg_right ?_
      (wNormSq_nn (fun y ↦ (hw.pos' y).le) A))⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw.one_le hpq) (by norm_num)
  pull k hk ω ω' Λ hw := by
    refine (h.pull k hk ω ω' Λ hw).trans (mul_le_mul_of_nonneg_right ?_
      (pullSize_nn (fun x ↦ (hw.pos x).le) k))
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hw.one_le hpq) (by norm_num)
  row := h.row
  col := h.col
  range := h.range

/-- **The laws at the weight one**: the average reads the corner up to sixteen times the curls, and
    contracts by `17 / 36` modulo the gradient of a function at most four times the field. -/
theorem StepLaws.at_one {S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} {p : ℕ} (h : StepLaws S p) :
    (∀ A : Link4D Nf → ℝ, linkNormSq (S A - cornerLin A) ≤ 16 ^ 2 * coarseCurlForm A) ∧
    ∀ A : Link4D Nf → ℝ, ∃ χ : Site4D Nc → ℝ, (∀ B, (∀ e, |A e| ≤ B) → ∀ x, |χ x| ≤ 4 * B) ∧
      linkNormSq (S A + latticeGrad4D χ) ≤ 17 / 36 * linkNormSq A := by
  refine ⟨fun A ↦ ?_, fun A ↦ ?_⟩
  · have h1 := h.near _ _ 1 nearWeights_one A
    rw [wNormSq_one, wCurlSq_one, one_pow, mul_one] at h1
    refine h1.trans (le_of_eq ?_)
    norm_num
  · obtain ⟨χ, h1, h2⟩ := h.contract A
    refine ⟨χ, h1, ?_⟩
    have h3 := h2 _ _ 1 nearWeights_one
    rwa [wNormSq_one, wNormSq_one, one_pow, mul_one] at h3

end Laws

/-! ## Section 5. The laws of a reflected average -/

section Flipped

variable {Nc Nf : Fin 4 → ℕ}

/-- **The average seen in the lattices reflected in the axes where `f` is true.** -/
def flipConj (f : Fin 4 → Bool) (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) :
    (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ) := linFlip f ∘ₗ S ∘ₗ linFlip f

theorem flipConj_apply (f : Fin 4 → Bool) (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ))
    (A : Link4D Nf → ℝ) : flipConj f S A = linFlip f (S (linFlip f A)) := rfl

theorem linFlip_single {N : Fin 4 → ℕ} (f : Fin 4 → Bool) (e : Link4D N) :
    linFlip f (Pi.single e 1) = flipSign f e.2 • (Pi.single (flipLink f e) 1 : Link4D N → ℝ) := by
  funext ℓ
  by_cases h : ℓ = flipLink f e
  · subst h
    change flipSign f e.2 * (Pi.single e 1 : Link4D N → ℝ) (flipLink f (flipLink f e)) =
      flipSign f e.2 * (Pi.single (flipLink f e) 1 : Link4D N → ℝ) (flipLink f e)
    rw [flipLink_flipLink, Pi.single_eq_same, Pi.single_eq_same]
  · have h2 : flipLink f ℓ ≠ e := fun h3 ↦ h (by rw [← h3, flipLink_flipLink])
    change flipSign f ℓ.2 * (Pi.single e 1 : Link4D N → ℝ) (flipLink f ℓ) =
      flipSign f e.2 * (Pi.single (flipLink f e) 1 : Link4D N → ℝ) ℓ
    rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem avgCoeff_flipConj (f : Fin 4 → Bool) (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ))
    (ℓ : Link4D Nc) (e : Link4D Nf) : avgCoeff (flipConj f S) ℓ e =
      flipSign f ℓ.2 * (flipSign f e.2 * avgCoeff S (flipLink f ℓ) (flipLink f e)) := by
  change flipSign f ℓ.2 * S (linFlip f (Pi.single e 1)) (flipLink f ℓ) = _
  rw [linFlip_single, map_smul]
  rfl

theorem abs_avgCoeff_flipConj (f : Fin 4 → Bool) (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ))
    (ℓ : Link4D Nc) (e : Link4D Nf) :
    |avgCoeff (flipConj f S) ℓ e| = |avgCoeff S (flipLink f ℓ) (flipLink f e)| := by
  rw [avgCoeff_flipConj, abs_mul, abs_mul, abs_flipSign, abs_flipSign, one_mul, one_mul]

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nf μ)] in
theorem pullOf_flipConj (f : Fin 4 → Bool) (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ))
    (h : Link4D Nc → ℝ) : pullOf (flipConj f S) h = linFlip f (pullOf S (linFlip f h)) := by
  funext e
  change linkPair h (linFlip f (S (linFlip f (Pi.single e 1)))) =
    flipSign f e.2 * linkPair (linFlip f h) (S (Pi.single (flipLink f e) 1))
  rw [← linkPair_linFlip, linFlip_single, map_smul, linkPair_eq_sum, linkPair_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- **A REFLECTED AVERAGE HAS THE LAWS**, with the power of the factor of the weights larger by
    four: a reflection moves the base of a coarse link by at most one step and the base of a fine
    link or plaquette by at most two. -/
theorem StepLaws.flip (hNf : ∀ μ, Nf μ = 2 * Nc μ) {S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)}
    {p : ℕ} (h : StepLaws S p) (f : Fin 4 → Bool)
    (hr : ∀ ℓ e, avgCoeff (flipConj f S) ℓ e ≠ 0 →
      siteInfDist e.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3) : StepLaws (flipConj f S) (p + 4) where
  grad g := by
    rw [flipConj_apply, linFlip_latticeGrad, h.grad, linFlip_latticeGrad]
    simp only [dblSite4D_flipSite hNf, flipSite_flipSite]
  shift v A := by
    rw [flipConj_apply, flipConj_apply, linFlip_shiftField, ← dblSite4D_flipSite hNf, h.shift,
      linFlip_shiftField, flipSite_flipSite]
  near ω ω' Λ hw A := by
    have hΛ := hw.nonneg
    have e1 : flipConj f S A - cornerLin A =
        linFlip f (S (linFlip f A) - cornerLin (linFlip f A)) := by
      rw [map_sub, cornerLin_linFlip hNf, linFlip_linFlip, flipConj_apply]
    have h1 := wNormSq_linFlip_le f (ω := ω) (ω₂ := fun x ↦ ω (flipSite f x)) (c := Λ ^ 2)
      (fun ℓ ↦ hw.coarse hNf (siteInfDist_flipLink_le f ℓ))
      (S (linFlip f A) - cornerLin (linFlip f A))
    have h2 := h.near _ _ Λ (hw.flip hNf f) (linFlip f A)
    have h3 := wCurlSq_linFlip_le f (ω := fun y ↦ ω' (flipSite f y)) (ω₂ := ω') (c := Λ ^ 2)
      (fun P ↦ hw.fine hNf (by
        have h4 := siteInfDist_flipPlaq_le f P
        rwa [← siteInfDist_flipSite f, flipSite_flipSite] at h4)) A
    rw [e1]
    calc wNormSq ω (linFlip f (S (linFlip f A) - cornerLin (linFlip f A)))
        ≤ Λ ^ 2 * wNormSq (fun x ↦ ω (flipSite f x))
          (S (linFlip f A) - cornerLin (linFlip f A)) := h1
      _ ≤ Λ ^ 2 * (256 * Λ ^ p * wCurlSq (fun y ↦ ω' (flipSite f y)) (linFlip f A)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Λ ^ 2 * (256 * Λ ^ p * (Λ ^ 2 * wCurlSq ω' A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      _ = 256 * Λ ^ (p + 4) * wCurlSq ω' A := by ring
  contract A := by
    obtain ⟨χ, hχ, hc⟩ := h.contract (linFlip f A)
    refine ⟨fun x ↦ χ (flipSite f x), fun B hB x ↦ hχ B (fun e ↦ ?_) _, fun ω ω' Λ hw ↦ ?_⟩
    · rw [abs_linFlip]
      exact hB _
    · have hΛ := hw.nonneg
      have e1 : flipConj f S A + latticeGrad4D (fun x ↦ χ (flipSite f x)) =
          linFlip f (S (linFlip f A) + latticeGrad4D χ) := by
        rw [map_add, linFlip_latticeGrad, flipConj_apply]
      have h1 := wNormSq_linFlip_le f (ω := ω) (ω₂ := fun x ↦ ω (flipSite f x)) (c := Λ ^ 2)
        (fun ℓ ↦ hw.coarse hNf (siteInfDist_flipLink_le f ℓ))
        (S (linFlip f A) + latticeGrad4D χ)
      have h2 := hc _ _ Λ (hw.flip hNf f)
      have h3 := wNormSq_linFlip_le f (ω := fun y ↦ ω' (flipSite f y)) (ω₂ := ω') (c := Λ ^ 2)
        (fun ℓ ↦ hw.fine hNf (by
          have h4 := siteInfDist_flipLink_le f ℓ
          rw [← siteInfDist_flipSite f, flipSite_flipSite] at h4
          exact h4.trans (by norm_num))) A
      rw [e1]
      calc wNormSq ω (linFlip f (S (linFlip f A) + latticeGrad4D χ))
          ≤ Λ ^ 2 * wNormSq (fun x ↦ ω (flipSite f x)) (S (linFlip f A) + latticeGrad4D χ) := h1
        _ ≤ Λ ^ 2 * (17 / 36 * Λ ^ p * wNormSq (fun y ↦ ω' (flipSite f y)) (linFlip f A)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ Λ ^ 2 * (17 / 36 * Λ ^ p * (Λ ^ 2 * wNormSq ω' A)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
              (by positivity)
        _ = 17 / 36 * Λ ^ (p + 4) * wNormSq ω' A := by ring
  pull k hk ω ω' Λ hw := by
    have hΛ := hw.nonneg
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hw.one_le
    have hw2 := hw.flip hNf f
    have h1 := pullSize_linFlip_le f (ω := ω') hΛ2 (fun y ↦ (hw.pos' y).le)
      (fun ℓ ↦ hw.fine hNf ((siteInfDist_flipLink_le f ℓ).trans (by norm_num)))
      (pullOf S (linFlip f k))
    have h2 := h.pull (linFlip f k) (closedNull_linFlip f hk) _ _ Λ hw2
    have h3 := pullSize_linFlip_le f (ω := fun x ↦ ω (flipSite f x)) hΛ2
      (fun x ↦ (hw2.pos x).le) (fun ℓ ↦ hw2.coarse hNf (siteInfDist_flipLink_le f ℓ)) k
    simp only [flipSite_flipSite] at h3
    rw [pullOf_flipConj]
    calc pullSize ω' (linFlip f (pullOf S (linFlip f k)))
        ≤ Λ ^ 2 * pullSize (fun y ↦ ω' (flipSite f y)) (pullOf S (linFlip f k)) := h1
      _ ≤ Λ ^ 2 * (Λ ^ p / 4 * pullSize (fun x ↦ ω (flipSite f x)) (linFlip f k)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Λ ^ 2 * (Λ ^ p / 4 * (Λ ^ 2 * pullSize ω k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      _ = Λ ^ (p + 4) / 4 * pullSize ω k := by ring
  row ℓ := by
    simp only [abs_avgCoeff_flipConj]
    rw [sum_flipLink f fun e ↦ |avgCoeff S (flipLink f ℓ) e|]
    exact h.row _
  col e := by
    simp only [abs_avgCoeff_flipConj]
    rw [sum_flipLink f fun ℓ ↦ |avgCoeff S ℓ (flipLink f e)|]
    exact h.col _
  range := hr

end Flipped

/-! ## Section 6. The laws of the stapled average -/

section Stapled

variable {Nc Nf : Fin 4 → ℕ}

theorem linFwdTrans_map_lin {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (T : E →ₗ[ℝ] E') (A : Link4D Nf → E) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (fun e ↦ T (A e)) z η σ = T (linFwdTrans A z η σ) := by
  have h : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (fun e ↦ T (A e)) y ν b = T (linCondStep A y ν b) := by
    intro y ν b
    cases b
    · exact (map_zero T).symm
    · rfl
  unfold linFwdTrans
  simp only [h, map_add]

/-- **THE LINEAR CENTRE OF A CELL**: the mean over the sixteen corners of the block and the 24
    orders of the axes of the sums of the field along the paths from the first corner, at most four
    links each. -/
def cellCentre (A : Link4D Nf → ℝ) (y : Site4D Nc) : ℝ :=
  1 / 384 * ∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4), linFwdTrans A (dblSite4D y) η σ

theorem abs_add_four_le {a b c d B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (hd : |d| ≤ B) : |a + b + c + d| ≤ 4 * B := by
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

/-- The linear centre is at most four times the field. -/
theorem abs_cellCentre_le {A : Link4D Nf → ℝ} {B : ℝ} (hA : ∀ e, |A e| ≤ B) (y : Site4D Nc) :
    |cellCentre A y| ≤ 4 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hA (0, 0))
  have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), |linCondStep A y ν b| ≤ B := by
    intro y ν b
    cases b
    · change |(0 : ℝ)| ≤ B
      rwa [abs_zero]
    · exact hA _
  have hfwd : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      |linFwdTrans A z η σ| ≤ 4 * B := by
    intro z η σ
    unfold linFwdTrans
    exact abs_add_four_le (hstep _ _ _) (hstep _ _ _) (hstep _ _ _) (hstep _ _ _)
  have h : |∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
      linFwdTrans A (dblSite4D (Nf := Nf) y) η σ| ≤
      ∑ _η : Fin 4 → Bool, ∑ _σ : Equiv.Perm (Fin 4), 4 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hfwd _ η σ))
  have c1 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have c2 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hc : ∑ _η : Fin 4 → Bool, ∑ _σ : Equiv.Perm (Fin 4), 4 * B = 1536 * B := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, c1, c2]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [hc] at h
  unfold cellCentre
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 384)]
  linarith

theorem reEntry_cellLin (A : Link4D Nf → ℝ) (y : Site4D Nc) :
    reEntry (cellLin (oneByOneField A) y) = cellCentre A y := by
  unfold cellLin pathAvg cellCentre
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1

/-- **THE STAPLED AVERAGE PLUS THE GRADIENT OF THE LINEAR CENTRES IS THE CENTRED READING.** -/
theorem stapAvg_add_grad_centre {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (A : Link4D (fun μ ↦ 2 * N μ) → ℝ) (y : Site4D N) (μ : Fin 4) :
    (stapAvg (Nc := N) A + latticeGrad4D (cellCentre (Nc := N) A) : Link4D N → ℝ) (y, μ) =
      centredReadR A y μ := by
  have h1 := centredReading_eq (oneByOneField A) y μ
  rw [← cellLin_sub_eq, stapledReading_eq_linStapledAvg] at h1
  have h2 := congrArg reEntry h1
  rw [map_sub, map_sub, reEntry_cellLin, reEntry_cellLin, ← linStapledAvg_map_lin] at h2
  simp only [reEntry_oneByOneField] at h2
  have h3 : reEntry (centredReading (oneByOneField A) y μ) = centredReadR A y μ := by
    change (centredReading (oneByOneField A) y μ 0 0).re = _
    rw [centredReading_re]
    exact congrArg (fun a ↦ centredReadR a y μ) (funext fun e ↦ reEntry_oneByOneField A e)
  rw [h3] at h2
  rw [h2]
  change linStapledAvg A (y, μ) + (cellCentre A (shiftSite4D y μ) - cellCentre A y) =
    linStapledAvg A (y, μ) - (cellCentre A y - cellCentre A (shiftSite4D y μ))
  ring

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

theorem siteInfDist_stepBack_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (y : Site4D N) (μ : Fin 4) :
    siteInfDist ((stepEquiv μ).symm y) y ≤ 1 := by
  have h := siteInfDist_sub_backVec_le (fun _ ↦ true) y μ
  have e : y - backVec (fun _ ↦ true) μ = (stepEquiv μ).symm y := (back_eq_sub y μ).symm
  rwa [e] at h

theorem siteInfDist_step_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (y : Site4D N) (μ : Fin 4) :
    siteInfDist (stepEquiv μ y) y ≤ 1 := by
  have h := siteInfDist_shiftSite4D_le_one y μ
  rw [siteInfDist_symm] at h
  exact h

theorem stapled_contract (hNf : ∀ μ, Nf μ = 2 * Nc μ) (A : Link4D Nf → ℝ) (ω : Site4D Nc → ℝ)
    (ω' : Site4D Nf → ℝ) (Λ : ℝ) (hw : NearWeights ω ω' Λ) :
    wNormSq ω (stapAvg (Nc := Nc) A + latticeGrad4D (cellCentre A)) ≤
      17 / 36 * Λ ^ 3 * wNormSq ω' A := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  have hΛ := hw.one_le
  have h1 : wNormSq ω (stapAvg (Nc := Nc) A + latticeGrad4D (cellCentre A)) =
      ∑ y : Site4D Nc, ω y * ∑ μ : Fin 4, centredReadR A y μ ^ 2 := by
    unfold wNormSq
    simp only [stapAvg_add_grad_centre]
  have h2 : ∑ y : Site4D Nc, ω y * ∑ μ : Fin 4, centredReadR A y μ ^ 2 ≤
      (43 / 144 + 25 / 144 * Λ ^ 2) * wNormSq (fun y ↦ ω (fineBlock4D hNf y)) A := by
    have h3 := sum_weight_centredReadR_sq_le ω hw.pos (Λ := Λ ^ 2)
      (fun y μ ↦ hw.coarse hNf (siteInfDist_stepBack_le y μ)) A
    refine h3.trans (le_of_eq ?_)
    rw [sum_weight_blockLinkSq_eq hNf ω _ (fun _ ↦ rfl) A]
    congr 1
    exact Finset.sum_congr rfl fun z _ ↦ by rw [sum_block_links_eq_blockLinkSq A z]
  have h4 := wNormSq_le_of_weight_le _ ω' (fun y ↦ (hw.block hNf y).1) A
  have h5 := wNormSq_nn (fun y ↦ (hw.pos' y).le) A
  rw [h1]
  refine h2.trans ?_
  have h6 : (0 : ℝ) ≤ 43 / 144 + 25 / 144 * Λ ^ 2 := by positivity
  have h7 : (43 / 144 + 25 / 144 * Λ ^ 2) * Λ ≤ 17 / 36 * Λ ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hΛ) (by positivity : (0 : ℝ) ≤ Λ * (Λ + 1))]
  calc (43 / 144 + 25 / 144 * Λ ^ 2) * wNormSq (fun y ↦ ω (fineBlock4D hNf y)) A
      ≤ (43 / 144 + 25 / 144 * Λ ^ 2) * (Λ * wNormSq ω' A) := mul_le_mul_of_nonneg_left h4 h6
    _ = (43 / 144 + 25 / 144 * Λ ^ 2) * Λ * wNormSq ω' A := by ring
    _ ≤ 17 / 36 * Λ ^ 3 * wNormSq ω' A := mul_le_mul_of_nonneg_right h7 h5

theorem wNormEnd_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ω : Site4D N → ℝ} {c : ℝ}
    (h : ∀ x μ, ω (stepEquiv μ x) ≤ c * ω x) (g : Link4D N → ℝ) :
    wNormEnd ω g ≤ c * wNormSq ω g := by
  rw [wNormSq_eq_sum_links, Fintype.sum_prod_type, Finset.mul_sum]
  unfold wNormEnd
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x μ) (sq_nonneg _)

variable (Nc Nf) in
/-- The stapled average as a linear map of the real link fields. -/
def stapLin : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ) := stapMapLin ℝ Nc Nf

theorem stapLin_apply (A : Link4D Nf → ℝ) : stapLin Nc Nf A = stapAvg (Nc := Nc) A := rfl

theorem avgCoeff_stapLin (ℓ : Link4D Nc) (e : Link4D Nf) :
    avgCoeff (stapLin Nc Nf) ℓ e = stapCoeff ℓ e := rfl

theorem isPull_pullOf (h : Link4D Nc → ℝ) : IsPull h (pullOf (stapLin Nc Nf) h) :=
  fun A ↦ linkPair_pullOf (stapLin Nc Nf) h A

theorem stapled_pull (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ} (hk : ClosedNull k)
    (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ) (hw : NearWeights ω ω' Λ) :
    pullSize ω' (pullOf (stapLin Nc Nf) k) ≤ Λ ^ 3 / 4 * pullSize ω k := by
  have hΛ := hw.one_le
  have hω : ∀ x, 0 ≤ ω x := fun x ↦ (hw.pos x).le
  have h1 := wNormSq_pull_eq hNf hk (isPull_pullOf (Nf := Nf) k) ω
    (fun y ↦ ω (fineBlock4D hNf y)) fun _ ↦ rfl
  have h2 := wLongSq_pull_eq hNf hk (isPull_pullOf (Nf := Nf) k) ω
    (fun y ↦ ω (fineBlock4D hNf y)) fun _ ↦ rfl
  have h3 := wNormEnd_le (c := Λ ^ 2) (fun x μ ↦ hw.coarse hNf (siteInfDist_step_le x μ)) k
  rw [wNormEnd_eq] at h3
  have hN := wNormSq_nn hω k
  have hL : 0 ≤ wLongSq ω k :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hω x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h4 : pullSize (fun y ↦ ω (fineBlock4D hNf y)) (pullOf (stapLin Nc Nf) k) ≤
      Λ ^ 2 / 4 * pullSize ω k := by
    unfold pullSize
    rw [h1, h2]
    have ha : 0 ≤ Λ ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg ha hN, mul_nonneg ha hL]
  have h5 : pullSize ω' (pullOf (stapLin Nc Nf) k) ≤
      Λ * pullSize (fun y ↦ ω (fineBlock4D hNf y)) (pullOf (stapLin Nc Nf) k) := by
    have a1 := wNormSq_le_of_weight_le ω' (fun y ↦ ω (fineBlock4D hNf y))
      (fun y ↦ (hw.block hNf y).2) (pullOf (stapLin Nc Nf) k)
    have a2 : wLongSq ω' (pullOf (stapLin Nc Nf) k) ≤
        Λ * wLongSq (fun y ↦ ω (fineBlock4D hNf y)) (pullOf (stapLin Nc Nf) k) := by
      unfold wLongSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw.block hNf y).2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    unfold pullSize
    linarith
  calc pullSize ω' (pullOf (stapLin Nc Nf) k)
      ≤ Λ * pullSize (fun y ↦ ω (fineBlock4D hNf y)) (pullOf (stapLin Nc Nf) k) := h5
    _ ≤ Λ * (Λ ^ 2 / 4 * pullSize ω k) := mul_le_mul_of_nonneg_left h4 hw.nonneg
    _ = Λ ^ 3 / 4 * pullSize ω k := by ring

/-- **THE STAPLED AVERAGE HAS THE LAWS** with the power three of the factor of the weights. -/
theorem stepLaws_stapLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) : StepLaws (stapLin Nc Nf) 3 where
  grad g := stapAvg_latticeGrad hNf g
  shift v A := stapAvg_shiftField hNf v A
  near ω ω' Λ hw A := by
    have h1 : wNormSq ω (stapLin Nc Nf A - cornerLin A) ≤
        256 * wCurlSq (fun y ↦ ω (fineBlock4D hNf y)) A :=
      sum_weight_stapAvg_sub_corner_sq_le hNf ω (fun x ↦ (hw.pos x).le) A
    have h2 := wCurlSq_le_of_weight_le _ ω' (fun y ↦ (hw.block hNf y).1) A
    have h3 := wCurlSq_nn (fun y ↦ (hw.pos' y).le) A
    have h4 : Λ ≤ Λ ^ 3 := le_self_pow₀ hw.one_le (by norm_num)
    calc wNormSq ω (stapLin Nc Nf A - cornerLin A)
        ≤ 256 * (Λ * wCurlSq ω' A) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ ≤ 256 * (Λ ^ 3 * wCurlSq ω' A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h3) (by norm_num)
      _ = 256 * Λ ^ 3 * wCurlSq ω' A := by ring
  contract A := ⟨cellCentre A, fun _ hB ↦ abs_cellCentre_le hB, stapled_contract hNf A⟩
  pull _ hk := stapled_pull hNf hk
  row ℓ := sum_abs_stapCoeff_row_le ℓ
  col e := sum_abs_stapCoeff_col_le hNf e
  range _ _ h := siteInfDist_dbl_le_of_stapCoeff_ne_zero hNf h

end Stapled

/-! ## Section 7. The range of the coefficients of a reflected stapled average -/

section Range

/-- Two residues that differ by an integer of absolute value at most `n` have a distance at most
    `n`. -/
theorem torusCoordDist_le_of_eq_add {M : ℕ} {u v : ZMod M} {k : ℤ} {n : ℕ}
    (h : u = v + (k : ZMod M)) (hk : |k| ≤ n) : torusCoordDist M u v ≤ n := by
  have e1 : u - v = (k : ZMod M) := by rw [h, add_sub_cancel_left]
  have e2 : v - u = ((-k : ℤ) : ZMod M) := by
    rw [h]
    push_cast
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, |k| = m := ⟨k.natAbs, (Int.natCast_natAbs k).symm⟩
  have hm2 : m ≤ n := by
    rw [hm] at hk
    exact_mod_cast hk
  have h3 : ((m : ℕ) : ZMod M).val ≤ n := by
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hm2
  unfold torusCoordDist
  rw [e1, e2]
  rcases abs_choice k with h4 | h4
  · refine (min_le_left _ _).trans ?_
    rw [← h4, hm, Int.cast_natCast]
    exact h3
  · refine (min_le_right _ _).trans ?_
    rw [← h4, hm, Int.cast_natCast]
    exact h3

/-- The coordinates of the step that a reflection turns round. -/
def backNum (f : Fin 4 → Bool) (p ν : Fin 4) : ℤ := if f p = true ∧ ν = p then 1 else 0

theorem backVec_coord {N : Fin 4 → ℕ} (f : Fin 4 → Bool) (p ν : Fin 4) :
    (backVec f p : Site4D N) ν = ((backNum f p ν : ℤ) : ZMod (N ν)) := by
  unfold backVec backNum
  cases f p with
  | false =>
    have h1 : ¬(false = true ∧ ν = p) := fun h ↦ Bool.false_ne_true h.1
    rw [ite_eq_right h1, Int.cast_zero]
    rfl
  | true =>
    by_cases h : ν = p
    · subst h
      have h1 : true = true ∧ ν = ν := ⟨rfl, rfl⟩
      rw [ite_eq_left h1, Int.cast_one]
      exact Pi.single_eq_same _ _
    · have h1 : ¬(true = true ∧ ν = p) := fun h2 ↦ h h2.2
      rw [ite_eq_right h1, Int.cast_zero]
      exact Pi.single_eq_of_ne h _

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **The fine links that the stapled average reads, coordinate by coordinate**: up to three steps
    along the axis of the coarse link and up to one step along the other axes. -/
theorem stapCoeff_window (hNf : ∀ μ, Nf μ = 2 * Nc μ) {ℓ : Link4D Nc} {e : Link4D Nf}
    (h : stapCoeff ℓ e ≠ 0) (ν : Fin 4) : ∃ j : ℤ, 0 ≤ j ∧ j ≤ (if ν = ℓ.2 then 3 else 1) ∧
      e.1 ν = dblSite4D (Nf := Nf) ℓ.1 ν + (j : ZMod (Nf ν)) := by
  obtain ⟨η, hη⟩ : ∃ η : Fin 4 → Bool,
      e.1 = blockSite4D (Nf := Nf) (fineBlock4D hNf e.1) η :=
    ⟨_, ((blockSiteEquiv hNf).apply_symm_apply e.1).symm⟩
  have hc : e.1 ν = dblSite4D (Nf := Nf) (fineBlock4D hNf e.1) ν +
      ((boolStep (η ν) : ℕ) : ZMod (Nf ν)) := congrFun hη ν
  have hb : boolStep (η ν) ≤ 1 := by cases η ν <;> decide
  by_cases h1 : fineBlock4D hNf e.1 = ℓ.1
  · refine ⟨(boolStep (η ν) : ℕ), by positivity, ?_, ?_⟩
    · split_ifs
      · omega
      · exact_mod_cast hb
    · rw [hc, h1, Int.cast_natCast]
  · have h2 : fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 := by
      by_contra h3
      exact h (stapCoeff_eq_zero hNf h1 h3)
    have h4 : dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ν = dblSite4D (Nf := Nf) ℓ.1 ν +
        ((Pi.single ℓ.2 1 : Site4D Nf) ν + (Pi.single ℓ.2 1 : Site4D Nf) ν) := by
      rw [← dblSite4D_shift_shift hNf, shift_eq_add, shift_eq_add, Pi.add_apply, Pi.add_apply,
        add_assoc]
    by_cases h5 : ν = ℓ.2
    · refine ⟨2 + (boolStep (η ν) : ℕ), by positivity, ?_, ?_⟩
      · rw [ite_eq_left h5]
        omega
      · subst h5
        rw [hc, h2, h4, Pi.single_eq_same]
        push_cast
        ring
    · refine ⟨(boolStep (η ν) : ℕ), by positivity, ?_, ?_⟩
      · rw [ite_eq_right h5]
        exact_mod_cast hb
      · rw [hc, h2, h4, Pi.single_eq_of_ne h5, add_zero, add_zero, Int.cast_natCast]

/-- **A fine link that the reflected stapled average reads at a coarse link is within three steps of
    the corner of its block.** -/
theorem range_flipConj_stapLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool) (ℓ : Link4D Nc)
    (e : Link4D Nf) (h : avgCoeff (flipConj f (stapLin Nc Nf)) ℓ e ≠ 0) :
    siteInfDist e.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3 := by
  have h1 : stapCoeff (flipLink f ℓ) (flipLink f e) ≠ 0 := fun h2 ↦ h (by
    rw [avgCoeff_flipConj, avgCoeff_stapLin, h2, mul_zero, mul_zero])
  rw [← siteInfDist_flipSite f, ← dblSite4D_flipSite hNf]
  unfold siteInfDist
  refine Finset.sup_le fun ν _ ↦ ?_
  obtain ⟨j, j0, j1, hj⟩ := stapCoeff_window hNf h1 ν
  rw [flipLink_eq, flipLink_eq] at hj
  dsimp only at hj
  have j2 : j ≤ if ν = ℓ.2 then 3 else 1 := j1
  rw [dbl_sub hNf, dbl_backVec hNf, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, backVec_coord,
    backVec_coord] at hj
  refine torusCoordDist_le_of_eq_add (k := j + backNum f e.2 ν - 2 * backNum f ℓ.2 ν) ?_ ?_
  · push_cast
    linear_combination hj
  · have b1 : 0 ≤ backNum f e.2 ν ∧ backNum f e.2 ν ≤ 1 := by
      unfold backNum
      split_ifs <;> norm_num
    rw [abs_le]
    by_cases h5 : ν = ℓ.2
    · rw [ite_eq_left h5] at j2
      cases hf : f ν with
      | false =>
        have b2 : backNum f e.2 ν = 0 := by
          unfold backNum
          refine ite_eq_right fun h6 ↦ ?_
          rw [h6.2] at hf
          rw [h6.1] at hf
          exact Bool.noConfusion hf
        have b3 : backNum f ℓ.2 ν = 0 := by
          unfold backNum
          refine ite_eq_right fun h6 ↦ ?_
          rw [h6.2] at hf
          rw [h6.1] at hf
          exact Bool.noConfusion hf
        rw [b2, b3]
        constructor <;> push_cast <;> omega
      | true =>
        have b3 : backNum f ℓ.2 ν = 1 := by
          unfold backNum
          exact ite_eq_left ⟨h5 ▸ hf, h5⟩
        rw [b3]
        constructor <;> push_cast <;> omega
    · rw [ite_eq_right h5] at j2
      have b3 : backNum f ℓ.2 ν = 0 := by
        unfold backNum
        exact ite_eq_right fun h6 ↦ h5 h6.2
      rw [b3]
      constructor <;> push_cast <;> omega

end Range

/-! ## Section 8. The laws of convex combinations, and of the averages between the two -/

section Convex

variable {ι : Type*} [Fintype ι]

theorem sq_sum_le {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (b : ι → ℝ) :
    (∑ i, w i * b i) ^ 2 ≤ ∑ i, w i * b i ^ 2 := by
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := w) (p := b)
    (fun i _ ↦ h0 i) h1 fun i _ ↦ Set.mem_univ _
  simpa only [smul_eq_mul] using h

theorem wNormSq_sum_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) {ω : Site4D N → ℝ} (hω : ∀ x, 0 ≤ ω x) (B : ι → Link4D N → ℝ) :
    wNormSq ω (∑ i, w i • B i) ≤ ∑ i, w i * wNormSq ω (B i) := by
  have e : ∀ ℓ, (∑ i, w i • B i) ℓ = ∑ i, w i * B i ℓ := fun _ ↦ Finset.sum_apply _ _ _
  have h2 : ∀ ℓ : Link4D N, ω ℓ.1 * (∑ i, w i • B i) ℓ ^ 2 ≤
      ∑ i, w i * (ω ℓ.1 * B i ℓ ^ 2) := fun ℓ ↦ by
    rw [e]
    have h := mul_le_mul_of_nonneg_left (sq_sum_le h0 h1 fun i ↦ B i ℓ) (hω ℓ.1)
    rw [Finset.mul_sum] at h
    exact h.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _))
  calc wNormSq ω (∑ i, w i • B i) = ∑ ℓ : Link4D N, ω ℓ.1 * (∑ i, w i • B i) ℓ ^ 2 :=
        wNormSq_eq_sum_links _ _
    _ ≤ ∑ ℓ : Link4D N, ∑ i, w i * (ω ℓ.1 * B i ℓ ^ 2) := Finset.sum_le_sum fun ℓ _ ↦ h2 ℓ
    _ = ∑ i, w i * wNormSq ω (B i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← wNormSq_eq_sum_links]

/-- The differences of every component along its own axis, as a linear map. -/
def backLin (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : (Link4D N → ℝ) →ₗ[ℝ] (Link4D N → ℝ) where
  toFun g ℓ := backDiff g ℓ.1 ℓ.2
  map_add' A B := by
    funext ℓ
    change backDiff (A + B) ℓ.1 ℓ.2 = backDiff A ℓ.1 ℓ.2 + backDiff B ℓ.1 ℓ.2
    rw [backDiff_apply, backDiff_apply, backDiff_apply, Pi.add_apply, Pi.add_apply]
    ring
  map_smul' c A := by
    funext ℓ
    change backDiff (c • A) ℓ.1 ℓ.2 = c * backDiff A ℓ.1 ℓ.2
    rw [backDiff_apply, backDiff_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_sub]

theorem wLongSq_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ω : Site4D N → ℝ) (g : Link4D N → ℝ) :
    wLongSq ω g = wNormSq ω (backLin N g) := rfl

theorem pullSize_sum_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) {ω : Site4D N → ℝ} (hω : ∀ x, 0 ≤ ω x) (B : ι → Link4D N → ℝ) :
    pullSize ω (∑ i, w i • B i) ≤ ∑ i, w i * pullSize ω (B i) := by
  have h2 := wNormSq_sum_le h0 h1 hω B
  have h3 := wNormSq_sum_le h0 h1 hω fun i ↦ backLin N (B i)
  have e : backLin N (∑ i, w i • B i) = ∑ i, w i • backLin N (B i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  unfold pullSize
  simp only [wLongSq_eq, e, mul_add, Finset.sum_add_distrib]
  have h4 : ∑ i, w i * (4 * wNormSq ω (backLin N (B i))) =
      4 * ∑ i, w i * wNormSq ω (backLin N (B i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  rw [h4]
  linarith

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem avgCoeff_sum (S : ι → (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (w : ι → ℝ) (ℓ : Link4D Nc)
    (e : Link4D Nf) :
    avgCoeff (∑ i, w i • S i) ℓ e = ∑ i, w i * avgCoeff (S i) ℓ e :=
  (congrFun (LinearMap.sum_apply Finset.univ (fun i ↦ w i • S i) (Pi.single e 1)) ℓ).trans
    (Finset.sum_apply _ _ _)

omit [∀ μ, NeZero (Nf μ)] in
theorem pullOf_sum (S : ι → (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) (w : ι → ℝ)
    (h : Link4D Nc → ℝ) : pullOf (∑ i, w i • S i) h = ∑ i, w i • pullOf (S i) h := by
  funext e
  rw [Finset.sum_apply]
  change linkPair h ((∑ i, w i • S i) (Pi.single e 1)) =
    ∑ i, w i * linkPair h (S i (Pi.single e 1))
  have h1 : ∀ ℓ, (∑ i, w i • S i) (Pi.single e 1) ℓ = ∑ i, w i * S i (Pi.single e 1) ℓ :=
    fun ℓ ↦ avgCoeff_sum S w ℓ e
  simp only [linkPair_eq_sum, h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ mul_left_comm _ _ _

/-- **CONVEX COMBINATIONS OF AVERAGES KEEP THE LAWS**, with the same constants and the same power of
    the factor of the weights. -/
theorem StepLaws.sum {S : ι → (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} {p : ℕ}
    (h : ∀ i, StepLaws (S i) p) {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    StepLaws (∑ i, w i • S i) p where
  grad g := by
    have e : ∀ i, (w i • S i) (latticeGrad4D g) =
        w i • latticeGrad4D fun x ↦ g (dblSite4D x) := fun i ↦ by
      rw [LinearMap.smul_apply, (h i).grad]
    rw [LinearMap.sum_apply]
    simp only [e]
    rw [← Finset.sum_smul, h1, one_smul]
  shift v A := by
    funext ℓ
    change (∑ i, w i • S i) (shiftField (dblSite4D v) A) ℓ =
      (∑ i, w i • S i) A (ℓ.1 + v, ℓ.2)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, (h i).shift]
    rfl
  near ω ω' Λ hw A := by
    have e : (∑ i, w i • S i) A - cornerLin A = ∑ i, w i • (S i A - cornerLin A) := by
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, h1, one_smul]
    rw [e]
    calc wNormSq ω (∑ i, w i • (S i A - cornerLin A))
        ≤ ∑ i, w i * wNormSq ω (S i A - cornerLin A) :=
          wNormSq_sum_le h0 h1 (fun x ↦ (hw.pos x).le) _
      _ ≤ ∑ i, w i * (256 * Λ ^ p * wCurlSq ω' A) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((h i).near ω ω' Λ hw A) (h0 i)
      _ = 256 * Λ ^ p * wCurlSq ω' A := by rw [← Finset.sum_mul, h1, one_mul]
  contract A := by
    choose χ hχ hc using fun i ↦ (h i).contract A
    refine ⟨fun x ↦ ∑ i, w i * χ i x, fun B hB x ↦ ?_, fun ω ω' Λ hw ↦ ?_⟩
    · calc |∑ i, w i * χ i x| ≤ ∑ i, |w i * χ i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, w i * (4 * B) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (h0 i)]
            exact mul_le_mul_of_nonneg_left (hχ i B hB x) (h0 i)
        _ = 4 * B := by rw [← Finset.sum_mul, h1, one_mul]
    · have e : (∑ i, w i • S i) A + latticeGrad4D (fun x ↦ ∑ i, w i * χ i x) =
          ∑ i, w i • (S i A + latticeGrad4D (χ i)) := by
        funext ℓ
        rw [LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
        change ∑ i, w i * S i A ℓ + (∑ i, w i * χ i (shiftSite4D ℓ.1 ℓ.2) -
          ∑ i, w i * χ i ℓ.1) =
            ∑ i, w i * (S i A ℓ + (χ i (shiftSite4D ℓ.1 ℓ.2) - χ i ℓ.1))
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e]
      calc wNormSq ω (∑ i, w i • (S i A + latticeGrad4D (χ i)))
          ≤ ∑ i, w i * wNormSq ω (S i A + latticeGrad4D (χ i)) :=
            wNormSq_sum_le h0 h1 (fun x ↦ (hw.pos x).le) _
        _ ≤ ∑ i, w i * (17 / 36 * Λ ^ p * wNormSq ω' A) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hc i ω ω' Λ hw) (h0 i)
        _ = 17 / 36 * Λ ^ p * wNormSq ω' A := by rw [← Finset.sum_mul, h1, one_mul]
  pull k hk ω ω' Λ hw := by
    rw [pullOf_sum]
    calc pullSize ω' (∑ i, w i • pullOf (S i) k) ≤ ∑ i, w i * pullSize ω' (pullOf (S i) k) :=
          pullSize_sum_le h0 h1 (fun y ↦ (hw.pos' y).le) _
      _ ≤ ∑ i, w i * (Λ ^ p / 4 * pullSize ω k) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((h i).pull k hk ω ω' Λ hw) (h0 i)
      _ = Λ ^ p / 4 * pullSize ω k := by rw [← Finset.sum_mul, h1, one_mul]
  row ℓ := by
    calc ∑ e, |avgCoeff (∑ i, w i • S i) ℓ e| ≤ ∑ e, ∑ i, w i * |avgCoeff (S i) ℓ e| :=
          Finset.sum_le_sum fun e _ ↦ by
            rw [avgCoeff_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (h0 i)]
      _ = ∑ i, w i * ∑ e, |avgCoeff (S i) ℓ e| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i, w i * 10 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((h i).row ℓ) (h0 i)
      _ = 10 := by rw [← Finset.sum_mul, h1, one_mul]
  col e := by
    calc ∑ ℓ, |avgCoeff (∑ i, w i • S i) ℓ e| ≤ ∑ ℓ, ∑ i, w i * |avgCoeff (S i) ℓ e| :=
          Finset.sum_le_sum fun ℓ _ ↦ by
            rw [avgCoeff_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (h0 i)]
      _ = ∑ i, w i * ∑ ℓ, |avgCoeff (S i) ℓ e| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i, w i * 80 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((h i).col e) (h0 i)
      _ = 80 := by rw [← Finset.sum_mul, h1, one_mul]
  range ℓ e hne := by
    by_contra hd
    refine hne ?_
    rw [avgCoeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2 : avgCoeff (S i) ℓ e = 0 := by
      by_contra h3
      exact hd ((h i).range ℓ e h3)
    rw [h2, mul_zero]

end Convex

section Mixed

variable (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **THE MEAN OF THE STAPLED AVERAGES OVER THE SIXTEEN REFLECTIONS OF THE AXES**, as a linear map
    of the real link fields. -/
def symLin : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ) :=
  ∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • flipConj f (stapLin Nc Nf)

/-- **THE LINEAR AVERAGES BETWEEN THE TWO**: the share `t` of the stapled average and the share
    `1 - t` of the mean over the reflections. -/
def mixLin (t : ℝ) : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ) :=
  (1 - t) • symLin Nc Nf + t • stapLin Nc Nf

theorem mixLin_zero : mixLin Nc Nf 0 = symLin Nc Nf := by
  unfold mixLin
  rw [sub_zero, one_smul, zero_smul, add_zero]

theorem mixLin_one : mixLin Nc Nf 1 = stapLin Nc Nf := by
  unfold mixLin
  rw [sub_self, zero_smul, one_smul, zero_add]

variable {Nc Nf}

/-- **THE MEAN OVER THE REFLECTIONS HAS THE LAWS.** -/
theorem stepLaws_symLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) : StepLaws (symLin Nc Nf) 7 := by
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
  refine StepLaws.sum (fun f ↦ (stepLaws_stapLin hNf).flip hNf f (range_flipConj_stapLin hNf f))
    (fun _ ↦ by norm_num) ?_
  rw [Finset.sum_const, Finset.card_univ, hc]
  norm_num

/-- **EVERY AVERAGE BETWEEN THE MEAN OVER THE REFLECTIONS AND THE STAPLED AVERAGE HAS THE LAWS**,
    with constants free of the share. -/
theorem stepLaws_mixLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    StepLaws (mixLin Nc Nf t) 7 := by
  have h2 : ∀ b : Bool, StepLaws (bif b then stapLin Nc Nf else symLin Nc Nf) 7 := by
    intro b
    cases b
    · exact stepLaws_symLin hNf
    · exact (stepLaws_stapLin hNf).mono (by norm_num)
  have h3 := StepLaws.sum h2 (w := fun b : Bool ↦ bif b then t else 1 - t) (fun b ↦ by
    cases b
    · exact sub_nonneg.mpr h1
    · exact h0) (by
    rw [Fintype.sum_bool]
    exact add_sub_cancel t 1)
  rw [Fintype.sum_bool] at h3
  have e : mixLin Nc Nf t = t • stapLin Nc Nf + (1 - t) • symLin Nc Nf := add_comm _ _
  rw [e]
  exact h3

/-- Averages with the laws, at every level of a ladder, are short in the sense of the model of a
    chain of block steps. -/
theorem shortAverage_of_stepLaws {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
    {S : ∀ j, (Link4D (N (j + 1)) → ℝ) →ₗ[ℝ] (Link4D (N j) → ℝ)} {p : ℕ}
    (h : ∀ j, StepLaws (S j) p) : ShortAverage N (fun j ↦ avgCoeff (S j)) 10 80 :=
  ⟨by norm_num, by norm_num, fun j ↦ (h j).row, fun j ↦ (h j).col, fun j ↦ (h j).range⟩

end Mixed

/-! ## Section 9. The averages of matrix fields at the unit field, and their change with the
share -/

section Linear

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {M : Type} [NormedRing M] [NormedAlgebra ℝ M]
  [StarRing M] [NormedStarGroup M] [StarModule ℝ M]

/-- **THE LINEAR PART `a S` OF A BLOCK AVERAGE OF MATRIX FIELDS AT THE UNIT FIELD**: at every coarse
    link the average has a derivative at the unit field, and along a skew field the derivative is
    `a` times the linear average `S` of the field. -/
def LinearPart (b : (Link4D Nf → M) → Link4D Nc → M) (a : ℝ)
    (S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)) : Prop :=
  ∀ ℓ : Link4D Nc, ∃ D : (Link4D Nf → M) →L[ℝ] M, HasFDerivAt (fun U ↦ b U ℓ) D 1 ∧
    ∀ X : Link4D Nf → M, (∀ e, star (X e) = -X e) → D X = a • ∑ e, avgCoeff S ℓ e • X e

/-- **The stapled average of matrix fields has the linear stapled average as its linear part.** -/
theorem linearPart_stapledMean [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    LinearPart (stapledMean (Nf := Nf) (Nc := Nc) (M := M) a) a (stapLin Nc Nf) := by
  intro ℓ
  have h : ∀ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4), ∃ D : (Link4D Nf → M) →L[ℝ] M,
      HasFDerivAt (fun U : Link4D Nf → M ↦ fieldWordVal U (pathWord (fun f ↦ f) ℓ t)) D 1 ∧
        ∀ X : Link4D Nf → M, (∀ e, star (X e) = -X e) → D X = linStapledPath X ℓ t.1 t.2 := by
    intro t
    obtain ⟨D, hD, hD'⟩ :=
      exists_hasFDerivAt_word (pathWord (M := M) (fun f : Link4D Nf ↦ f) ℓ t) 1
    refine ⟨D, hD, fun X hX ↦ ?_⟩
    have h1 := hD' X
    rw [one_mul] at h1
    exact h1.trans ((unitSum_wordDers hX (varWord_pathWord _ ℓ t)).trans
      (wordSum_pathWord X _ ℓ t))
  choose D hD hD' using h
  refine ⟨(a / 192) • ∑ t ∈ pathTerms ℓ.2, D t,
    (HasFDerivAt.fun_sum fun t _ ↦ hD t).const_smul (a / 192), fun X hX ↦ ?_⟩
  have h1 : (∑ t ∈ pathTerms ℓ.2, D t) X =
      ∑ t ∈ pathTerms ℓ.2, linStapledPath X ℓ t.1 t.2 := by
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ hD' t X hX
  have h2 : ∑ e, avgCoeff (stapLin Nc Nf) ℓ e • X e = linStapledAvg X ℓ :=
    (linStapledAvg_eq_sum_coeff X ℓ).symm
  rw [_root_.smul_apply, h1, h2, linStapledAvg_eq_pathTerms, smul_smul]
  congr 1
  ring

/-- The reflection of matrix fields as a continuous linear map. -/
def flipCLM {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool) :
    (Link4D N → M) →L[ℝ] (Link4D N → M) :=
  ContinuousLinearMap.pi fun ℓ ↦ bif f ℓ.2 then
      ((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M).comp (ContinuousLinearMap.proj (flipLink f ℓ))
    else ContinuousLinearMap.proj (flipLink f ℓ)

theorem flipCLM_apply {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool)
    (X : Link4D N → M) : flipCLM f X = flipField f X := by
  funext ℓ
  change (bif f ℓ.2 then
      ((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M).comp (ContinuousLinearMap.proj (flipLink f ℓ))
    else ContinuousLinearMap.proj (flipLink f ℓ) : (Link4D N → M) →L[ℝ] M) X =
      bif f ℓ.2 then star (X (flipLink f ℓ)) else X (flipLink f ℓ)
  cases f ℓ.2 <;> rfl

omit [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [NormedStarGroup M] [StarModule ℝ M] in
theorem flipField_one {N : Fin 4 → ℕ} (f : Fin 4 → Bool) :
    flipField f (1 : Link4D N → M) = 1 := by
  funext ℓ
  change (bif f ℓ.2 then star (1 : M) else 1) = 1
  cases f ℓ.2
  · rfl
  · exact star_one M

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M] in
/-- A reflected skew field is the field at the reflected links with the signs of the
    reflection. -/
theorem flipField_skew {N : Fin 4 → ℕ} (f : Fin 4 → Bool) {X : Link4D N → M}
    (hX : ∀ e, star (X e) = -X e) (ℓ : Link4D N) :
    flipField f X ℓ = flipSign f ℓ.2 • X (flipLink f ℓ) := by
  unfold flipField flipSign
  cases f ℓ.2
  · exact (one_smul ℝ _).symm
  · change star (X (flipLink f ℓ)) = (-1 : ℝ) • X (flipLink f ℓ)
    rw [hX, neg_one_smul]

theorem LinearPart.flip {b : (Link4D Nf → M) → Link4D Nc → M} {a : ℝ}
    {S : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} (h : LinearPart b a S) (f : Fin 4 → Bool) :
    LinearPart (fun U ↦ flipField f (b (flipField f U))) a (flipConj f S) := by
  intro ℓ
  obtain ⟨D, hD, hD'⟩ := h (flipLink f ℓ)
  let g : M →L[ℝ] M := bif f ℓ.2 then ((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M)
    else ContinuousLinearMap.id ℝ M
  have hg : ∀ x : M, g x = bif f ℓ.2 then star x else x := fun x ↦ by
    change (bif f ℓ.2 then ((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M)
      else ContinuousLinearMap.id ℝ M) x = _
    cases f ℓ.2 <;> rfl
  have h1 : HasFDerivAt (fun U : Link4D Nf → M ↦ b (flipCLM f U) (flipLink f ℓ))
      (D.comp (flipCLM f)) 1 := by
    have h2 : HasFDerivAt (fun U ↦ b U (flipLink f ℓ)) D (flipCLM f (1 : Link4D Nf → M)) := by
      rw [flipCLM_apply, flipField_one]
      exact hD
    exact h2.comp 1 (flipCLM (M := M) f).hasFDerivAt
  have h3 : HasFDerivAt (fun U : Link4D Nf → M ↦ flipField f (b (flipField f U)) ℓ)
      (g.comp (D.comp (flipCLM f))) 1 := by
    have h4 : (fun U : Link4D Nf → M ↦ flipField f (b (flipField f U)) ℓ) =
        fun U ↦ g (b (flipCLM f U) (flipLink f ℓ)) := funext fun U ↦ by
      rw [hg, flipCLM_apply]
      rfl
    rw [h4]
    exact g.hasFDerivAt.comp 1 h1
  refine ⟨_, h3, fun X hX ↦ ?_⟩
  have hs : ∀ e, star (flipField f X e) = -flipField f X e := fun e ↦ by
    rw [flipField_skew f hX, star_smul, hX, smul_neg, star_trivial]
  have h5 : ∑ e, avgCoeff S (flipLink f ℓ) e • flipField f X e =
      ∑ e, (flipSign f e.2 * avgCoeff S (flipLink f ℓ) (flipLink f e)) • X e := by
    refine (Equiv.sum_comp (flipLinkEquiv f) fun e ↦
      avgCoeff S (flipLink f ℓ) e • flipField f X e).symm.trans ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change avgCoeff S (flipLink f ℓ) (flipLink f e) • flipField f X (flipLink f e) = _
    rw [flipField_skew f hX, flipLink_flipLink, smul_smul, mul_comm]
    rfl
  have h6 : D (flipCLM f X) =
      a • ∑ e, (flipSign f e.2 * avgCoeff S (flipLink f ℓ) (flipLink f e)) • X e := by
    rw [flipCLM_apply, hD' _ hs, h5]
  have h7 : ∀ Y : M, star Y = -Y → g Y = flipSign f ℓ.2 • Y := fun Y hY ↦ by
    rw [hg]
    unfold flipSign
    cases f ℓ.2
    · exact (one_smul ℝ _).symm
    · change star Y = (-1 : ℝ) • Y
      rw [hY, neg_one_smul]
  change g (D (flipCLM f X)) = _
  rw [h6, h7]
  · rw [smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [avgCoeff_flipConj, smul_smul]
  · rw [star_smul, star_trivial, star_sum, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [star_smul, star_trivial, hX, smul_neg]

omit [NormedStarGroup M] [StarModule ℝ M] in
theorem LinearPart.sum {ι : Type*} [Fintype ι] {b : ι → (Link4D Nf → M) → Link4D Nc → M} {a : ℝ}
    {S : ι → (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} (h : ∀ i, LinearPart (b i) a (S i))
    (w : ι → ℝ) : LinearPart (fun U ℓ ↦ ∑ i, w i • b i U ℓ) a (∑ i, w i • S i) := by
  intro ℓ
  choose D hD hD' using fun i ↦ h i ℓ
  refine ⟨∑ i, w i • D i, HasFDerivAt.fun_sum fun i _ ↦ (hD i).const_smul (w i),
    fun X hX ↦ ?_⟩
  rw [_root_.sum_apply]
  have h1 : ∀ i, (w i • D i) X = a • ∑ e, (w i * avgCoeff (S i) ℓ e) • X e := fun i ↦ by
    rw [_root_.smul_apply, hD' i X hX, smul_comm, Finset.smul_sum]
    simp only [smul_smul]
  simp only [h1]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_smul, avgCoeff_sum]

omit [NormedStarGroup M] [StarModule ℝ M] in
theorem LinearPart.between {b₀ b₁ : (Link4D Nf → M) → Link4D Nc → M} {a : ℝ}
    {S₀ S₁ : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ)} (h₀ : LinearPart b₀ a S₀)
    (h₁ : LinearPart b₁ a S₁) (t : ℝ) :
    LinearPart (fun U ↦ betweenAverages b₀ b₁ (t, U)) a ((1 - t) • S₀ + t • S₁) := by
  intro ℓ
  obtain ⟨D₀, hD₀, hD₀'⟩ := h₀ ℓ
  obtain ⟨D₁, hD₁, hD₁'⟩ := h₁ ℓ
  refine ⟨(1 - t) • D₀ + t • D₁, (hD₀.const_smul (1 - t)).add (hD₁.const_smul t),
    fun X hX ↦ ?_⟩
  have h1 : ∀ e, avgCoeff ((1 - t) • S₀ + t • S₁) ℓ e • X e =
      (1 - t) • avgCoeff S₀ ℓ e • X e + t • avgCoeff S₁ ℓ e • X e := fun e ↦ by
    rw [smul_smul, smul_smul, ← add_smul]
    rfl
  change (1 - t) • D₀ X + t • D₁ X = _
  rw [hD₀' X hX, hD₁' X hX, smul_comm (1 - t) a, smul_comm t a, ← smul_add]
  simp only [h1, Finset.sum_add_distrib, Finset.smul_sum]

/-- **THE LINEAR PART OF THE MEAN OVER THE REFLECTIONS.** -/
theorem linearPart_symMean [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    LinearPart (symMean (Nf := Nf) (Nc := Nc) (M := M) a) a (symLin Nc Nf) :=
  LinearPart.sum (fun f ↦ (linearPart_stapledMean (M := M) a).flip f) fun _ ↦ 1 / 16

/-- **THE LINEAR PART OF EVERY AVERAGE BETWEEN THE TWO**: along a skew matrix field the derivative
    of `mixMean a t` at the unit field is `a` times `mixLin t` of the field. -/
theorem linearPart_mixMean [∀ μ, NeZero (Nc μ)] (a t : ℝ) :
    LinearPart (mixMean (Nf := Nf) (Nc := Nc) (M := M) a t) a (mixLin Nc Nf t) :=
  (linearPart_symMean a).between (linearPart_stapledMean a) t

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M] in
/-- The averages between the two move with the share at the rate of the difference of the two. -/
theorem hasDerivAt_mixMean (a t : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) :
    HasDerivAt (fun t ↦ mixMean a t U ℓ) (stapledMean a U ℓ - symMean a U ℓ) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • symMean a U ℓ + s • stapledMean a U ℓ)
      ((-1 : ℝ) • symMean a U ℓ + (1 : ℝ) • stapledMean a U ℓ) t :=
    (((hasDerivAt_id' t).const_sub 1).smul_const _).add ((hasDerivAt_id' t).smul_const _)
  rw [neg_one_smul, one_smul, neg_add_eq_sub] at h1
  exact h1

omit [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [NormedStarGroup M] [StarModule ℝ M] in
/-- A stapled path has at most ten letters. -/
theorem wordCount_pathWord_le {X : Link4D Nf → M} {r : ℝ} (hX : ∀ e, ‖X e‖ ≤ r) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    wordCount X (pathWord (fun f ↦ f) ℓ t) ≤ 10 * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hX (0, 0))
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      wordCount X (stepWord (fun f ↦ f) y ν b) ≤ r := fun y ν b ↦ by
    cases b
    · exact hr
    · change ‖X (y, ν)‖ + 0 ≤ r
      rw [add_zero]
      exact hX _
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      wordCount X (fwdWord (fun f ↦ f) z η σ) ≤ 4 * r := fun z η σ ↦ by
    unfold fwdWord
    rw [wordCount_append, wordCount_append, wordCount_append]
    linarith [h1 z (σ 0) (η (σ 0)), h1 (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)),
      h1 (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)),
      h1 (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2))) (σ 3) (η (σ 3))]
  have h3 : ∀ e e' : Link4D Nf, wordCount X [.link e, .link e'] ≤ 2 * r := fun e e' ↦ by
    change ‖X e‖ + (‖X e'‖ + 0) ≤ 2 * r
    linarith [hX e, hX e']
  unfold pathWord
  rw [wordCount_append, wordCount_append, wordCount_starWord]
  linarith [h2 (dblSite4D ℓ.1) t.1 t.2, h2 (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) t.1 t.2,
    h3 (blockSite4D ℓ.1 t.1, ℓ.2) (shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2)]

omit [∀ μ, NeZero (Nf μ)] [StarModule ℝ M] in
/-- **The stapled average of a field near the unit field is near `a`.** -/
theorem norm_stapledMean_sub_le {a r : ℝ} (ha : 0 ≤ a) {U : Link4D Nf → M}
    (hU : ContractiveField U) (hr : ∀ e, ‖U e - 1‖ ≤ r) (ℓ : Link4D Nc) :
    ‖stapledMean a U ℓ - a • (1 : M)‖ ≤ 10 * a * r * ‖(1 : M)‖ := by
  have hc : ((pathTerms ℓ.2).card : ℝ) = 192 := by
    rw [card_pathTerms]
    norm_num
  have h1 : ∀ t ∈ pathTerms ℓ.2,
      ‖fieldWordVal U (pathWord (fun f ↦ f) ℓ t) - 1‖ ≤ 10 * r * ‖(1 : M)‖ := fun t _ ↦ by
    have h2 := norm_fieldWordVal_sub_one_le hU (pathWord (fun f ↦ f) ℓ t)
    rw [fieldWordVal_one_of_var (varWord_pathWord _ ℓ t), fixedSize_pathWord, one_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (wordCount_pathWord_le hr ℓ t) (norm_nonneg _))
  have h3 : stapledMean a U ℓ - a • (1 : M) = (a / 192) • ∑ t ∈ pathTerms ℓ.2,
      (fieldWordVal U (pathWord (fun f ↦ f) ℓ t) - 1) := by
    unfold stapledMean
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hc,
      smul_smul, div_mul_cancel₀ a (by norm_num : (192 : ℝ) ≠ 0)]
  rw [h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha (by norm_num))]
  calc a / 192 * ‖∑ t ∈ pathTerms ℓ.2, (fieldWordVal U (pathWord (fun f ↦ f) ℓ t) - 1)‖
      ≤ a / 192 * ∑ _t ∈ pathTerms ℓ.2, 10 * r * ‖(1 : M)‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h1))
          (div_nonneg ha (by norm_num))
    _ = 10 * a * r * ‖(1 : M)‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, hc]
        ring

omit [∀ μ, NeZero (Nf μ)] in
/-- **The mean over the reflections of a field near the unit field is near `a`.** -/
theorem norm_symMean_sub_le {a r : ℝ} (ha : 0 ≤ a) {U : Link4D Nf → M}
    (hU : ContractiveField U) (hr : ∀ e, ‖U e - 1‖ ≤ r) (ℓ : Link4D Nc) :
    ‖symMean a U ℓ - a • (1 : M)‖ ≤ 10 * a * r * ‖(1 : M)‖ := by
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have h1 : ∀ f : Fin 4 → Bool, ‖flipMean f a U ℓ - a • (1 : M)‖ ≤ 10 * a * r * ‖(1 : M)‖ := by
    intro f
    have h2 : ContractiveField (flipField f U) := fun e x ↦ by
      unfold flipField
      cases f e.2
      · exact hU _ x
      · change ‖star (U (flipLink f e)) * x‖ ≤ ‖x‖ ∧ ‖star (star (U (flipLink f e))) * x‖ ≤ ‖x‖
        rw [star_star]
        exact ⟨(hU _ x).2, (hU _ x).1⟩
    have h3 : ∀ e, ‖flipField f U e - 1‖ ≤ r := fun e ↦ by
      unfold flipField
      cases f e.2
      · exact hr _
      · change ‖star (U (flipLink f e)) - 1‖ ≤ r
        rw [← star_one M, ← star_sub, norm_star]
        exact hr _
    have h4 := norm_stapledMean_sub_le ha h2 h3 (flipLink f ℓ)
    unfold flipMean
    change ‖(bif f ℓ.2 then star (stapledMean a (flipField f U) (flipLink f ℓ))
      else stapledMean a (flipField f U) (flipLink f ℓ)) - a • (1 : M)‖ ≤ _
    cases f ℓ.2
    · exact h4
    · change ‖star (stapledMean a (flipField f U) (flipLink f ℓ)) - a • (1 : M)‖ ≤ _
      have h5 : star (a • (1 : M)) = a • (1 : M) := by rw [star_smul, star_trivial, star_one]
      rw [← h5, ← star_sub, norm_star]
      exact h4
  have h6 : symMean a U ℓ - a • (1 : M) =
      ∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • (flipMean f a U ℓ - a • (1 : M)) := by
    unfold symMean
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, hc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  rw [h6]
  calc ‖∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • (flipMean f a U ℓ - a • (1 : M))‖
      ≤ ∑ _f : Fin 4 → Bool, 1 / 16 * (10 * a * r * ‖(1 : M)‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
          exact mul_le_mul_of_nonneg_left (h1 f) (by norm_num))
    _ = 10 * a * r * ‖(1 : M)‖ := by
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
        push_cast
        ring

omit [∀ μ, NeZero (Nf μ)] in
/-- **THE RATE OF THE AVERAGES IN THE SHARE IS SMALL NEAR THE UNIT FIELD**: at a field within `r` of
    the unit it is at most `20 a r`. -/
theorem norm_stapledMean_sub_symMean_le {a r : ℝ} (ha : 0 ≤ a) {U : Link4D Nf → M}
    (hU : ContractiveField U) (hr : ∀ e, ‖U e - 1‖ ≤ r) (ℓ : Link4D Nc) :
    ‖stapledMean a U ℓ - symMean a U ℓ‖ ≤ 20 * a * r * ‖(1 : M)‖ := by
  have h1 := norm_stapledMean_sub_le ha hU hr ℓ
  have h2 := norm_symMean_sub_le ha hU hr ℓ
  have h3 : stapledMean a U ℓ - symMean a U ℓ =
      (stapledMean a U ℓ - a • (1 : M)) - (symMean a U ℓ - a • (1 : M)) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Linear

end

end Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
