/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
import Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D
/-!
# The form of J block steps is unchanged by the shifts of the lattice, and so is its polar

Namespace `Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`linPlaqCurl`, `linCondStep`, `linFwdTrans`, `linLongTwoStep`, `linStapledPath`,
`linStapledAvg`, `extendTreeZero` of root 485; `condStepSite`, `blockSite4D` of root 469;
`dblSite4D` of the module `CovariantSoftBlockStep4D`; `dblSite4D_add_even` of the module
`PolymerSoftBlockAndCovariantWalsh4D`; `shiftSite4D_add` of the module `LatticeSchwingerO4`;
`stapAvg` of root 2477; `latticeGrad4D` of root 864; `coarseCurlForm` of root 2466;
`linkNormSq` of root 2417; `blockSchurStepForm4D`, `iterBlockSchurForm4D`,
`iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le` of root 872;
`blockSchurStepForm4D_stapAvg_add_le`, `iterBlockSchurForm4D_succ_eq`, `linkNormSq_smul` of
root 2499; `polarOf` of root 2516; `singleLink` of root 2503; the hypothesis `hT` of
`abs_dirForm_coordProfile_sub_le` of root 1177.

## What it proves

1. `shiftField v A`: THE SHIFT OF A LINK FIELD by the site `v`: its value at the link
   `(x, μ)` is the value of `A` at `(x + v, μ)`. `shiftField_apply`,
   `shiftField_neg_shiftField` (the shift by `-v` undoes the shift by `v`),
   `shiftField_singleLink` (the shift by `z` of the field of the one link `(x + z, μ)` is the
   field of the one link `(x, μ)`).
2. `condStepSite_add_site`, `linCondStep_shiftField`, `linFwdTrans_shiftField`,
   `linLongTwoStep_shiftField`, `linStapledPath_shiftField`: the steps, the transports, the
   two-step wires and the paths of a shifted field are those of the field from the shifted
   site; a path of the coarse link `(x, μ)` in the field shifted by the doubled site of `v`
   is the path of the coarse link `(x + v, μ)` in the field.
   `stapAvg_shiftField`: THE STAPLED AVERAGE OF A FIELD SHIFTED BY THE DOUBLED SITE OF `v` IS
   THE STAPLED AVERAGE SHIFTED BY `v`.
3. `linPlaqCurl_shiftField`, `coarseCurlForm_shiftField`, `linkNormSq_shiftField`: the curl
   of a shifted field is the curl of the field at the shifted plaquette; the curl form and
   the sum of the squared norms are unchanged by a shift.
4. `blockSchurStepForm4D_shiftField_le`, `blockSchurStepForm4D_shiftField`: for a sharpness
   `a > 0` and a nonnegative form `q` of the fine lattice unchanged by the gradients and by
   every shift of the fine lattice, the form of the block step of `q` is unchanged by every
   shift of the coarse lattice.
5. `iterBlockSchurForm4D_shiftField`: THE FORM OF `J` BLOCK STEPS IS UNCHANGED BY THE SHIFTS
   OF ITS LATTICE, at every depth `J`, for positive sharpnesses.
6. `polarOf_shiftField`: the polar of a function of link fields that is unchanged by the
   shifts is unchanged when both fields are shifted. `polarOf_singleLink_shift`,
   `iterBlockSchurForm4D_polarOf_singleLink_shift`: THE POLAR ON SINGLE LINKS IS UNCHANGED BY
   THE SHIFTS: for `Q` the form of `J` block steps,

       polarOf Q (singleLink (x + z, μ) c) (singleLink (y + z, ν) c') =
         polarOf Q (singleLink (x, μ) c) (singleLink (y, ν) c').

## The row

Root 469 holds the covariance of the stapled block kernel of the group under a shift of the
coarse lattice with the shift of the fine lattice by the doubled site
(`stapledBlockKer_shift_covariant`), and root 1060 the step of a weight unchanged by the shifts
(`stepStapledWeight_shiftConfig`);
root 872 holds that the form of `J` block steps is unchanged by the gradients. No statement of
the library held the shift of the linear stapled average or of the forms of the tower. The
kernel of root 1177 whose form on a profile of one coordinate is the total, the stiffness and
a remainder asks the kernel to be unchanged by the shifts (`hT`); for the kernel that is the
polar of the form of `J` block steps on single links, statement 6 is that hypothesis.

## The constants at the values the hypotheses force

The statements hold no constant. The sharpnesses are positive and are not bounded.

## The controls

At the desk. `v = 0`: every statement reads `X = X`. Depth `0`: statement 5 is the shift of
the sum over the plaquettes. A field of one link shifted by `z` is the field of the link
shifted back by `z`, which is why the links of statement 6 carry `+ z` on the left. A shift
of the fine lattice by a site that is not doubled does not carry the blocks to the blocks: the
statement on the stapled average is for the doubled sites alone. The forged claim owed: the
stapled average of the field shifted by the doubled site of `v` equal to the stapled average
with no shift.

## The field it works towards

The kernel of the form of a level as its polar on single links, unchanged by the shifts: the
hypothesis `hT` of `abs_dirForm_coordProfile_sub_le` (root 1177), by which the stiffness of
the classical potential of a level is read from the form on profiles (the member `c0_norm`
of the class of a level and the step of C2, `wall2_1221/PLAN.md` sections 24.61 to 24.63,
item (2) of its order of the next texts), which the chart modulus of the weight of every
level reads (parts (d1), (d2) of the rung theorem, the plan of the seven statements,
section 3), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374). The module concludes
no clause of the class.
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D
open Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (singleLink singleLink_same singleLink_ne)
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D (dblSite4D_add_even)

/-! ## Section 1. The shift of a link field -/

/-- THE SHIFT OF A LINK FIELD by a site: the value at the link `(x, μ)` is the value of the
    field at the link `(x + v, μ)`. -/
def shiftField {E : Type*} {N : Fin 4 → ℕ} (v : Site4D N) (A : Link4D N → E) : Link4D N → E :=
  fun ℓ ↦ A (ℓ.1 + v, ℓ.2)

theorem shiftField_apply {E : Type*} {N : Fin 4 → ℕ} (v : Site4D N) (A : Link4D N → E)
    (x : Site4D N) (μ : Fin 4) : shiftField v A (x, μ) = A (x + v, μ) := rfl

/-- The shift by `-v` undoes the shift by `v`. -/
theorem shiftField_neg_shiftField {E : Type*} {N : Fin 4 → ℕ} (v : Site4D N)
    (A : Link4D N → E) : shiftField (-v) (shiftField v A) = A := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  change A (x + -v + v, μ) = A (x, μ)
  rw [neg_add_cancel_right]

/-- The shift by `z` of the field of the one link `(x + z, μ)` is the field of the one link
    `(x, μ)`. -/
theorem shiftField_singleLink {E : Type*} [Zero E] {N : Fin 4 → ℕ} (z x : Site4D N)
    (μ : Fin 4) (c : E) : shiftField z (singleLink (x + z, μ) c) = singleLink (x, μ) c := by
  funext ℓ
  obtain ⟨y, ν⟩ := ℓ
  by_cases h : (y, ν) = (x, μ)
  · have hy : y = x := congrArg Prod.fst h
    have hν : ν = μ := congrArg Prod.snd h
    subst hy
    subst hν
    rw [singleLink_same]
    exact singleLink_same (y + z, ν) c
  · rw [singleLink_ne (x, μ) c h]
    refine singleLink_ne (x + z, μ) c fun h' ↦ h ?_
    have h1 : y + z = x + z := congrArg Prod.fst h'
    have h2 : ν = μ := congrArg Prod.snd h'
    rw [add_right_cancel h1, h2]

/-! ## Section 2. The paths and the stapled average of a shifted field -/

theorem condStepSite_add_site {Nf : Fin 4 → ℕ} (y d : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite (y + d) ν b = condStepSite y ν b + d := by
  cases b
  · rfl
  · exact Peristrophe.shiftSite4D_add y d ν

theorem linCondStep_shiftField {E : Type*} [Zero E] {Nf : Fin 4 → ℕ} (d : Site4D Nf)
    (A : Link4D Nf → E) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    linCondStep (shiftField d A) y ν b = linCondStep A (y + d) ν b := by
  cases b <;> rfl

theorem linFwdTrans_shiftField {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ} (d : Site4D Nf)
    (A : Link4D Nf → E) (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (shiftField d A) z η σ = linFwdTrans A (z + d) η σ := by
  unfold linFwdTrans
  simp only [condStepSite_add_site, linCondStep_shiftField]

theorem linLongTwoStep_shiftField {E : Type*} [Add E] {Nf : Fin 4 → ℕ} (d : Site4D Nf)
    (A : Link4D Nf → E) (z : Site4D Nf) (μ : Fin 4) :
    linLongTwoStep (shiftField d A) z μ = linLongTwoStep A (z + d) μ := by
  change A (z + d, μ) + A (shiftSite4D z μ + d, μ) =
    A (z + d, μ) + A (shiftSite4D (z + d) μ, μ)
  rw [Peristrophe.shiftSite4D_add]

/-- A path of the coarse link `(x, μ)` in the fine field shifted by the doubled site of `v` is
    the path of the coarse link `(x + v, μ)` in the field. -/
theorem linStapledPath_shiftField {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc)
    (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linStapledPath (shiftField (dblSite4D (Nf := Nf) v) A) (x, μ) η σ =
      linStapledPath A (x + v, μ) η σ := by
  have hdbl1 : dblSite4D (Nf := Nf) (x + v) =
      dblSite4D (Nf := Nf) x + dblSite4D (Nf := Nf) v := dblSite4D_add_even hNf x v
  have hdbl2 : dblSite4D (Nf := Nf) (shiftSite4D (x + v) μ) =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) + dblSite4D (Nf := Nf) v := by
    rw [Peristrophe.shiftSite4D_add, dblSite4D_add_even hNf (shiftSite4D x μ) v]
  have hblk : blockSite4D (Nf := Nf) (x + v) η =
      blockSite4D (Nf := Nf) x η + dblSite4D (Nf := Nf) v := by
    unfold blockSite4D
    rw [hdbl1]
    abel
  change linFwdTrans (shiftField (dblSite4D (Nf := Nf) v) A) (dblSite4D (Nf := Nf) x) η σ +
      linLongTwoStep (shiftField (dblSite4D (Nf := Nf) v) A) (blockSite4D (Nf := Nf) x η) μ -
      linFwdTrans (shiftField (dblSite4D (Nf := Nf) v) A)
        (dblSite4D (Nf := Nf) (shiftSite4D x μ)) η σ =
    linFwdTrans A (dblSite4D (Nf := Nf) (x + v)) η σ +
      linLongTwoStep A (blockSite4D (Nf := Nf) (x + v) η) μ -
      linFwdTrans A (dblSite4D (Nf := Nf) (shiftSite4D (x + v) μ)) η σ
  rw [hdbl1, hdbl2, hblk, linFwdTrans_shiftField, linLongTwoStep_shiftField,
    linFwdTrans_shiftField]

/-- **THE STAPLED AVERAGE OF A FIELD SHIFTED BY THE DOUBLED SITE OF `v` IS THE STAPLED AVERAGE
    SHIFTED BY `v`.** -/
theorem stapAvg_shiftField {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc)
    (A : Link4D Nf → E) :
    stapAvg (Nc := Nc) (shiftField (dblSite4D (Nf := Nf) v) A) =
      shiftField v (stapAvg (Nc := Nc) A) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  change linStapledAvg (Nc := Nc) (shiftField (dblSite4D (Nf := Nf) v) A) (x, μ) =
    linStapledAvg (Nc := Nc) A (x + v, μ)
  unfold linStapledAvg
  exact congrArg (fun S : E ↦ (1 / 192 : ℝ) • S)
    (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦
      linStapledPath_shiftField hNf v A x μ η σ)

/-! ## Section 3. The curl form and the norm of a shifted field -/

theorem linPlaqCurl_shiftField {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (v : Site4D N)
    (Y : Link4D N → E) (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (shiftField v Y) (x, pq) = linPlaqCurl Y (x + v, pq) := by
  change Y (x + v, pq.1.1) + Y (shiftSite4D x pq.1.1 + v, pq.1.2) -
      Y (shiftSite4D x pq.1.2 + v, pq.1.1) - Y (x + v, pq.1.2) =
    Y (x + v, pq.1.1) + Y (shiftSite4D (x + v) pq.1.1, pq.1.2) -
      Y (shiftSite4D (x + v) pq.1.2, pq.1.1) - Y (x + v, pq.1.2)
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add]

theorem coarseCurlForm_shiftField {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (v : Site4D N) (Y : Link4D N → E) :
    coarseCurlForm (shiftField v Y) = coarseCurlForm Y := by
  unfold coarseCurlForm
  refine Fintype.sum_equiv ((Equiv.addRight v).prodCongr (Equiv.refl _)) _ _ fun P ↦ ?_
  obtain ⟨x, pq⟩ := P
  exact congrArg (fun w : E ↦ ‖w‖ ^ 2) (linPlaqCurl_shiftField v Y x pq)

theorem linkNormSq_shiftField {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (v : Site4D N) (Y : Link4D N → E) :
    linkNormSq (shiftField v Y) = linkNormSq Y := by
  unfold linkNormSq
  exact Fintype.sum_equiv ((Equiv.addRight v).prodCongr (Equiv.refl _)) _ _ fun _ ↦ rfl

/-! ## Section 4. One block step -/

/-- The form of a block step at a shifted field is at most the form at the field: the fine
    field of the infimum, shifted by the doubled site, is a field of the comparison of
    root 2499. -/
theorem blockSchurStepForm4D_shiftField_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 < a)
    {q : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_gauge : ∀ (A : Link4D Nf → E) (φ : Site4D Nf → E), q (A + latticeGrad4D φ) = q A)
    (hq_shift : ∀ (w : Site4D Nf) (A : Link4D Nf → E), q (shiftField w A) = q A)
    (v : Site4D Nc) (Y : Link4D Nc → E) :
    blockSchurStepForm4D hNf a q (shiftField v Y) ≤ blockSchurStepForm4D hNf a q Y := by
  have ha0 : a ≠ 0 := ha.ne'
  change blockSchurStepForm4D hNf a q (shiftField v Y) ≤
    ⨅ X : NonTreeLink4D Nc Nf → E, q (extendTreeZero X) +
      a * ∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2
  refine le_ciInf fun X ↦ ?_
  have hfield : stapAvg (Nc := Nc) (shiftField (dblSite4D (Nf := Nf) v) (extendTreeZero X)) +
      a⁻¹ • (a • shiftField v (Y - stapAvg (Nc := Nc) (extendTreeZero X))) =
        shiftField v Y := by
    rw [smul_smul, inv_mul_cancel₀ ha0, one_smul, stapAvg_shiftField hNf v (extendTreeZero X)]
    funext ℓ
    change stapAvg (Nc := Nc) (extendTreeZero X) (ℓ.1 + v, ℓ.2) +
      (Y (ℓ.1 + v, ℓ.2) - stapAvg (Nc := Nc) (extendTreeZero X) (ℓ.1 + v, ℓ.2)) =
        Y (ℓ.1 + v, ℓ.2)
    abel
  have hsum : linkNormSq (Y - stapAvg (Nc := Nc) (extendTreeZero X)) =
      ∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 := by
    unfold linkNormSq
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change ‖Y ℓ - linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ‖ ^ 2 = _
    rw [norm_sub_rev]
  have h1 := blockSchurStepForm4D_stapAvg_add_le hNf ha hq_nn hq_gauge
    (a • shiftField v (Y - stapAvg (Nc := Nc) (extendTreeZero X)))
    (shiftField (dblSite4D (Nf := Nf) v) (extendTreeZero X))
  rw [hfield, hq_shift, linkNormSq_smul, linkNormSq_shiftField, hsum, pow_two a, mul_assoc,
    mul_div_assoc, mul_div_cancel_left₀ _ ha0] at h1
  exact h1

/-- **THE FORM OF A BLOCK STEP IS UNCHANGED BY THE SHIFTS OF THE COARSE LATTICE**, for a
    nonnegative fine form unchanged by the gradients and by the shifts of the fine lattice. -/
theorem blockSchurStepForm4D_shiftField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 < a)
    {q : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_gauge : ∀ (A : Link4D Nf → E) (φ : Site4D Nf → E), q (A + latticeGrad4D φ) = q A)
    (hq_shift : ∀ (w : Site4D Nf) (A : Link4D Nf → E), q (shiftField w A) = q A)
    (v : Site4D Nc) (Y : Link4D Nc → E) :
    blockSchurStepForm4D hNf a q (shiftField v Y) = blockSchurStepForm4D hNf a q Y := by
  refine le_antisymm (blockSchurStepForm4D_shiftField_le hNf ha hq_nn hq_gauge hq_shift v Y) ?_
  have h := blockSchurStepForm4D_shiftField_le hNf ha hq_nn hq_gauge hq_shift (-v)
    (shiftField v Y)
  rwa [shiftField_neg_shiftField] at h

/-! ## Section 5. Every depth -/

/-- **THE FORM OF `J` BLOCK STEPS IS UNCHANGED BY THE SHIFTS OF ITS LATTICE**, at every depth,
    for positive sharpnesses. -/
theorem iterBlockSchurForm4D_shiftField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (v : Site4D Nc) (Y : Link4D Nc → E),
      iterBlockSchurForm4D E aSeq J Nc (shiftField v Y) =
        iterBlockSchurForm4D E aSeq J Nc Y := by
  intro J
  induction J with
  | zero =>
    intro Nc _ v Y
    exact coarseCurlForm_shiftField v Y
  | succ J ih =>
    intro Nc _ v Y
    have ha' : ∀ k, 0 ≤ aSeq k := fun k ↦ (ha k).le
    have hfine := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha' J
      (scaleBox4D 1 Nc)
    rw [iterBlockSchurForm4D_succ_eq (E := E) aSeq J Nc]
    exact blockSchurStepForm4D_shiftField (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
      (ha J) hfine.2.1 hfine.2.2.2.1 (fun w A ↦ ih (scaleBox4D 1 Nc) w A) v Y

/-! ## Section 6. The polar on single links -/

/-- The polar of a function of link fields that is unchanged by the shifts is unchanged when
    both fields are shifted. -/
theorem polarOf_shiftField {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    {q : (Link4D N → E) → ℝ}
    (hq : ∀ (w : Site4D N) (A : Link4D N → E), q (shiftField w A) = q A) (w : Site4D N)
    (u Y : Link4D N → E) : polarOf q (shiftField w u) (shiftField w Y) = polarOf q u Y := by
  have h1 : shiftField w u + shiftField w Y = shiftField w (u + Y) := rfl
  have h2 : shiftField w u - shiftField w Y = shiftField w (u - Y) := rfl
  unfold polarOf
  rw [h1, h2, hq, hq]

/-- THE POLAR ON SINGLE LINKS IS UNCHANGED BY THE SHIFTS, for a function of link fields that
    is unchanged by the shifts. -/
theorem polarOf_singleLink_shift {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    {q : (Link4D N → E) → ℝ}
    (hq : ∀ (w : Site4D N) (A : Link4D N → E), q (shiftField w A) = q A) (z x y : Site4D N)
    (μ ν : Fin 4) (c c' : E) :
    polarOf q (singleLink (x + z, μ) c) (singleLink (y + z, ν) c') =
      polarOf q (singleLink (x, μ) c) (singleLink (y, ν) c') := by
  rw [← polarOf_shiftField hq z (singleLink (x + z, μ) c) (singleLink (y + z, ν) c'),
    shiftField_singleLink, shiftField_singleLink]

/-- **THE POLAR OF THE FORM OF `J` BLOCK STEPS ON SINGLE LINKS IS UNCHANGED BY THE SHIFTS**: the
    hypothesis `hT` of `abs_dirForm_coordProfile_sub_le` for that kernel. -/
theorem iterBlockSchurForm4D_polarOf_singleLink_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (z x y : Site4D N) (μ ν : Fin 4) (c c' : E) :
    polarOf (iterBlockSchurForm4D E aSeq J N) (singleLink (x + z, μ) c)
        (singleLink (y + z, ν) c') =
      polarOf (iterBlockSchurForm4D E aSeq J N) (singleLink (x, μ) c) (singleLink (y, ν) c') :=
  polarOf_singleLink_shift (fun w A ↦ iterBlockSchurForm4D_shiftField ha J N w A) z x y μ ν c c'

end

end Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
