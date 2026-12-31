/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
/-!
# The stapled average against the sixteen-offset average by the first differences of the curls

Namespace
`Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`linStapledPath`, `linStapledAvg`, `linFwdTrans`, `linCondStep`, `linLongTwoStep`,
`linOrientedCurl` of root 485; `condStepSite`, `blockSite4D`, `faceOffsets4D` of root 469;
`allOffsetsAvg`, `ribbonTerm`, `condStepVec`, `condStepSite_eq_add`, `condStepSite_shift2`,
`sum_dblSite_add_le`, `norm_sq_avg16_le`, `norm_add_four_sq_le` of root 2466; `stapAvg` of root
2477; `sum_cube_split` of root 1544; `linkNormSq` of root 2417; `curlDiff`, `gradCurlForm`,
`linOrientedCurl_self` of the module of the lattice identity.

## What it proves

1. `ribbonTerm_false`, `ribbonTerm_true`: a step of the ribbon that is not taken is zero; a
   taken step along `ν` at the site `y` is minus the two oriented curls of the plane `(μ, ν)`
   at `y` and at its neighbour in the direction `μ`, for every `ν` (for `ν = μ` both sides
   vanish).
2. `pSite1`, `pSite2`, `pSite3` (the sites of the path of an offset in any order of the axes,
   with `pSite1_eq_add`, `pSite2_eq_add`, `pSite3_eq_add`, `pSite1_shift2`, `pSite2_shift2`,
   `pSite3_shift2`, `pSite3_step_eq_blockSite`, `linFwdTrans_eq`);
   `linStapledPath_sub_corner_eq`: THE PATH OF ANY OFFSET IN ANY ORDER LESS THE TWO LINKS AT
   THE CORNER IS FOUR STEPS OF THE RIBBON (root 2466 holds the order of the axes).
3. `sum_corner_ribbons`, `cornerSum_update`, `face_avg_cornerSum_eq`: THE TWO AVERAGES OF THE
   RIBBONS AT THE CORNER AGREE: along a path every axis is stepped once, so the four ribbons of
   a path read at the corner of the block are the sum over the axes, whatever the order; over
   the eight offsets of the face of `μ` with the weight `1/8` and over the sixteen offsets
   with the weight `1/16` the sums are equal, the ribbon of the axis `μ` being zero.
4. `ribDiff3`, `ribDiff` (the ribbons of a path less the ribbons at the corner),
   `linStapledPath_sub_corner_eq_ribDiff`, `stapAvg_sub_corner_eq`,
   `allOffsetsAvg_sub_corner_eq`, `stapAvg_sub_allOffsetsAvg_eq`: THE STAPLED AVERAGE LESS THE
   SIXTEEN-OFFSET AVERAGE IS AN AVERAGE OF DIFFERENCES OF RIBBONS BETWEEN TWO SITES OF A BLOCK:
   the ribbons at the corner cancel.
5. `norm_add_sq_le_two`, `norm_add_three_sq_le`, `norm_sum_sq_le_card_mul`,
   `norm_sq_avg192_le`; `curlJump` (the squared difference of an oriented curl between two
   sites), `norm_sq_ribbonTerm_sub_le`, `curlJump_add_le`, `curlJump_add_add_le`;
   `curlDiffSq` (the sum over the sites of the squared first difference of one oriented curl
   along one direction), `curlDiffSq_nonneg`; `Sparse`, `sparse_dbl`, `sparse_add`,
   `sum_curlJump_one_le`, `sum_curlJump_two_le`, `sum_curlJump_three_le`,
   `sum_ribDiff3_sq_le`, `sum_ribDiff_sq_le`: the squared differences of the ribbons of a
   path, summed over the blocks, are at most `36` times the sum of the squared first
   differences of the curls of the planes of `μ`.
6. `sum_site_stap_sub_allOffsets_sq_le`, `gradCurlForm_eq_sum_curlDiffSq`,
   `linkNormSq_stapAvg_sub_allOffsetsAvg_le`: for a lattice and the lattice of the doubled
   sides and every fine link field `A`,

       linkNormSq (stapAvg A - allOffsetsAvg A) ≤ 144 * gradCurlForm A.

## The row

Root 2466 bounds the same difference by the curl form:
`sum_linStapledAvg_sub_allOffsetsAvg_sq_le`, with the constant `1024`. That bound is of the
first order: on a field whose curl changes slowly it does not fall. Here the difference is
bounded by the FIRST DIFFERENCES of the curls, which by the lattice identity are the squared
norm of the Maxwell current: the two averages read the same sum of ribbons at the corner of
every block, so their difference reads only how the curl changes inside a block. No statement
of the library holds a bound of this difference by differences of curls (a search by conclusion
over 356371 statements on 2026-12-25 finds none).

## The constants at the values the hypotheses force

`144 * gradCurlForm A` is `288 * linkNormSq h` for the Maxwell current `h` of `A`. A
floating-point check (`proofplan_1219/hb/curl1/desk_curl2.cjs`, tori of the fine sides 6 and
12, three random fields and six plane waves each) reads the quotient of the left side by
`linkNormSq h` at most `0.033`: the constant of the proof is about nine thousand times the
largest sampled value. It comes from bounding every difference of a curl between two sites of a
block by a path of three steps and every average by its largest member.

## The controls

At the desk. `A` a gradient: both averages are the gradient of the function at the corners of
the blocks, the left side is zero and so are all curls. A field with one constant oriented
curl cannot be periodic, so the statement has no constant-curl instance on a torus; the
floating-point check above reads the left side over the curl form falling with the wave number
(`0.0247` to `0.0077` along `(1,1,0,0)` from the side 6 to the side 12) while the quotient by
the first differences stays bounded.

## The field it works towards

The one-step comparison `coarseCurlForm (stapAvg A) ≤ coarseCurlForm A + C * linkNormSq h`
(item (3) of the order of the next texts, `wall2_1221/PLAN.md` sections 24.65 and 24.67 item
2), a step towards the bound of the form of `J` block steps from below by the curl form with
the coefficient one less a multiple of `linkNormSq h` (root 2524 holds it with the
coefficient `1 - s` for every `s > 0`): the classical clause of the class of a level, which the
chart modulus of the weight of every level reads, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). The module concludes no clause of
the class.
-/

set_option autoImplicit false

namespace Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (sum_cube_split)
open private shift2_dblSite4D_eq_cbh
  from Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open private condStepSite_four_from_dbl from Aperanton.OneLoopBackgroundDetShift4D

/-! ## Section 1. A step of the ribbon as two oriented curls -/

/-- A step of the ribbon that is not taken is zero. -/
theorem ribbonTerm_false {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (y : Site4D N) (μ ν : Fin 4) : ribbonTerm A y μ ν false = 0 := by
  unfold ribbonTerm
  dsimp only [linCondStep, condStepSite, Bool.cond_false]
  abel

/-- A taken step of the ribbon along `ν` is minus the two oriented curls of the plane
    `(μ, ν)` at the site and at its neighbour in the direction `μ`; for `ν = μ` both sides
    are zero. -/
theorem ribbonTerm_true {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (y : Site4D N) (μ ν : Fin 4) :
    ribbonTerm A y μ ν true =
      -(linOrientedCurl A y μ ν + linOrientedCurl A (y + unitSite μ) μ ν) := by
  rw [← shiftSite4D_eq_add_unitSite]
  by_cases hν : ν = μ
  · subst hν
    unfold ribbonTerm
    dsimp only [linCondStep, condStepSite, Bool.cond_true, linLongTwoStep, linOrientedCurl]
    abel
  · have hne : μ ≠ ν := fun h ↦ hν h.symm
    unfold ribbonTerm
    dsimp only [linCondStep, condStepSite, Bool.cond_true, linLongTwoStep, linOrientedCurl]
    rw [shiftSite4D_comm y hne.symm]
    abel

/-! ## Section 2. The path of any offset in any order of the axes -/

/-- The site of the path of the offset `η` in the order `σ` after its first step. -/
def pSite1 {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Site4D N :=
  condStepSite z (σ 0) (η (σ 0))

/-- The site of the path of the offset `η` in the order `σ` after its second step. -/
def pSite2 {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Site4D N :=
  condStepSite (pSite1 z η σ) (σ 1) (η (σ 1))

/-- The site of the path of the offset `η` in the order `σ` after its third step. -/
def pSite3 {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Site4D N :=
  condStepSite (pSite2 z η σ) (σ 2) (η (σ 2))

theorem pSite1_eq_add {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : pSite1 z η σ = z + condStepVec (σ 0) (η (σ 0)) :=
  condStepSite_eq_add z (σ 0) (η (σ 0))

theorem pSite2_eq_add {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    pSite2 z η σ = z + (condStepVec (σ 0) (η (σ 0)) + condStepVec (σ 1) (η (σ 1))) := by
  unfold pSite2
  rw [condStepSite_eq_add, pSite1_eq_add, add_assoc]

theorem pSite3_eq_add {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    pSite3 z η σ = z + (condStepVec (σ 0) (η (σ 0)) + condStepVec (σ 1) (η (σ 1)) +
      condStepVec (σ 2) (η (σ 2))) := by
  unfold pSite3
  rw [condStepSite_eq_add, pSite2_eq_add, add_assoc]

theorem pSite1_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    pSite1 (shiftSite4D (shiftSite4D y μ) μ) η σ =
      shiftSite4D (shiftSite4D (pSite1 y η σ) μ) μ :=
  condStepSite_shift2 y μ (σ 0) (η (σ 0))

theorem pSite2_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    pSite2 (shiftSite4D (shiftSite4D y μ) μ) η σ =
      shiftSite4D (shiftSite4D (pSite2 y η σ) μ) μ := by
  unfold pSite2
  rw [pSite1_shift2]
  exact condStepSite_shift2 _ μ (σ 1) (η (σ 1))

theorem pSite3_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    pSite3 (shiftSite4D (shiftSite4D y μ) μ) η σ =
      shiftSite4D (shiftSite4D (pSite3 y η σ) μ) μ := by
  unfold pSite3
  rw [pSite2_shift2]
  exact condStepSite_shift2 _ μ (σ 2) (η (σ 2))

/-- The fourth step of the path of an offset from the corner of a block ends at the site of
    the offset, in every order of the axes. -/
theorem pSite3_step_eq_blockSite {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    condStepSite (pSite3 (dblSite4D (Nf := Nf) x) η σ) (σ 3) (η (σ 3)) =
      blockSite4D (Nf := Nf) x η :=
  condStepSite_four_from_dbl x η σ

/-- The transverse path of an offset in the order `σ`, by its four steps. -/
theorem linFwdTrans_eq {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (z : Site4D N) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans A z η σ =
      linCondStep A z (σ 0) (η (σ 0)) + linCondStep A (pSite1 z η σ) (σ 1) (η (σ 1)) +
        linCondStep A (pSite2 z η σ) (σ 2) (η (σ 2)) +
        linCondStep A (pSite3 z η σ) (σ 3) (η (σ 3)) :=
  rfl

/-- **THE PATH OF ANY OFFSET IN ANY ORDER LESS THE TWO LINKS AT THE CORNER IS FOUR STEPS OF THE
    RIBBON.** -/
theorem linStapledPath_sub_corner_eq {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E)
    (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      ribbonTerm A (dblSite4D x) μ (σ 0) (η (σ 0)) +
        ribbonTerm A (pSite1 (dblSite4D x) η σ) μ (σ 1) (η (σ 1)) +
        ribbonTerm A (pSite2 (dblSite4D x) η σ) μ (σ 2) (η (σ 2)) +
        ribbonTerm A (pSite3 (dblSite4D x) η σ) μ (σ 3) (η (σ 3)) := by
  have hz : dblSite4D (Nf := Nf) (shiftSite4D x μ) =
      shiftSite4D (shiftSite4D (dblSite4D x) μ) μ := (shift2_dblSite4D_eq_cbh hNf x μ).symm
  have e : linStapledPath A (x, μ) η σ =
      linFwdTrans A (dblSite4D x) η σ + linLongTwoStep A (blockSite4D x η) μ -
        linFwdTrans A (dblSite4D (shiftSite4D x μ)) η σ := rfl
  rw [e, hz, linFwdTrans_eq, linFwdTrans_eq, pSite1_shift2, pSite2_shift2,
    pSite3_shift2, ← pSite3_step_eq_blockSite x η σ]
  unfold ribbonTerm pSite3 pSite2 pSite1
  abel

/-! ## Section 3. The ribbons at the corner of a block -/

/-- Along a path every axis is stepped once: the four ribbons of a path, all read at one
    site, are the sum over the axes. -/
theorem sum_corner_ribbons {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (z : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ribbonTerm A z μ (σ 0) (η (σ 0)) + ribbonTerm A z μ (σ 1) (η (σ 1)) +
        ribbonTerm A z μ (σ 2) (η (σ 2)) + ribbonTerm A z μ (σ 3) (η (σ 3)) =
      ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν) :=
  (Fin.sum_univ_four (fun i : Fin 4 ↦ ribbonTerm A z μ (σ i) (η (σ i)))).symm.trans
    (Equiv.sum_comp σ (fun ν : Fin 4 ↦ ribbonTerm A z μ ν (η ν)))

/-- The sum of the ribbons at one site does not read the flag of the axis `μ`. -/
theorem cornerSum_update {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (z : Site4D N) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η μ = false) :
    ∑ ν : Fin 4, ribbonTerm A z μ ν (Function.update η μ true ν) =
      ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν) := by
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases h : ν = μ
  · subst h
    rw [Function.update_self, hη, ribbonTerm_true, ribbonTerm_false, linOrientedCurl_self,
      linOrientedCurl_self, add_zero, neg_zero]
  · rw [Function.update_of_ne h]

/-- **THE TWO AVERAGES OF THE RIBBONS AT ONE SITE AGREE:** over the eight offsets of the face
    of `μ` with the weight `1/8` and over the sixteen offsets with the weight `1/16`. -/
theorem face_avg_cornerSum_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (z : Site4D N) (μ : Fin 4) :
    (1 / 8 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν) =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν) := by
  have h : ∑ η : Fin 4 → Bool, ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν) =
      ∑ η ∈ faceOffsets4D μ, ((∑ ν : Fin 4, ribbonTerm A z μ ν (η ν)) +
        ∑ ν : Fin 4, ribbonTerm A z μ ν (Function.update η μ true ν)) :=
    sum_cube_split μ (fun η : Fin 4 → Bool ↦ ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν))
  have h2 : ∑ η ∈ faceOffsets4D μ, ((∑ ν : Fin 4, ribbonTerm A z μ ν (η ν)) +
      ∑ ν : Fin 4, ribbonTerm A z μ ν (Function.update η μ true ν)) =
      (2 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ ν : Fin 4, ribbonTerm A z μ ν (η ν) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [cornerSum_update A z μ (Finset.mem_filter.mp hη).2, two_smul]
  rw [h, h2, smul_smul]
  norm_num

/-! ## Section 4. The stapled average less the sixteen-offset average -/

/-- The ribbons of three steps at the sites of a path, less the same ribbons at the first
    site. The path steps along `k0`, `k1`, `k2` when the flags `b0`, `b1`, `b2` are set, and
    the ribbons are those of the steps along `k1`, `k2`, `k3`. -/
def ribDiff3 {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E) (z : Site4D N)
    (μ k0 k1 k2 k3 : Fin 4) (b0 b1 b2 b3 : Bool) : E :=
  (ribbonTerm A (z + condStepVec k0 b0) μ k1 b1 - ribbonTerm A z μ k1 b1) +
    (ribbonTerm A (z + (condStepVec k0 b0 + condStepVec k1 b1)) μ k2 b2 -
      ribbonTerm A z μ k2 b2) +
    (ribbonTerm A (z + (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2)) μ k3 b3 -
      ribbonTerm A z μ k3 b3)

/-- The ribbons of the path of the offset `η` in the order `σ` from the site `z`, less the
    same ribbons at `z`. -/
def ribDiff {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E) (z : Site4D N)
    (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : E :=
  ribDiff3 A z μ (σ 0) (σ 1) (σ 2) (σ 3) (η (σ 0)) (η (σ 1)) (η (σ 2)) (η (σ 3))

/-- A path less the two links at the corner: the differences of its ribbons against the corner
    plus the sum over the axes of the ribbons at the corner. -/
theorem linStapledPath_sub_corner_eq_ribDiff {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      ribDiff A (dblSite4D (Nf := Nf) x) μ η σ +
        ∑ ν : Fin 4, ribbonTerm A (dblSite4D (Nf := Nf) x) μ ν (η ν) := by
  rw [linStapledPath_sub_corner_eq hNf, ← sum_corner_ribbons A (dblSite4D (Nf := Nf) x) μ η σ,
    pSite1_eq_add, pSite2_eq_add, pSite3_eq_add]
  unfold ribDiff ribDiff3
  abel

/-- The stapled average less the two links at the corner. -/
theorem stapAvg_sub_corner_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E)
    (x : Site4D Nc) (μ : Fin 4) :
    linStapledAvg (Nc := Nc) A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ribDiff A (dblSite4D (Nf := Nf) x) μ η σ +
        (1 / 8 : ℝ) • ∑ η ∈ faceOffsets4D μ,
          ∑ ν : Fin 4, ribbonTerm A (dblSite4D (Nf := Nf) x) μ ν (η ν) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard_face : (faceOffsets4D μ).card = 8 := card_faceOffsets4D μ
  have hc192 : (1 / 192 : ℝ) • (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) =
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, smul_smul]
    norm_num
  have hdiff : linStapledAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        (linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) := by
    unfold linStapledAvg
    simp only [Finset.sum_sub_distrib, smul_sub, hc192]
  have hin : ∀ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      (linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) =
      ∑ σ : Equiv.Perm (Fin 4), ribDiff A (dblSite4D (Nf := Nf) x) μ η σ +
        (24 : ℝ) • ∑ ν : Fin 4, ribbonTerm A (dblSite4D (Nf := Nf) x) μ ν (η ν) := by
    intro η _
    rw [Finset.sum_congr rfl fun σ _ ↦ linStapledPath_sub_corner_eq_ribDiff hNf A x μ η σ,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
      ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [hdiff, Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add,
    smul_smul]
  norm_num

/-- The sixteen-offset average less the two links at the corner. -/
theorem allOffsetsAvg_sub_corner_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) :
    allOffsetsAvg (Nc := Nc) A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, ribDiff A (dblSite4D (Nf := Nf) x) μ η 1 +
        (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool,
          ∑ ν : Fin 4, ribbonTerm A (dblSite4D (Nf := Nf) x) μ ν (η ν) := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hconst : (1 / 16 : ℝ) • (∑ _η : Fin 4 → Bool,
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) =
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ := by
    simp only [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul]
    norm_num
  have hdiff : allOffsetsAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool,
        (linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) := by
    rw [Finset.sum_sub_distrib, smul_sub, hconst]
    rfl
  rw [hdiff, Finset.sum_congr rfl fun η _ ↦ linStapledPath_sub_corner_eq_ribDiff hNf A x μ η 1,
    Finset.sum_add_distrib, smul_add]

/-- **THE STAPLED AVERAGE LESS THE SIXTEEN-OFFSET AVERAGE IS AN AVERAGE OF DIFFERENCES OF
    RIBBONS BETWEEN TWO SITES OF A BLOCK:** the ribbons at the corner cancel. -/
theorem stapAvg_sub_allOffsetsAvg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) :
    linStapledAvg (Nc := Nc) A (x, μ) - allOffsetsAvg (Nc := Nc) A (x, μ) =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ribDiff A (dblSite4D (Nf := Nf) x) μ η σ -
        (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, ribDiff A (dblSite4D (Nf := Nf) x) μ η 1 := by
  have h1 := stapAvg_sub_corner_eq hNf A x μ
  have h2 := allOffsetsAvg_sub_corner_eq hNf A x μ
  have h3 := face_avg_cornerSum_eq A (dblSite4D (Nf := Nf) x) μ
  have e : linStapledAvg (Nc := Nc) A (x, μ) - allOffsetsAvg (Nc := Nc) A (x, μ) =
      (linStapledAvg (Nc := Nc) A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) -
        (allOffsetsAvg (Nc := Nc) A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) := by abel
  rw [e, h1, h2, h3]
  abel

/-! ## Section 5. Norms of sums; the differences of a curl between two sites -/

theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h2, sq_nonneg (‖a‖ - ‖b‖)]

theorem norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [h2, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

/-- The squared norm of a sum over a finite set is at most the number of its members times
    the sum of the squared norms. -/
theorem norm_sum_sq_le_card_mul {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖v i‖)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h3.trans h2

/-- The squared norm of the average over the eight offsets of a face and the twenty-four
    orders is at most the average of the squared norms. -/
theorem norm_sq_avg192_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) (v : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → E) :
    ‖(1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), v η σ‖ ^ 2 ≤
      (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ‖v η σ‖ ^ 2 := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have e1 : ∑ q ∈ faceOffsets4D μ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      v q.1 q.2 = ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), v η σ :=
    Finset.sum_product' _ _ v
  have e2 : ∑ q ∈ faceOffsets4D μ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      ‖v q.1 q.2‖ ^ 2 = ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ‖v η σ‖ ^ 2 :=
    Finset.sum_product' _ _ (fun η σ ↦ ‖v η σ‖ ^ 2)
  have h := norm_sum_sq_le_card_mul
    (faceOffsets4D μ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))))
    (fun q : (Fin 4 → Bool) × Equiv.Perm (Fin 4) ↦ v q.1 q.2)
  rw [e1, e2, Finset.card_product, card_faceOffsets4D, Finset.card_univ, hcard_perm] at h
  have h3 : ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), v η σ‖ ^ 2 ≤
      192 * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ‖v η σ‖ ^ 2 := by
    have hc : ((8 * 24 : ℕ) : ℝ) = 192 := by norm_num
    rw [hc] at h
    exact h
  have h5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ (1 / 192) ^ 2)
  calc ‖(1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), v η σ‖ ^ 2
      = (1 / 192 : ℝ) ^ 2 *
          ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), v η σ‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
    _ ≤ (1 / 192 : ℝ) ^ 2 *
          (192 * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ‖v η σ‖ ^ 2) := h5
    _ = (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ‖v η σ‖ ^ 2 := by
        ring

/-- The squared norm of the difference of the oriented curl of the plane `(μ, ν)` between the
    sites `z + v` and `z`. -/
def curlJump {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (μ ν : Fin 4) (z v : Site4D N) : ℝ :=
  ‖linOrientedCurl A (z + v) μ ν - linOrientedCurl A z μ ν‖ ^ 2

/-- The difference of a step of the ribbon between two sites against the differences of the
    two oriented curls of the step. -/
theorem norm_sq_ribbonTerm_sub_le {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (z v : Site4D N) (μ ν : Fin 4) (b : Bool) :
    ‖ribbonTerm A (z + v) μ ν b - ribbonTerm A z μ ν b‖ ^ 2 ≤
      2 * curlJump A μ ν z v + 2 * curlJump A μ ν (z + unitSite μ) v := by
  unfold curlJump
  cases b
  · rw [ribbonTerm_false, ribbonTerm_false, sub_zero, norm_zero, zero_pow two_ne_zero]
    positivity
  · rw [ribbonTerm_true, ribbonTerm_true, add_right_comm z v (unitSite μ)]
    have e : -(linOrientedCurl A (z + v) μ ν + linOrientedCurl A (z + unitSite μ + v) μ ν) -
        -(linOrientedCurl A z μ ν + linOrientedCurl A (z + unitSite μ) μ ν) =
        -((linOrientedCurl A (z + v) μ ν - linOrientedCurl A z μ ν) +
          (linOrientedCurl A (z + unitSite μ + v) μ ν -
            linOrientedCurl A (z + unitSite μ) μ ν)) := by abel
    rw [e, norm_neg]
    exact norm_add_sq_le_two _ _

theorem curlJump_add_le {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (μ ν : Fin 4) (z u v : Site4D N) :
    curlJump A μ ν z (u + v) ≤ 2 * curlJump A μ ν z u + 2 * curlJump A μ ν (z + u) v := by
  unfold curlJump
  have e : linOrientedCurl A (z + (u + v)) μ ν - linOrientedCurl A z μ ν =
      (linOrientedCurl A (z + u) μ ν - linOrientedCurl A z μ ν) +
        (linOrientedCurl A (z + u + v) μ ν - linOrientedCurl A (z + u) μ ν) := by
    rw [← add_assoc]
    abel
  rw [e]
  exact norm_add_sq_le_two _ _

theorem curlJump_add_add_le {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (μ ν : Fin 4) (z u v t : Site4D N) :
    curlJump A μ ν z (u + v + t) ≤
      3 * (curlJump A μ ν z u + curlJump A μ ν (z + u) v + curlJump A μ ν (z + u + v) t) := by
  unfold curlJump
  have e : linOrientedCurl A (z + (u + v + t)) μ ν - linOrientedCurl A z μ ν =
      (linOrientedCurl A (z + u) μ ν - linOrientedCurl A z μ ν) +
        (linOrientedCurl A (z + u + v) μ ν - linOrientedCurl A (z + u) μ ν) +
        (linOrientedCurl A (z + u + v + t) μ ν - linOrientedCurl A (z + u + v) μ ν) := by
    rw [← add_assoc, ← add_assoc]
    abel
  rw [e]
  exact norm_add_three_sq_le _ _ _

/-- The sum over the sites of the squared first difference along `k` of the oriented curl of
    the plane `(μ, ν)`. -/
def curlDiffSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (A : Link4D N → E) (k μ ν : Fin 4) : ℝ :=
  ∑ y : Site4D N, ‖curlDiff A k μ ν y‖ ^ 2

theorem curlDiffSq_nonneg {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) (k μ ν : Fin 4) : 0 ≤ curlDiffSq A k μ ν :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A map of the coarse sites into the fine sites whose translates meet every fine site at
    most once: the sum of a function that is not negative over the translated image is at
    most its sum over the fine sites. -/
def Sparse {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (p : Site4D Nc → Site4D Nf) : Prop :=
  ∀ g : Site4D Nf → ℝ, (∀ y, 0 ≤ g y) → ∀ v : Site4D Nf,
    ∑ x : Site4D Nc, g (p x + v) ≤ ∑ y : Site4D Nf, g y

theorem sparse_dbl {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Sparse (fun x : Site4D Nc ↦ dblSite4D (Nf := Nf) x) :=
  fun g hg v ↦ sum_dblSite_add_le hNf g hg v

theorem sparse_add {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {p : Site4D Nc → Site4D Nf} (hp : Sparse p) (u : Site4D Nf) :
    Sparse (fun x : Site4D Nc ↦ p x + u) := by
  intro g hg v
  have h := hp g hg (u + v)
  simpa only [add_assoc] using h

/-- One conditional step: the jumps of a curl over the image of a sparse map are at most the
    squared first differences of the curl along the direction of the step. -/
theorem sum_curlJump_one_le {E : Type*} [NormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {p : Site4D Nc → Site4D Nf} (hp : Sparse p)
    (A : Link4D Nf → E) (μ ν k : Fin 4) (b : Bool) :
    ∑ x : Site4D Nc, curlJump A μ ν (p x) (condStepVec k b) ≤ curlDiffSq A k μ ν := by
  cases b
  · have h0 : ∀ x : Site4D Nc, curlJump A μ ν (p x) (condStepVec k false) = 0 := fun x ↦ by
      unfold curlJump
      have e : (condStepVec k false : Site4D Nf) = 0 := rfl
      rw [e, add_zero, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ h0 x, Finset.sum_const_zero]
    exact curlDiffSq_nonneg A k μ ν
  · have h := hp (fun y : Site4D Nf ↦ ‖curlDiff A k μ ν y‖ ^ 2) (fun _ ↦ sq_nonneg _) 0
    simp only [add_zero] at h
    exact h

theorem sum_curlJump_two_le {E : Type*} [NormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {p : Site4D Nc → Site4D Nf} (hp : Sparse p)
    (A : Link4D Nf → E) (μ ν k0 k1 : Fin 4) (b0 b1 : Bool) :
    ∑ x : Site4D Nc, curlJump A μ ν (p x) (condStepVec k0 b0 + condStepVec k1 b1) ≤
      2 * (curlDiffSq A k0 μ ν + curlDiffSq A k1 μ ν) := by
  have h0 := sum_curlJump_one_le hp A μ ν k0 b0
  have h1 := sum_curlJump_one_le (sparse_add hp (condStepVec k0 b0)) A μ ν k1 b1
  have hs := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦
      curlJump_add_le A μ ν (p x) (condStepVec k0 b0) (condStepVec k1 b1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  linarith [hs, h0, h1]

theorem sum_curlJump_three_le {E : Type*} [NormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {p : Site4D Nc → Site4D Nf} (hp : Sparse p)
    (A : Link4D Nf → E) (μ ν k0 k1 k2 : Fin 4) (b0 b1 b2 : Bool) :
    ∑ x : Site4D Nc, curlJump A μ ν (p x)
        (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2) ≤
      3 * (curlDiffSq A k0 μ ν + curlDiffSq A k1 μ ν + curlDiffSq A k2 μ ν) := by
  have h0 := sum_curlJump_one_le hp A μ ν k0 b0
  have h1 := sum_curlJump_one_le (sparse_add hp (condStepVec k0 b0)) A μ ν k1 b1
  have h2 := sum_curlJump_one_le
    (sparse_add (sparse_add hp (condStepVec k0 b0)) (condStepVec k1 b1)) A μ ν k2 b2
  have hs := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦
      curlJump_add_add_le A μ ν (p x) (condStepVec k0 b0) (condStepVec k1 b1)
        (condStepVec k2 b2)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  linarith [hs, h0, h1, h2]

/-- The differences of the ribbons of three steps against the corner, summed over the blocks,
    against the squared first differences of the curls. -/
theorem sum_ribDiff3_sq_le {E : Type*} [NormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (μ k0 k1 k2 k3 : Fin 4) (b0 b1 b2 b3 : Bool) :
    ∑ x : Site4D Nc, ‖ribDiff3 A (dblSite4D (Nf := Nf) x) μ k0 k1 k2 k3 b0 b1 b2 b3‖ ^ 2 ≤
      12 * curlDiffSq A k0 μ k1 + 24 * (curlDiffSq A k0 μ k2 + curlDiffSq A k1 μ k2) +
        36 * (curlDiffSq A k0 μ k3 + curlDiffSq A k1 μ k3 + curlDiffSq A k2 μ k3) := by
  have hp0 : Sparse (fun x : Site4D Nc ↦ dblSite4D (Nf := Nf) x) := sparse_dbl hNf
  have hp1 : Sparse (fun x : Site4D Nc ↦ dblSite4D (Nf := Nf) x + unitSite μ) :=
    sparse_add hp0 (unitSite μ)
  have a0 := sum_curlJump_one_le hp0 A μ k1 k0 b0
  have a1 := sum_curlJump_one_le hp1 A μ k1 k0 b0
  have c0 := sum_curlJump_two_le hp0 A μ k2 k0 k1 b0 b1
  have c1 := sum_curlJump_two_le hp1 A μ k2 k0 k1 b0 b1
  have d0 := sum_curlJump_three_le hp0 A μ k3 k0 k1 k2 b0 b1 b2
  have d1 := sum_curlJump_three_le hp1 A μ k3 k0 k1 k2 b0 b1 b2
  have hx : ∀ x : Site4D Nc,
      ‖ribDiff3 A (dblSite4D (Nf := Nf) x) μ k0 k1 k2 k3 b0 b1 b2 b3‖ ^ 2 ≤
        3 * ((2 * curlJump A μ k1 (dblSite4D (Nf := Nf) x) (condStepVec k0 b0) +
              2 * curlJump A μ k1 (dblSite4D (Nf := Nf) x + unitSite μ)
                (condStepVec k0 b0)) +
            (2 * curlJump A μ k2 (dblSite4D (Nf := Nf) x)
                (condStepVec k0 b0 + condStepVec k1 b1) +
              2 * curlJump A μ k2 (dblSite4D (Nf := Nf) x + unitSite μ)
                (condStepVec k0 b0 + condStepVec k1 b1)) +
            (2 * curlJump A μ k3 (dblSite4D (Nf := Nf) x)
                (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2) +
              2 * curlJump A μ k3 (dblSite4D (Nf := Nf) x + unitSite μ)
                (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2))) := by
    intro x
    unfold ribDiff3
    have h := norm_add_three_sq_le
      (ribbonTerm A (dblSite4D (Nf := Nf) x + condStepVec k0 b0) μ k1 b1 -
        ribbonTerm A (dblSite4D (Nf := Nf) x) μ k1 b1)
      (ribbonTerm A (dblSite4D (Nf := Nf) x + (condStepVec k0 b0 + condStepVec k1 b1)) μ k2 b2 -
        ribbonTerm A (dblSite4D (Nf := Nf) x) μ k2 b2)
      (ribbonTerm A (dblSite4D (Nf := Nf) x +
          (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2)) μ k3 b3 -
        ribbonTerm A (dblSite4D (Nf := Nf) x) μ k3 b3)
    have e1 := norm_sq_ribbonTerm_sub_le A (dblSite4D (Nf := Nf) x) (condStepVec k0 b0) μ k1 b1
    have e2 := norm_sq_ribbonTerm_sub_le A (dblSite4D (Nf := Nf) x)
      (condStepVec k0 b0 + condStepVec k1 b1) μ k2 b2
    have e3 := norm_sq_ribbonTerm_sub_le A (dblSite4D (Nf := Nf) x)
      (condStepVec k0 b0 + condStepVec k1 b1 + condStepVec k2 b2) μ k3 b3
    linarith [h, e1, e2, e3]
  have hs := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hx x
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith [hs, a0, a1, c0, c1, d0, d1]

/-- **THE DIFFERENCES OF THE RIBBONS OF A PATH AGAINST THE CORNER, SUMMED OVER THE BLOCKS,** are
    at most `36` times the sum of the squared first differences of the curls of the planes of
    `μ`, for every offset and every order of the axes. -/
theorem sum_ribDiff_sq_le {E : Type*} [NormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ∑ x : Site4D Nc, ‖ribDiff A (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 ≤
      36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν := by
  have h := sum_ribDiff3_sq_le (Nc := Nc) hNf A μ (σ 0) (σ 1) (σ 2) (σ 3) (η (σ 0)) (η (σ 1))
    (η (σ 2)) (η (σ 3))
  have hre : ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν =
      ∑ i : Fin 4, ∑ j : Fin 4, curlDiffSq A (σ j) μ (σ i) :=
    calc ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν
        = ∑ i : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ (σ i) :=
          (Equiv.sum_comp σ (fun ν : Fin 4 ↦ ∑ k : Fin 4, curlDiffSq A k μ ν)).symm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, curlDiffSq A (σ j) μ (σ i) :=
          Finset.sum_congr rfl fun i _ ↦
            (Equiv.sum_comp σ (fun k : Fin 4 ↦ curlDiffSq A k μ (σ i))).symm
  have hnn : ∀ i j : Fin 4, 0 ≤ curlDiffSq A (σ j) μ (σ i) := fun i j ↦
    curlDiffSq_nonneg A (σ j) μ (σ i)
  rw [hre]
  simp only [Fin.sum_univ_four]
  unfold ribDiff
  linarith [h, hnn 0 0, hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 0, hnn 1 1, hnn 1 2, hnn 1 3,
    hnn 2 0, hnn 2 1, hnn 2 2, hnn 2 3, hnn 3 0, hnn 3 1, hnn 3 2, hnn 3 3]

/-! ## Section 6. The bound -/

/-- The squared differences of the two averages over the coarse links of one direction. -/
theorem sum_site_stap_sub_allOffsets_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) (μ : Fin 4) :
    ∑ x : Site4D Nc,
        ‖linStapledAvg (Nc := Nc) A (x, μ) - allOffsetsAvg (Nc := Nc) A (x, μ)‖ ^ 2 ≤
      144 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hpt : ∀ x : Site4D Nc,
      ‖linStapledAvg (Nc := Nc) A (x, μ) - allOffsetsAvg (Nc := Nc) A (x, μ)‖ ^ 2 ≤
        2 * ((1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            ‖ribDiff A (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2) +
          2 * ((1 / 16 : ℝ) * ∑ η : Fin 4 → Bool,
            ‖ribDiff A (dblSite4D (Nf := Nf) x) μ η 1‖ ^ 2) := by
    intro x
    rw [stapAvg_sub_allOffsetsAvg_eq hNf, sub_eq_add_neg]
    have h1 := norm_add_sq_le_two
      ((1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ribDiff A (dblSite4D (Nf := Nf) x) μ η σ)
      (-((1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, ribDiff A (dblSite4D (Nf := Nf) x) μ η 1))
    rw [norm_neg] at h1
    have h2 := norm_sq_avg192_le μ
      (fun η σ ↦ ribDiff A (dblSite4D (Nf := Nf) x) μ η σ)
    have h3 := norm_sq_avg16_le
      (fun η : Fin 4 → Bool ↦ ribDiff A (dblSite4D (Nf := Nf) x) μ η 1)
    linarith [h1, h2, h3]
  have hA : ∑ x : Site4D Nc, ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      ‖ribDiff A (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 ≤
      192 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) := by
    have hη : ∀ η ∈ faceOffsets4D μ, ∑ x : Site4D Nc, ∑ σ : Equiv.Perm (Fin 4),
        ‖ribDiff A (dblSite4D (Nf := Nf) x) μ η σ‖ ^ 2 ≤
        24 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) := by
      intro η _
      have hc : ∑ _σ : Equiv.Perm (Fin 4), 36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν =
          24 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_perm, nsmul_eq_mul, Nat.cast_ofNat]
      refine le_of_eq_of_le Finset.sum_comm ?_
      exact (Finset.sum_le_sum fun σ _ ↦ sum_ribDiff_sq_le hNf A μ η σ).trans (le_of_eq hc)
    have hc8 : ∑ _η ∈ faceOffsets4D μ,
        24 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) =
        192 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) := by
      rw [Finset.sum_const, card_faceOffsets4D, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    refine le_of_eq_of_le Finset.sum_comm ?_
    exact (Finset.sum_le_sum hη).trans (le_of_eq hc8)
  have hB : ∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖ribDiff A (dblSite4D (Nf := Nf) x) μ η 1‖ ^ 2 ≤
      16 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) := by
    have hc : ∑ _η : Fin 4 → Bool, 36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν =
        16 * (36 * ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν) := by
      rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, Nat.cast_ofNat]
    refine le_of_eq_of_le Finset.sum_comm ?_
    exact (Finset.sum_le_sum fun η _ ↦ sum_ribDiff_sq_le hNf A μ η 1).trans (le_of_eq hc)
  have hs := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hpt x
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith [hs, hA, hB]

/-- The sum of the squared first differences of the curls by the directions of the plane. -/
theorem gradCurlForm_eq_sum_curlDiffSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    gradCurlForm A = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin 4, curlDiffSq A k μ ν := by
  unfold gradCurlForm curlDiffSq
  calc ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N, ‖curlDiff A k a b y‖ ^ 2
      = ∑ a : Fin 4, ∑ k : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N, ‖curlDiff A k a b y‖ ^ 2 :=
        Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ y : Site4D N, ‖curlDiff A k a b y‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- **THE STAPLED AVERAGE AGAINST THE SIXTEEN-OFFSET AVERAGE BY THE FIRST DIFFERENCES OF THE
    CURLS.** For a lattice and the lattice of the doubled sides and every fine link field:
    `linkNormSq (stapAvg A - allOffsetsAvg A) ≤ 144 * gradCurlForm A`. -/
theorem linkNormSq_stapAvg_sub_allOffsetsAvg_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ≤
      144 * gradCurlForm A := by
  have e : linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) =
      ∑ μ : Fin 4, ∑ x : Site4D Nc,
        ‖linStapledAvg (Nc := Nc) A (x, μ) - allOffsetsAvg (Nc := Nc) A (x, μ)‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun ℓ : Link4D Nc ↦
      ‖(stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ℓ‖ ^ 2)
  rw [e, gradCurlForm_eq_sum_curlDiffSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ sum_site_stap_sub_allOffsets_sq_le hNf A μ

end

end Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D
