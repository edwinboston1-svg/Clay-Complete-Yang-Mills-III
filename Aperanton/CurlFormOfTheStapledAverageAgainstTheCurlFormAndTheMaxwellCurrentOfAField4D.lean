/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D
/-!
# The curl form of the stapled average against the curl form and the Maxwell current of a field

Namespace
`Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`linPlaqCurl` of root 485; `blockSite4D` of root 469; `allOffsetsAvg`, `shiftedDecimation`,
`linPlaqCurl_allOffsetsAvg_eq`, `linPlaqCurl_shiftedDecimation_eq`, `sum_blockSite_add`,
`norm_sq_avg16_le`, `norm_add_four_sq_le`, `coarseCurlForm` of root 2466;
`coarseCurlForm_allOffsetsAvg_le`, `coarseCurlForm_le_linkNormSq`, `linPlaqCurl_add_fields` of
root 2474; `stapAvg` of root 2477; `linkPair`, `curlPair` of root 2499; `two_linkPair_le` of
root 2524; `linkNormSq` of root 2417; `maxwellCur`, `linkPair_maxwellCur`, `eq_maxwellCur`,
`gradCurlForm`, `gradCurlPlaq`, `two_mul_linkNormSq_maxwellCur`, `linkNormSq_eq_gradCurlPlaq`
of the module of the lattice identity; `linkNormSq_stapAvg_sub_allOffsetsAvg_le`,
`norm_add_sq_le_two` of the module of the two averages.

## What it proves

1. `plaqDiff A k pq y` (the first difference along the direction `k` of the curl of the plane
   `pq` at the site `y`), `gradCurlPlaq_eq_sum_plaqDiff`, `blockSite4D_add_unitSite`,
   `linPlaqCurl_shiftedDecimation_sub_eq`: the first difference along a coarse direction of the
   curl of the decimation at an offset is a sum of eight first differences of the fine curls:
   the four squares of the sheet, each over two fine steps.
2. `norm_add_eight_sq_le`, `norm_sq_shiftedDecimation_sub_le`,
   `norm_sq_plaqDiff_allOffsetsAvg_le`, `sum_site_plaqDiff_allOffsetsAvg_sq_le`,
   `gradCurlPlaq_allOffsetsAvg_le`: THE SIXTEEN-OFFSET AVERAGE AND THE FIRST DIFFERENCES OF THE
   CURLS:

       gradCurlPlaq (allOffsetsAvg A) ≤ 4 * gradCurlPlaq A,

   and `linkNormSq_maxwellCur_allOffsetsAvg_le`: the squared norm of the Maxwell current of the
   sixteen-offset average is at most four times that of the Maxwell current of the field.
3. `coarseCurlForm_add_eq`: the curl form of a sum of two fields is the sum of the two curl
   forms and twice the pairing of the curls.
4. `coarseCurlForm_stapAvg_le_maxwellCur`, `coarseCurlForm_stapAvg_le_add`,
   `coarseCurlForm_stapAvg_le_gradCurlForm`: THE ONE-STEP COMPARISON. For a lattice and the
   lattice of the doubled sides, every fine link field `A` with values in a real inner product
   space and every current `h` that pairs with every link field as the curls of `A` pair with
   its curls:

       coarseCurlForm (stapAvg A) ≤ coarseCurlForm A + 6980 * linkNormSq h,

   and the same with `3490 * gradCurlForm A` in the place of the last term.

## From which hypotheses

None beyond the doubling of the sides (`Nf μ = 2 * Nc μ`) and the pairings of `h` (which fix
`h`: it is `maxwellCur A`).

## The row

Root 2477 bounds the curl form of the iterated stapled reading of a field by `505586` times
the curl form of the field at every depth (`seqStap_curl_le_of_contraction`; the contraction of
the stapled average modulo gradients at the constant `17/36` is its hypothesis); root 2474
holds `coarseCurlForm (allOffsetsAvg A) ≤ coarseCurlForm A`, with the constant one, for the
sixteen-offset average; root 2590 holds an exact right inverse of the stapled average with four
times the curl form. No statement of the library compares the curl form of the STAPLED average
with the curl form of the field at the constant one (a search by conclusion over 356371
statements on 2026-12-25 finds none). Here the stapled average is the sixteen-offset average
plus a difference field; the difference field is bounded by the first differences of the curls
(the module of the two averages), the pairing of the curls of the two is the pairing of the
Maxwell current of the sixteen-offset average with the difference field, and by the lattice
identity both norms are multiples of `linkNormSq h`.

## The constants at the values the hypotheses force

`6980 = 68 + 6912`: `68 = 8 * 4 + 288 / 8` bounds twice the pairing (the current of the
sixteen-offset average at most `4 * linkNormSq h`, the difference field at most
`288 * linkNormSq h`, the weight `8` in the inequality of the two squares) and
`6912 = 24 * 288` bounds the curl form of the difference field. On a plane wave of the wave
vector `p` the term `linkNormSq h` is of the order `|p|^2` times the curl form, so the added
term is small against `coarseCurlForm A` only for `|p|^2` below about `1 / 6980`: the constant
is a finite number for the sums over the levels of a ladder and is not sharp. A floating-point
check (`proofplan_1219/hb/curl1/desk_curl1.L3.out`, fine side 6, one random field and four
plane waves) reads `(coarseCurlForm (stapAvg A) - coarseCurlForm A) / linkNormSq h` between
`-0.44` and `-0.10`: in those samples the stapled average lowers the curl form and the added
term is not needed.

## The controls

At the desk. `A` a gradient: the stapled average of a gradient is a gradient
(`stapAvg_latticeGrad` of root 2477), both curl forms and the current vanish, and the statement
reads `0 ≤ 0`. A field with `linkNormSq h = 0`: by the lattice identity its curls are constant,
and the curls of a link field of the torus sum to zero over every plane, so they vanish; the
statement then reads `coarseCurlForm (stapAvg A) ≤ 0`: the stapled average of a field with no
curl (a gradient plus a constant field) has no curl.

## The field it works towards

The classical clause of the class of a level (`wall2_1221/PLAN.md` sections 24.65 and 24.67
item 2). The next statement, which this module does not hold: with the exact law of the pull
of a current (root 2588), a bound of the dual of the form of `J` block steps by the Coulomb
form plus a multiple of `linkNormSq h` at every depth, and from it the form of `J` block steps
from below by the curl form with the coefficient one less a multiple of the squared norm of
the Maxwell current (root 2524 holds it with the coefficient `1 - s` for every `s > 0`). The
chart modulus of the weight of every level reads that bound, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). The module concludes no clause of
the class.
-/

set_option autoImplicit false

namespace Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
open Aperanton.StapledAverageAgainstTheSixteenOffsetAverageByTheFirstDifferencesOfTheCurls4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open private shift2_blockSite4D_cbh
  from Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D

/-! ## Section 1. The first differences of the curl of the decimation at an offset -/

/-- The first difference along the direction `k` of the curl of the plane `pq` at the site
    `y`. -/
def plaqDiff {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E) (k : Fin 4)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (y : Site4D N) : E :=
  linPlaqCurl A (y + unitSite k, pq) - linPlaqCurl A (y, pq)

theorem gradCurlPlaq_eq_sum_plaqDiff {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    gradCurlPlaq A = ∑ k : Fin 4, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ y : Site4D N, ‖plaqDiff A k pq y‖ ^ 2 :=
  rfl

/-- The site of an offset in the block of the next coarse site along `k` is two fine steps
    along `k` from the site of the offset in the block. -/
theorem blockSite4D_add_unitSite {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (k : Fin 4) (η : Fin 4 → Bool) :
    blockSite4D (Nf := Nf) (x + unitSite k) η =
      blockSite4D (Nf := Nf) x η + unitSite k + unitSite k := by
  have h := shift2_blockSite4D_cbh hNf x k η
  rw [shiftSite4D_eq_add_unitSite, shiftSite4D_eq_add_unitSite,
    shiftSite4D_eq_add_unitSite] at h
  exact h.symm

/-- **THE FIRST DIFFERENCE OF THE CURL OF THE DECIMATION AT AN OFFSET** along a coarse direction
    is the sum of eight first differences of the fine curls: the four squares of the sheet,
    each over two fine steps. -/
theorem linPlaqCurl_shiftedDecimation_sub_eq {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (η : Fin 4 → Bool) (A : Link4D Nf → E) (x : Site4D Nc) (k : Fin 4)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x + unitSite k, pq) -
        linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq) =
      (plaqDiff A k pq (blockSite4D x η) +
          plaqDiff A k pq (blockSite4D x η + unitSite k)) +
        (plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1) +
          plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite k)) +
        (plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2) +
          plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2 + unitSite k)) +
        (plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2) +
          plaqDiff A k pq
            (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2 + unitSite k)) := by
  rw [linPlaqCurl_shiftedDecimation_eq hNf, linPlaqCurl_shiftedDecimation_eq hNf,
    blockSite4D_add_unitSite hNf]
  unfold plaqDiff
  have e1 : blockSite4D (Nf := Nf) x η + unitSite k + unitSite k + unitSite pq.1.1 =
      blockSite4D (Nf := Nf) x η + unitSite pq.1.1 + unitSite k + unitSite k := by abel
  have e2 : blockSite4D (Nf := Nf) x η + unitSite k + unitSite k + unitSite pq.1.2 =
      blockSite4D (Nf := Nf) x η + unitSite pq.1.2 + unitSite k + unitSite k := by abel
  have e3 : blockSite4D (Nf := Nf) x η + unitSite k + unitSite k + unitSite pq.1.1 +
        unitSite pq.1.2 =
      blockSite4D (Nf := Nf) x η + unitSite pq.1.1 + unitSite pq.1.2 + unitSite k +
        unitSite k := by abel
  rw [e3, e1, e2]
  abel

/-! ## Section 2. The sixteen-offset average and the first differences of the curls -/

theorem norm_add_eight_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g h : E) :
    ‖(a + b) + (c + d) + (e + f) + (g + h)‖ ^ 2 ≤
      8 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2 + ‖f‖ ^ 2 + ‖g‖ ^ 2 +
        ‖h‖ ^ 2) := by
  have h4 := norm_add_four_sq_le (a + b) (c + d) (e + f) (g + h)
  have h1 := norm_add_sq_le_two a b
  have h2 := norm_add_sq_le_two c d
  have h3 := norm_add_sq_le_two e f
  have h5 := norm_add_sq_le_two g h
  linarith [h4, h1, h2, h3, h5]

/-- The first difference of the curl of the decimation at an offset, squared, against the
    eight first differences of the fine curls. -/
theorem norm_sq_shiftedDecimation_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (η : Fin 4 → Bool) (A : Link4D Nf → E) (x : Site4D Nc) (k : Fin 4)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ‖linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x + unitSite k, pq) -
        linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq)‖ ^ 2 ≤
      8 * (‖plaqDiff A k pq (blockSite4D x η)‖ ^ 2 +
        ‖plaqDiff A k pq (blockSite4D x η + unitSite k)‖ ^ 2 +
        ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1)‖ ^ 2 +
        ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite k)‖ ^ 2 +
        ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2)‖ ^ 2 +
        ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2 + unitSite k)‖ ^ 2 +
        ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2)‖ ^ 2 +
        ‖plaqDiff A k pq
          (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2 + unitSite k)‖ ^ 2) := by
  rw [linPlaqCurl_shiftedDecimation_sub_eq hNf]
  exact norm_add_eight_sq_le _ _ _ _ _ _ _ _

/-- The first difference of the curl of the sixteen-offset average at a coarse site, squared,
    against the first differences of the fine curls over the block. -/
theorem norm_sq_plaqDiff_allOffsetsAvg_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) (x : Site4D Nc) (k : Fin 4)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ‖plaqDiff (allOffsetsAvg (Nc := Nc) A) k pq x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ η : Fin 4 → Bool,
        (‖plaqDiff A k pq (blockSite4D x η)‖ ^ 2 +
          ‖plaqDiff A k pq (blockSite4D x η + unitSite k)‖ ^ 2 +
          ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1)‖ ^ 2 +
          ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite k)‖ ^ 2 +
          ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2)‖ ^ 2 +
          ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2 + unitSite k)‖ ^ 2 +
          ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2)‖ ^ 2 +
          ‖plaqDiff A k pq
            (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2 + unitSite k)‖ ^ 2) := by
  have e : plaqDiff (allOffsetsAvg (Nc := Nc) A) k pq x =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool,
        (linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x + unitSite k, pq) -
          linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq)) := by
    unfold plaqDiff
    rw [linPlaqCurl_allOffsetsAvg_eq, linPlaqCurl_allOffsetsAvg_eq, Finset.sum_sub_distrib,
      smul_sub]
  rw [e]
  have hJ := norm_sq_avg16_le (fun η : Fin 4 → Bool ↦
    linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x + unitSite k, pq) -
      linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq))
  have hs := Finset.sum_le_sum fun (η : Fin 4 → Bool)
    (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦
      norm_sq_shiftedDecimation_sub_le hNf η A x k pq
  rw [← Finset.mul_sum] at hs
  linarith [hJ, hs]

/-- The squared first differences of the curl of the sixteen-offset average along one coarse
    direction and for one plane, summed over the coarse sites. -/
theorem sum_site_plaqDiff_allOffsetsAvg_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) (k : Fin 4)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ∑ x : Site4D Nc, ‖plaqDiff (allOffsetsAvg (Nc := Nc) A) k pq x‖ ^ 2 ≤
      4 * ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 := by
  have k0 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 := by
    have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2) 0
    simpa only [add_zero] using h
  have k1 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η + unitSite k)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 :=
    sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2) (unitSite k)
  have k2 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 :=
    sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2) (unitSite pq.1.1)
  have k3 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite k)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 := by
    have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2)
      (unitSite pq.1.1 + unitSite k)
    simpa only [← add_assoc] using h
  have k4 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 :=
    sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2) (unitSite pq.1.2)
  have k5 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.2 + unitSite k)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 := by
    have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2)
      (unitSite pq.1.2 + unitSite k)
    simpa only [← add_assoc] using h
  have k6 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 := by
    have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2)
      (unitSite pq.1.1 + unitSite pq.1.2)
    simpa only [← add_assoc] using h
  have k7 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      ‖plaqDiff A k pq
        (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2 + unitSite k)‖ ^ 2) =
      ∑ y : Site4D Nf, ‖plaqDiff A k pq y‖ ^ 2 := by
    have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖plaqDiff A k pq y‖ ^ 2)
      (unitSite pq.1.1 + unitSite pq.1.2 + unitSite k)
    simpa only [← add_assoc] using h
  have hsum := Finset.sum_le_sum fun (x : Site4D Nc)
    (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦
      norm_sq_plaqDiff_allOffsetsAvg_le hNf A x k pq
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [k0, k1, k2, k3, k4, k5, k6, k7] at hsum
  linarith [hsum]

/-- **THE SIXTEEN-OFFSET AVERAGE AND THE FIRST DIFFERENCES OF THE CURLS.** The sum of the squared
    first differences of the curls of the sixteen-offset average of a fine field is at most
    four times that of the field. -/
theorem gradCurlPlaq_allOffsetsAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    gradCurlPlaq (allOffsetsAvg (Nc := Nc) A) ≤ 4 * gradCurlPlaq A := by
  rw [gradCurlPlaq_eq_sum_plaqDiff, gradCurlPlaq_eq_sum_plaqDiff, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun pq _ ↦ sum_site_plaqDiff_allOffsetsAvg_sq_le hNf A k pq

/-- The squared norm of the Maxwell current of the sixteen-offset average is at most four
    times that of the Maxwell current of the field. -/
theorem linkNormSq_maxwellCur_allOffsetsAvg_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    linkNormSq (maxwellCur (allOffsetsAvg (Nc := Nc) A)) ≤
      4 * linkNormSq (maxwellCur A) := by
  have hV : linkNormSq (maxwellCur (allOffsetsAvg (Nc := Nc) A)) =
      gradCurlPlaq (allOffsetsAvg (Nc := Nc) A) :=
    linkNormSq_eq_gradCurlPlaq (linkPair_maxwellCur (allOffsetsAvg (Nc := Nc) A))
  have hp : linkNormSq (maxwellCur A) = gradCurlPlaq A :=
    linkNormSq_eq_gradCurlPlaq (linkPair_maxwellCur A)
  have h4 := gradCurlPlaq_allOffsetsAvg_le (Nc := Nc) hNf A
  linarith [hV, hp, h4]

/-! ## Section 3. The one-step comparison -/

/-- The curl form of a sum of two fields. -/
theorem coarseCurlForm_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u v : Link4D N → E) :
    coarseCurlForm (u + v) = coarseCurlForm u + 2 * curlPair u v + coarseCurlForm v := by
  unfold coarseCurlForm curlPair
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_add_fields, norm_add_sq_real]

/-- **THE ONE-STEP COMPARISON, WITH THE MAXWELL CURRENT WRITTEN OUT.** The curl form of the
    stapled average of a fine field is at most the curl form of the field plus `6980` times
    the squared norm of its Maxwell current. -/
theorem coarseCurlForm_stapAvg_le_maxwellCur {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    coarseCurlForm (stapAvg (Nc := Nc) A) ≤
      coarseCurlForm A + 6980 * linkNormSq (maxwellCur A) := by
  have hn : 2 * linkNormSq (maxwellCur A) = gradCurlForm A := two_mul_linkNormSq_maxwellCur A
  have hD := linkNormSq_stapAvg_sub_allOffsetsAvg_le (Nc := Nc) hNf A
  have hV4 := linkNormSq_maxwellCur_allOffsetsAvg_le (Nc := Nc) hNf A
  have hsplit : stapAvg (Nc := Nc) A =
      allOffsetsAvg (Nc := Nc) A +
        (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) := by
    abel
  have hexp := coarseCurlForm_add_eq (allOffsetsAvg (Nc := Nc) A)
    (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A)
  rw [← hsplit] at hexp
  have hcross : 2 * curlPair (allOffsetsAvg (Nc := Nc) A)
      (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ≤
      8 * linkNormSq (maxwellCur (allOffsetsAvg (Nc := Nc) A)) +
        linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) / 8 := by
    rw [← linkPair_maxwellCur]
    exact two_linkPair_le (by norm_num) _ _
  have hDc := coarseCurlForm_le_linkNormSq
    (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A)
  have hVc := coarseCurlForm_allOffsetsAvg_le (Nc := Nc) hNf A
  rw [hexp]
  linarith [hcross, hDc, hVc, hD, hV4, hn]

/-- **THE ONE-STEP COMPARISON.** For a lattice and the lattice of the doubled sides, every fine
    link field `A` and every current `h` that pairs with every link field as the curls of `A`
    pair with its curls:
    `coarseCurlForm (stapAvg A) ≤ coarseCurlForm A + 6980 * linkNormSq h`. -/
theorem coarseCurlForm_stapAvg_le_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h A : Link4D Nf → E}
    (hh : ∀ B : Link4D Nf → E, linkPair h B = curlPair A B) :
    coarseCurlForm (stapAvg (Nc := Nc) A) ≤ coarseCurlForm A + 6980 * linkNormSq h := by
  have e : h = maxwellCur A := eq_maxwellCur hh
  rw [e]
  exact coarseCurlForm_stapAvg_le_maxwellCur hNf A

/-- The one-step comparison with the sum of the squared first differences of the curls. -/
theorem coarseCurlForm_stapAvg_le_gradCurlForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    coarseCurlForm (stapAvg (Nc := Nc) A) ≤ coarseCurlForm A + 3490 * gradCurlForm A := by
  have hn : 2 * linkNormSq (maxwellCur A) = gradCurlForm A := two_mul_linkNormSq_maxwellCur A
  have h := coarseCurlForm_stapAvg_le_maxwellCur (Nc := Nc) hNf A
  linarith [h, hn]

end

end Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D
