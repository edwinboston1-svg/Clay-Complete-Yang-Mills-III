/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
/-!
# The squared norm of the Maxwell current is the sum of the squared differences of its curls

Namespace
`Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`linPlaqCurl`, `linOrientedCurl` of root 485; `unitSite`, `shiftSite4D_eq_add_unitSite` of
root 1068; `linkNormSq` of root 2417; `coarseCurlForm` of root 2466; `linkPair`, `curlPair`,
`linkPair_self` of root 2499; `exists_maxwell_current` of root 2524 (the Maxwell current of a
link field, there by its pairings alone).

## What it proves

1. `linOrientedCurl_eq_add`, `linOrientedCurl_self`, `linOrientedCurl_swap`,
   `linPlaqCurl_eq_linOrientedCurl`: the oriented curl with its sites written as sums; it
   vanishes on the diagonal and changes its sign with the order of the two directions; the
   curl of a plaquette is the oriented curl of its plane.
2. `curlDiff A k a b y`: the forward difference along the direction `k` of the oriented curl
   of the plane `(a, b)` at the site `y` (`curlDiff_self`, `curlDiff_swap`).
   `curlDiff_bianchi`: THE BIANCHI IDENTITY, for every three directions with no condition that
   they differ: `curlDiff A k a b y + curlDiff A a b k y + curlDiff A b k a y = 0`.
3. `sum_planes_eq_half_sum_pairs`: a sum over the six planes is half the sum over the sixteen
   ordered pairs of directions, for a symmetric function that vanishes on the diagonal.
4. `curlBack`, `maxwellCur A`: THE MAXWELL CURRENT WRITTEN OUT: at the link `(y, ν)` the sum over
   the directions `k` of the oriented curl of the plane `(ν, k)` at `y` less the same curl one
   step back along `k`. `sum_inner_sub_eq_sum_inner_add` (a shift of the site of summation),
   `sum_inner_curlBack`; `linkPair_maxwellCur`: its pairing with every link field `B` is the
   pairing of the curls of `A` and of `B`. `eq_maxwellCur`: a current with those pairings is
   `maxwellCur A`.
5. `sum_inner_back_eq_sum_inner_fwd`: the summation by parts of two backward differences into
   two forward differences, each along the direction of the other.
6. `gradCurlForm A`: the sum over the directions `k`, the ordered pairs `(a, b)` and the sites
   of the squared norms of `curlDiff A k a b y` (`gradCurlForm_nonneg`).
   `linkNormSq_maxwellCur_eq`, `sum_inner_curlDiff_add`, `two_mul_linkNormSq_maxwellCur`,
   `two_mul_linkNormSq_eq_gradCurlForm`: THE LATTICE IDENTITY: for a current `h` that pairs with
   every field as the curls of `A` pair with its curls,

       2 * linkNormSq h = gradCurlForm A.

   `gradCurlPlaq A` (the same sum over the six planes in the place of the ordered pairs),
   `gradCurlForm_eq_two_mul_gradCurlPlaq`, `linkNormSq_eq_gradCurlPlaq`:
   `linkNormSq h = gradCurlPlaq A`.

## The row

Root 2524 has the Maxwell current of a field by its pairings (`exists_maxwell_current`, from
the adjoint of the curl map) and bounds the form of `J` block steps from below by the curl form
less a multiple of `linkNormSq h`. No statement of the library writes the current out, states
the Bianchi identity of the curl of a link field of the torus, or reads `linkNormSq h` on the
curls (a search by conclusion over 356371 statements on 2026-12-25 finds none). Here the
squared norm of the current is the sum of the squared first differences of the curls: the
cross terms of the divergence are turned by two summations by parts into pairings of forward
differences, and the Bianchi identity pairs them off against the squares that the divergence
does not hold. So a bound of a quantity by the first differences of the curls is a bound by
`linkNormSq h`.

## The constants at the values the hypotheses force

The statements are identities: no constant enters.

## The controls

A floating-point check on tori of the fine sides 6 and 12
(`proofplan_1219/hb/curl1/desk_curl1.cjs`, `desk_curl2.cjs`): the two sides of
`linkNormSq h = gradCurlPlaq A` differ by 3e-10 at values up to 23115 on a random field and
four plane waves, and by at most 1.4e-9 for the sixteen-offset average of a field on the coarse
lattice.
At the desk: for a gradient both sides vanish; for the field of one direction `μ` that reads one
other coordinate `ν` the current is the second difference of the profile and both sides are the
sum of the squares of the second differences.

## The field it works towards

The one-step comparison `coarseCurlForm (stapAvg A) ≤ coarseCurlForm A + C * linkNormSq h` of
the stapled average (item (3) of the order of the next texts, `wall2_1221/PLAN.md` sections
24.65 and 24.67 item 2), a step towards the bound of the form of `J` block steps from below
by the curl form with the coefficient one less a multiple of `linkNormSq h` (root 2524 holds
it with the coefficient `1 - s` for every `s > 0`): the classical clause of
the class of a level, which the chart modulus of the weight of every level reads, for the first
clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). The module concludes no clause of
the class.
-/

set_option autoImplicit false

namespace Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)

/-! ## Section 1. The oriented curl -/

/-- The oriented curl with its sites written as sums. -/
theorem linOrientedCurl_eq_add {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (a b : Fin 4) :
    linOrientedCurl A y a b =
      A (y, a) + A (y + unitSite a, b) - A (y + unitSite b, a) - A (y, b) := by
  unfold linOrientedCurl
  rw [shiftSite4D_eq_add_unitSite, shiftSite4D_eq_add_unitSite]

/-- The oriented curl of a direction with itself is zero. -/
theorem linOrientedCurl_self {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (a : Fin 4) : linOrientedCurl A y a a = 0 := by
  unfold linOrientedCurl
  abel

/-- The oriented curl changes its sign with the order of the two directions. -/
theorem linOrientedCurl_swap {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (a b : Fin 4) :
    linOrientedCurl A y b a = -linOrientedCurl A y a b := by
  unfold linOrientedCurl
  abel

/-- The curl of a plaquette is the oriented curl of its plane. -/
theorem linPlaqCurl_eq_linOrientedCurl {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl A (y, pq) = linOrientedCurl A y pq.1.1 pq.1.2 := rfl

/-! ## Section 2. The first differences of the curl and the Bianchi identity -/

/-- The forward difference along the direction `k` of the oriented curl of the plane `(a, b)`
    at the site `y`. -/
def curlDiff {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E) (k a b : Fin 4)
    (y : Site4D N) : E :=
  linOrientedCurl A (y + unitSite k) a b - linOrientedCurl A y a b

theorem curlDiff_self {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (k a : Fin 4) (y : Site4D N) : curlDiff A k a a y = 0 := by
  unfold curlDiff
  rw [linOrientedCurl_self, linOrientedCurl_self, sub_zero]

theorem curlDiff_swap {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (k a b : Fin 4) (y : Site4D N) : curlDiff A k b a y = -curlDiff A k a b y := by
  unfold curlDiff
  rw [linOrientedCurl_swap A (y + unitSite k) a b, linOrientedCurl_swap A y a b]
  abel

/-- **THE BIANCHI IDENTITY OF THE CURL OF A LINK FIELD.** For every three directions, with no
    condition that they differ: the difference along `k` of the curl of `(a, b)`, the
    difference along `a` of the curl of `(b, k)` and the difference along `b` of the curl of
    `(k, a)` sum to zero. -/
theorem curlDiff_bianchi {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (k a b : Fin 4) (y : Site4D N) :
    curlDiff A k a b y + curlDiff A a b k y + curlDiff A b k a y = 0 := by
  unfold curlDiff
  simp only [linOrientedCurl_eq_add]
  have e1 : y + unitSite a + unitSite k = y + unitSite k + unitSite a := add_right_comm _ _ _
  have e2 : y + unitSite b + unitSite k = y + unitSite k + unitSite b := add_right_comm _ _ _
  have e3 : y + unitSite b + unitSite a = y + unitSite a + unitSite b := add_right_comm _ _ _
  rw [e1, e2, e3]
  abel

/-! ## Section 3. Sums over the planes and over the ordered pairs of directions -/

/-- A sum over the six planes is half the sum over the sixteen ordered pairs of directions,
    for a symmetric function that vanishes on the diagonal. -/
theorem sum_planes_eq_half_sum_pairs (F : Fin 4 → Fin 4 → ℝ) (hsym : ∀ a b, F a b = F b a)
    (hdiag : ∀ a, F a a = 0) :
    ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, F pq.1.1 pq.1.2 =
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, F a b := by
  have h0 : ∑ pq ∈ Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2), F pq.1 pq.2 =
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, F pq.1.1 pq.1.2 :=
    Finset.sum_subtype _ (fun pq ↦ by simp) (fun pq : Fin 4 × Fin 4 ↦ F pq.1 pq.2)
  have h1 : ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, F pq.1.1 pq.1.2 =
      ∑ a : Fin 4, ∑ b : Fin 4, if a < b then F a b else 0 := by
    rw [← h0, Finset.sum_filter]
    exact Fintype.sum_prod_type _
  have h2 : ∀ a b : Fin 4, F a b =
      (if a < b then F a b else 0) + (if b < a then F b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
    · rw [h, ite_eq_right (lt_irrefl b), add_zero, hdiag]
    · rw [ite_eq_right (lt_asymm h), ite_eq_left h, zero_add, hsym]
  have h3 : ∑ a : Fin 4, ∑ b : Fin 4, (if b < a then F b a else 0) =
      ∑ a : Fin 4, ∑ b : Fin 4, if a < b then F a b else 0 := Finset.sum_comm
  have h4 : ∑ a : Fin 4, ∑ b : Fin 4, F a b =
      (∑ a : Fin 4, ∑ b : Fin 4, if a < b then F a b else 0) +
        ∑ a : Fin 4, ∑ b : Fin 4, if b < a then F b a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ h2 a b
  rw [h1, h4, h3]
  ring

/-! ## Section 4. The Maxwell current written out -/

/-- The oriented curl of the plane `(ν, k)` at a site less the same curl one step back along
    `k`. -/
def curlBack {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E) (ν k : Fin 4)
    (y : Site4D N) : E :=
  linOrientedCurl A y ν k - linOrientedCurl A (y - unitSite k) ν k

/-- **THE MAXWELL CURRENT OF A LINK FIELD, WRITTEN OUT:** at the link `(y, ν)` the sum over the
    directions `k` of the oriented curl of the plane `(ν, k)` at `y` less the same curl one
    step back along `k`. -/
def maxwellCur {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E) :
    Link4D N → E :=
  fun ℓ ↦ ∑ k : Fin 4, curlBack A ℓ.2 k ℓ.1

/-- A shift of the site of summation: a step back in the first factor is a step forward in
    the second. -/
theorem sum_inner_sub_eq_sum_inner_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f g : Site4D N → E)
    (u : Site4D N) :
    ∑ y : Site4D N, ⟪f (y - u), g y⟫_ℝ = ∑ y : Site4D N, ⟪f y, g (y + u)⟫_ℝ :=
  calc ∑ y : Site4D N, ⟪f (y - u), g y⟫_ℝ
      = ∑ y : Site4D N, ⟪f (y + u - u), g (y + u)⟫_ℝ :=
        (Equiv.sum_comp (Equiv.addRight u) (fun y : Site4D N ↦ ⟪f (y - u), g y⟫_ℝ)).symm
    _ = ∑ y : Site4D N, ⟪f y, g (y + u)⟫_ℝ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [add_sub_cancel_right]

/-- The pairing of the backward differences of a curl with one component of a field is the
    pairing of the curl with the backward difference of the component. -/
theorem sum_inner_curlBack {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A B : Link4D N → E) (a b : Fin 4) :
    ∑ y : Site4D N, ⟪curlBack A a b y, B (y, a)⟫_ℝ =
      ∑ y : Site4D N, ⟪linOrientedCurl A y a b, B (y, a) - B (y + unitSite b, a)⟫_ℝ := by
  have hsh : ∑ y : Site4D N, ⟪linOrientedCurl A (y - unitSite b) a b, B (y, a)⟫_ℝ =
      ∑ y : Site4D N, ⟪linOrientedCurl A y a b, B (y + unitSite b, a)⟫_ℝ :=
    sum_inner_sub_eq_sum_inner_add (fun y : Site4D N ↦ linOrientedCurl A y a b)
      (fun y : Site4D N ↦ B (y, a)) (unitSite b)
  unfold curlBack
  simp only [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  rw [hsh]

/-- **THE PAIRINGS OF THE MAXWELL CURRENT.** The pairing of `maxwellCur A` with a link field
    `B` is the pairing of the curls of `A` and of `B`. -/
theorem linkPair_maxwellCur {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A B : Link4D N → E) :
    linkPair (maxwellCur A) B = curlPair A B := by
  have hA : curlPair A B = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
      ⟪linOrientedCurl A y a b, linOrientedCurl B y a b⟫_ℝ := by
    unfold curlPair
    rw [Fintype.sum_prod_type_right]
    exact sum_planes_eq_half_sum_pairs
      (fun a b ↦ ∑ y : Site4D N, ⟪linOrientedCurl A y a b, linOrientedCurl B y a b⟫_ℝ)
      (fun a b ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [linOrientedCurl_swap A y a b, linOrientedCurl_swap B y a b, inner_neg_neg])
      (fun a ↦ Finset.sum_eq_zero fun y _ ↦ by rw [linOrientedCurl_self, inner_zero_left])
  have hB : ∀ (a b : Fin 4) (y : Site4D N),
      ⟪linOrientedCurl A y a b, linOrientedCurl B y a b⟫_ℝ =
        ⟪linOrientedCurl A y a b, B (y, a) - B (y + unitSite b, a)⟫_ℝ +
          ⟪linOrientedCurl A y b a, B (y, b) - B (y + unitSite a, b)⟫_ℝ := by
    intro a b y
    have e : linOrientedCurl B y a b =
        (B (y, a) - B (y + unitSite b, a)) - (B (y, b) - B (y + unitSite a, b)) := by
      rw [linOrientedCurl_eq_add]
      abel
    rw [e, inner_sub_right, linOrientedCurl_swap A y a b, inner_neg_left]
    ring
  have h1 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
      ⟪linOrientedCurl A y a b, linOrientedCurl B y a b⟫_ℝ =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
        ⟪linOrientedCurl A y a b, B (y, a) - B (y + unitSite b, a)⟫_ℝ) +
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
        ⟪linOrientedCurl A y b a, B (y, b) - B (y + unitSite a, b)⟫_ℝ := by
    simp only [hB, Finset.sum_add_distrib]
  have h2 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
      ⟪linOrientedCurl A y b a, B (y, b) - B (y + unitSite a, b)⟫_ℝ =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
        ⟪linOrientedCurl A y a b, B (y, a) - B (y + unitSite b, a)⟫_ℝ := Finset.sum_comm
  have hL : linkPair (maxwellCur A) B = ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N,
      ⟪linOrientedCurl A y a b, B (y, a) - B (y + unitSite b, a)⟫_ℝ := by
    unfold linkPair
    rw [Fintype.sum_prod_type]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h3 : ∀ y : Site4D N, ⟪maxwellCur A (y, a), B (y, a)⟫_ℝ =
        ∑ b : Fin 4, ⟪curlBack A a b y, B (y, a)⟫_ℝ := fun y ↦ sum_inner _ _ _
    rw [Finset.sum_congr rfl fun y _ ↦ h3 y]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun b _ ↦ sum_inner_curlBack A B a b
  rw [hL, hA, h1, h2]
  ring

/-- A current that pairs with every link field as the curls of `A` pair with its curls is the
    Maxwell current of `A`. -/
theorem eq_maxwellCur {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h A : Link4D N → E}
    (hh : ∀ B : Link4D N → E, linkPair h B = curlPair A B) : h = maxwellCur A := by
  have h0 : linkNormSq (h - maxwellCur A) = 0 := by
    have e1 : linkNormSq (h - maxwellCur A) =
        linkPair h (h - maxwellCur A) - linkPair (maxwellCur A) (h - maxwellCur A) := by
      unfold linkNormSq linkPair
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have e : (h - maxwellCur A) ℓ = h ℓ - maxwellCur A ℓ := rfl
      rw [← inner_sub_left, ← e, real_inner_self_eq_norm_sq]
    rw [e1, hh, linkPair_maxwellCur, sub_self]
  funext ℓ
  have hsq : ∀ ℓ ∈ (Finset.univ : Finset (Link4D N)), ‖(h - maxwellCur A) ℓ‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0
  have hz : (h - maxwellCur A) ℓ = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (hsq ℓ (Finset.mem_univ ℓ)))
  exact sub_eq_zero.mp hz

/-! ## Section 5. The summation by parts -/

/-- **THE SUMMATION BY PARTS OF TWO BACKWARD DIFFERENCES.** The sum over the sites of the
    pairing of the backward difference of `f` along `u` with the backward difference of `g`
    along `v` is the sum of the pairing of the forward difference of `f` along `v` with the
    forward difference of `g` along `u`. -/
theorem sum_inner_back_eq_sum_inner_fwd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f g : Site4D N → E)
    (u v : Site4D N) :
    ∑ y : Site4D N, ⟪f y - f (y - u), g y - g (y - v)⟫_ℝ =
      ∑ y : Site4D N, ⟪f (y + v) - f y, g (y + u) - g y⟫_ℝ := by
  have e1 : ∑ y : Site4D N, ⟪f (y - u), g (y - v)⟫_ℝ =
      ∑ y : Site4D N, ⟪f (y + v), g (y + u)⟫_ℝ :=
    calc ∑ y : Site4D N, ⟪f (y - u), g (y - v)⟫_ℝ
        = ∑ y : Site4D N, ⟪f (y + (u + v) - u), g (y + (u + v) - v)⟫_ℝ :=
          (Equiv.sum_comp (Equiv.addRight (u + v))
            (fun y : Site4D N ↦ ⟪f (y - u), g (y - v)⟫_ℝ)).symm
      _ = ∑ y : Site4D N, ⟪f (y + v), g (y + u)⟫_ℝ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have h1 : y + (u + v) - u = y + v := by abel
          have h2 : y + (u + v) - v = y + u := by abel
          rw [h1, h2]
  have e2 : ∑ y : Site4D N, ⟪f y, g (y - v)⟫_ℝ = ∑ y : Site4D N, ⟪f (y + v), g y⟫_ℝ :=
    calc ∑ y : Site4D N, ⟪f y, g (y - v)⟫_ℝ
        = ∑ y : Site4D N, ⟪f (y + v), g (y + v - v)⟫_ℝ :=
          (Equiv.sum_comp (Equiv.addRight v) (fun y : Site4D N ↦ ⟪f y, g (y - v)⟫_ℝ)).symm
      _ = ∑ y : Site4D N, ⟪f (y + v), g y⟫_ℝ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [add_sub_cancel_right]
  have e3 : ∑ y : Site4D N, ⟪f (y - u), g y⟫_ℝ = ∑ y : Site4D N, ⟪f y, g (y + u)⟫_ℝ :=
    calc ∑ y : Site4D N, ⟪f (y - u), g y⟫_ℝ
        = ∑ y : Site4D N, ⟪f (y + u - u), g (y + u)⟫_ℝ :=
          (Equiv.sum_comp (Equiv.addRight u) (fun y : Site4D N ↦ ⟪f (y - u), g y⟫_ℝ)).symm
      _ = ∑ y : Site4D N, ⟪f y, g (y + u)⟫_ℝ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [add_sub_cancel_right]
  simp only [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  rw [e1, e2, e3]
  ring

/-! ## Section 6. The lattice identity -/

/-- **THE SUM OF THE SQUARED FIRST DIFFERENCES OF THE CURLS** of a link field: over the
    directions of the difference, the ordered pairs of directions of the curl and the
    sites. -/
def gradCurlForm {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (A : Link4D N → E) : ℝ :=
  ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ y : Site4D N, ‖curlDiff A k a b y‖ ^ 2

theorem gradCurlForm_nonneg {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) : 0 ≤ gradCurlForm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared norm of the Maxwell current as a sum of pairings of forward differences of the
    curls, each along the direction of the plane of the other. -/
theorem linkNormSq_maxwellCur_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    linkNormSq (maxwellCur A) = ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
      ∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ := by
  have hpt : ∀ (y : Site4D N) (ν : Fin 4), ‖maxwellCur A (y, ν)‖ ^ 2 =
      ∑ k : Fin 4, ∑ k' : Fin 4, ⟪curlBack A ν k y, curlBack A ν k' y⟫_ℝ := by
    intro y ν
    have h1 : ⟪maxwellCur A (y, ν), maxwellCur A (y, ν)⟫_ℝ =
        ∑ k : Fin 4, ⟪curlBack A ν k y, maxwellCur A (y, ν)⟫_ℝ := sum_inner _ _ _
    rw [← real_inner_self_eq_norm_sq, h1]
    exact Finset.sum_congr rfl fun k _ ↦ inner_sum _ _ _
  have hstep : ∀ ν k k' : Fin 4,
      ∑ y : Site4D N, ⟪curlBack A ν k y, curlBack A ν k' y⟫_ℝ =
        ∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ := fun ν k k' ↦
    sum_inner_back_eq_sum_inner_fwd (fun y ↦ linOrientedCurl A y ν k)
      (fun y ↦ linOrientedCurl A y ν k') (unitSite k) (unitSite k')
  unfold linkNormSq
  rw [Fintype.sum_prod_type]
  calc ∑ y : Site4D N, ∑ ν : Fin 4, ‖maxwellCur A (y, ν)‖ ^ 2
      = ∑ y : Site4D N, ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
          ⟪curlBack A ν k y, curlBack A ν k' y⟫_ℝ :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun ν _ ↦ hpt y ν
    _ = ∑ ν : Fin 4, ∑ y : Site4D N, ∑ k : Fin 4, ∑ k' : Fin 4,
          ⟪curlBack A ν k y, curlBack A ν k' y⟫_ℝ := Finset.sum_comm
    _ = ∑ ν : Fin 4, ∑ k : Fin 4, ∑ y : Site4D N, ∑ k' : Fin 4,
          ⟪curlBack A ν k y, curlBack A ν k' y⟫_ℝ :=
        Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
    _ = ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4, ∑ y : Site4D N,
          ⟪curlBack A ν k y, curlBack A ν k' y⟫_ℝ :=
        Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
          ∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ :=
        Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun k' _ ↦ hstep ν k k'

/-- The pairings of the forward differences at a triple of directions and at the triple with
    its first and last directions exchanged sum to the squares of one difference: the Bianchi
    identity. -/
theorem sum_inner_curlDiff_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A : Link4D N → E) (ν k k' : Fin 4) :
    (∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ) +
        ∑ y : Site4D N, ⟪curlDiff A ν k' k y, curlDiff A k k' ν y⟫_ℝ =
      ∑ y : Site4D N, ‖curlDiff A k ν k' y‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hb := curlDiff_bianchi A k' ν k y
  rw [curlDiff_swap A k ν k' y, add_neg_eq_zero] at hb
  have e1 : curlDiff A k' ν k y = curlDiff A k ν k' y - curlDiff A ν k k' y :=
    eq_sub_of_add_eq hb
  rw [e1, curlDiff_swap A ν k k' y, curlDiff_swap A k ν k' y, inner_neg_neg, inner_sub_left,
    real_inner_self_eq_norm_sq]
  ring

/-- **THE LATTICE IDENTITY FOR THE MAXWELL CURRENT WRITTEN OUT.** Twice its squared norm is the
    sum of the squared first differences of the curls. -/
theorem two_mul_linkNormSq_maxwellCur {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    2 * linkNormSq (maxwellCur A) = gradCurlForm A := by
  have hnorm := linkNormSq_maxwellCur_eq A
  have hswap : ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
      ∑ y : Site4D N, ⟪curlDiff A ν k' k y, curlDiff A k k' ν y⟫_ℝ =
      ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
        ∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ :=
    calc ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
          ∑ y : Site4D N, ⟪curlDiff A ν k' k y, curlDiff A k k' ν y⟫_ℝ
        = ∑ k : Fin 4, ∑ ν : Fin 4, ∑ k' : Fin 4,
            ∑ y : Site4D N, ⟪curlDiff A ν k' k y, curlDiff A k k' ν y⟫_ℝ := Finset.sum_comm
      _ = ∑ k : Fin 4, ∑ k' : Fin 4, ∑ ν : Fin 4,
            ∑ y : Site4D N, ⟪curlDiff A ν k' k y, curlDiff A k k' ν y⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
            ∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ := Finset.sum_comm
  have hT : ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4, ∑ y : Site4D N,
      ‖curlDiff A k ν k' y‖ ^ 2 = gradCurlForm A := by
    unfold gradCurlForm
    exact Finset.sum_comm
  have hadd : (∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
        ∑ y : Site4D N, ⟪curlDiff A k' ν k y, curlDiff A k ν k' y⟫_ℝ) +
      ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4,
        ∑ y : Site4D N, ⟪curlDiff A ν k' k y, curlDiff A k k' ν y⟫_ℝ =
      ∑ ν : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4, ∑ y : Site4D N,
        ‖curlDiff A k ν k' y‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k' _ ↦ sum_inner_curlDiff_add A ν k k'
  rw [hswap] at hadd
  linarith [hnorm, hadd, hT]

/-- **THE LATTICE IDENTITY.** For a current `h` that pairs with every link field as the curls
    of `A` pair with its curls: `2 * linkNormSq h = gradCurlForm A`. -/
theorem two_mul_linkNormSq_eq_gradCurlForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h A : Link4D N → E}
    (hh : ∀ B : Link4D N → E, linkPair h B = curlPair A B) :
    2 * linkNormSq h = gradCurlForm A := by
  rw [eq_maxwellCur hh]
  exact two_mul_linkNormSq_maxwellCur A

/-- The sum of the squared first differences of the curls of the six planes. -/
def gradCurlPlaq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (A : Link4D N → E) : ℝ :=
  ∑ k : Fin 4, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D N,
    ‖linPlaqCurl A (y + unitSite k, pq) - linPlaqCurl A (y, pq)‖ ^ 2

/-- The sum over the ordered pairs is twice the sum over the planes. -/
theorem gradCurlForm_eq_two_mul_gradCurlPlaq {E : Type*} [NormedAddCommGroup E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A : Link4D N → E) :
    gradCurlForm A = 2 * gradCurlPlaq A := by
  unfold gradCurlForm gradCurlPlaq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := sum_planes_eq_half_sum_pairs
    (fun a b ↦ ∑ y : Site4D N, ‖curlDiff A k a b y‖ ^ 2)
    (fun a b ↦ Finset.sum_congr rfl fun y _ ↦ by rw [curlDiff_swap A k a b y, norm_neg])
    (fun a ↦ Finset.sum_eq_zero fun y _ ↦ by rw [curlDiff_self, norm_zero, zero_pow two_ne_zero])
  have e : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D N,
      ‖linPlaqCurl A (y + unitSite k, pq) - linPlaqCurl A (y, pq)‖ ^ 2) =
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D N,
        ‖curlDiff A k pq.1.1 pq.1.2 y‖ ^ 2 := rfl
  rw [e, h]
  ring

/-- **THE LATTICE IDENTITY OVER THE PLANES.** For a current `h` that pairs with every link
    field as the curls of `A` pair with its curls: `linkNormSq h = gradCurlPlaq A`. -/
theorem linkNormSq_eq_gradCurlPlaq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h A : Link4D N → E}
    (hh : ∀ B : Link4D N → E, linkPair h B = curlPair A B) :
    linkNormSq h = gradCurlPlaq A := by
  have h1 := two_mul_linkNormSq_eq_gradCurlForm hh
  rw [gradCurlForm_eq_two_mul_gradCurlPlaq] at h1
  linarith

end

end Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
