/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D
/-!
# The form of J block steps from below by the curl form less the Maxwell current

Namespace
`Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`iterBlockSchurForm4D` of root 872 (the form of `J` block steps); `linkPair`, `curlPair`,
`IsPotential`, `IsPull`, `PotChain`, `ClosedNull`, `exists_base_potential`,
`closedNull_of_isPull`, `exists_isPotential_iterBlockSchurForm4D` of root 2499;
`two_curlPair_le`, `closedNull_of_curlPair`, `linkNormSq_pull_le`, `compBound`,
`compBound_le` of root 2524; `StapContracts` of root 2477; `stapContracts_real`,
`stapContracts_euclidean` of root 2482; `coarseCurlForm_stapAvg_le_add` of root 2602 (the
one-step comparison of the curl form of the stapled average); `coarseCurlForm` of root 2466,
`linkNormSq` of root 2417, `scaleBox4D` of root 491.

## What it proves

1. `pullGeom b J` (the sum `b + b² + … + b^J`, by the recursion of a chain), `pullGeom_zero`,
   `pullGeom_succ`, `pullGeom_nonneg`, `pullGeom_le` (at most `b / (1 - b)` for `0 ≤ b < 1`).
2. `coarseCurlForm_potential_pull_le`: ONE LEVEL DOWN. If `h'` is the pull of the current `h`,
   `h` is the Maxwell current of the field `Y` and `h'` the Maxwell current of the fine field
   `Y'`, then

       coarseCurlForm Y' ≤ coarseCurlForm Y + 6980 * linkNormSq h'.

3. `potChain_value_le`: THE VALUE OF EVERY CHAIN OF THE MAXWELL CURRENT OF A FIELD. For a
   finite-dimensional `E`, under the contraction `b > 0` of the stapled average between every
   lattice and its double and positive sharpnesses, the value `d` of a chain of the depth `J`
   of the Maxwell current `h` of a field `Y` satisfies

       d ≤ coarseCurlForm Y + (6980 * pullGeom b J + compBound b aSeq J) * linkNormSq h.

4. `iterBlockSchurForm4D_ge_curl_sub`: THE FORM OF `J` BLOCK STEPS FROM BELOW BY THE CURL FORM
   WITH THE COEFFICIENT ONE, with no free parameter: under the same hypotheses, at every depth,

       coarseCurlForm Y - (6980 * pullGeom b J + compBound b aSeq J) * linkNormSq h
         ≤ iterBlockSchurForm4D E aSeq J Nc Y.

   `iterBlockSchurForm4D_ge_curl_sub_of_le`: with `b < 1` and sharpnesses at least `amin > 0`
   the constant is at most `6980 * (b / (1 - b)) + 1 / (amin * (1 - b))`, at every depth.
5. `iterBlockSchurForm4D_real_ge_curl_sub`, `iterBlockSchurForm4D_euclidean_ge_curl_sub`: for
   real fields and for fields with values in a Euclidean space, sharpnesses at least
   `amin > 0`, a field `Y` with its Maxwell current `h`, at every depth, with no hypothesis on
   the reading:

       coarseCurlForm Y - (118660 / 19 + 36 / (19 * amin)) * linkNormSq h
         ≤ iterBlockSchurForm4D E aSeq J Nc Y.

## From which hypotheses

Statements 2 to 4: the contraction of the stapled average modulo the readings of the gradients
(`StapContracts`, with the constant `b`) between every lattice and its double is a hypothesis;
root 2482 holds it at `b = 17/36` for real fields and for fields with values in a Euclidean
space, and statement 5 has no such hypothesis. `E` is finite-dimensional (the Maxwell current
of the pulled current has a potential at every level, by root 2499).

## The row

Root 2524 holds `(1 - s) curl (Y) - ((1 + 1/s) Mc + compBound b a J) |h|² ≤ Q_J (Y)` for every
`s > 0`: the coefficient of the curl form is `1 - s`, and the term of `|h|²` grows as `1 / s`,
so on a field of the wave number `k` the loss is of the first order in `k`. Root 2602 compares
the curl form of the stapled average of a field with the curl form of the field at the
coefficient one. Here that comparison is read in the dual, one level at a time: the curl form
of a field whose Maxwell current is the pull of the Maxwell current of `Y` is the pairing of
the curls of `Y` and of the stapled average of that field, which is at most half of the curl
form of `Y` plus half of the curl form of the stapled average; so the curl form of the finest
potential of a chain is at most the curl form of `Y` plus `6980` times the sum of the squared
norms of the pulled currents, and the pulled currents contract. The coefficient of the curl
form is ONE and the term of `|h|²` has a constant free of the depth: the loss is of the second
order in the wave number. On file before this module (a search by conclusion over 356371
statements on 2026-12-25): root 2524 and the two profile statements of roots 2531 and 2547, the
last with the coefficient one on profiles of one coordinate.

## The constants at the values the hypotheses force

For real and Euclidean fields `b = 17/36`: `6980 * (17/19) = 118660 / 19`, about `6245.3`, and
`1 / (amin (1 - b)) = 36 / (19 amin)`. On a field of the lowest wave number `k = 2 π / n` of a
lattice of the side `n`, `|h|² / curl (Y)` is at most `k²`: without the term of `amin` the
bound is `curl (Y) (1 - 6245.3 k²)`, positive from `n = 497` on, `0.99753` at `n = 10^4` and
`0.999975` at `n = 10^5` (root 2524: positive from `n = 1557`, `0.867` and `0.987`). With the
term of `amin` at the admitted sharpness `amin = 10^-17` the bound is positive for `n` above
about `2.8 · 10^9`: the compliance of the kernel, `1 / amin` at each level, is the larger term
there, as in root 2547 on profiles.

## The controls

At the desk. Depth `0`: `pullGeom = 0`, `compBound = 0`, `Q_0` is the curl form, and the
statement reads `curl (Y) ≤ curl (Y)`. A closed field `Y`: `h = 0` and the statement reads
`0 ≤ Q_J (Y)`. One variable (a form `c x²` with the curl form `x²`, the current of `y` is
`y`): the statement asks `c ≥ 1 - K`, which a term of `|h|²` pays on one variable; on a
lattice `|h|²` is small against the curl form on slowly varying fields, and there the statement
says that the coefficient of the curl form in `Q_J` is at least one. Against root 2547 on a
profile of one coordinate: that root has `incSq - (4 / (3 amin)) inc2Sq ≤ Q_J`, the same shape
with a smaller constant; the statement here holds at every field.

## The field it works towards

THE FORM MEMBER OF THE MODULUS OF THE CHART POTENTIAL OF A LEVEL (the classical clause of
the class of a level, `wall2_1221/PLAN.md` sections 24.65 and 24.67 item 2): a lower bound
of the form of `J` block steps with the coefficient one of the curl form and an error in the
squared norm of the Maxwell current, at every depth. Statement 5 is that bound for real
fields and for fields with values in a Euclidean space, and the class of a level takes it in
this shape as its form member. The chart modulus of the weight of every level reads it, for
the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)

/-! ## Section 1. The sum of the powers of the contraction -/

/-- The sum `b + b² + … + b^J`, by the recursion of a chain: `0` at the depth `0` and
    `b * (1 + pullGeom b J)` at the depth `J + 1`. -/
def pullGeom (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | J + 1 => b * (1 + pullGeom b J)

theorem pullGeom_zero (b : ℝ) : pullGeom b 0 = 0 := by
  simp only [pullGeom]

theorem pullGeom_succ (b : ℝ) (J : ℕ) : pullGeom b (J + 1) = b * (1 + pullGeom b J) := by
  simp only [pullGeom]

theorem pullGeom_nonneg {b : ℝ} (hb : 0 ≤ b) : ∀ J : ℕ, 0 ≤ pullGeom b J
  | 0 => (pullGeom_zero b).ge
  | J + 1 => by
      rw [pullGeom_succ]
      exact mul_nonneg hb (add_nonneg zero_le_one (pullGeom_nonneg hb J))

/-- For `0 ≤ b < 1`: `pullGeom b J ≤ b / (1 - b)` at every depth. -/
theorem pullGeom_le {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) : ∀ J : ℕ, pullGeom b J ≤ b / (1 - b)
  | 0 => by
      have h1b : 0 ≤ 1 - b := by linarith
      rw [pullGeom_zero]
      exact div_nonneg hb h1b
  | J + 1 => by
      have h1b : 0 < 1 - b := by linarith
      have ih := pullGeom_le hb hb1 J
      have hy : (1 - b) * (1 / (1 - b)) = 1 := mul_one_div_cancel h1b.ne'
      have e : b * (1 + b * (1 / (1 - b))) = b * (1 / (1 - b)) := by
        linear_combination (-b) * hy
      rw [div_eq_mul_one_div] at ih ⊢
      have h1 : 1 + pullGeom b J ≤ 1 + b * (1 / (1 - b)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hb
      rw [e] at h2
      rw [pullGeom_succ]
      exact h2

/-! ## Section 2. One level down -/

/-- **ONE LEVEL DOWN.** If `h'` is the pull of the current `h`, the current `h` pairs with every
    field as the curls of `Y` pair with its curls, and `h'` pairs with every fine field as the
    curls of the fine field `Y'` pair with its curls, then the curl form of `Y'` is at most
    the curl form of `Y` plus `6980` times the squared norm of `h'`. -/
theorem coarseCurlForm_potential_pull_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h Y : Link4D Nc → E} {h' Y' : Link4D Nf → E}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A)
    (hh' : ∀ A : Link4D Nf → E, linkPair h' A = curlPair Y' A) (hpull : IsPull h h') :
    coarseCurlForm Y' ≤ coarseCurlForm Y + 6980 * linkNormSq h' := by
  have e : coarseCurlForm Y' = curlPair Y (stapAvg (Nc := Nc) Y') := by
    rw [← curlPair_self, ← hh' Y', hpull Y', hh]
  have h1 := two_curlPair_le (by norm_num : (0 : ℝ) < 1) Y (stapAvg (Nc := Nc) Y')
  have h2 := coarseCurlForm_stapAvg_le_add (Nc := Nc) hNf hh'
  rw [← e] at h1
  linarith

/-! ## Section 3. The value of every chain of the Maxwell current of a field -/

/-- **THE VALUE OF EVERY CHAIN OF THE MAXWELL CURRENT OF A FIELD.** For a finite-dimensional
    `E`, under the contraction `b > 0` of the stapled average between every lattice and its
    double, for positive sharpnesses: the value `d` of a chain of the depth `J` of a current
    `h` that pairs with every field as the curls of `Y` pair with its curls is at most the curl
    form of `Y` plus `(6980 * pullGeom b J + compBound b aSeq J) * |h|²`. -/
theorem potChain_value_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u Y : Link4D Nc → E) (d : ℝ),
      PotChain E aSeq J Nc h u d → (∀ A : Link4D Nc → E, linkPair h A = curlPair Y A) →
        d ≤ coarseCurlForm Y + (6980 * pullGeom b J + compBound b aSeq J) * linkNormSq h
  | 0, Nc, _, h, u, Y, d, hc, hh => by
      obtain ⟨hY, hd⟩ := (potChain_zero aSeq Nc h u d).mp hc
      have e : coarseCurlForm u = curlPair Y u := by
        rw [← curlPair_self, ← hY u, hh]
      have h1 := two_curlPair_le (by norm_num : (0 : ℝ) < 1) Y u
      rw [← e] at h1
      rw [pullGeom_zero, compBound_zero, hd]
      linarith
  | J + 1, Nc, _, h, u, Y, d, hc, hh => by
      obtain ⟨h', u', d', hpull, hch, -, hd⟩ := (potChain_succ aSeq J Nc h u d).mp hc
      have hcl : ClosedNull h := closedNull_of_curlPair hh
      have hcl' : ClosedNull h' :=
        closedNull_of_isPull (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hcl hpull
      obtain ⟨Y', hY'⟩ := exists_base_potential h' hcl'
      have ih := potChain_value_le hb hcon ha J (scaleBox4D 1 Nc) h' u' Y' d' hch hY'
      have hone := coarseCurlForm_potential_pull_le (Nc := Nc) (Nf := scaleBox4D 1 Nc)
        (fun _ ↦ rfl) hh hY' hpull
      have hnorm : linkNormSq h' ≤ b * linkNormSq h :=
        linkNormSq_pull_le (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb (hcon Nc)
          hcl hpull
      have hG : 0 ≤ pullGeom b J := pullGeom_nonneg hb.le J
      have hB : 0 ≤ compBound b aSeq J := compBound_nonneg hb.le ha J
      have hK : 0 ≤ 6980 + (6980 * pullGeom b J + compBound b aSeq J) := by linarith
      have h1 : (6980 + (6980 * pullGeom b J + compBound b aSeq J)) * linkNormSq h' ≤
          (6980 + (6980 * pullGeom b J + compBound b aSeq J)) * (b * linkNormSq h) :=
        mul_le_mul_of_nonneg_left hnorm hK
      have e : (6980 * pullGeom b (J + 1) + compBound b aSeq (J + 1)) * linkNormSq h =
          (6980 + (6980 * pullGeom b J + compBound b aSeq J)) * (b * linkNormSq h) +
            linkNormSq h / aSeq J := by
        rw [pullGeom_succ, compBound_succ]
        ring
      rw [hd, e]
      linarith [ih, hone, h1]

/-! ## Section 4. The form of `J` block steps from below, with the coefficient one -/

/-- **THE FORM OF `J` BLOCK STEPS FROM BELOW BY THE CURL FORM WITH THE COEFFICIENT ONE, AT EVERY
    DEPTH.** For a finite-dimensional `E`, under the contraction `b > 0` of the stapled average
    between every lattice and its double, for positive sharpnesses, a link field `Y` of the
    lattice `Nc` with its Maxwell current `h`:

        curl (Y) - (6980 pullGeom b J + compBound b aSeq J) |h|²
          ≤ iterBlockSchurForm4D E aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_curl_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h Y : Link4D Nc → E} (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A) :
    coarseCurlForm Y - (6980 * pullGeom b J + compBound b aSeq J) * linkNormSq h ≤
      iterBlockSchurForm4D E aSeq J Nc Y := by
  have hcl : ClosedNull h := closedNull_of_curlPair hh
  obtain ⟨u, d, hc, hp⟩ := exists_isPotential_iterBlockSchurForm4D ha J Nc h hcl
  have hd := potChain_value_le hb hcon ha J Nc h u Y d hc hh
  have h1 := hp.1 Y
  rw [hh Y, curlPair_self] at h1
  linarith

/-- The same with a constant free of the depth: for `b < 1` and sharpnesses at least
    `amin > 0`,
    `curl (Y) - (6980 b / (1 - b) + 1 / (amin (1 - b))) |h|² ≤ Q_J (Y)` at every depth. -/
theorem iterBlockSchurForm4D_ge_curl_sub_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {h Y : Link4D Nc → E}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A) :
    coarseCurlForm Y - (6980 * (b / (1 - b)) + 1 / (amin * (1 - b))) * linkNormSq h ≤
      iterBlockSchurForm4D E aSeq J Nc Y := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  have h1 := iterBlockSchurForm4D_ge_curl_sub hb hcon ha0 J Nc hh
  have hG := pullGeom_le hb.le hb1 J
  have hB := compBound_le hb.le hb1 hamin ha J
  have hN : 0 ≤ linkNormSq h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hK : 6980 * pullGeom b J + compBound b aSeq J ≤
      6980 * (b / (1 - b)) + 1 / (amin * (1 - b)) := by linarith
  have h2 := mul_le_mul_of_nonneg_right hK hN
  linarith

/-! ## Section 5. Real fields and fields with values in a Euclidean space -/

/-- The constant of the contraction `17/36`. -/
theorem const_at_seventeen (amin : ℝ) (hamin : 0 < amin) :
    6980 * ((17 / 36 : ℝ) / (1 - 17 / 36)) + 1 / (amin * (1 - 17 / 36)) =
      118660 / 19 + 36 / (19 * amin) := by
  have h19 : (0 : ℝ) < 1 - 17 / 36 := by norm_num
  have h19' : (0 : ℝ) < 19 := by norm_num
  have e1 : 1 / (amin * (1 - 17 / 36)) = 36 / (19 * amin) := by
    rw [div_eq_div_iff (mul_pos hamin h19).ne' (mul_pos h19' hamin).ne']
    ring
  have e2 : 6980 * ((17 / 36 : ℝ) / (1 - 17 / 36)) = 118660 / 19 := by norm_num
  rw [e1, e2]

/-- **THE SAME FOR REAL FIELDS, WITH NO HYPOTHESIS ON THE READING.** With sharpnesses at least
    `amin > 0`, a real field `Y` with its Maxwell current `h`, at every depth:

        curl (Y) - (118660 / 19 + 36 / (19 amin)) |h|² ≤ iterBlockSchurForm4D ℝ aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_real_ge_curl_sub {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h Y : Link4D Nc → ℝ} (hh : ∀ A : Link4D Nc → ℝ, linkPair h A = curlPair Y A) :
    coarseCurlForm Y - (118660 / 19 + 36 / (19 * amin)) * linkNormSq h ≤
      iterBlockSchurForm4D ℝ aSeq J Nc Y := by
  have h1 := iterBlockSchurForm4D_ge_curl_sub_of_le (E := ℝ) (b := 17 / 36) (by norm_num)
    (by norm_num) (fun M _ ↦ stapContracts_real (fun _ ↦ rfl)) hamin ha J Nc hh
  rw [const_at_seventeen amin hamin] at h1
  exact h1

/-- **THE SAME FOR FIELDS WITH VALUES IN A EUCLIDEAN SPACE.** With sharpnesses at least
    `amin > 0`, a field `Y` with its Maxwell current `h`, at every depth:

        curl (Y) - (118660 / 19 + 36 / (19 amin)) |h|²
          ≤ iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_euclidean_ge_curl_sub {ι : Type*} [Fintype ι]
    {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {h Y : Link4D Nc → EuclideanSpace ℝ ι}
    (hh : ∀ A : Link4D Nc → EuclideanSpace ℝ ι, linkPair h A = curlPair Y A) :
    coarseCurlForm Y - (118660 / 19 + 36 / (19 * amin)) * linkNormSq h ≤
      iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y := by
  have h1 := iterBlockSchurForm4D_ge_curl_sub_of_le (E := EuclideanSpace ℝ ι) (b := 17 / 36)
    (by norm_num) (by norm_num)
    (fun M _ ↦ stapContracts_euclidean (stapContracts_real (fun _ ↦ rfl))) hamin ha J Nc hh
  rw [const_at_seventeen amin hamin] at h1
  exact h1

end

end Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D
