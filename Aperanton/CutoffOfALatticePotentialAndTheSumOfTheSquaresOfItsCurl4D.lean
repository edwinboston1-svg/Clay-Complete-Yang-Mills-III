/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl

/-!
# The cutoff of a lattice potential and the sum of the squares of its curl

Namespace `Aperanton.CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The box `boxZ4`, the distance `infNormZ4` and the curl `fieldStrengthZ4` of the integer lattice of
four dimensions (the module `WeitzenbockLatticeGreenTent4D`) and the planes `Plane` of root 1747.

## What it proves

1. `cut`, `cut_eq_one`, `cut_eq_zero`, `abs_cut_shift_sub_le`: THE CUTOFF BETWEEN THE RADII
   `r < s`. It is `1` on the box of the radius `r`, `0` from the distance `s` on, between `0` and
   `1` everywhere, and it changes by at most `1 / (s - r)` over one link.
2. `fieldStrength_cutPot`: the curl of the potential times the cutoff is the cutoff times the
   curl, plus the differences of the cutoff over the two links of the face at its base, each
   times the potential at the far end of that link. `fieldStrength_cutPot_eq`: it is the curl of
   the potential where the base of the face and its two neighbours lie in the box of the radius
   `r`; `fieldStrength_cutPot_eq_zero`: it is zero where the three lie at the distance `s` or
   beyond.
3. `sum_sq_curl_cutPot_le`: THE SUM. If the potential `A` has the curl `G` at the faces with all
   corners in the box of the radius `s`, the sum over that box of the squares of the six
   components of the curl of the potential under the cutoff is at most three times that of `G`
   plus `36 / (s - r) ^ 2` times the sum over the box of the squares of the four components of `A`.

## The row

The second half of the extension of a closed form from a cube: a potential of norm of the order
of the side (the module on the potential of a closed form on a cube), cut off over a collar of
the width of the side, has a curl whose norm does not hold the side.

## The constants

The factor `3` is that of the square of a sum of three terms; `36` is `3` times the two links of
a face times the six planes. At `s = 2 r` with a potential of sum of squares at most
`12 * (2 r + 1) ^ 2` times that of the form, the second term is at most `3888` times the sum of
squares of the form, at every `r ≥ 1`.

## The controls

At `s = r` the cutoff is not defined by a width and the hypothesis `r < s` fails. A face of the
box of the radius `s` with a corner off the box has its base and its two neighbours at the
distance `s` or beyond, and the curl under the cutoff is zero there; without that the hypothesis
on the curl of `A`, asked only at the faces with all corners in the box, would not cover it.

## The field it works towards

The lower bound of the variance of the observable of the core of the free lattice field by the
field of the boundary on the core, with a constant that does not hold the side: the reference law
of the first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of root 1594) and of
the joint moment clause in the third premise of root 1594.

## The proofs

The rule of the product for the forward difference; `abs_max_sub_max_le_max` and
`abs_min_sub_min_le_max` for the change of the cutoff; the far ends of the links are counted by
the shift `x ↦ x + e i`, which is one to one into the box (`sum_shift_le`).
-/

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)

namespace Aperanton.CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D

noncomputable section

/-! ## Section 1. The cutoff -/

/-- The cutoff between two boxes: `1` on the box of the radius `r`, `0` at the distance `s` from
    the centre and beyond, and linear in the distance between the two. -/
def cut (r s : ℕ) (x : SiteZ4) : ℝ :=
  max 0 (min 1 (((s : ℝ) - (infNormZ4 x : ℝ)) / ((s : ℝ) - r)))

theorem cut_nonneg (r s : ℕ) (x : SiteZ4) : 0 ≤ cut r s x := le_max_left _ _

theorem cut_le_one (r s : ℕ) (x : SiteZ4) : cut r s x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cut_eq_one {r s : ℕ} (hrs : r < s) {x : SiteZ4} (hx : infNormZ4 x ≤ r) :
    cut r s x = 1 := by
  have h1 : (0 : ℝ) < (s : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrs)
  have h2 : (1 : ℝ) ≤ ((s : ℝ) - (infNormZ4 x : ℝ)) / ((s : ℝ) - r) := by
    rw [le_div_iff₀ h1, one_mul]
    have h3 : (infNormZ4 x : ℝ) ≤ r := by exact_mod_cast hx
    linarith
  rw [cut, min_eq_left h2, max_eq_right zero_le_one]

theorem cut_eq_zero {r s : ℕ} (hrs : r < s) {x : SiteZ4} (hx : s ≤ infNormZ4 x) :
    cut r s x = 0 := by
  have h1 : (0 : ℝ) < (s : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrs)
  have h2 : ((s : ℝ) - (infNormZ4 x : ℝ)) / ((s : ℝ) - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hx)) h1.le
  rw [cut, min_eq_right (h2.trans zero_le_one), max_eq_left h2]

/-- The cutoff changes by at most the inverse of the width over one link. -/
theorem abs_cut_shift_sub_le {r s : ℕ} (hrs : r < s) (x : SiteZ4) (i : Fin 4) :
    |cut r s (shiftZ4 x i) - cut r s x| ≤ 1 / ((s : ℝ) - r) := by
  have h1 : (0 : ℝ) < (s : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrs)
  have hn1 := (infNormZ4_shift_le x i).1
  have hn2 := (infNormZ4_shift_le (shiftZ4 x i) i).2
  rw [unshiftZ4_shiftZ4] at hn2
  have hd : |(infNormZ4 (shiftZ4 x i) : ℝ) - (infNormZ4 x : ℝ)| ≤ 1 := by
    have a1 : (infNormZ4 x : ℝ) ≤ (infNormZ4 (shiftZ4 x i) : ℝ) + 1 := by exact_mod_cast hn2
    have a2 : (infNormZ4 (shiftZ4 x i) : ℝ) ≤ (infNormZ4 x : ℝ) + 1 := by exact_mod_cast hn1
    rw [abs_le]
    constructor <;> linarith
  have h0 : (0 : ℝ) ≤ 1 / ((s : ℝ) - r) := div_nonneg zero_le_one h1.le
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact h0
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact h0
  rw [← sub_div, abs_div, abs_of_pos h1]
  refine div_le_div_of_nonneg_right ?_ h1.le
  have e : (s : ℝ) - (infNormZ4 (shiftZ4 x i) : ℝ) - ((s : ℝ) - (infNormZ4 x : ℝ)) =
      -((infNormZ4 (shiftZ4 x i) : ℝ) - (infNormZ4 x : ℝ)) := by ring
  rw [e, abs_neg]
  exact hd

/-! ## Section 2. The potential under the cutoff and its curl -/

/-- The potential times the cutoff. -/
def cutPot (r s : ℕ) (A : SiteZ4 → Fin 4 → ℝ) (x : SiteZ4) (j : Fin 4) : ℝ :=
  cut r s x * A x j

theorem cutPot_eq {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ) {x : SiteZ4}
    (hx : infNormZ4 x ≤ r) (j : Fin 4) : cutPot r s A x j = A x j := by
  rw [cutPot, cut_eq_one hrs hx, one_mul]

theorem cutPot_eq_zero {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ) {x : SiteZ4}
    (hx : s ≤ infNormZ4 x) (j : Fin 4) : cutPot r s A x j = 0 := by
  rw [cutPot, cut_eq_zero hrs hx, zero_mul]

/-- **THE CURL OF THE POTENTIAL UNDER THE CUTOFF**: the cutoff times the curl, and the two
    differences of the cutoff times the potential at the far ends of the two links. -/
theorem fieldStrength_cutPot (r s : ℕ) (A : SiteZ4 → Fin 4 → ℝ) (i j : Fin 4) (x : SiteZ4) :
    fieldStrengthZ4 (cutPot r s A) i j x =
      cut r s x * fieldStrengthZ4 A i j x +
        (cut r s (shiftZ4 x i) - cut r s x) * A (shiftZ4 x i) j -
          (cut r s (shiftZ4 x j) - cut r s x) * A (shiftZ4 x j) i := by
  simp only [fieldStrengthZ4, fwdDiffZ4, cutPot]
  ring

theorem fieldStrength_cutPot_eq {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ) (i j : Fin 4)
    {x : SiteZ4} (h0 : infNormZ4 x ≤ r) (hi : infNormZ4 (shiftZ4 x i) ≤ r)
    (hj : infNormZ4 (shiftZ4 x j) ≤ r) :
    fieldStrengthZ4 (cutPot r s A) i j x = fieldStrengthZ4 A i j x := by
  rw [fieldStrength_cutPot, cut_eq_one hrs h0, cut_eq_one hrs hi, cut_eq_one hrs hj]
  ring

theorem fieldStrength_cutPot_eq_zero {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ)
    (i j : Fin 4) {x : SiteZ4} (h0 : s ≤ infNormZ4 x) (hi : s ≤ infNormZ4 (shiftZ4 x i))
    (hj : s ≤ infNormZ4 (shiftZ4 x j)) : fieldStrengthZ4 (cutPot r s A) i j x = 0 := by
  rw [fieldStrength_cutPot, cut_eq_zero hrs h0, cut_eq_zero hrs hi, cut_eq_zero hrs hj]
  ring

/-- The square of the curl under the cutoff at one face. -/
theorem sq_fieldStrength_cutPot_le {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ)
    (i j : Fin 4) (x : SiteZ4) :
    fieldStrengthZ4 (cutPot r s A) i j x ^ 2 ≤
      3 * fieldStrengthZ4 A i j x ^ 2 + 3 / ((s : ℝ) - r) ^ 2 * A (shiftZ4 x i) j ^ 2 +
        3 / ((s : ℝ) - r) ^ 2 * A (shiftZ4 x j) i ^ 2 := by
  have h1 : (0 : ℝ) < (s : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrs)
  have hc0 := cut_nonneg r s x
  have hc1 := cut_le_one r s x
  have di := abs_le.mp (abs_cut_shift_sub_le hrs x i)
  have dj := abs_le.mp (abs_cut_shift_sub_le hrs x j)
  have ha : (cut r s x * fieldStrengthZ4 A i j x) ^ 2 ≤ fieldStrengthZ4 A i j x ^ 2 := by
    rw [mul_pow]
    have h2 : cut r s x ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (fieldStrengthZ4 A i j x)]
  have hb : ((cut r s (shiftZ4 x i) - cut r s x) * A (shiftZ4 x i) j) ^ 2 ≤
      1 / ((s : ℝ) - r) ^ 2 * A (shiftZ4 x i) j ^ 2 := by
    rw [mul_pow, ← one_div_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' di.1 di.2) (sq_nonneg _)
  have hc : ((cut r s (shiftZ4 x j) - cut r s x) * A (shiftZ4 x j) i) ^ 2 ≤
      1 / ((s : ℝ) - r) ^ 2 * A (shiftZ4 x j) i ^ 2 := by
    rw [mul_pow, ← one_div_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' dj.1 dj.2) (sq_nonneg _)
  rw [fieldStrength_cutPot]
  have e : ∀ c : ℝ, 3 / ((s : ℝ) - r) ^ 2 * c = 3 * (1 / ((s : ℝ) - r) ^ 2 * c) := fun c ↦ by
    ring
  rw [e, e]
  nlinarith [sq_nonneg (cut r s x * fieldStrengthZ4 A i j x -
      (cut r s (shiftZ4 x i) - cut r s x) * A (shiftZ4 x i) j),
    sq_nonneg (cut r s x * fieldStrengthZ4 A i j x +
      (cut r s (shiftZ4 x j) - cut r s x) * A (shiftZ4 x j) i),
    sq_nonneg ((cut r s (shiftZ4 x i) - cut r s x) * A (shiftZ4 x i) j +
      (cut r s (shiftZ4 x j) - cut r s x) * A (shiftZ4 x j) i)]

/-! ## Section 3. The sum over the box -/

theorem shift_mem_box {s : ℕ} {x : SiteZ4} (hx : x ∈ boxZ4 s) {i : Fin 4} (hi : x i < s) :
    shiftZ4 x i ∈ boxZ4 s := by
  rw [boxZ4, Fintype.mem_piFinset] at hx ⊢
  intro k
  have hk := Finset.mem_Icc.mp (hx k)
  have e : shiftZ4 x i k = x k + if k = i then 1 else 0 := rfl
  rw [Finset.mem_Icc, e]
  by_cases h : k = i
  · rw [ite_eq_left h]
    subst h
    constructor <;> omega
  · rw [ite_eq_right h]
    constructor <;> omega

theorem le_infNorm_of_coord {s : ℕ} {y : SiteZ4} {k : Fin 4} (h : (s : ℤ) ≤ y k) :
    s ≤ infNormZ4 y := by
  have h1 : (y k).natAbs ≤ infNormZ4 y :=
    Finset.le_sup (f := fun a : Fin 4 ↦ (y a).natAbs) (Finset.mem_univ k)
  omega

/-- The sum of a nonnegative function at the far ends of the links of the box that stay in the
    box is at most its sum over the box. -/
theorem sum_shift_le (s : ℕ) (i : Fin 4) {f : SiteZ4 → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ boxZ4 s, (if shiftZ4 x i ∈ boxZ4 s then f (shiftZ4 x i) else 0) ≤
      ∑ y ∈ boxZ4 s, f y := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun x ↦ shiftZ4 x i)
      ((boxZ4 s).filter fun x ↦ shiftZ4 x i ∈ boxZ4 s : Set SiteZ4) := by
    intro x _ y _ hxy
    have h := congrArg (fun z ↦ unshiftZ4 z i) hxy
    simpa only [unshiftZ4_shiftZ4] using h
  rw [← Finset.sum_image (f := f) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ hf y
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp hx).2

/-- The sum over the box of the squares of one component of the curl under the cutoff. -/
theorem sum_sq_curl_cutPot_plane_le {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ)
    (G : Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (hG : ∀ x ∈ boxZ4 s, ∀ i j : Fin 4, x i < s → x j < s →
      fieldStrengthZ4 A i j x = G i j x) (i j : Fin 4) :
    ∑ x ∈ boxZ4 s, fieldStrengthZ4 (cutPot r s A) i j x ^ 2 ≤
      3 * ∑ x ∈ boxZ4 s, G i j x ^ 2 +
        6 / ((s : ℝ) - r) ^ 2 * ∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2 := by
  have h1 : (0 : ℝ) < (s : ℝ) - r := sub_pos.mpr (by exact_mod_cast hrs)
  have h3 : (0 : ℝ) ≤ 3 / ((s : ℝ) - r) ^ 2 := by positivity
  have hT : ∀ a b : Fin 4,
      ∑ x ∈ boxZ4 s, (if shiftZ4 x a ∈ boxZ4 s then A (shiftZ4 x a) b ^ 2 else 0) ≤
        ∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2 := fun a b ↦
    (sum_shift_le s a fun y ↦ sq_nonneg (A y b)).trans (Finset.sum_le_sum fun y _ ↦
      Finset.single_le_sum (f := fun k ↦ A y k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b))
  have hpt : ∀ x ∈ boxZ4 s, fieldStrengthZ4 (cutPot r s A) i j x ^ 2 ≤
      3 * G i j x ^ 2 +
        3 / ((s : ℝ) - r) ^ 2 * (if shiftZ4 x i ∈ boxZ4 s then A (shiftZ4 x i) j ^ 2 else 0) +
        3 / ((s : ℝ) - r) ^ 2 *
          (if shiftZ4 x j ∈ boxZ4 s then A (shiftZ4 x j) i ^ 2 else 0) := by
    intro x hx
    have hxi : x i ≤ s := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) i)).2
    have hxj : x j ≤ s := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) j)).2
    by_cases hin : x i < s ∧ x j < s
    · rw [ite_eq_left (shift_mem_box hx hin.1), ite_eq_left (shift_mem_box hx hin.2),
        ← hG x hx i j hin.1 hin.2]
      exact sq_fieldStrength_cutPot_le hrs A i j x
    · have hk : ∃ k : Fin 4, (s : ℤ) ≤ x k := by
        by_cases hi : x i < s
        · exact ⟨j, not_lt.mp fun hj ↦ hin ⟨hi, hj⟩⟩
        · exact ⟨i, not_lt.mp hi⟩
      obtain ⟨k, hk⟩ := hk
      have e0 : s ≤ infNormZ4 x := le_infNorm_of_coord hk
      have es : ∀ a : Fin 4, s ≤ infNormZ4 (shiftZ4 x a) := fun a ↦ by
        refine le_infNorm_of_coord (k := k) ?_
        have e : shiftZ4 x a k = x k + if k = a then 1 else 0 := rfl
        rw [e]
        split_ifs <;> omega
      rw [fieldStrength_cutPot_eq_zero hrs A i j e0 (es i) (es j)]
      have t1 : (0 : ℝ) ≤ if shiftZ4 x i ∈ boxZ4 s then A (shiftZ4 x i) j ^ 2 else 0 := by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      have t2 : (0 : ℝ) ≤ if shiftZ4 x j ∈ boxZ4 s then A (shiftZ4 x j) i ^ 2 else 0 := by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      have t3 := mul_nonneg h3 t1
      have t4 := mul_nonneg h3 t2
      nlinarith [sq_nonneg (G i j x)]
  calc ∑ x ∈ boxZ4 s, fieldStrengthZ4 (cutPot r s A) i j x ^ 2
      ≤ ∑ x ∈ boxZ4 s, (3 * G i j x ^ 2 +
          3 / ((s : ℝ) - r) ^ 2 *
            (if shiftZ4 x i ∈ boxZ4 s then A (shiftZ4 x i) j ^ 2 else 0) +
          3 / ((s : ℝ) - r) ^ 2 *
            (if shiftZ4 x j ∈ boxZ4 s then A (shiftZ4 x j) i ^ 2 else 0)) :=
        Finset.sum_le_sum hpt
    _ = 3 * ∑ x ∈ boxZ4 s, G i j x ^ 2 +
          3 / ((s : ℝ) - r) ^ 2 *
            ∑ x ∈ boxZ4 s, (if shiftZ4 x i ∈ boxZ4 s then A (shiftZ4 x i) j ^ 2 else 0) +
          3 / ((s : ℝ) - r) ^ 2 *
            ∑ x ∈ boxZ4 s, (if shiftZ4 x j ∈ boxZ4 s then A (shiftZ4 x j) i ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ 3 * ∑ x ∈ boxZ4 s, G i j x ^ 2 +
          6 / ((s : ℝ) - r) ^ 2 * ∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2 := by
        have a1 := mul_le_mul_of_nonneg_left (hT i j) h3
        have a2 := mul_le_mul_of_nonneg_left (hT j i) h3
        have e : 6 / ((s : ℝ) - r) ^ 2 * ∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2 =
            3 / ((s : ℝ) - r) ^ 2 * (∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2) +
              3 / ((s : ℝ) - r) ^ 2 * ∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2 := by ring
        rw [e]
        linarith

/-- **THE SUM OF THE SQUARES OF THE CURL UNDER THE CUTOFF.** If the potential `A` has the curl `G`
    on the faces with all corners in the box of the radius `s`, the potential under the cutoff
    between the radii `r < s` has a curl whose sum of squares over the box is at most three times
    that of `G` plus `36 / (s - r) ^ 2` times the sum of the squares of `A` over the box. -/
theorem sum_sq_curl_cutPot_le {r s : ℕ} (hrs : r < s) (A : SiteZ4 → Fin 4 → ℝ)
    (G : Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (hG : ∀ x ∈ boxZ4 s, ∀ i j : Fin 4, x i < s → x j < s →
      fieldStrengthZ4 A i j x = G i j x) :
    ∑ x ∈ boxZ4 s, ∑ p : Plane, fieldStrengthZ4 (cutPot r s A) p.1.1 p.1.2 x ^ 2 ≤
      3 * ∑ x ∈ boxZ4 s, ∑ p : Plane, G p.1.1 p.1.2 x ^ 2 +
        36 / ((s : ℝ) - r) ^ 2 * ∑ y ∈ boxZ4 s, ∑ k, A y k ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := boxZ4 s) (t := (Finset.univ : Finset Plane))]
  have h := Finset.sum_le_sum fun (p : Plane) (_ : p ∈ Finset.univ) ↦
    sum_sq_curl_cutPot_plane_le hrs A G hG p.1.1 p.1.2
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    show Fintype.card Plane = 6 by decide, nsmul_eq_mul]
  push_cast
  ring

end

end Aperanton.CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D
