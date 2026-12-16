/-
  Aperanton/ReducedFormUnique.lean -- A REDUCED BINARY QUADRATIC FORM IS ALONE IN ITS PROPER CLASS,
  AND ITS PROPER AUTOMORPHS ARE THE SET `autSet` OF 2, 4 OR 6 SUBSTITUTIONS COUNTED BY
  `autOrderForm`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 42 (staked before this module, commit 3a2294700f).  Seat iii-6f, 2026-11-17.  The second
  module of the Lane 2 glue; W = 0 (Lagrange, Gauss): the build is the earning.

    RF0 `isRed_of_mem_reducedForms`: a member of the kernel's `reducedForms N` is reduced, with
        `4ac = b² + N`.
    RF1 `bq_ge`: the minimum of a reduced form off the origin is `a`.
    RF2 `eq_of_bq_eq`, `minvec_bounds`: the minimum is taken off the line `y = 0` only when
        `a = c`, and only at vectors with entries in `{-1, 0, 1}`.
    RF3 `reduced_unique`: two reduced forms related by a substitution of determinant `1` are equal.
    RF4 `automorph_mem_autSet`, `card_autSet_eq_autOrderForm`.

  WHAT THIS IS NOT.  A statement on a lattice or on a curve.  `DeuringLiftAt p t` is not proved for
  any `p`, `t`.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.DeuringGroupoidMass
public import Aperanton.DeuringLattice

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.ReducedFormUnique

open Aperanton.DeuringLattice Aperanton.DeuringGroupoidMass

/-- A reduced positive form `(a, b, c)`, with the conventions of the kernel's `reducedForms`. -/
structure IsRed (a b c : ℤ) : Prop where
  pos : 0 < a
  lo : -a < b
  hi : b ≤ a
  ac : a ≤ c
  eq : a = c → 0 ≤ b

/-- **RF0.** A member of `reducedForms N` is reduced, and `4ac = b² + N`. -/
theorem isRed_of_mem_reducedForms {N : ℕ} {q : Σ _a : ℤ, ℤ} (hq : q ∈ reducedForms N) :
    IsRed q.1 q.2 ((q.2 ^ 2 + (N : ℤ)) / (4 * q.1)) ∧
      4 * q.1 * ((q.2 ^ 2 + (N : ℤ)) / (4 * q.1)) = q.2 ^ 2 + (N : ℤ) := by
  unfold reducedForms at hq
  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hq
  obtain ⟨⟨⟨ha1, _⟩, hb1, hb2⟩, hdvd, hac, heq⟩ := hq
  exact ⟨⟨by omega, by omega, hb2, hac, heq⟩, Int.mul_ediv_cancel' hdvd⟩

theorem four_mul_bq (a b c x y : ℤ) :
    4 * a * bq a b c x y = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by
  unfold bq
  ring

theorem IsRed.disc_ge {a b c : ℤ} (h : IsRed a b c) : 3 * a ^ 2 ≤ 4 * a * c - b ^ 2 := by
  have e1 := mul_nonneg (by linarith [h.hi] : (0 : ℤ) ≤ a - b) (by linarith [h.lo] : (0 : ℤ) ≤ a + b)
  have e2 := mul_nonneg h.pos.le (by linarith [h.ac] : (0 : ℤ) ≤ c - a)
  nlinarith

theorem sq_sub_self_nonneg (x : ℤ) : 0 ≤ x ^ 2 - x := by
  rcases le_or_gt x 0 with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x) (by linarith : (0 : ℤ) ≤ x - 1)]

theorem sq_add_self_nonneg (x : ℤ) : 0 ≤ x ^ 2 + x := by
  rcases le_or_gt x (-1) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -x) (by linarith : (0 : ℤ) ≤ -x - 1)]
  · nlinarith [sq_nonneg x]

theorem four_le_sq {y : ℤ} (hy : y ≤ -2 ∨ 2 ≤ y) : 4 ≤ y ^ 2 := by
  rcases hy with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -y - 2) (by linarith : (0 : ℤ) ≤ -y + 2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ y - 2) (by linarith : (0 : ℤ) ≤ y + 2)]

/-- At `y = ±1` a reduced form is at least `c`. -/
theorem bq_pm_one_ge {a b c : ℤ} (h : IsRed a b c) (x : ℤ) :
    c ≤ bq a b c x 1 ∧ c ≤ bq a b c x (-1) := by
  have hx1 := sq_sub_self_nonneg x
  have hx2 := sq_add_self_nonneg x
  have h1 : (0 : ℤ) ≤ a + b := by linarith [h.lo]
  have h2 : (0 : ℤ) ≤ a - b := by linarith [h.hi]
  have e1 := mul_nonneg h1 hx2
  have e2 := mul_nonneg h2 hx1
  have e3 := mul_nonneg h1 hx1
  have e4 := mul_nonneg h2 hx2
  constructor
  · unfold bq
    nlinarith
  · unfold bq
    nlinarith

/-- At `|y| ≥ 2` a reduced form is at least `3a`. -/
theorem bq_ge_of_sq {a b c : ℤ} (h : IsRed a b c) (x y : ℤ) (hy : 4 ≤ y ^ 2) :
    3 * a ≤ bq a b c x y := by
  have h4 := four_mul_bq a b c x y
  have hd := h.disc_ge
  have hpos := h.pos
  have hD0 : (0 : ℤ) ≤ 4 * a * c - b ^ 2 := le_trans (by positivity) hd
  have e1 : 3 * a ^ 2 * 4 ≤ (4 * a * c - b ^ 2) * y ^ 2 := mul_le_mul hd hy (by norm_num) hD0
  have e2 : 12 * a ^ 2 ≤ 4 * a * bq a b c x y := by
    nlinarith [sq_nonneg (2 * a * x + b * y)]
  by_contra hlt
  push Not at hlt
  have e3 := mul_lt_mul_of_pos_left hlt hpos
  nlinarith

/-- **RF1.** The minimum of a reduced form off the origin is `a`. -/
theorem bq_ge {a b c : ℤ} (h : IsRed a b c) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    a ≤ bq a b c x y := by
  have hpos := h.pos
  rcases (by omega : y ≤ -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ 2 ≤ y) with hy | hy | hy | hy | hy
  · have := bq_ge_of_sq h x y (four_le_sq (Or.inl hy))
    linarith
  · subst hy
    linarith [(bq_pm_one_ge h x).2, h.ac]
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with hx | hy0
      · exact hx
      · exact absurd rfl hy0
    have hx2 : 1 ≤ x ^ 2 := by
      rcases (by omega : x ≤ -1 ∨ 1 ≤ x) with h1 | h1 <;> nlinarith
    have e := mul_le_mul_of_nonneg_left hx2 hpos.le
    unfold bq
    nlinarith
  · subst hy
    linarith [(bq_pm_one_ge h x).1, h.ac]
  · have := bq_ge_of_sq h x y (four_le_sq (Or.inr hy))
    linarith

/-- **RF2.** The minimum is taken off the line `y = 0` only when `a = c`. -/
theorem eq_of_bq_eq {a b c : ℤ} (h : IsRed a b c) {x y : ℤ} (hy : y ≠ 0)
    (he : bq a b c x y = a) : a = c := by
  have hpos := h.pos
  rcases (by omega : y ≤ -2 ∨ y = -1 ∨ y = 1 ∨ 2 ≤ y) with hy' | hy' | hy' | hy'
  · have := bq_ge_of_sq h x y (four_le_sq (Or.inl hy'))
    linarith
  · subst hy'
    exact le_antisymm h.ac (by linarith [(bq_pm_one_ge h x).2])
  · subst hy'
    exact le_antisymm h.ac (by linarith [(bq_pm_one_ge h x).1])
  · have := bq_ge_of_sq h x y (four_le_sq (Or.inr hy'))
    linarith

/-- The linear part beats `2a` at `|x| ≥ 2`. -/
theorem lin_part_ge {a b : ℤ} (ha : 0 < a) (hlo : -a < b) (hhi : b ≤ a) {x : ℤ}
    (hx : x ≤ -2 ∨ 2 ≤ x) : 2 * a ≤ a * x ^ 2 + b * x ∧ 2 * a ≤ a * x ^ 2 - b * x := by
  rcases hx with hx | hx
  · have e1 := mul_nonneg ha.le
      (mul_nonneg (by linarith : (0 : ℤ) ≤ -x - 2) (by linarith : (0 : ℤ) ≤ -x + 1))
    have e2 := mul_nonneg (by linarith : (0 : ℤ) ≤ a - b) (by linarith : (0 : ℤ) ≤ -x)
    have e3 := mul_nonneg (by linarith : (0 : ℤ) ≤ a + b) (by linarith : (0 : ℤ) ≤ -x)
    constructor <;> nlinarith
  · have e1 := mul_nonneg ha.le
      (mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2) (by linarith : (0 : ℤ) ≤ x + 1))
    have e2 := mul_nonneg (by linarith : (0 : ℤ) ≤ a + b) (by linarith : (0 : ℤ) ≤ x)
    have e3 := mul_nonneg (by linarith : (0 : ℤ) ≤ a - b) (by linarith : (0 : ℤ) ≤ x)
    constructor <;> nlinarith

/-- **RF2.** A vector at which a reduced form takes its minimum has entries in `{-1, 0, 1}`. -/
theorem minvec_bounds {a b c : ℤ} (h : IsRed a b c) {x y : ℤ} (he : bq a b c x y = a) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have hpos := h.pos
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    by_contra hcon
    have := bq_ge_of_sq h x y (four_le_sq (by omega))
    linarith
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    by_contra hcon
    have hx2 : x ≤ -2 ∨ 2 ≤ x := by omega
    obtain ⟨l1, l2⟩ := lin_part_ge hpos h.lo h.hi hx2
    rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with hy' | hy' | hy'
    · subst hy'
      unfold bq at he
      nlinarith [h.ac]
    · subst hy'
      have h4 := four_le_sq hx2
      have e := mul_le_mul_of_nonneg_left h4 hpos.le
      unfold bq at he
      nlinarith
    · subst hy'
      unfold bq at he
      nlinarith [h.ac]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- **RF3. A REDUCED FORM IS ALONE IN ITS PROPER CLASS.** -/
theorem reduced_unique {a b c a' b' c' : ℤ} (h : IsRed a b c) (h' : IsRed a' b' c')
    {r s u v : ℤ} (hdet : r * v - s * u = 1)
    (hq : ∀ x y : ℤ, bq a' b' c' x y = bq a b c (r * x + s * y) (u * x + v * y)) :
    a' = a ∧ b' = b ∧ c' = c := by
  have hinv : ∀ x y : ℤ, bq a b c x y = bq a' b' c' (v * x - s * y) (-u * x + r * y) := by
    intro x y
    rw [hq]
    have e1 : r * (v * x - s * y) + s * (-u * x + r * y) = x := by linear_combination x * hdet
    have e2 : u * (v * x - s * y) + v * (-u * x + r * y) = y := by linear_combination y * hdet
    rw [e1, e2]
  have ha' : a' = bq a b c r u := by
    have e := hq 1 0
    unfold bq at e ⊢
    linear_combination e
  have ha : a = bq a' b' c' v (-u) := by
    have e := hinv 1 0
    unfold bq at e ⊢
    linear_combination e
  have hc' : c' = bq a b c s v := by
    have e := hq 0 1
    unfold bq at e ⊢
    linear_combination e
  have hb' : b' = 2 * a * (r * s) + b * (r * v + s * u) + 2 * c * (u * v) := by
    have h11 := hq 1 1
    have h10 := hq 1 0
    have h01 := hq 0 1
    unfold bq at h11 h10 h01
    linear_combination h11 - h10 - h01
  have hru : r ≠ 0 ∨ u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hdet
    norm_num at hdet
  have hvu : v ≠ 0 ∨ -u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hu0 : u = 0 := by linarith [hcon.2]
    rw [hcon.1, hu0] at hdet
    norm_num at hdet
  have h1 : a ≤ a' := by rw [ha']; exact bq_ge h hru
  have h2 : a' ≤ a := by rw [ha]; exact bq_ge h' hvu
  have haa : a' = a := le_antisymm h2 h1
  by_cases hu : u = 0
  · subst hu
    have hrv : r * v = 1 := by linarith [hdet]
    have hapos := h.pos
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hrv with hr | hr
    · subst hr
      have hv : v = 1 := by linarith [hrv]
      subst hv
      have hb2 : b' = b + 2 * (a * s) := by linear_combination hb'
      have hs : s = 0 := by
        have hl := h.lo
        have hh := h.hi
        have hl' := h'.lo
        have hh' := h'.hi
        rw [haa] at hl' hh'
        have l1 : a * s < a * 1 := by nlinarith
        have l2 : a * (-1) < a * s := by nlinarith
        have s1 : s < 1 := lt_of_mul_lt_mul_left l1 hapos.le
        have s2 : -1 < s := lt_of_mul_lt_mul_left l2 hapos.le
        omega
      subst hs
      refine ⟨haa, by linarith [hb2], ?_⟩
      rw [hc']
      unfold bq
      ring
    · subst hr
      have hv : v = -1 := by linarith [hrv]
      subst hv
      have hb2 : b' = b - 2 * (a * s) := by linear_combination hb'
      have hs : s = 0 := by
        have hl := h.lo
        have hh := h.hi
        have hl' := h'.lo
        have hh' := h'.hi
        rw [haa] at hl' hh'
        have l1 : a * s < a * 1 := by nlinarith
        have l2 : a * (-1) < a * s := by nlinarith
        have s1 : s < 1 := lt_of_mul_lt_mul_left l1 hapos.le
        have s2 : -1 < s := lt_of_mul_lt_mul_left l2 hapos.le
        omega
      subst hs
      refine ⟨haa, by linarith [hb2], ?_⟩
      rw [hc']
      unfold bq
      ring
  · have hac : a = c := eq_of_bq_eq h hu (by rw [← ha', haa])
    have hac' : a' = c' := eq_of_bq_eq h' (neg_ne_zero.mpr hu) (by rw [← ha, haa])
    have hsq : (r * v - s * u) ^ 2 = 1 := by rw [hdet]; ring
    have hdisc : b' ^ 2 - 4 * a' * c' = b ^ 2 - 4 * a * c := by
      rw [hb', hc', ha']
      unfold bq
      linear_combination (b ^ 2 - 4 * a * c) * hsq
    have hbb : (b' - b) * (b' + b) = 0 := by
      have e1 : c = a := hac.symm
      have e2 : c' = a' := hac'.symm
      rw [e1, e2, haa] at hdisc
      linear_combination hdisc
    have hb0 : 0 ≤ b := h.eq hac
    have hb0' : 0 ≤ b' := h'.eq hac'
    have hbeq : b' = b := by
      rcases mul_eq_zero.mp hbb with e | e
      · linarith
      · omega
    exact ⟨haa, hbeq, by rw [← hac', haa, hac]⟩

/-- The proper automorphs of a reduced form, classified. -/
theorem automorph_cases {a b c : ℤ} (h : IsRed a b c) {r s u v : ℤ} (hdet : r * v - s * u = 1)
    (hq : ∀ x y : ℤ, bq a b c x y = bq a b c (r * x + s * y) (u * x + v * y)) :
    (r = 1 ∧ s = 0 ∧ u = 0 ∧ v = 1) ∨ (r = -1 ∧ s = 0 ∧ u = 0 ∧ v = -1) ∨
      (b = 0 ∧ a = c ∧
        ((r = 0 ∧ s = -1 ∧ u = 1 ∧ v = 0) ∨ (r = 0 ∧ s = 1 ∧ u = -1 ∧ v = 0))) ∨
      (b = a ∧ a = c ∧
        ((r = 0 ∧ s = -1 ∧ u = 1 ∧ v = 1) ∨ (r = 0 ∧ s = 1 ∧ u = -1 ∧ v = -1) ∨
          (r = -1 ∧ s = -1 ∧ u = 1 ∧ v = 0) ∨ (r = 1 ∧ s = 1 ∧ u = -1 ∧ v = 0))) := by
  have hapos := h.pos
  have ha : a = a * (r * r) + b * (r * u) + c * (u * u) := by
    have e := hq 1 0
    unfold bq at e
    linear_combination e
  have hc : c = a * (s * s) + b * (s * v) + c * (v * v) := by
    have e := hq 0 1
    unfold bq at e
    linear_combination e
  have hb : b = 2 * a * (r * s) + b * (r * v + s * u) + 2 * c * (u * v) := by
    have h11 := hq 1 1
    have h10 := hq 1 0
    have h01 := hq 0 1
    unfold bq at h11 h10 h01
    linear_combination h11 - h10 - h01
  by_cases hu : u = 0
  · subst hu
    have hrv : r * v = 1 := by linarith [hdet]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hrv with hr | hr
    · subst hr
      have hv : v = 1 := by linarith [hrv]
      subst hv
      have hs2 : 2 * (a * s) = 0 := by linear_combination -hb
      have hs0 : a * s = 0 := by linarith
      rcases mul_eq_zero.mp hs0 with e | e
      · omega
      · exact Or.inl ⟨rfl, e, rfl, rfl⟩
    · subst hr
      have hv : v = -1 := by linarith [hrv]
      subst hv
      have hs2 : 2 * (a * s) = 0 := by linear_combination hb
      have hs0 : a * s = 0 := by linarith
      rcases mul_eq_zero.mp hs0 with e | e
      · omega
      · exact Or.inr (Or.inl ⟨rfl, e, rfl, rfl⟩)
  · have he1 : bq a b c r u = a := by unfold bq; linear_combination -ha
    have hac : a = c := eq_of_bq_eq h hu he1
    have he2 : bq a b c s v = a := by unfold bq; linear_combination -hc - hac
    obtain ⟨hr1, hr2, hu1, hu2⟩ := minvec_bounds h he1
    obtain ⟨hs1, hs2, hv1, hv2⟩ := minvec_bounds h he2
    have hb0 : 0 ≤ b := h.eq hac
    have hba : b ≤ a := h.hi
    subst hac
    clear hq he1 he2 h
    have hr : r = -1 ∨ r = 0 ∨ r = 1 := by omega
    have hu' : u = -1 ∨ u = 1 := by omega
    have hs : s = -1 ∨ s = 0 ∨ s = 1 := by omega
    have hv : v = -1 ∨ v = 0 ∨ v = 1 := by omega
    clear hr1 hr2 hu1 hu2 hs1 hs2 hv1 hv2 hu
    rcases hu' with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega

/-- The set of the proper automorphs of a reduced form, as rows `(r, s, u, v)` of the substitution
`(x, y) ↦ (r x + s y, u x + v y)`. -/
def autSet (a b c : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  if b = 0 ∧ a = c then {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 0), (0, 1, -1, 0)}
  else if b = a ∧ a = c then
    {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 1), (0, 1, -1, -1), (-1, -1, 1, 0), (1, 1, -1, 0)}
  else {(1, 0, 0, 1), (-1, 0, 0, -1)}

/-- **RF4.** A substitution of determinant `1` that keeps a reduced form is in `autSet`. -/
theorem automorph_mem_autSet {a b c : ℤ} (h : IsRed a b c) {r s u v : ℤ}
    (hdet : r * v - s * u = 1)
    (hq : ∀ x y : ℤ, bq a b c x y = bq a b c (r * x + s * y) (u * x + v * y)) :
    (r, s, u, v) ∈ autSet a b c := by
  have hc0 : c ≠ 0 := by have := h.pos; have := h.ac; omega
  rcases automorph_cases h hdet hq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨hb, hac, hcase⟩ | ⟨hb, hac, hcase⟩
  · unfold autSet
    split_ifs <;> simp
  · unfold autSet
    split_ifs <;> simp
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [autSet, hb, hac]
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> simp [autSet, hb, hac, hc0]

theorem card_autSet (a b c : ℤ) :
    (autSet a b c).card = if b = 0 ∧ a = c then 4 else if b = a ∧ a = c then 6 else 2 := by
  unfold autSet
  split_ifs <;> decide

/-- **RF4.** The number of the members of `autSet` is the kernel's `autOrderForm`. -/
theorem card_autSet_eq_autOrderForm (N : ℕ) (q : Σ _a : ℤ, ℤ) :
    (autSet q.1 q.2 ((q.2 ^ 2 + (N : ℤ)) / (4 * q.1))).card = autOrderForm N q := by
  rw [card_autSet]
  rfl

end Aperanton.ReducedFormUnique

#print axioms Aperanton.ReducedFormUnique.isRed_of_mem_reducedForms
#print axioms Aperanton.ReducedFormUnique.bq_ge
#print axioms Aperanton.ReducedFormUnique.reduced_unique
#print axioms Aperanton.ReducedFormUnique.automorph_mem_autSet
#print axioms Aperanton.ReducedFormUnique.card_autSet_eq_autOrderForm
