/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib
/-!
# Jets of finite differences in a ring with a multiplier bound and a norm, and their products

Namespace
`Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D`.

## What it binds

A ring, two real functions on it and the pointwise ring of the families on two, three and four
nodes. Nothing of the lattice enters.

## What it proves

1. `NormPair`, `normPair_nu_sub`, `normPair_mu_list_prod_le`, `nu_add3_le`, `nu_add4_le`: A
   MULTIPLIER BOUND AND A NORM. `mu` is nonnegative, at most one at the unit and
   submultiplicative; `nu` is nonnegative, zero at zero, subadditive and even; a product is
   bounded in `nu` by `mu a * nu b`, by `nu a * mu b` and by `nu a * nu b`.
2. `top2`, `jet2Val`, `le_top2_zero`, `le_top2_one`, `top2_nonneg`, `jet2Val_le_of_bounds`,
   `jet2Val_mul_le`, `jet2`, `jet2_first_le`: TWO NODES. The jet `top + s * nu (F 1 - F 0)` of
   a product of two families is at most the product of the jets, for every `s >= 0`; the jets
   are a multiplier bound and a norm on the ring of the families.
3. `top3`, `first3`, `second3`, `jet3Val`, `le_top3_zero`, `le_top3_one`, `le_top3_two`,
   `top3_nonneg`, `first3_nonneg`, `jet3Val_le_of_bounds`, `top3_mul_le`, `first3_mul_le`,
   `second3_mul_le`, `jet3Val_mul_le`, `jet3`, `jet3_parts_le`: THREE NODES. The second
   difference of a product is
   `F 0 * D2 G + 2 (F 1 - F 0) * (G 2 - G 1) + D2 F * G 2`, so the jet
   `top + t * first + t ^ 2 * second / 2` is submultiplicative.
4. `top4`, `first4`, `second4`, `third4`, `jet4Val`, `le_top4_zero`, `le_top4_one`,
   `le_top4_two`, `le_top4_three`, `top4_nonneg`, `le_first4_zero`, `le_first4_one`,
   `le_first4_two`, `first4_nonneg`, `second4_nonneg`, `jet4Val_le_of_bounds`, `top4_mul_le`,
   `first4_mul_le`, `second4_mul_le`, `third4_mul_le`, `jet4Val_mul_le`, `jet4`,
   `jet4_third_le`: FOUR NODES. The third difference of a product is
   `F 0 * D3 G + 3 (F 1 - F 0) * D2 G' + 3 D2 F * (G 3 - G 2) + D3 F * G 3`, so the jet
   `top + t * first + t ^ 2 * second / 2 + t ^ 3 * third / 6` is submultiplicative.

## The field it works towards

The estimates of the block step in a frame that moves with the background ask differences in
several variables at once: of a plaquette or a path of the kernel between two or three
backgrounds, and of the second and the third order in the chart coordinates. A family of
families is a family in the ring of the families, and by statements 2 to 4 that ring carries a
multiplier bound and a norm again, so the jets nest and a mixed difference of a product of
links is read off a product of numbers. With the multiplier bound one on the unitary matrices
and the Frobenius norm as the norm, this is the calculus of root 2025 in every number of
variables. It works towards the dial share errors `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every ring; no commutativity, no topology and no scalar multiplication enters.
-/

namespace Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D

open Filter Topology

set_option autoImplicit false

noncomputable section

variable {A : Type*} [Ring A]

/-! ## Section 1. A multiplier bound and a norm on a ring -/

/-- A multiplier bound `mu` and a norm `nu` on a ring: `nu` is subadditive and even, and a
    product is bounded in `nu` by `mu` of one factor times `nu` of the other, on either side,
    and by the product of the two values of `nu`; `mu` is submultiplicative. -/
structure NormPair (A : Type*) [Ring A] where
  /-- the multiplier bound -/
  mu : A → ℝ
  /-- the norm -/
  nu : A → ℝ
  mu_nonneg : ∀ a, 0 ≤ mu a
  nu_nonneg : ∀ a, 0 ≤ nu a
  mu_one : mu 1 ≤ 1
  nu_zero : nu 0 = 0
  nu_add : ∀ a b, nu (a + b) ≤ nu a + nu b
  nu_neg : ∀ a, nu (-a) = nu a
  mu_mul : ∀ a b, mu (a * b) ≤ mu a * mu b
  mu_nu_mul : ∀ a b, nu (a * b) ≤ mu a * nu b
  nu_mu_mul : ∀ a b, nu (a * b) ≤ nu a * mu b
  nu_nu_mul : ∀ a b, nu (a * b) ≤ nu a * nu b

/-- The norm of a difference. -/
theorem normPair_nu_sub (P : NormPair A) (a b : A) : P.nu (a - b) ≤ P.nu a + P.nu b := by
  have h := P.nu_add a (-b)
  rwa [P.nu_neg, ← sub_eq_add_neg] at h

/-- The multiplier bound of a product of a list is at most the product of the bounds. -/
theorem normPair_mu_list_prod_le (P : NormPair A) (l : List A) :
    P.mu l.prod ≤ (l.map P.mu).prod := by
  induction l with
  | nil => simpa using P.mu_one
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (P.mu_mul a l.prod).trans (mul_le_mul_of_nonneg_left ih (P.mu_nonneg a))

theorem nu_add3_le {nu : A → ℝ} (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y) (x y z : A) :
    nu (x + y + z) ≤ nu x + nu y + nu z :=
  (hadd _ _).trans (add_le_add (hadd _ _) le_rfl)

theorem nu_add4_le {nu : A → ℝ} (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y) (x y z w : A) :
    nu (x + y + z + w) ≤ nu x + nu y + nu z + nu w :=
  (hadd _ _).trans (add_le_add (nu_add3_le hadd _ _ _) le_rfl)

/-! ## Section 2. Two nodes: the first difference -/

/-- The larger of the values of `g` at the two nodes. -/
def top2 (g : A → ℝ) (F : Fin 2 → A) : ℝ := max (g (F 0)) (g (F 1))

/-- The jet of a family on two nodes at the parameter `s`. -/
def jet2Val (g nu : A → ℝ) (s : ℝ) (F : Fin 2 → A) : ℝ := top2 g F + s * nu (F 1 - F 0)

omit [Ring A] in
theorem le_top2_zero (g : A → ℝ) (F : Fin 2 → A) : g (F 0) ≤ top2 g F := le_max_left _ _

omit [Ring A] in
theorem le_top2_one (g : A → ℝ) (F : Fin 2 → A) : g (F 1) ≤ top2 g F := le_max_right _ _

omit [Ring A] in
theorem top2_nonneg {g : A → ℝ} (hg : ∀ x, 0 ≤ g x) (F : Fin 2 → A) : 0 ≤ top2 g F :=
  (hg _).trans (le_top2_zero g F)

/-- A jet on two nodes from bounds of its parts. -/
theorem jet2Val_le_of_bounds {g nu : A → ℝ} {s : ℝ} (hs : 0 ≤ s) {F : Fin 2 → A} {n e : ℝ}
    (h0 : g (F 0) ≤ n) (h1 : g (F 1) ≤ n) (he : nu (F 1 - F 0) ≤ e) :
    jet2Val g nu s F ≤ n + s * e := by
  unfold jet2Val top2
  exact add_le_add (max_le h0 h1) (mul_le_mul_of_nonneg_left he hs)

/-- **The jet on two nodes of a product.** -/
theorem jet2Val_mul_le {a b c nu : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (hc : ∀ x y, c (x * y) ≤ a x * b y) (h1 : ∀ x y, nu (x * y) ≤ nu x * b y)
    (h2 : ∀ x y, nu (x * y) ≤ a x * nu y) {s : ℝ} (hs : 0 ≤ s) (F G : Fin 2 → A) :
    jet2Val c nu s (F * G) ≤ jet2Val a nu s F * jet2Val b nu s G := by
  have hnA := top2_nonneg ha F
  have hnB := top2_nonneg hb G
  have v0 : c (F 0 * G 0) ≤ top2 a F * top2 b G :=
    (hc _ _).trans (mul_le_mul (le_top2_zero a F) (le_top2_zero b G) (hb _) hnA)
  have v1 : c (F 1 * G 1) ≤ top2 a F * top2 b G :=
    (hc _ _).trans (mul_le_mul (le_top2_one a F) (le_top2_one b G) (hb _) hnA)
  have id1 : F 1 * G 1 - F 0 * G 0 = (F 1 - F 0) * G 1 + F 0 * (G 1 - G 0) := by noncomm_ring
  have d : nu (F 1 * G 1 - F 0 * G 0) ≤
      nu (F 1 - F 0) * top2 b G + top2 a F * nu (G 1 - G 0) := by
    rw [id1]
    exact (hadd _ _).trans (add_le_add
      ((h1 _ _).trans (mul_le_mul_of_nonneg_left (le_top2_one b G) (hnu _)))
      ((h2 _ _).trans (mul_le_mul_of_nonneg_right (le_top2_zero a F) (hnu _))))
  have hmax : top2 c (F * G) ≤ top2 a F * top2 b G := by
    unfold top2
    simp only [Pi.mul_apply]
    exact max_le v0 v1
  have hd := mul_le_mul_of_nonneg_left d hs
  have hsq := mul_nonneg (mul_nonneg hs hs) (mul_nonneg (hnu (F 1 - F 0)) (hnu (G 1 - G 0)))
  unfold jet2Val
  simp only [Pi.mul_apply]
  nlinarith [hmax, hd, hsq]

/-- **The jets on two nodes of a multiplier bound and a norm are a multiplier bound and a norm
    on the ring of the families.** -/
def jet2 (P : NormPair A) (s : ℝ) (hs : 0 ≤ s) : NormPair (Fin 2 → A) where
  mu F := jet2Val P.mu P.nu s F
  nu F := jet2Val P.nu P.nu s F
  mu_nonneg F := add_nonneg (top2_nonneg P.mu_nonneg F) (mul_nonneg hs (P.nu_nonneg _))
  nu_nonneg F := add_nonneg (top2_nonneg P.nu_nonneg F) (mul_nonneg hs (P.nu_nonneg _))
  mu_one := by
    have h := jet2Val_le_of_bounds (g := P.mu) (nu := P.nu) hs (F := (1 : Fin 2 → A))
      (n := 1) (e := 0) P.mu_one P.mu_one (by simp [P.nu_zero])
    simpa using h
  nu_zero := by
    unfold jet2Val top2
    simp [P.nu_zero]
  nu_add F G := by
    have t0 := (P.nu_add (F 0) (G 0)).trans
      (add_le_add (le_top2_zero P.nu F) (le_top2_zero P.nu G))
    have t1 := (P.nu_add (F 1) (G 1)).trans
      (add_le_add (le_top2_one P.nu F) (le_top2_one P.nu G))
    have e : (F + G) 1 - (F + G) 0 = (F 1 - F 0) + (G 1 - G 0) := by
      simp only [Pi.add_apply]
      abel
    have d := P.nu_add (F 1 - F 0) (G 1 - G 0)
    rw [← e] at d
    have hd := mul_le_mul_of_nonneg_left d hs
    have hmax : top2 P.nu (F + G) ≤ top2 P.nu F + top2 P.nu G := max_le t0 t1
    unfold jet2Val
    linarith
  nu_neg F := by
    have e : (-F) 1 - (-F) 0 = -(F 1 - F 0) := by
      simp only [Pi.neg_apply]
      abel
    unfold jet2Val top2
    rw [e, P.nu_neg]
    simp only [Pi.neg_apply, P.nu_neg]
  mu_mul F G := jet2Val_mul_le P.mu_nonneg P.mu_nonneg P.nu_nonneg P.nu_add P.mu_mul
    P.nu_mu_mul P.mu_nu_mul hs F G
  mu_nu_mul F G := jet2Val_mul_le P.mu_nonneg P.nu_nonneg P.nu_nonneg P.nu_add P.mu_nu_mul
    P.nu_nu_mul P.mu_nu_mul hs F G
  nu_mu_mul F G := jet2Val_mul_le P.nu_nonneg P.mu_nonneg P.nu_nonneg P.nu_add P.nu_mu_mul
    P.nu_mu_mul P.nu_nu_mul hs F G
  nu_nu_mul F G := jet2Val_mul_le P.nu_nonneg P.nu_nonneg P.nu_nonneg P.nu_add P.nu_nu_mul
    P.nu_nu_mul P.nu_nu_mul hs F G

/-- The first difference of a family on two nodes is read off its jet. -/
theorem jet2_first_le (P : NormPair A) {s : ℝ} (hs : 0 ≤ s) (F : Fin 2 → A) :
    s * P.nu (F 1 - F 0) ≤ (jet2 P s hs).nu F ∧ s * P.nu (F 1 - F 0) ≤ (jet2 P s hs).mu F :=
  ⟨le_add_of_nonneg_left (top2_nonneg P.nu_nonneg F),
    le_add_of_nonneg_left (top2_nonneg P.mu_nonneg F)⟩

/-! ## Section 3. Three nodes: the second difference -/

/-- The largest of the values of `g` at the three nodes. -/
def top3 (g : A → ℝ) (F : Fin 3 → A) : ℝ := max (max (g (F 0)) (g (F 1))) (g (F 2))

/-- The larger of the norms of the two first differences. -/
def first3 (nu : A → ℝ) (F : Fin 3 → A) : ℝ := max (nu (F 1 - F 0)) (nu (F 2 - F 1))

/-- The norm of the second difference. -/
def second3 (nu : A → ℝ) (F : Fin 3 → A) : ℝ := nu (F 2 + F 0 - F 1 - F 1)

/-- The jet of a family on three nodes at the parameter `t`. -/
def jet3Val (g nu : A → ℝ) (t : ℝ) (F : Fin 3 → A) : ℝ :=
  top3 g F + t * first3 nu F + t ^ 2 * second3 nu F / 2

omit [Ring A] in
theorem le_top3_zero (g : A → ℝ) (F : Fin 3 → A) : g (F 0) ≤ top3 g F :=
  (le_max_left _ _).trans (le_max_left _ _)

omit [Ring A] in
theorem le_top3_one (g : A → ℝ) (F : Fin 3 → A) : g (F 1) ≤ top3 g F :=
  (le_max_right _ _).trans (le_max_left _ _)

omit [Ring A] in
theorem le_top3_two (g : A → ℝ) (F : Fin 3 → A) : g (F 2) ≤ top3 g F := le_max_right _ _

omit [Ring A] in
theorem top3_nonneg {g : A → ℝ} (hg : ∀ x, 0 ≤ g x) (F : Fin 3 → A) : 0 ≤ top3 g F :=
  (hg _).trans (le_top3_zero g F)

theorem first3_nonneg {nu : A → ℝ} (hnu : ∀ x, 0 ≤ nu x) (F : Fin 3 → A) :
    0 ≤ first3 nu F := (hnu _).trans (le_max_left _ _)

/-- A jet on three nodes from bounds of its parts. -/
theorem jet3Val_le_of_bounds {g nu : A → ℝ} {t : ℝ} (ht : 0 ≤ t) {F : Fin 3 → A}
    {n e f : ℝ} (h0 : g (F 0) ≤ n) (h1 : g (F 1) ≤ n) (h2 : g (F 2) ≤ n)
    (he0 : nu (F 1 - F 0) ≤ e) (he1 : nu (F 2 - F 1) ≤ e)
    (hf : nu (F 2 + F 0 - F 1 - F 1) ≤ f) :
    jet3Val g nu t F ≤ n + t * e + t ^ 2 * f / 2 := by
  unfold jet3Val top3 first3 second3
  have a1 := mul_le_mul_of_nonneg_left (max_le he0 he1) ht
  have a2 := mul_le_mul_of_nonneg_left hf (sq_nonneg t)
  have a0 : max (max (g (F 0)) (g (F 1))) (g (F 2)) ≤ n := max_le (max_le h0 h1) h2
  linarith

theorem top3_mul_le {a b c : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hc : ∀ x y, c (x * y) ≤ a x * b y) (F G : Fin 3 → A) :
    top3 c (F * G) ≤ top3 a F * top3 b G := by
  have hnA := top3_nonneg ha F
  have v0 : c (F 0 * G 0) ≤ top3 a F * top3 b G :=
    (hc _ _).trans (mul_le_mul (le_top3_zero a F) (le_top3_zero b G) (hb _) hnA)
  have v1 : c (F 1 * G 1) ≤ top3 a F * top3 b G :=
    (hc _ _).trans (mul_le_mul (le_top3_one a F) (le_top3_one b G) (hb _) hnA)
  have v2 : c (F 2 * G 2) ≤ top3 a F * top3 b G :=
    (hc _ _).trans (mul_le_mul (le_top3_two a F) (le_top3_two b G) (hb _) hnA)
  exact max_le (max_le v0 v1) v2

theorem first3_mul_le {a b nu : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (h1 : ∀ x y, nu (x * y) ≤ nu x * b y) (h2 : ∀ x y, nu (x * y) ≤ a x * nu y)
    (F G : Fin 3 → A) :
    first3 nu (F * G) ≤ first3 nu F * top3 b G + top3 a F * first3 nu G := by
  have hnA := top3_nonneg ha F
  have hnB := top3_nonneg hb G
  have heF := first3_nonneg hnu F
  have heG := first3_nonneg hnu G
  have id0 : F 1 * G 1 - F 0 * G 0 = (F 1 - F 0) * G 1 + F 0 * (G 1 - G 0) := by noncomm_ring
  have id1 : F 2 * G 2 - F 1 * G 1 = (F 2 - F 1) * G 2 + F 1 * (G 2 - G 1) := by noncomm_ring
  have d0 : nu (F 1 * G 1 - F 0 * G 0) ≤
      first3 nu F * top3 b G + top3 a F * first3 nu G := by
    rw [id0]
    exact (hadd _ _).trans (add_le_add
      ((h1 _ _).trans (mul_le_mul (le_max_left _ _) (le_top3_one b G) (hb _) heF))
      ((h2 _ _).trans (mul_le_mul (le_top3_zero a F) (le_max_left _ _) (hnu _) hnA)))
  have d1 : nu (F 2 * G 2 - F 1 * G 1) ≤
      first3 nu F * top3 b G + top3 a F * first3 nu G := by
    rw [id1]
    exact (hadd _ _).trans (add_le_add
      ((h1 _ _).trans (mul_le_mul (le_max_right _ _) (le_top3_two b G) (hb _) heF))
      ((h2 _ _).trans (mul_le_mul (le_top3_one a F) (le_max_right _ _) (hnu _) hnA)))
  exact max_le d0 d1

theorem second3_mul_le {a b nu : A → ℝ}
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (h1 : ∀ x y, nu (x * y) ≤ nu x * b y) (h2 : ∀ x y, nu (x * y) ≤ a x * nu y)
    (h3 : ∀ x y, nu (x * y) ≤ nu x * nu y) (F G : Fin 3 → A) :
    second3 nu (F * G) ≤ top3 a F * second3 nu G + 2 * (first3 nu F * first3 nu G) +
      second3 nu F * top3 b G := by
  have heF := first3_nonneg hnu F
  have id2 : F 2 * G 2 + F 0 * G 0 - F 1 * G 1 - F 1 * G 1 =
      F 0 * (G 2 + G 0 - G 1 - G 1) + (F 1 - F 0) * (G 2 - G 1) + (F 1 - F 0) * (G 2 - G 1) +
        (F 2 + F 0 - F 1 - F 1) * G 2 := by noncomm_ring
  have m : nu ((F 1 - F 0) * (G 2 - G 1)) ≤ first3 nu F * first3 nu G :=
    (h3 _ _).trans (mul_le_mul (le_max_left _ _) (le_max_right _ _) (hnu _) heF)
  have p0 : nu (F 0 * (G 2 + G 0 - G 1 - G 1)) ≤ top3 a F * second3 nu G :=
    (h2 _ _).trans (mul_le_mul_of_nonneg_right (le_top3_zero a F) (hnu _))
  have p2 : nu ((F 2 + F 0 - F 1 - F 1) * G 2) ≤ second3 nu F * top3 b G :=
    (h1 _ _).trans (mul_le_mul_of_nonneg_left (le_top3_two b G) (hnu _))
  have h := nu_add4_le hadd (F 0 * (G 2 + G 0 - G 1 - G 1)) ((F 1 - F 0) * (G 2 - G 1))
    ((F 1 - F 0) * (G 2 - G 1)) ((F 2 + F 0 - F 1 - F 1) * G 2)
  rw [← id2] at h
  change nu ((F * G) 2 + (F * G) 0 - (F * G) 1 - (F * G) 1) ≤ _
  simp only [Pi.mul_apply]
  linarith

/-- **The jet on three nodes of a product.** -/
theorem jet3Val_mul_le {a b c nu : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (hc : ∀ x y, c (x * y) ≤ a x * b y) (h1 : ∀ x y, nu (x * y) ≤ nu x * b y)
    (h2 : ∀ x y, nu (x * y) ≤ a x * nu y) (h3 : ∀ x y, nu (x * y) ≤ nu x * nu y) {t : ℝ}
    (ht : 0 ≤ t) (F G : Fin 3 → A) :
    jet3Val c nu t (F * G) ≤ jet3Val a nu t F * jet3Val b nu t G := by
  have hnA := top3_nonneg ha F
  have hnB := top3_nonneg hb G
  have heF := first3_nonneg hnu F
  have heG := first3_nonneg hnu G
  have hfF : 0 ≤ second3 nu F := hnu _
  have hfG : 0 ≤ second3 nu G := hnu _
  have b0 := top3_mul_le ha hb hc F G
  have b1 := mul_le_mul_of_nonneg_left (first3_mul_le ha hb hnu hadd h1 h2 F G) ht
  have b2 := mul_le_mul_of_nonneg_left (second3_mul_le hnu hadd h1 h2 h3 F G)
    (sq_nonneg t)
  have r3a := mul_nonneg (pow_nonneg ht 3) (mul_nonneg heF hfG)
  have r3b := mul_nonneg (pow_nonneg ht 3) (mul_nonneg hfF heG)
  have r4 := mul_nonneg (pow_nonneg ht 4) (mul_nonneg hfF hfG)
  unfold jet3Val
  nlinarith [b0, b1, b2, r3a, r3b, r4]

/-- **The jets on three nodes of a multiplier bound and a norm are a multiplier bound and a
    norm on the ring of the families.** -/
def jet3 (P : NormPair A) (t : ℝ) (ht : 0 ≤ t) : NormPair (Fin 3 → A) where
  mu F := jet3Val P.mu P.nu t F
  nu F := jet3Val P.nu P.nu t F
  mu_nonneg F := add_nonneg (add_nonneg (top3_nonneg P.mu_nonneg F)
    (mul_nonneg ht (first3_nonneg P.nu_nonneg F)))
    (div_nonneg (mul_nonneg (sq_nonneg t) (P.nu_nonneg _)) (by norm_num))
  nu_nonneg F := add_nonneg (add_nonneg (top3_nonneg P.nu_nonneg F)
    (mul_nonneg ht (first3_nonneg P.nu_nonneg F)))
    (div_nonneg (mul_nonneg (sq_nonneg t) (P.nu_nonneg _)) (by norm_num))
  mu_one := by
    have h := jet3Val_le_of_bounds (g := P.mu) (nu := P.nu) ht (F := (1 : Fin 3 → A))
      (n := 1) (e := 0) (f := 0) P.mu_one P.mu_one P.mu_one (by simp [P.nu_zero])
      (by simp [P.nu_zero]) (by simp [P.nu_zero])
    simpa using h
  nu_zero := by
    unfold jet3Val top3 first3 second3
    simp [P.nu_zero]
  nu_add F G := by
    have t0 := (P.nu_add (F 0) (G 0)).trans
      (add_le_add (le_top3_zero P.nu F) (le_top3_zero P.nu G))
    have t1 := (P.nu_add (F 1) (G 1)).trans
      (add_le_add (le_top3_one P.nu F) (le_top3_one P.nu G))
    have t2 := (P.nu_add (F 2) (G 2)).trans
      (add_le_add (le_top3_two P.nu F) (le_top3_two P.nu G))
    have hmax : top3 P.nu (F + G) ≤ top3 P.nu F + top3 P.nu G := max_le (max_le t0 t1) t2
    have e0 : (F + G) 1 - (F + G) 0 = (F 1 - F 0) + (G 1 - G 0) := by
      simp only [Pi.add_apply]
      abel
    have e1 : (F + G) 2 - (F + G) 1 = (F 2 - F 1) + (G 2 - G 1) := by
      simp only [Pi.add_apply]
      abel
    have e2 : (F + G) 2 + (F + G) 0 - (F + G) 1 - (F + G) 1 =
        (F 2 + F 0 - F 1 - F 1) + (G 2 + G 0 - G 1 - G 1) := by
      simp only [Pi.add_apply]
      abel
    have d0 : P.nu ((F + G) 1 - (F + G) 0) ≤ first3 P.nu F + first3 P.nu G := by
      rw [e0]
      exact (P.nu_add _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have d1 : P.nu ((F + G) 2 - (F + G) 1) ≤ first3 P.nu F + first3 P.nu G := by
      rw [e1]
      exact (P.nu_add _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    have hfirst : first3 P.nu (F + G) ≤ first3 P.nu F + first3 P.nu G := max_le d0 d1
    have hsecond : second3 P.nu (F + G) ≤ second3 P.nu F + second3 P.nu G := by
      unfold second3
      rw [e2]
      exact P.nu_add _ _
    have h1 := mul_le_mul_of_nonneg_left hfirst ht
    have h2 := mul_le_mul_of_nonneg_left hsecond (sq_nonneg t)
    unfold jet3Val
    linarith
  nu_neg F := by
    have e0 : (-F) 1 - (-F) 0 = -(F 1 - F 0) := by
      simp only [Pi.neg_apply]
      abel
    have e1 : (-F) 2 - (-F) 1 = -(F 2 - F 1) := by
      simp only [Pi.neg_apply]
      abel
    have e2 : (-F) 2 + (-F) 0 - (-F) 1 - (-F) 1 = -(F 2 + F 0 - F 1 - F 1) := by
      simp only [Pi.neg_apply]
      abel
    unfold jet3Val top3 first3 second3
    rw [e0, e1, e2, P.nu_neg, P.nu_neg, P.nu_neg]
    simp only [Pi.neg_apply, P.nu_neg]
  mu_mul F G := jet3Val_mul_le P.mu_nonneg P.mu_nonneg P.nu_nonneg P.nu_add P.mu_mul
    P.nu_mu_mul P.mu_nu_mul P.nu_nu_mul ht F G
  mu_nu_mul F G := jet3Val_mul_le P.mu_nonneg P.nu_nonneg P.nu_nonneg P.nu_add P.mu_nu_mul
    P.nu_nu_mul P.mu_nu_mul P.nu_nu_mul ht F G
  nu_mu_mul F G := jet3Val_mul_le P.nu_nonneg P.mu_nonneg P.nu_nonneg P.nu_add P.nu_mu_mul
    P.nu_mu_mul P.nu_nu_mul P.nu_nu_mul ht F G
  nu_nu_mul F G := jet3Val_mul_le P.nu_nonneg P.nu_nonneg P.nu_nonneg P.nu_add P.nu_nu_mul
    P.nu_nu_mul P.nu_nu_mul P.nu_nu_mul ht F G

/-- The first and the second difference of a family on three nodes are read off its jet. -/
theorem jet3_parts_le (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) (F : Fin 3 → A) :
    t * P.nu (F 1 - F 0) ≤ (jet3 P t ht).mu F ∧ t * P.nu (F 2 - F 1) ≤ (jet3 P t ht).mu F ∧
      t ^ 2 * P.nu (F 2 + F 0 - F 1 - F 1) / 2 ≤ (jet3 P t ht).mu F ∧
      t ^ 2 * P.nu (F 2 + F 0 - F 1 - F 1) / 2 ≤ (jet3 P t ht).nu F := by
  have hn := top3_nonneg P.mu_nonneg F
  have hn' := top3_nonneg P.nu_nonneg F
  have he := first3_nonneg P.nu_nonneg F
  have h0 := mul_le_mul_of_nonneg_left (le_max_left (P.nu (F 1 - F 0)) (P.nu (F 2 - F 1))) ht
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (P.nu (F 1 - F 0)) (P.nu (F 2 - F 1))) ht
  have hs : 0 ≤ t ^ 2 * P.nu (F 2 + F 0 - F 1 - F 1) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg t) (P.nu_nonneg _)) (by norm_num)
  have hte := mul_nonneg ht he
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ ≤ jet3Val P.mu P.nu t F
    unfold jet3Val first3 second3
    linarith
  · change _ ≤ jet3Val P.mu P.nu t F
    unfold jet3Val first3 second3
    linarith
  · change _ ≤ jet3Val P.mu P.nu t F
    unfold jet3Val second3
    linarith
  · change _ ≤ jet3Val P.nu P.nu t F
    unfold jet3Val second3
    linarith

/-! ## Section 4. Four nodes: the third difference -/

/-- The largest of the values of `g` at the four nodes. -/
def top4 (g : A → ℝ) (F : Fin 4 → A) : ℝ :=
  max (max (max (g (F 0)) (g (F 1))) (g (F 2))) (g (F 3))

/-- The largest of the norms of the three first differences. -/
def first4 (nu : A → ℝ) (F : Fin 4 → A) : ℝ :=
  max (max (nu (F 1 - F 0)) (nu (F 2 - F 1))) (nu (F 3 - F 2))

/-- The larger of the norms of the two second differences. -/
def second4 (nu : A → ℝ) (F : Fin 4 → A) : ℝ :=
  max (nu (F 2 + F 0 - F 1 - F 1)) (nu (F 3 + F 1 - F 2 - F 2))

/-- The norm of the third difference `F 3 - 3 F 2 + 3 F 1 - F 0`. -/
def third4 (nu : A → ℝ) (F : Fin 4 → A) : ℝ :=
  nu (F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1))

/-- The jet of a family on four nodes at the parameter `t`. -/
def jet4Val (g nu : A → ℝ) (t : ℝ) (F : Fin 4 → A) : ℝ :=
  top4 g F + t * first4 nu F + t ^ 2 * second4 nu F / 2 + t ^ 3 * third4 nu F / 6

omit [Ring A] in
theorem le_top4_zero (g : A → ℝ) (F : Fin 4 → A) : g (F 0) ≤ top4 g F :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

omit [Ring A] in
theorem le_top4_one (g : A → ℝ) (F : Fin 4 → A) : g (F 1) ≤ top4 g F :=
  ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

omit [Ring A] in
theorem le_top4_two (g : A → ℝ) (F : Fin 4 → A) : g (F 2) ≤ top4 g F :=
  (le_max_right _ _).trans (le_max_left _ _)

omit [Ring A] in
theorem le_top4_three (g : A → ℝ) (F : Fin 4 → A) : g (F 3) ≤ top4 g F := le_max_right _ _

omit [Ring A] in
theorem top4_nonneg {g : A → ℝ} (hg : ∀ x, 0 ≤ g x) (F : Fin 4 → A) : 0 ≤ top4 g F :=
  (hg _).trans (le_top4_zero g F)

theorem le_first4_zero (nu : A → ℝ) (F : Fin 4 → A) : nu (F 1 - F 0) ≤ first4 nu F :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem le_first4_one (nu : A → ℝ) (F : Fin 4 → A) : nu (F 2 - F 1) ≤ first4 nu F :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem le_first4_two (nu : A → ℝ) (F : Fin 4 → A) : nu (F 3 - F 2) ≤ first4 nu F :=
  le_max_right _ _

theorem first4_nonneg {nu : A → ℝ} (hnu : ∀ x, 0 ≤ nu x) (F : Fin 4 → A) :
    0 ≤ first4 nu F := (hnu _).trans (le_first4_zero nu F)

theorem second4_nonneg {nu : A → ℝ} (hnu : ∀ x, 0 ≤ nu x) (F : Fin 4 → A) :
    0 ≤ second4 nu F := (hnu _).trans (le_max_left _ _)

/-- A jet on four nodes from bounds of its parts. -/
theorem jet4Val_le_of_bounds {g nu : A → ℝ} {t : ℝ} (ht : 0 ≤ t) {F : Fin 4 → A}
    {n e f k : ℝ} (hn : ∀ i, g (F i) ≤ n) (he0 : nu (F 1 - F 0) ≤ e)
    (he1 : nu (F 2 - F 1) ≤ e) (he2 : nu (F 3 - F 2) ≤ e)
    (hf0 : nu (F 2 + F 0 - F 1 - F 1) ≤ f) (hf1 : nu (F 3 + F 1 - F 2 - F 2) ≤ f)
    (hk : nu (F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) ≤ k) :
    jet4Val g nu t F ≤ n + t * e + t ^ 2 * f / 2 + t ^ 3 * k / 6 := by
  unfold jet4Val top4 first4 second4 third4
  have a0 : max (max (max (g (F 0)) (g (F 1))) (g (F 2))) (g (F 3)) ≤ n :=
    max_le (max_le (max_le (hn 0) (hn 1)) (hn 2)) (hn 3)
  have a1 := mul_le_mul_of_nonneg_left (max_le (max_le he0 he1) he2) ht
  have a2 := mul_le_mul_of_nonneg_left (max_le hf0 hf1) (sq_nonneg t)
  have a3 := mul_le_mul_of_nonneg_left hk (pow_nonneg ht 3)
  linarith

theorem top4_mul_le {a b c : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hc : ∀ x y, c (x * y) ≤ a x * b y) (F G : Fin 4 → A) :
    top4 c (F * G) ≤ top4 a F * top4 b G := by
  have hnA := top4_nonneg ha F
  have v0 : c (F 0 * G 0) ≤ top4 a F * top4 b G :=
    (hc _ _).trans (mul_le_mul (le_top4_zero a F) (le_top4_zero b G) (hb _) hnA)
  have v1 : c (F 1 * G 1) ≤ top4 a F * top4 b G :=
    (hc _ _).trans (mul_le_mul (le_top4_one a F) (le_top4_one b G) (hb _) hnA)
  have v2 : c (F 2 * G 2) ≤ top4 a F * top4 b G :=
    (hc _ _).trans (mul_le_mul (le_top4_two a F) (le_top4_two b G) (hb _) hnA)
  have v3 : c (F 3 * G 3) ≤ top4 a F * top4 b G :=
    (hc _ _).trans (mul_le_mul (le_top4_three a F) (le_top4_three b G) (hb _) hnA)
  exact max_le (max_le (max_le v0 v1) v2) v3

theorem first4_mul_le {a b nu : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (h1 : ∀ x y, nu (x * y) ≤ nu x * b y) (h2 : ∀ x y, nu (x * y) ≤ a x * nu y)
    (F G : Fin 4 → A) :
    first4 nu (F * G) ≤ first4 nu F * top4 b G + top4 a F * first4 nu G := by
  have hnA := top4_nonneg ha F
  have heF := first4_nonneg hnu F
  have id0 : F 1 * G 1 - F 0 * G 0 = (F 1 - F 0) * G 1 + F 0 * (G 1 - G 0) := by noncomm_ring
  have id1 : F 2 * G 2 - F 1 * G 1 = (F 2 - F 1) * G 2 + F 1 * (G 2 - G 1) := by noncomm_ring
  have id2 : F 3 * G 3 - F 2 * G 2 = (F 3 - F 2) * G 3 + F 2 * (G 3 - G 2) := by noncomm_ring
  have d0 : nu (F 1 * G 1 - F 0 * G 0) ≤
      first4 nu F * top4 b G + top4 a F * first4 nu G := by
    rw [id0]
    exact (hadd _ _).trans (add_le_add
      ((h1 _ _).trans (mul_le_mul (le_first4_zero nu F) (le_top4_one b G) (hb _) heF))
      ((h2 _ _).trans (mul_le_mul (le_top4_zero a F) (le_first4_zero nu G) (hnu _) hnA)))
  have d1 : nu (F 2 * G 2 - F 1 * G 1) ≤
      first4 nu F * top4 b G + top4 a F * first4 nu G := by
    rw [id1]
    exact (hadd _ _).trans (add_le_add
      ((h1 _ _).trans (mul_le_mul (le_first4_one nu F) (le_top4_two b G) (hb _) heF))
      ((h2 _ _).trans (mul_le_mul (le_top4_one a F) (le_first4_one nu G) (hnu _) hnA)))
  have d2 : nu (F 3 * G 3 - F 2 * G 2) ≤
      first4 nu F * top4 b G + top4 a F * first4 nu G := by
    rw [id2]
    exact (hadd _ _).trans (add_le_add
      ((h1 _ _).trans (mul_le_mul (le_first4_two nu F) (le_top4_three b G) (hb _) heF))
      ((h2 _ _).trans (mul_le_mul (le_top4_two a F) (le_first4_two nu G) (hnu _) hnA)))
  exact max_le (max_le d0 d1) d2

theorem second4_mul_le {a b nu : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (h1 : ∀ x y, nu (x * y) ≤ nu x * b y) (h2 : ∀ x y, nu (x * y) ≤ a x * nu y)
    (h3 : ∀ x y, nu (x * y) ≤ nu x * nu y) (F G : Fin 4 → A) :
    second4 nu (F * G) ≤ top4 a F * second4 nu G + 2 * (first4 nu F * first4 nu G) +
      second4 nu F * top4 b G := by
  have hnA := top4_nonneg ha F
  have hnB := top4_nonneg hb G
  have heF := first4_nonneg hnu F
  have hfF := second4_nonneg hnu F
  have ida : F 2 * G 2 + F 0 * G 0 - F 1 * G 1 - F 1 * G 1 =
      F 0 * (G 2 + G 0 - G 1 - G 1) + (F 1 - F 0) * (G 2 - G 1) + (F 1 - F 0) * (G 2 - G 1) +
        (F 2 + F 0 - F 1 - F 1) * G 2 := by noncomm_ring
  have idb : F 3 * G 3 + F 1 * G 1 - F 2 * G 2 - F 2 * G 2 =
      F 1 * (G 3 + G 1 - G 2 - G 2) + (F 2 - F 1) * (G 3 - G 2) + (F 2 - F 1) * (G 3 - G 2) +
        (F 3 + F 1 - F 2 - F 2) * G 3 := by noncomm_ring
  have ma : nu ((F 1 - F 0) * (G 2 - G 1)) ≤ first4 nu F * first4 nu G :=
    (h3 _ _).trans (mul_le_mul (le_first4_zero nu F) (le_first4_one nu G) (hnu _) heF)
  have mb : nu ((F 2 - F 1) * (G 3 - G 2)) ≤ first4 nu F * first4 nu G :=
    (h3 _ _).trans (mul_le_mul (le_first4_one nu F) (le_first4_two nu G) (hnu _) heF)
  have pa0 : nu (F 0 * (G 2 + G 0 - G 1 - G 1)) ≤ top4 a F * second4 nu G :=
    (h2 _ _).trans (mul_le_mul (le_top4_zero a F) (le_max_left _ _) (hnu _) hnA)
  have pb0 : nu (F 1 * (G 3 + G 1 - G 2 - G 2)) ≤ top4 a F * second4 nu G :=
    (h2 _ _).trans (mul_le_mul (le_top4_one a F) (le_max_right _ _) (hnu _) hnA)
  have pa2 : nu ((F 2 + F 0 - F 1 - F 1) * G 2) ≤ second4 nu F * top4 b G :=
    (h1 _ _).trans (mul_le_mul (le_max_left _ _) (le_top4_two b G) (hb _) hfF)
  have pb2 : nu ((F 3 + F 1 - F 2 - F 2) * G 3) ≤ second4 nu F * top4 b G :=
    (h1 _ _).trans (mul_le_mul (le_max_right _ _) (le_top4_three b G) (hb _) hfF)
  have ha' := nu_add4_le hadd (F 0 * (G 2 + G 0 - G 1 - G 1)) ((F 1 - F 0) * (G 2 - G 1))
    ((F 1 - F 0) * (G 2 - G 1)) ((F 2 + F 0 - F 1 - F 1) * G 2)
  have hb' := nu_add4_le hadd (F 1 * (G 3 + G 1 - G 2 - G 2)) ((F 2 - F 1) * (G 3 - G 2))
    ((F 2 - F 1) * (G 3 - G 2)) ((F 3 + F 1 - F 2 - F 2) * G 3)
  rw [← ida] at ha'
  rw [← idb] at hb'
  have da : nu (F 2 * G 2 + F 0 * G 0 - F 1 * G 1 - F 1 * G 1) ≤
      top4 a F * second4 nu G + 2 * (first4 nu F * first4 nu G) +
        second4 nu F * top4 b G := by linarith
  have db : nu (F 3 * G 3 + F 1 * G 1 - F 2 * G 2 - F 2 * G 2) ≤
      top4 a F * second4 nu G + 2 * (first4 nu F * first4 nu G) +
        second4 nu F * top4 b G := by linarith
  exact max_le da db

theorem third4_mul_le {a b nu : A → ℝ}
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (h1 : ∀ x y, nu (x * y) ≤ nu x * b y) (h2 : ∀ x y, nu (x * y) ≤ a x * nu y)
    (h3 : ∀ x y, nu (x * y) ≤ nu x * nu y) (F G : Fin 4 → A) :
    third4 nu (F * G) ≤ top4 a F * third4 nu G + 3 * (first4 nu F * second4 nu G) +
      3 * (second4 nu F * first4 nu G) + third4 nu F * top4 b G := by
  have heF := first4_nonneg hnu F
  have hfF := second4_nonneg hnu F
  have id3 : F 3 * G 3 - F 0 * G 0 - (F 2 * G 2 - F 1 * G 1) - (F 2 * G 2 - F 1 * G 1) -
      (F 2 * G 2 - F 1 * G 1) =
      F 0 * (G 3 - G 0 - (G 2 - G 1) - (G 2 - G 1) - (G 2 - G 1)) +
        ((F 1 - F 0) * (G 3 + G 1 - G 2 - G 2) + (F 1 - F 0) * (G 3 + G 1 - G 2 - G 2) +
          (F 1 - F 0) * (G 3 + G 1 - G 2 - G 2)) +
        ((F 2 + F 0 - F 1 - F 1) * (G 3 - G 2) + (F 2 + F 0 - F 1 - F 1) * (G 3 - G 2) +
          (F 2 + F 0 - F 1 - F 1) * (G 3 - G 2)) +
        (F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) * G 3 := by noncomm_ring
  have m1 : nu ((F 1 - F 0) * (G 3 + G 1 - G 2 - G 2)) ≤ first4 nu F * second4 nu G :=
    (h3 _ _).trans (mul_le_mul (le_first4_zero nu F) (le_max_right _ _) (hnu _) heF)
  have m2 : nu ((F 2 + F 0 - F 1 - F 1) * (G 3 - G 2)) ≤ second4 nu F * first4 nu G :=
    (h3 _ _).trans (mul_le_mul (le_max_left _ _) (le_first4_two nu G) (hnu _) hfF)
  have p0 : nu (F 0 * (G 3 - G 0 - (G 2 - G 1) - (G 2 - G 1) - (G 2 - G 1))) ≤
      top4 a F * third4 nu G :=
    (h2 _ _).trans (mul_le_mul_of_nonneg_right (le_top4_zero a F) (hnu _))
  have p3 : nu ((F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) * G 3) ≤
      third4 nu F * top4 b G :=
    (h1 _ _).trans (mul_le_mul_of_nonneg_left (le_top4_three b G) (hnu _))
  have q1 := nu_add3_le hadd ((F 1 - F 0) * (G 3 + G 1 - G 2 - G 2))
    ((F 1 - F 0) * (G 3 + G 1 - G 2 - G 2)) ((F 1 - F 0) * (G 3 + G 1 - G 2 - G 2))
  have q2 := nu_add3_le hadd ((F 2 + F 0 - F 1 - F 1) * (G 3 - G 2))
    ((F 2 + F 0 - F 1 - F 1) * (G 3 - G 2)) ((F 2 + F 0 - F 1 - F 1) * (G 3 - G 2))
  have h := nu_add4_le hadd (F 0 * (G 3 - G 0 - (G 2 - G 1) - (G 2 - G 1) - (G 2 - G 1)))
    ((F 1 - F 0) * (G 3 + G 1 - G 2 - G 2) + (F 1 - F 0) * (G 3 + G 1 - G 2 - G 2) +
      (F 1 - F 0) * (G 3 + G 1 - G 2 - G 2))
    ((F 2 + F 0 - F 1 - F 1) * (G 3 - G 2) + (F 2 + F 0 - F 1 - F 1) * (G 3 - G 2) +
      (F 2 + F 0 - F 1 - F 1) * (G 3 - G 2))
    ((F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) * G 3)
  rw [← id3] at h
  change nu ((F * G) 3 - (F * G) 0 - ((F * G) 2 - (F * G) 1) - ((F * G) 2 - (F * G) 1) -
    ((F * G) 2 - (F * G) 1)) ≤ _
  simp only [Pi.mul_apply]
  linarith

/-- **The jet on four nodes of a product.** -/
theorem jet4Val_mul_le {a b c nu : A → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hnu : ∀ x, 0 ≤ nu x) (hadd : ∀ x y, nu (x + y) ≤ nu x + nu y)
    (hc : ∀ x y, c (x * y) ≤ a x * b y) (h1 : ∀ x y, nu (x * y) ≤ nu x * b y)
    (h2 : ∀ x y, nu (x * y) ≤ a x * nu y) (h3 : ∀ x y, nu (x * y) ≤ nu x * nu y) {t : ℝ}
    (ht : 0 ≤ t) (F G : Fin 4 → A) :
    jet4Val c nu t (F * G) ≤ jet4Val a nu t F * jet4Val b nu t G := by
  have hnA := top4_nonneg ha F
  have hnB := top4_nonneg hb G
  have heF := first4_nonneg hnu F
  have heG := first4_nonneg hnu G
  have hfF := second4_nonneg hnu F
  have hfG := second4_nonneg hnu G
  have hkF : 0 ≤ third4 nu F := hnu _
  have hkG : 0 ≤ third4 nu G := hnu _
  have b0 := top4_mul_le ha hb hc F G
  have b1 := mul_le_mul_of_nonneg_left (first4_mul_le ha hb hnu hadd h1 h2 F G) ht
  have b2 := mul_le_mul_of_nonneg_left (second4_mul_le ha hb hnu hadd h1 h2 h3 F G)
    (sq_nonneg t)
  have b3 := mul_le_mul_of_nonneg_left (third4_mul_le hnu hadd h1 h2 h3 F G)
    (pow_nonneg ht 3)
  have r4a := mul_nonneg (pow_nonneg ht 4) (mul_nonneg heF hkG)
  have r4b := mul_nonneg (pow_nonneg ht 4) (mul_nonneg hfF hfG)
  have r4c := mul_nonneg (pow_nonneg ht 4) (mul_nonneg hkF heG)
  have r5a := mul_nonneg (pow_nonneg ht 5) (mul_nonneg hfF hkG)
  have r5b := mul_nonneg (pow_nonneg ht 5) (mul_nonneg hkF hfG)
  have r6 := mul_nonneg (pow_nonneg ht 6) (mul_nonneg hkF hkG)
  unfold jet4Val
  nlinarith [b0, b1, b2, b3, r4a, r4b, r4c, r5a, r5b, r6]

/-- **The jets on four nodes of a multiplier bound and a norm are a multiplier bound and a
    norm on the ring of the families.** -/
def jet4 (P : NormPair A) (t : ℝ) (ht : 0 ≤ t) : NormPair (Fin 4 → A) where
  mu F := jet4Val P.mu P.nu t F
  nu F := jet4Val P.nu P.nu t F
  mu_nonneg F := add_nonneg (add_nonneg (add_nonneg (top4_nonneg P.mu_nonneg F)
    (mul_nonneg ht (first4_nonneg P.nu_nonneg F)))
    (div_nonneg (mul_nonneg (sq_nonneg t) (second4_nonneg P.nu_nonneg F)) (by norm_num)))
    (div_nonneg (mul_nonneg (pow_nonneg ht 3) (P.nu_nonneg _)) (by norm_num))
  nu_nonneg F := add_nonneg (add_nonneg (add_nonneg (top4_nonneg P.nu_nonneg F)
    (mul_nonneg ht (first4_nonneg P.nu_nonneg F)))
    (div_nonneg (mul_nonneg (sq_nonneg t) (second4_nonneg P.nu_nonneg F)) (by norm_num)))
    (div_nonneg (mul_nonneg (pow_nonneg ht 3) (P.nu_nonneg _)) (by norm_num))
  mu_one := by
    have h := jet4Val_le_of_bounds (g := P.mu) (nu := P.nu) ht (F := (1 : Fin 4 → A))
      (n := 1) (e := 0) (f := 0) (k := 0) (fun _ ↦ P.mu_one) (by simp [P.nu_zero])
      (by simp [P.nu_zero]) (by simp [P.nu_zero]) (by simp [P.nu_zero])
      (by simp [P.nu_zero]) (by simp [P.nu_zero])
    simpa using h
  nu_zero := by
    unfold jet4Val top4 first4 second4 third4
    simp [P.nu_zero]
  nu_add F G := by
    have hn : ∀ i, P.nu ((F + G) i) ≤ top4 P.nu F + top4 P.nu G := by
      intro i
      have hF : P.nu (F i) ≤ top4 P.nu F := by
        fin_cases i
        · exact le_top4_zero P.nu F
        · exact le_top4_one P.nu F
        · exact le_top4_two P.nu F
        · exact le_top4_three P.nu F
      have hG : P.nu (G i) ≤ top4 P.nu G := by
        fin_cases i
        · exact le_top4_zero P.nu G
        · exact le_top4_one P.nu G
        · exact le_top4_two P.nu G
        · exact le_top4_three P.nu G
      exact (P.nu_add (F i) (G i)).trans (add_le_add hF hG)
    have e0 : (F + G) 1 - (F + G) 0 = (F 1 - F 0) + (G 1 - G 0) := by
      simp only [Pi.add_apply]
      abel
    have e1 : (F + G) 2 - (F + G) 1 = (F 2 - F 1) + (G 2 - G 1) := by
      simp only [Pi.add_apply]
      abel
    have e2 : (F + G) 3 - (F + G) 2 = (F 3 - F 2) + (G 3 - G 2) := by
      simp only [Pi.add_apply]
      abel
    have f0 : (F + G) 2 + (F + G) 0 - (F + G) 1 - (F + G) 1 =
        (F 2 + F 0 - F 1 - F 1) + (G 2 + G 0 - G 1 - G 1) := by
      simp only [Pi.add_apply]
      abel
    have f1 : (F + G) 3 + (F + G) 1 - (F + G) 2 - (F + G) 2 =
        (F 3 + F 1 - F 2 - F 2) + (G 3 + G 1 - G 2 - G 2) := by
      simp only [Pi.add_apply]
      abel
    have k0 : (F + G) 3 - (F + G) 0 - ((F + G) 2 - (F + G) 1) - ((F + G) 2 - (F + G) 1) -
        ((F + G) 2 - (F + G) 1) =
        (F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) +
          (G 3 - G 0 - (G 2 - G 1) - (G 2 - G 1) - (G 2 - G 1)) := by
      simp only [Pi.add_apply]
      abel
    have he : ∀ {x y : A} {u w : ℝ}, P.nu x ≤ u → P.nu y ≤ w → P.nu (x + y) ≤ u + w :=
      fun hx hy ↦ (P.nu_add _ _).trans (add_le_add hx hy)
    have h := jet4Val_le_of_bounds (g := P.nu) (nu := P.nu) ht (F := F + G)
      (n := top4 P.nu F + top4 P.nu G) (e := first4 P.nu F + first4 P.nu G)
      (f := second4 P.nu F + second4 P.nu G) (k := third4 P.nu F + third4 P.nu G) hn
      (by rw [e0]; exact he (le_first4_zero P.nu F) (le_first4_zero P.nu G))
      (by rw [e1]; exact he (le_first4_one P.nu F) (le_first4_one P.nu G))
      (by rw [e2]; exact he (le_first4_two P.nu F) (le_first4_two P.nu G))
      (by rw [f0]; exact he (le_max_left _ _) (le_max_left _ _))
      (by rw [f1]; exact he (le_max_right _ _) (le_max_right _ _))
      (by rw [k0]; exact he le_rfl le_rfl)
    refine h.trans (le_of_eq ?_)
    unfold jet4Val
    ring
  nu_neg F := by
    have e0 : (-F) 1 - (-F) 0 = -(F 1 - F 0) := by
      simp only [Pi.neg_apply]
      abel
    have e1 : (-F) 2 - (-F) 1 = -(F 2 - F 1) := by
      simp only [Pi.neg_apply]
      abel
    have e2 : (-F) 3 - (-F) 2 = -(F 3 - F 2) := by
      simp only [Pi.neg_apply]
      abel
    have f0 : (-F) 2 + (-F) 0 - (-F) 1 - (-F) 1 = -(F 2 + F 0 - F 1 - F 1) := by
      simp only [Pi.neg_apply]
      abel
    have f1 : (-F) 3 + (-F) 1 - (-F) 2 - (-F) 2 = -(F 3 + F 1 - F 2 - F 2) := by
      simp only [Pi.neg_apply]
      abel
    have k0 : (-F) 3 - (-F) 0 - ((-F) 2 - (-F) 1) - ((-F) 2 - (-F) 1) - ((-F) 2 - (-F) 1) =
        -(F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) := by
      simp only [Pi.neg_apply]
      abel
    unfold jet4Val top4 first4 second4 third4
    rw [k0, f0, f1, e0, e1, e2, P.nu_neg, P.nu_neg, P.nu_neg, P.nu_neg, P.nu_neg, P.nu_neg]
    simp only [Pi.neg_apply, P.nu_neg]
  mu_mul F G := jet4Val_mul_le P.mu_nonneg P.mu_nonneg P.nu_nonneg P.nu_add P.mu_mul
    P.nu_mu_mul P.mu_nu_mul P.nu_nu_mul ht F G
  mu_nu_mul F G := jet4Val_mul_le P.mu_nonneg P.nu_nonneg P.nu_nonneg P.nu_add P.mu_nu_mul
    P.nu_nu_mul P.mu_nu_mul P.nu_nu_mul ht F G
  nu_mu_mul F G := jet4Val_mul_le P.nu_nonneg P.mu_nonneg P.nu_nonneg P.nu_add P.nu_mu_mul
    P.nu_mu_mul P.nu_nu_mul P.nu_nu_mul ht F G
  nu_nu_mul F G := jet4Val_mul_le P.nu_nonneg P.nu_nonneg P.nu_nonneg P.nu_add P.nu_nu_mul
    P.nu_nu_mul P.nu_nu_mul P.nu_nu_mul ht F G

/-- The third difference of a family on four nodes is read off its jet. -/
theorem jet4_third_le (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) (F : Fin 4 → A) :
    t ^ 3 * P.nu (F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) / 6 ≤
        (jet4 P t ht).mu F ∧
      t ^ 3 * P.nu (F 3 - F 0 - (F 2 - F 1) - (F 2 - F 1) - (F 2 - F 1)) / 6 ≤
        (jet4 P t ht).nu F := by
  have hn := top4_nonneg P.mu_nonneg F
  have hn' := top4_nonneg P.nu_nonneg F
  have he := mul_nonneg ht (first4_nonneg P.nu_nonneg F)
  have hf : 0 ≤ t ^ 2 * second4 P.nu F / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg t) (second4_nonneg P.nu_nonneg F)) (by norm_num)
  constructor
  · change _ ≤ jet4Val P.mu P.nu t F
    unfold jet4Val third4
    linarith
  · change _ ≤ jet4Val P.nu P.nu t F
    unfold jet4Val third4
    linarith

end

end Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D
