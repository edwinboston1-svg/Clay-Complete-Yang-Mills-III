/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
import Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D
/-!
# The multiplier bound one on the unitary matrices, and the jets of a link at several backgrounds

Namespace
`Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D`.

## What it binds

The multiplier bound and the norm on a ring with their jets on two, three and four nodes
(root 2037: `NormPair`, `jet2`, `jet3`, `jet4`), the Frobenius norm of a complex square matrix
with its invariance under a unitary factor, and the triples of unitary matrices of root 2025
(`UTriple`).

## What it proves

1. `jet2Val_const`, `jet3Val_const`, `jet4Val_const`, `jet3_const`, `jet4_const`: the jet of a
   constant family is the value of the function.
2. `jet2_mu_lift`, `jet3_mu_lift`: a family of families that is constant in the inner variable
   has the jet of its values.
3. `jet2_mu_prodType_le`, `jet2_mu_prodType_rev_le`, `jet3_mu_prodType_le`,
   `jet3_mu_prodType_rev_le`: A FAMILY OF THE PRODUCT TYPE. The family `W b * X k`, and the family
   `X k * W b`, on two or three outer nodes has a nested jet of at most the jet of `W` times
   the bound of `X`.
4. `jet2_jet3_read`, `jet3_jet3_read`, `jet2_jet4_read`: MIXED DIFFERENCES READ OFF A NESTED
   JET: the second difference in the inner variable of the first and of the second difference
   in the outer variable, and the third difference in the inner variable of the first
   difference in the outer variable.
5. `unitaryMu`, `unitaryMu_of_mem`, `unitaryMu_of_not_mem`, `one_le_unitaryMu`,
   `frobNorm_mul_le_unitaryMu_mul`, `frobNorm_mul_le_mul_unitaryMu`, `unitaryMu_mul_le`,
   `matNormPair`: THE MULTIPLIER BOUND ONE ON THE UNITARY MATRICES. The function that is one on
   the unitary matrices and the larger of one and the Frobenius norm on the others is
   submultiplicative and bounds a product in the Frobenius norm from either side; with the
   Frobenius norm it is a multiplier bound and a norm on the matrices.
6. `jet3_mu_le_of_utriple`, `jet2_mu_le_of_pair`, `jet2_mu_le_of_pair_conjTranspose`: a triple
   of unitary matrices has the jet `1 + t e + t ^ 2 f / 2` and a pair the jet `1 + s δ`.
7. `link_jet2_jet3_le`, `link_conjTranspose_jet2_jet3_le`, `link_jet3_jet3_le`,
   `link_conjTranspose_jet3_jet3_le`: A LINK AT SEVERAL BACKGROUNDS AND SEVERAL POINTS OF THE
   CHART. The family `W b * F k` of a background factor and a chart factor, and its conjugate
   transpose, at two backgrounds has a nested jet of at most
   `(1 + s δ) (1 + t e + t ^ 2 f / 2)`, and at three backgrounds of at most
   `(1 + s e₀ + s ^ 2 f₀ / 2) (1 + t e + t ^ 2 f / 2)`.

## The field it works towards

A word of the lattice (a plaquette, a path of the kernel) is a product of links and of
conjugate transposes of links. By statement 7 and the submultiplicativity of the nested jet
(root 2037) the jet of the word at several backgrounds and several points of the chart is at
most the product of the numbers of its links, and by statement 4 the differences of the word
of the orders (1, 2), (2, 2) and (1, 3) in (background, chart) are read off that product. These
are the bounds that the frame which moves with the background asks of the second difference
over three backgrounds of the chart potential and of the terms of the third order. It works
towards the dial share errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010)
and, through them, the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Statements 1 to 4 for every ring; statements 5 to 7 for the complex square matrices of every
size.
-/

set_option autoImplicit false

namespace Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D

open scoped Nat Matrix
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
open Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D

noncomputable section

/-! ## Section 1. Constant families and families that are constant in the inner variable -/

/-- The jet on two nodes of a constant family. -/
theorem jet2Val_const {A : Type*} [Ring A] {g nu : A → ℝ} (hnu0 : nu 0 = 0) (s : ℝ) (a : A) :
    jet2Val g nu s (fun _ ↦ a) = g a := by
  unfold jet2Val top2
  simp [hnu0]

/-- The jet on three nodes of a constant family. -/
theorem jet3Val_const {A : Type*} [Ring A] {g nu : A → ℝ} (hnu0 : nu 0 = 0) (t : ℝ) (a : A) :
    jet3Val g nu t (fun _ ↦ a) = g a := by
  unfold jet3Val top3 first3 second3
  simp [hnu0]

/-- The jet on four nodes of a constant family. -/
theorem jet4Val_const {A : Type*} [Ring A] {g nu : A → ℝ} (hnu0 : nu 0 = 0) (t : ℝ) (a : A) :
    jet4Val g nu t (fun _ ↦ a) = g a := by
  unfold jet4Val top4 first4 second4 third4
  simp [hnu0]

/-- The jets on three nodes of the constant families are the two functions themselves. -/
theorem jet3_const {A : Type*} [Ring A] (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) (a : A) :
    (jet3 P t ht).mu (fun _ ↦ a) = P.mu a ∧ (jet3 P t ht).nu (fun _ ↦ a) = P.nu a :=
  ⟨jet3Val_const P.nu_zero t a, jet3Val_const P.nu_zero t a⟩

/-- The jets on four nodes of the constant families are the two functions themselves. -/
theorem jet4_const {A : Type*} [Ring A] (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) (a : A) :
    (jet4 P t ht).mu (fun _ ↦ a) = P.mu a ∧ (jet4 P t ht).nu (fun _ ↦ a) = P.nu a :=
  ⟨jet4Val_const P.nu_zero t a, jet4Val_const P.nu_zero t a⟩

/-- A family on two outer nodes that is constant in the inner variable has the jet of its
    values. -/
theorem jet2_mu_lift {A ι : Type*} [Ring A] (P : NormPair A) (Q : NormPair (ι → A))
    (hc : ∀ a : A, Q.mu (fun _ ↦ a) = P.mu a ∧ Q.nu (fun _ ↦ a) = P.nu a) {s : ℝ}
    (hs : 0 ≤ s) (W : Fin 2 → A) :
    (jet2 Q s hs).mu (fun b _ ↦ W b) = (jet2 P s hs).mu W := by
  change max (Q.mu (fun _ ↦ W 0)) (Q.mu (fun _ ↦ W 1)) + s * Q.nu (fun _ ↦ W 1 - W 0) =
    max (P.mu (W 0)) (P.mu (W 1)) + s * P.nu (W 1 - W 0)
  rw [(hc (W 0)).1, (hc (W 1)).1, (hc (W 1 - W 0)).2]

/-- A family on three outer nodes that is constant in the inner variable has the jet of its
    values. -/
theorem jet3_mu_lift {A ι : Type*} [Ring A] (P : NormPair A) (Q : NormPair (ι → A))
    (hc : ∀ a : A, Q.mu (fun _ ↦ a) = P.mu a ∧ Q.nu (fun _ ↦ a) = P.nu a) {s : ℝ}
    (hs : 0 ≤ s) (W : Fin 3 → A) :
    (jet3 Q s hs).mu (fun b _ ↦ W b) = (jet3 P s hs).mu W := by
  change max (max (Q.mu (fun _ ↦ W 0)) (Q.mu (fun _ ↦ W 1))) (Q.mu (fun _ ↦ W 2)) +
      s * max (Q.nu (fun _ ↦ W 1 - W 0)) (Q.nu (fun _ ↦ W 2 - W 1)) +
      s ^ 2 * Q.nu (fun _ ↦ W 2 + W 0 - W 1 - W 1) / 2 =
    max (max (P.mu (W 0)) (P.mu (W 1))) (P.mu (W 2)) +
      s * max (P.nu (W 1 - W 0)) (P.nu (W 2 - W 1)) + s ^ 2 * P.nu (W 2 + W 0 - W 1 - W 1) / 2
  rw [(hc (W 0)).1, (hc (W 1)).1, (hc (W 2)).1, (hc (W 1 - W 0)).2, (hc (W 2 - W 1)).2,
    (hc (W 2 + W 0 - W 1 - W 1)).2]

/-- **A family of the product type on two outer nodes.** The family `W b * X k` has a jet of at
    most the jet of `W` times the bound of `X`. -/
theorem jet2_mu_prodType_le {A ι : Type*} [Ring A] (P : NormPair A) (Q : NormPair (ι → A))
    (hc : ∀ a : A, Q.mu (fun _ ↦ a) = P.mu a ∧ Q.nu (fun _ ↦ a) = P.nu a) {s : ℝ}
    (hs : 0 ≤ s) (W : Fin 2 → A) (X : ι → A) :
    (jet2 Q s hs).mu (fun b k ↦ W b * X k) ≤ (jet2 P s hs).mu W * Q.mu X := by
  have h := (jet2 Q s hs).mu_mul (fun b _ ↦ W b) (fun _ ↦ X)
  have hX : (jet2 Q s hs).mu (fun _ ↦ X) = Q.mu X := jet2Val_const Q.nu_zero s X
  rw [jet2_mu_lift P Q hc hs W, hX] at h
  exact h

/-- The family `X k * W b` on two outer nodes. -/
theorem jet2_mu_prodType_rev_le {A ι : Type*} [Ring A] (P : NormPair A) (Q : NormPair (ι → A))
    (hc : ∀ a : A, Q.mu (fun _ ↦ a) = P.mu a ∧ Q.nu (fun _ ↦ a) = P.nu a) {s : ℝ}
    (hs : 0 ≤ s) (W : Fin 2 → A) (X : ι → A) :
    (jet2 Q s hs).mu (fun b k ↦ X k * W b) ≤ Q.mu X * (jet2 P s hs).mu W := by
  have h := (jet2 Q s hs).mu_mul (fun _ ↦ X) (fun b _ ↦ W b)
  have hX : (jet2 Q s hs).mu (fun _ ↦ X) = Q.mu X := jet2Val_const Q.nu_zero s X
  rw [jet2_mu_lift P Q hc hs W, hX] at h
  exact h

/-- **A family of the product type on three outer nodes.** -/
theorem jet3_mu_prodType_le {A ι : Type*} [Ring A] (P : NormPair A) (Q : NormPair (ι → A))
    (hc : ∀ a : A, Q.mu (fun _ ↦ a) = P.mu a ∧ Q.nu (fun _ ↦ a) = P.nu a) {s : ℝ}
    (hs : 0 ≤ s) (W : Fin 3 → A) (X : ι → A) :
    (jet3 Q s hs).mu (fun b k ↦ W b * X k) ≤ (jet3 P s hs).mu W * Q.mu X := by
  have h := (jet3 Q s hs).mu_mul (fun b _ ↦ W b) (fun _ ↦ X)
  have hX : (jet3 Q s hs).mu (fun _ ↦ X) = Q.mu X := jet3Val_const Q.nu_zero s X
  rw [jet3_mu_lift P Q hc hs W, hX] at h
  exact h

/-- The family `X k * W b` on three outer nodes. -/
theorem jet3_mu_prodType_rev_le {A ι : Type*} [Ring A] (P : NormPair A) (Q : NormPair (ι → A))
    (hc : ∀ a : A, Q.mu (fun _ ↦ a) = P.mu a ∧ Q.nu (fun _ ↦ a) = P.nu a) {s : ℝ}
    (hs : 0 ≤ s) (W : Fin 3 → A) (X : ι → A) :
    (jet3 Q s hs).mu (fun b k ↦ X k * W b) ≤ Q.mu X * (jet3 P s hs).mu W := by
  have h := (jet3 Q s hs).mu_mul (fun _ ↦ X) (fun b _ ↦ W b)
  have hX : (jet3 Q s hs).mu (fun _ ↦ X) = Q.mu X := jet3Val_const Q.nu_zero s X
  rw [jet3_mu_lift P Q hc hs W, hX] at h
  exact h

/-! ## Section 2. Mixed differences read off a nested jet -/

/-- **Two outer nodes, three inner nodes.** The second difference in the inner variable of the
    first difference in the outer variable. -/
theorem jet2_jet3_read {A : Type*} [Ring A] (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (R : Fin 2 → Fin 3 → A) :
    s * (t ^ 2 * P.nu ((R 1 2 - R 0 2) + (R 1 0 - R 0 0) - (R 1 1 - R 0 1) -
      (R 1 1 - R 0 1)) / 2) ≤ (jet2 (jet3 P t ht) s hs).mu R := by
  have h1 := (jet2_first_le (jet3 P t ht) hs R).2
  have h2 := (jet3_parts_le P ht (R 1 - R 0)).2.2.2
  exact (mul_le_mul_of_nonneg_left h2 hs).trans h1

/-- **Three outer nodes, three inner nodes.** The second difference in the inner variable of
    the second difference in the outer variable. -/
theorem jet3_jet3_read {A : Type*} [Ring A] (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (R : Fin 3 → Fin 3 → A) :
    s ^ 2 * (t ^ 2 * P.nu ((R 2 2 + R 0 2 - R 1 2 - R 1 2) + (R 2 0 + R 0 0 - R 1 0 - R 1 0) -
      (R 2 1 + R 0 1 - R 1 1 - R 1 1) - (R 2 1 + R 0 1 - R 1 1 - R 1 1)) / 2) / 2 ≤
      (jet3 (jet3 P t ht) s hs).mu R := by
  have h1 := (jet3_parts_le (jet3 P t ht) hs R).2.2.1
  have h2 := (jet3_parts_le P ht (R 2 + R 0 - R 1 - R 1)).2.2.2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
  have h4 : s ^ 2 * (t ^ 2 * P.nu ((R 2 + R 0 - R 1 - R 1) 2 + (R 2 + R 0 - R 1 - R 1) 0 -
      (R 2 + R 0 - R 1 - R 1) 1 - (R 2 + R 0 - R 1 - R 1) 1) / 2) / 2 ≤
      s ^ 2 * (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) / 2 := by linarith
  exact h4.trans h1

/-- **Two outer nodes, four inner nodes.** The third difference in the inner variable of the
    first difference in the outer variable. -/
theorem jet2_jet4_read {A : Type*} [Ring A] (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (R : Fin 2 → Fin 4 → A) :
    s * (t ^ 3 * P.nu ((R 1 3 - R 0 3) - (R 1 0 - R 0 0) - ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) -
      ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) - ((R 1 2 - R 0 2) - (R 1 1 - R 0 1))) / 6) ≤
      (jet2 (jet4 P t ht) s hs).mu R := by
  have h1 := (jet2_first_le (jet4 P t ht) hs R).2
  have h2 := (jet4_third_le P ht (R 1 - R 0)).2
  exact (mul_le_mul_of_nonneg_left h2 hs).trans h1

/-! ## Section 3. The multiplier bound one on the unitary matrices -/

open Classical in
/-- The multiplier bound of a matrix: one on the unitary matrices, the larger of one and the
    Frobenius norm on the others. -/
def unitaryMu {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if A ∈ Matrix.unitaryGroup (Fin d) ℂ then 1 else max 1 (frobNorm A)

theorem unitaryMu_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A ∈ Matrix.unitaryGroup (Fin d) ℂ) : unitaryMu A = 1 := by
  unfold unitaryMu
  simp only [h, ↓reduceIte]

theorem unitaryMu_of_not_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A ∉ Matrix.unitaryGroup (Fin d) ℂ) : unitaryMu A = max 1 (frobNorm A) := by
  unfold unitaryMu
  simp only [h, ↓reduceIte]

theorem one_le_unitaryMu {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 1 ≤ unitaryMu A := by
  by_cases h : A ∈ Matrix.unitaryGroup (Fin d) ℂ
  · rw [unitaryMu_of_mem h]
  · rw [unitaryMu_of_not_mem h]
    exact le_max_left _ _

/-- A product is bounded in the Frobenius norm by the multiplier bound of the left factor. -/
theorem frobNorm_mul_le_unitaryMu_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B) ≤ unitaryMu A * frobNorm B := by
  by_cases h : A ∈ Matrix.unitaryGroup (Fin d) ℂ
  · rw [unitaryMu_of_mem h, one_mul, frobNorm_unitary_mul_left ⟨A, h⟩ B]
  · rw [unitaryMu_of_not_mem h]
    exact (frobNorm_mul_le A B).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (frobNorm_nonneg B))

/-- A product is bounded in the Frobenius norm by the multiplier bound of the right factor. -/
theorem frobNorm_mul_le_mul_unitaryMu {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * unitaryMu B := by
  by_cases h : B ∈ Matrix.unitaryGroup (Fin d) ℂ
  · rw [unitaryMu_of_mem h, mul_one, frobNorm_unitary_mul_right A ⟨B, h⟩]
  · rw [unitaryMu_of_not_mem h]
    exact (frobNorm_mul_le A B).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (frobNorm_nonneg A))

/-- The multiplier bound is submultiplicative. -/
theorem unitaryMu_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    unitaryMu (A * B) ≤ unitaryMu A * unitaryMu B := by
  have hA := one_le_unitaryMu A
  have hB := one_le_unitaryMu B
  by_cases hAB : A * B ∈ Matrix.unitaryGroup (Fin d) ℂ
  · rw [unitaryMu_of_mem hAB]
    nlinarith
  · rw [unitaryMu_of_not_mem hAB]
    refine max_le (by nlinarith) ?_
    by_cases hB' : B ∈ Matrix.unitaryGroup (Fin d) ℂ
    · have hA' : A ∉ Matrix.unitaryGroup (Fin d) ℂ := fun hA' ↦ hAB (mul_mem hA' hB')
      rw [frobNorm_unitary_mul_right A ⟨B, hB'⟩, unitaryMu_of_not_mem hA',
        unitaryMu_of_mem hB', mul_one]
      exact le_max_right _ _
    · rw [unitaryMu_of_not_mem hB']
      exact (frobNorm_mul_le_unitaryMu_mul A B).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hA))

/-- **The multiplier bound one on the unitary matrices and the Frobenius norm.** -/
def matNormPair (d : ℕ) : NormPair (Matrix (Fin d) (Fin d) ℂ) where
  mu := unitaryMu
  nu := frobNorm
  mu_nonneg A := zero_le_one.trans (one_le_unitaryMu A)
  nu_nonneg := frobNorm_nonneg
  mu_one := (unitaryMu_of_mem (one_mem _)).le
  nu_zero := frobNorm_zero
  nu_add := frobNorm_add_le
  nu_neg := frobNorm_neg
  mu_mul := unitaryMu_mul_le
  mu_nu_mul := frobNorm_mul_le_unitaryMu_mul
  nu_mu_mul := frobNorm_mul_le_mul_unitaryMu
  nu_nu_mul := frobNorm_mul_le

/-! ## Section 4. The jets of the families of unitary matrices -/

/-- **A triple of unitary matrices as a family on three nodes.** Its jet is at most
    `1 + t e + t ^ 2 f / 2`. -/
theorem jet3_mu_le_of_utriple {d : ℕ} {F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {e f : ℝ}
    (h : UTriple (F 2) (F 1) (F 0) e f) {t : ℝ} (ht : 0 ≤ t) :
    (jet3 (matNormPair d) t ht).mu F ≤ 1 + t * e + t ^ 2 * f / 2 := by
  have e' : F 2 + F 0 - F 1 - F 1 = F 2 + F 0 - (F 1 + F 1) := by abel
  refine jet3Val_le_of_bounds (g := unitaryMu) (nu := frobNorm) ht
    (unitaryMu_of_mem h.memM).le (unitaryMu_of_mem h.memZ).le (unitaryMu_of_mem h.memP).le
    ?_ h.firstP ?_
  · rw [frobNorm_sub_rev]
    exact h.firstM
  · rw [e']
    exact h.second

/-- **A pair of unitary matrices as a family on two nodes.** Its jet is at most `1 + s δ`. -/
theorem jet2_mu_le_of_pair {d : ℕ} {W : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {δ : ℝ}
    (h0 : W 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (h1 : W 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : frobNorm (W 1 - W 0) ≤ δ) {s : ℝ} (hs : 0 ≤ s) :
    (jet2 (matNormPair d) s hs).mu W ≤ 1 + s * δ :=
  jet2Val_le_of_bounds (g := unitaryMu) (nu := frobNorm) hs (unitaryMu_of_mem h0).le
    (unitaryMu_of_mem h1).le hδ

/-- The conjugate transposes of a pair of unitary matrices. -/
theorem jet2_mu_le_of_pair_conjTranspose {d : ℕ} {W : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {δ : ℝ} (h0 : W 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h1 : W 1 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hδ : frobNorm (W 1 - W 0) ≤ δ) {s : ℝ}
    (hs : 0 ≤ s) : (jet2 (matNormPair d) s hs).mu (fun b ↦ (W b)ᴴ) ≤ 1 + s * δ := by
  refine jet2_mu_le_of_pair (W := fun b ↦ (W b)ᴴ)
    ((⟨W 0, h0⟩ : Matrix.unitaryGroup (Fin d) ℂ)⁻¹).2
    ((⟨W 1, h1⟩ : Matrix.unitaryGroup (Fin d) ℂ)⁻¹).2 ?_ hs
  rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
  exact hδ

/-! ## Section 5. A link at several backgrounds and several points of the chart -/

/-- **A link at two backgrounds and three points of the chart.** The family `W b * F k` has a
    nested jet of at most `(1 + s δ) (1 + t e + t ^ 2 f / 2)`. -/
theorem link_jet2_jet3_le {d : ℕ} {W : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {δ e f : ℝ}
    (h0 : W 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (h1 : W 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : frobNorm (W 1 - W 0) ≤ δ) (hF : UTriple (F 2) (F 1) (F 0) e f) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (jet2 (jet3 (matNormPair d) t ht) s hs).mu (fun b k ↦ W b * F k) ≤
      (1 + s * δ) * (1 + t * e + t ^ 2 * f / 2) := by
  have h := jet2_mu_prodType_le (matNormPair d) (jet3 (matNormPair d) t ht)
    (jet3_const (matNormPair d) ht) hs W F
  have a := jet2_mu_le_of_pair h0 h1 hδ hs
  have b := jet3_mu_le_of_utriple hF ht
  exact h.trans (mul_le_mul a b ((jet3 (matNormPair d) t ht).mu_nonneg F)
    (((jet2 (matNormPair d) s hs).mu_nonneg W).trans a))

/-- **The conjugate transpose of a link at two backgrounds and three points of the chart.** -/
theorem link_conjTranspose_jet2_jet3_le {d : ℕ} {W : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {δ e f : ℝ}
    (h0 : W 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (h1 : W 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : frobNorm (W 1 - W 0) ≤ δ) (hF : UTriple (F 2) (F 1) (F 0) e f) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (jet2 (jet3 (matNormPair d) t ht) s hs).mu (fun b k ↦ (W b * F k)ᴴ) ≤
      (1 + s * δ) * (1 + t * e + t ^ 2 * f / 2) := by
  have h := jet2_mu_prodType_rev_le (matNormPair d) (jet3 (matNormPair d) t ht)
    (jet3_const (matNormPair d) ht) hs (fun b ↦ (W b)ᴴ) (fun k ↦ (F k)ᴴ)
  have a := jet2_mu_le_of_pair_conjTranspose h0 h1 hδ hs
  have b := jet3_mu_le_of_utriple (F := fun k ↦ (F k)ᴴ) (utriple_conjTranspose hF) ht
  have e1 : (fun (b : Fin 2) (k : Fin 3) ↦ (W b * F k)ᴴ) = fun b k ↦ (F k)ᴴ * (W b)ᴴ := by
    funext b k
    exact Matrix.conjTranspose_mul _ _
  rw [e1]
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul a b ((jet3 (matNormPair d) t ht).mu_nonneg _)
    (((jet2 (matNormPair d) s hs).mu_nonneg _).trans a)

/-- **A link at three backgrounds and three points of the chart.** -/
theorem link_jet3_jet3_le {d : ℕ} {W F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {e₀ f₀ e f : ℝ}
    (hW : UTriple (W 2) (W 1) (W 0) e₀ f₀) (hF : UTriple (F 2) (F 1) (F 0) e f) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (jet3 (jet3 (matNormPair d) t ht) s hs).mu (fun b k ↦ W b * F k) ≤
      (1 + s * e₀ + s ^ 2 * f₀ / 2) * (1 + t * e + t ^ 2 * f / 2) := by
  have h := jet3_mu_prodType_le (matNormPair d) (jet3 (matNormPair d) t ht)
    (jet3_const (matNormPair d) ht) hs W F
  have a := jet3_mu_le_of_utriple hW hs
  have b := jet3_mu_le_of_utriple hF ht
  exact h.trans (mul_le_mul a b ((jet3 (matNormPair d) t ht).mu_nonneg F)
    (((jet3 (matNormPair d) s hs).mu_nonneg W).trans a))

/-- **The conjugate transpose of a link at three backgrounds and three points of the chart.** -/
theorem link_conjTranspose_jet3_jet3_le {d : ℕ} {W F : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {e₀ f₀ e f : ℝ} (hW : UTriple (W 2) (W 1) (W 0) e₀ f₀)
    (hF : UTriple (F 2) (F 1) (F 0) e f) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (jet3 (jet3 (matNormPair d) t ht) s hs).mu (fun b k ↦ (W b * F k)ᴴ) ≤
      (1 + s * e₀ + s ^ 2 * f₀ / 2) * (1 + t * e + t ^ 2 * f / 2) := by
  have h := jet3_mu_prodType_rev_le (matNormPair d) (jet3 (matNormPair d) t ht)
    (jet3_const (matNormPair d) ht) hs (fun b ↦ (W b)ᴴ) (fun k ↦ (F k)ᴴ)
  have a := jet3_mu_le_of_utriple (F := fun b ↦ (W b)ᴴ) (utriple_conjTranspose hW) hs
  have b := jet3_mu_le_of_utriple (F := fun k ↦ (F k)ᴴ) (utriple_conjTranspose hF) ht
  have e1 : (fun (b : Fin 3) (k : Fin 3) ↦ (W b * F k)ᴴ) = fun b k ↦ (F k)ᴴ * (W b)ᴴ := by
    funext b k
    exact Matrix.conjTranspose_mul _ _
  rw [e1]
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul a b ((jet3 (matNormPair d) t ht).mu_nonneg _)
    (((jet3 (matNormPair d) s hs).mu_nonneg _).trans a)

end

end Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D
