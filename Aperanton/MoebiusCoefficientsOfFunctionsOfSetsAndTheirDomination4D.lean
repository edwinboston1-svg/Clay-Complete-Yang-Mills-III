/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The coefficients of a function of finite sets, and the domination of one function by another

Namespace `Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D`.

A real function `F` of the finite subsets of a type is the sum of its coefficients over the
subsets: `F S = ∑ X ⊆ S, mob F X`, with `mob F X = ∑ Y ⊆ X, (-1) ^ |X \ Y| F Y`. The coefficient
at `X` of the logarithm of a partition function is the whole contribution of the clusters whose
blocks are exactly those of `X`. This module holds the algebra of the coefficients and the
relation by which the coefficients of one function bound those of another.

## The statements
* `sum_mob_powerset`, `mob_eq_of_sum_powerset`: `F S` is the sum of the coefficients over the
  subsets of `S`, and the coefficients are the only function with this property.
* `mob_const`, `mob_ind`, `mob_restrict`, `mob_mul`: the coefficients of a constant, of the
  function that is `1` on the sets that hold `Y`, of `S ↦ F (S ∩ A)`, and of a product (the sum
  over the pairs of sets with union `W`).
* `mob_congr`, `mob_eq_zero_of_additive_split`, `mob_image`: the coefficient at `X` is a function
  of the values on the subsets of `X`; it is zero when `X` is the union of two nonempty disjoint
  parts over which `F` is additive; it is carried by an injective map of the blocks.
* `Dom lam G F`: `|mob G X| lam ^ |X| ≤ mob F X` at every `X`. For `lam ≥ 1` it passes to sums,
  products, multiples and powers (`Dom.add`, `Dom.sum`, `Dom.mul`, `Dom.smul`, `Dom.pow`), to
  power series (`Dom.of_hasSum`), and so to `1 / (1 + v)` against `1 / (1 - u)` and to
  `log (1 + v)` against `-log (1 - u)` (`Dom.inv_one_add`, `Dom.log_one_add`).
-/

set_option autoImplicit false

namespace Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D

open Filter Topology
open scoped BigOperators

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ## Section 1. The coefficients and their inversion -/

/-- The coefficient at `X` of a function of the finite sets: the alternating sum of its values
    over the subsets of `X`. -/
def mob (F : Finset V → ℝ) (X : Finset V) : ℝ :=
  ∑ Y ∈ X.powerset, (-1 : ℝ) ^ (X \ Y).card * F Y

theorem disjoint_powerset_image_insert {b : V} {S : Finset V} (hb : b ∉ S) :
    Disjoint S.powerset (S.powerset.image (insert b)) := by
  rw [Finset.disjoint_left]
  intro Y hY hY'
  obtain ⟨Z, -, hZ⟩ := Finset.mem_image.mp hY'
  exact hb (Finset.mem_powerset.mp hY (hZ ▸ Finset.mem_insert_self b Z))

theorem insert_injOn_powerset {b : V} {S : Finset V} (hb : b ∉ S) :
    ∀ Y ∈ S.powerset, ∀ Y' ∈ S.powerset, insert b Y = insert b Y' → Y = Y' := by
  intro Y hY Y' hY' h
  have hbY : b ∉ Y := fun hh ↦ hb (Finset.mem_powerset.mp hY hh)
  have hbY' : b ∉ Y' := fun hh ↦ hb (Finset.mem_powerset.mp hY' hh)
  rw [← Finset.erase_insert hbY, ← Finset.erase_insert hbY', h]

/-- The coefficient at `insert b W` is the coefficient at `W` of the difference in `b`. -/
theorem mob_insert (F : Finset V → ℝ) {b : V} {W : Finset V} (hb : b ∉ W) :
    mob F (insert b W) = mob (fun S ↦ F (insert b S) - F S) W := by
  unfold mob
  rw [Finset.powerset_insert, Finset.sum_union (disjoint_powerset_image_insert hb),
    Finset.sum_image (insert_injOn_powerset hb), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  beta_reduce
  have hYW : Y ⊆ W := Finset.mem_powerset.mp hY
  have hbY : b ∉ Y := fun h ↦ hb (hYW h)
  have e1 : insert b W \ Y = insert b (W \ Y) := Finset.insert_sdiff_of_notMem W hbY
  have e2 : insert b W \ insert b Y = W \ Y := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact ⟨h1, fun h ↦ h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h1, ?_⟩
      rintro (h | h)
      · exact hb (h ▸ h1)
      · exact h2 h
  have hbWY : b ∉ W \ Y := fun h ↦ hb (Finset.mem_sdiff.mp h).1
  rw [e1, e2, Finset.card_insert_of_notMem hbWY, pow_succ]
  ring

/-- **Inversion.** A function of the finite sets is the sum of its coefficients over the
    subsets. -/
theorem sum_mob_powerset (F : Finset V → ℝ) (S : Finset V) :
    ∑ W ∈ S.powerset, mob F W = F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [mob]
  | insert b S hb ih =>
    rw [Finset.powerset_insert, Finset.sum_union (disjoint_powerset_image_insert hb),
      Finset.sum_image (insert_injOn_powerset hb)]
    have h1 : ∑ W ∈ S.powerset, mob F (insert b W) =
        ∑ W ∈ S.powerset, mob (fun T ↦ F (insert b T) - F T) W :=
      Finset.sum_congr rfl fun W hW ↦ mob_insert F fun h ↦ hb (Finset.mem_powerset.mp hW h)
    rw [h1, ih F, ih (fun T ↦ F (insert b T) - F T)]
    ring

/-- **Uniqueness.** If `F S` is the sum of `h` over the subsets of `S` for every `S`, the
    coefficients of `F` are `h`. -/
theorem mob_eq_of_sum_powerset {F h : Finset V → ℝ}
    (hF : ∀ S, F S = ∑ W ∈ S.powerset, h W) : ∀ X, mob F X = h X := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    have h1 := sum_mob_powerset F X
    rw [hF X] at h1
    have hX : X ∈ X.powerset := Finset.mem_powerset_self X
    rw [← Finset.add_sum_erase X.powerset (mob F) hX, ← Finset.add_sum_erase X.powerset h hX]
      at h1
    have h2 : ∑ W ∈ X.powerset.erase X, mob F W = ∑ W ∈ X.powerset.erase X, h W :=
      Finset.sum_congr rfl fun W hW ↦ by
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hW
        exact ih W (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
    linarith

/-- The coefficient at `X` is a function of the values on the subsets of `X`. -/
theorem mob_congr {F G : Finset V → ℝ} {X : Finset V} (h : ∀ Y, Y ⊆ X → F Y = G Y) :
    mob F X = mob G X := by
  unfold mob
  exact Finset.sum_congr rfl fun Y hY ↦ by rw [h Y (Finset.mem_powerset.mp hY)]

theorem mob_add (F G : Finset V → ℝ) (X : Finset V) :
    mob (fun S ↦ F S + G S) X = mob F X + mob G X := by
  unfold mob
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

theorem mob_smul (c : ℝ) (F : Finset V → ℝ) (X : Finset V) :
    mob (fun S ↦ c * F S) X = c * mob F X := by
  unfold mob
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

theorem mob_neg (F : Finset V → ℝ) (X : Finset V) : mob (fun S ↦ -F S) X = -mob F X := by
  unfold mob
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

theorem mob_sub (F G : Finset V → ℝ) (X : Finset V) :
    mob (fun S ↦ F S - G S) X = mob F X - mob G X := by
  unfold mob
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

theorem mob_sum {ι : Type*} (s : Finset ι) (F : ι → Finset V → ℝ) (X : Finset V) :
    mob (fun S ↦ ∑ i ∈ s, F i S) X = ∑ i ∈ s, mob (F i) X := by
  unfold mob
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun Y _ ↦ by rw [Finset.mul_sum]

/-- The coefficients of a constant. -/
theorem mob_const (c : ℝ) (X : Finset V) :
    mob (fun _ : Finset V ↦ c) X = if X = ∅ then c else 0 :=
  mob_eq_of_sum_powerset (F := fun _ ↦ c) (h := fun W ↦ if W = ∅ then c else 0)
    (fun S ↦ by
      rw [Finset.sum_ite_eq' S.powerset ∅ (fun _ ↦ c)]
      simp) X

/-- The function that is `1` on the sets that hold `Y` and `0` on the others. -/
def ind (Y S : Finset V) : ℝ := if Y ⊆ S then 1 else 0

/-- The coefficients of `ind Y`: `1` at `Y` and `0` elsewhere. -/
theorem mob_ind (Y X : Finset V) : mob (ind Y) X = if X = Y then 1 else 0 :=
  mob_eq_of_sum_powerset (F := ind Y) (h := fun W ↦ if W = Y then 1 else 0)
    (fun S ↦ by
      unfold ind
      rw [Finset.sum_ite_eq' S.powerset Y (fun _ ↦ (1 : ℝ))]
      simp only [Finset.mem_powerset]) X

/-- The coefficients of `S ↦ F (S ∩ A)`: those of `F` at the subsets of `A`, and `0` at the
    other sets. -/
theorem mob_restrict (F : Finset V → ℝ) (A X : Finset V) :
    mob (fun S ↦ F (S ∩ A)) X = if X ⊆ A then mob F X else 0 :=
  mob_eq_of_sum_powerset (F := fun S ↦ F (S ∩ A)) (h := fun W ↦ if W ⊆ A then mob F W else 0)
    (fun S ↦ by
      show F (S ∩ A) = ∑ W ∈ S.powerset, if W ⊆ A then mob F W else 0
      rw [← sum_mob_powerset F (S ∩ A), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext W
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]) X

/-- **The coefficients of a product.** The coefficient at `W` is the sum, over the pairs of
    subsets of `W` with union `W`, of the products of the coefficients. -/
theorem mob_mul (F G : Finset V → ℝ) (W : Finset V) :
    mob (fun S ↦ F S * G S) W =
      ∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W),
        mob F p.1 * mob G p.2 := by
  refine mob_eq_of_sum_powerset (F := fun S ↦ F S * G S)
    (h := fun W ↦ ∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W),
      mob F p.1 * mob G p.2) (fun S ↦ ?_) W
  show F S * G S = ∑ W ∈ S.powerset,
    ∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W), mob F p.1 * mob G p.2
  have hmaps : ∀ p ∈ S.powerset ×ˢ S.powerset, p.1 ∪ p.2 ∈ S.powerset := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  have hL : F S * G S = ∑ p ∈ S.powerset ×ˢ S.powerset, mob F p.1 * mob G p.2 := by
    rw [← sum_mob_powerset F S, ← sum_mob_powerset G S, Finset.sum_mul_sum,
      ← Finset.sum_product']
  rw [hL, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun W hW ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨⟨h ▸ Finset.subset_union_left, h ▸ Finset.subset_union_right⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    have hWS := Finset.mem_powerset.mp hW
    exact ⟨⟨h1.trans hWS, h2.trans hWS⟩, h⟩

/-- **A function that is additive over two parts has no coefficient at their union.** If `X` is
    the union of two nonempty disjoint sets `X₁`, `X₂`, and `F Y = F (Y ∩ X₁) + F (Y ∩ X₂)` for
    every subset `Y` of `X`, then the coefficient of `F` at `X` is zero. -/
theorem mob_eq_zero_of_additive_split (F : Finset V → ℝ) {X X₁ X₂ : Finset V}
    (hX : X = X₁ ∪ X₂) (hdisj : Disjoint X₁ X₂) (h1 : X₁.Nonempty) (h2 : X₂.Nonempty)
    (hadd : ∀ Y, Y ⊆ X → F Y = F (Y ∩ X₁) + F (Y ∩ X₂)) : mob F X = 0 := by
  rw [mob_congr (G := fun S ↦ F (S ∩ X₁) + F (S ∩ X₂)) hadd,
    mob_add (fun S ↦ F (S ∩ X₁)) (fun S ↦ F (S ∩ X₂)), mob_restrict, mob_restrict]
  have hn1 : ¬ X ⊆ X₁ := by
    intro hsub
    obtain ⟨y, hy⟩ := h2
    have hyX : y ∈ X := hX ▸ Finset.mem_union_right X₁ hy
    exact Finset.disjoint_left.mp hdisj (hsub hyX) hy
  have hn2 : ¬ X ⊆ X₂ := by
    intro hsub
    obtain ⟨y, hy⟩ := h1
    have hyX : y ∈ X := hX ▸ Finset.mem_union_left X₂ hy
    exact Finset.disjoint_left.mp hdisj hy (hsub hyX)
  simp [hn1, hn2]

/-- **The coefficients are carried by an injective map of the blocks.** If `F' (Y.image f) = F Y`
    for every subset `Y` of `X`, then the coefficient of `F'` at `X.image f` is the coefficient
    of `F` at `X`. -/
theorem mob_image {V' : Type*} [DecidableEq V'] {f : V → V'} (hf : Function.Injective f)
    (F : Finset V → ℝ) (F' : Finset V' → ℝ) {X : Finset V}
    (h : ∀ Y, Y ⊆ X → F' (Y.image f) = F Y) : mob F' (X.image f) = mob F X := by
  unfold mob
  rw [Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun Y hY ↦ ?_
    rw [h Y (Finset.mem_powerset.mp hY), ← Finset.image_sdiff X Y hf,
      Finset.card_image_of_injective _ hf]
  · intro Y _ Y' _ hYY'
    exact Finset.image_injective hf hYY'

/-! ## Section 2. Domination -/

/-- `G` is dominated by `F` with the weight `lam ^ |X|`: at every `X` the absolute value of the
    coefficient of `G`, times `lam ^ |X|`, is at most the coefficient of `F`. -/
def Dom (lam : ℝ) (G F : Finset V → ℝ) : Prop :=
  ∀ X : Finset V, |mob G X| * lam ^ X.card ≤ mob F X

variable {lam : ℝ}

theorem Dom.coeff_nonneg (hl : 1 ≤ lam) {G F : Finset V → ℝ} (h : Dom lam G F)
    (X : Finset V) : 0 ≤ mob F X :=
  (mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hl) _)).trans (h X)

/-- A dominated function is bounded by the dominating one at every set. -/
theorem Dom.abs_le (hl : 1 ≤ lam) {G F : Finset V → ℝ} (h : Dom lam G F) (S : Finset V) :
    |G S| ≤ F S := by
  rw [← sum_mob_powerset G S, ← sum_mob_powerset F S]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ ↦ ?_)
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl)).trans (h X)

theorem Dom.congr {G G' F F' : Finset V → ℝ} (h : Dom lam G F) (hG : ∀ S, G S = G' S)
    (hF : ∀ S, F S = F' S) : Dom lam G' F' := by
  have e1 : G = G' := funext hG
  have e2 : F = F' := funext hF
  rw [← e1, ← e2]
  exact h

/-- Larger coefficients on the right keep the domination. -/
theorem Dom.mono_right {G F F' : Finset V → ℝ} (h : Dom lam G F)
    (hF : ∀ X, mob F X ≤ mob F' X) : Dom lam G F' := fun X ↦ (h X).trans (hF X)

theorem Dom.add (hl : 1 ≤ lam) {G₁ F₁ G₂ F₂ : Finset V → ℝ} (h₁ : Dom lam G₁ F₁)
    (h₂ : Dom lam G₂ F₂) : Dom lam (fun S ↦ G₁ S + G₂ S) (fun S ↦ F₁ S + F₂ S) := by
  intro X
  have hp : 0 ≤ lam ^ X.card := pow_nonneg (zero_le_one.trans hl) _
  rw [mob_add, mob_add]
  calc |mob G₁ X + mob G₂ X| * lam ^ X.card
      ≤ (|mob G₁ X| + |mob G₂ X|) * lam ^ X.card :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hp
    _ = |mob G₁ X| * lam ^ X.card + |mob G₂ X| * lam ^ X.card := add_mul _ _ _
    _ ≤ mob F₁ X + mob F₂ X := add_le_add (h₁ X) (h₂ X)

theorem Dom.sum (hl : 1 ≤ lam) {ι : Type*} (s : Finset ι) {G F : ι → Finset V → ℝ}
    (h : ∀ i ∈ s, Dom lam (G i) (F i)) :
    Dom lam (fun S ↦ ∑ i ∈ s, G i S) (fun S ↦ ∑ i ∈ s, F i S) := by
  intro X
  have hp : 0 ≤ lam ^ X.card := pow_nonneg (zero_le_one.trans hl) _
  rw [mob_sum, mob_sum]
  calc |∑ i ∈ s, mob (G i) X| * lam ^ X.card
      ≤ (∑ i ∈ s, |mob (G i) X|) * lam ^ X.card :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp
    _ = ∑ i ∈ s, |mob (G i) X| * lam ^ X.card := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ s, mob (F i) X := Finset.sum_le_sum fun i hi ↦ h i hi X

/-- A multiple of a dominated function, with a larger multiple on the right. -/
theorem Dom.smul (hl : 1 ≤ lam) {G F : Finset V → ℝ} (h : Dom lam G F) {c d : ℝ}
    (hcd : |c| ≤ d) : Dom lam (fun S ↦ c * G S) (fun S ↦ d * F S) := by
  intro X
  rw [mob_smul, mob_smul, abs_mul, mul_assoc]
  exact mul_le_mul hcd (h X)
    (mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hl) _))
    ((abs_nonneg c).trans hcd)

/-- A multiple `c G` of a function dominated by `e F`, `e > 0`, is dominated by `d F` when
    `|c| e ≤ d`. -/
theorem Dom.smul_of_le (hl : 1 ≤ lam) {G F : Finset V → ℝ} {e : ℝ} (he : 0 < e)
    (h : Dom lam G (fun S ↦ e * F S)) {c d : ℝ} (hcd : |c| * e ≤ d) :
    Dom lam (fun S ↦ c * G S) (fun S ↦ d * F S) := by
  intro X
  have h1 := h X
  rw [mob_smul] at h1
  have hF0 : 0 ≤ mob F X := by
    have h2 : 0 ≤ e * mob F X :=
      (mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hl) _)).trans h1
    by_contra hneg
    have h3 := mul_neg_of_pos_of_neg he (not_le.mp hneg)
    linarith
  rw [mob_smul, mob_smul, abs_mul, mul_assoc]
  calc |c| * (|mob G X| * lam ^ X.card) ≤ |c| * (e * mob F X) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = |c| * e * mob F X := (mul_assoc _ _ _).symm
    _ ≤ d * mob F X := mul_le_mul_of_nonneg_right hcd hF0

theorem Dom.mul (hl : 1 ≤ lam) {G₁ F₁ G₂ F₂ : Finset V → ℝ} (h₁ : Dom lam G₁ F₁)
    (h₂ : Dom lam G₂ F₂) : Dom lam (fun S ↦ G₁ S * G₂ S) (fun S ↦ F₁ S * F₂ S) := by
  intro W
  have hl0 : 0 ≤ lam := zero_le_one.trans hl
  rw [mob_mul, mob_mul]
  calc |∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W),
          mob G₁ p.1 * mob G₂ p.2| * lam ^ W.card
      ≤ (∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W),
          |mob G₁ p.1 * mob G₂ p.2|) * lam ^ W.card :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hl0 _)
    _ = ∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W),
          |mob G₁ p.1 * mob G₂ p.2| * lam ^ W.card := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ (W.powerset ×ˢ W.powerset).filter (fun p ↦ p.1 ∪ p.2 = W),
          mob F₁ p.1 * mob F₂ p.2 := Finset.sum_le_sum fun p hp ↦ ?_
  have hW : p.1 ∪ p.2 = W := (Finset.mem_filter.mp hp).2
  have hcard : W.card ≤ p.1.card + p.2.card := hW ▸ Finset.card_union_le p.1 p.2
  have hpow : lam ^ W.card ≤ lam ^ p.1.card * lam ^ p.2.card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hl hcard
  calc |mob G₁ p.1 * mob G₂ p.2| * lam ^ W.card
      ≤ |mob G₁ p.1 * mob G₂ p.2| * (lam ^ p.1.card * lam ^ p.2.card) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = (|mob G₁ p.1| * lam ^ p.1.card) * (|mob G₂ p.2| * lam ^ p.2.card) := by
        rw [abs_mul]
        ring
    _ ≤ mob F₁ p.1 * mob F₂ p.2 :=
        mul_le_mul (h₁ p.1) (h₂ p.2) (mul_nonneg (abs_nonneg _) (pow_nonneg hl0 _))
          (h₁.coeff_nonneg hl p.1)

/-- A constant is dominated by a larger constant. -/
theorem dom_const (c : ℝ) {d : ℝ} (hcd : |c| ≤ d) :
    Dom lam (fun _ : Finset V ↦ c) (fun _ : Finset V ↦ d) := by
  intro X
  rw [mob_const, mob_const]
  by_cases hX : X = ∅
  · subst hX
    simpa using hcd
  · simp [hX]

/-- `ind Y` is dominated by `lam ^ |Y|` times itself. -/
theorem dom_ind (Y : Finset V) : Dom lam (ind Y) (fun S ↦ lam ^ Y.card * ind Y S) := by
  intro X
  rw [mob_smul, mob_ind]
  by_cases hX : X = Y
  · subst hX
    simp
  · simp [hX]

theorem Dom.pow (hl : 1 ≤ lam) {G F : Finset V → ℝ} (h : Dom lam G F) (n : ℕ) :
    Dom lam (fun S ↦ G S ^ n) (fun S ↦ F S ^ n) := by
  induction n with
  | zero =>
    have e1 : (fun S : Finset V ↦ G S ^ 0) = fun _ ↦ (1 : ℝ) := by
      funext S
      exact pow_zero _
    have e2 : (fun S : Finset V ↦ F S ^ 0) = fun _ ↦ (1 : ℝ) := by
      funext S
      exact pow_zero _
    rw [e1, e2]
    exact dom_const 1 (le_of_eq abs_one)
  | succ n ih =>
    have e1 : (fun S : Finset V ↦ G S ^ (n + 1)) = fun S ↦ G S ^ n * G S := by
      funext S
      exact pow_succ _ _
    have e2 : (fun S : Finset V ↦ F S ^ (n + 1)) = fun S ↦ F S ^ n * F S := by
      funext S
      exact pow_succ _ _
    rw [e1, e2]
    exact Dom.mul hl ih h

/-! ## Section 3. Power series -/

/-- **Domination passes to power series.** If `v` is dominated by `u`, the coefficients `c n`
    are bounded by `d n` in absolute value, and the two series `∑ c n v ^ (e n)`,
    `∑ d n u ^ (e n)` converge at every set to `P` and `Q`, then `P` is dominated by `Q`. -/
theorem Dom.of_hasSum (hl : 1 ≤ lam) {v u P Q : Finset V → ℝ} {c d : ℕ → ℝ} (e : ℕ → ℕ)
    (hcd : ∀ n, |c n| ≤ d n) (h : Dom lam v u)
    (hP : ∀ S, HasSum (fun n ↦ c n * v S ^ e n) (P S))
    (hQ : ∀ S, HasSum (fun n ↦ d n * u S ^ e n) (Q S)) : Dom lam P Q := by
  intro X
  have hpart : ∀ N : ℕ,
      |mob (fun S ↦ ∑ n ∈ Finset.range N, c n * v S ^ e n) X| * lam ^ X.card ≤
        mob (fun S ↦ ∑ n ∈ Finset.range N, d n * u S ^ e n) X := fun N ↦
    Dom.sum hl (Finset.range N) (G := fun n S ↦ c n * v S ^ e n)
      (F := fun n S ↦ d n * u S ^ e n)
      (fun n _ ↦ Dom.smul hl (h.pow hl (e n)) (hcd n)) X
  have hlimP : Tendsto (fun N : ℕ ↦ mob (fun S ↦ ∑ n ∈ Finset.range N, c n * v S ^ e n) X)
      atTop (𝓝 (mob P X)) := by
    unfold mob
    exact tendsto_finsetSum _ fun Y _ ↦ ((hP Y).tendsto_sum_nat).const_mul _
  have hlimQ : Tendsto (fun N : ℕ ↦ mob (fun S ↦ ∑ n ∈ Finset.range N, d n * u S ^ e n) X)
      atTop (𝓝 (mob Q X)) := by
    unfold mob
    exact tendsto_finsetSum _ fun Y _ ↦ ((hQ Y).tendsto_sum_nat).const_mul _
  have h1 : Tendsto (fun N : ℕ ↦
      |mob (fun S ↦ ∑ n ∈ Finset.range N, c n * v S ^ e n) X| * lam ^ X.card) atTop
      (𝓝 (|mob P X| * lam ^ X.card)) :=
    ((continuous_abs.tendsto _).comp hlimP).mul_const _
  exact le_of_tendsto_of_tendsto' h1 hlimQ hpart

/-- **The geometric series.** If `v` is dominated by `u` and `u < 1` at every set, then
    `1 / (1 + v)` is dominated by `1 / (1 - u)`. -/
theorem Dom.inv_one_add (hl : 1 ≤ lam) {v u : Finset V → ℝ} (h : Dom lam v u)
    (hu : ∀ S, u S < 1) : Dom lam (fun S ↦ (1 + v S)⁻¹) (fun S ↦ (1 - u S)⁻¹) := by
  have hvu : ∀ S, |v S| ≤ u S := fun S ↦ h.abs_le hl S
  refine Dom.of_hasSum hl (c := fun n ↦ (-1 : ℝ) ^ n) (d := fun _ ↦ (1 : ℝ)) (fun n ↦ n)
    (fun n ↦ ?_) h (fun S ↦ ?_) (fun S ↦ ?_)
  · show |(-1 : ℝ) ^ n| ≤ 1
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · show HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * v S ^ n) ((1 + v S)⁻¹)
    have hlt : |-(v S)| < 1 := by
      rw [abs_neg]
      exact (hvu S).trans_lt (hu S)
    have e1 : (fun n : ℕ ↦ (-1 : ℝ) ^ n * v S ^ n) = fun n ↦ (-(v S)) ^ n := by
      funext n
      exact (neg_pow (v S) n).symm
    have e2 : (1 + v S)⁻¹ = (1 - -(v S))⁻¹ := by rw [sub_neg_eq_add]
    rw [e1, e2]
    exact hasSum_geometric_of_abs_lt_one hlt
  · show HasSum (fun n : ℕ ↦ (1 : ℝ) * u S ^ n) ((1 - u S)⁻¹)
    have hu0 : 0 ≤ u S := (abs_nonneg _).trans (hvu S)
    have hlt : |u S| < 1 := by
      rw [abs_of_nonneg hu0]
      exact hu S
    have e1 : (fun n : ℕ ↦ (1 : ℝ) * u S ^ n) = fun n ↦ u S ^ n := by
      funext n
      exact one_mul _
    rw [e1]
    exact hasSum_geometric_of_abs_lt_one hlt

/-- **The series of the logarithm.** If `v` is dominated by `u` and `u < 1` at every set, then
    `log (1 + v)` is dominated by `-log (1 - u)`. -/
theorem Dom.log_one_add (hl : 1 ≤ lam) {v u : Finset V → ℝ} (h : Dom lam v u)
    (hu : ∀ S, u S < 1) :
    Dom lam (fun S ↦ Real.log (1 + v S)) (fun S ↦ -Real.log (1 - u S)) := by
  have hvu : ∀ S, |v S| ≤ u S := fun S ↦ h.abs_le hl S
  refine Dom.of_hasSum hl (c := fun n ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1))
    (d := fun n ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ n + 1) (fun n ↦ ?_) h (fun S ↦ ?_) (fun S ↦ ?_)
  · show |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1 / ((n : ℝ) + 1)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hn]
  · show HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) * v S ^ (n + 1))
      (Real.log (1 + v S))
    have hlt : |-(v S)| < 1 := by
      rw [abs_neg]
      exact (hvu S).trans_lt (hu S)
    have h0 := (Real.hasSum_pow_div_log_of_abs_lt_one hlt).neg
    have e1 : (fun n : ℕ ↦ -((-(v S)) ^ (n + 1) / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) * v S ^ (n + 1) := by
      funext n
      rw [neg_pow (v S) (n + 1), pow_succ (-1 : ℝ) n]
      ring
    have e2 : -(-Real.log (1 - -(v S))) = Real.log (1 + v S) := by
      rw [neg_neg, sub_neg_eq_add]
    rw [e1, e2] at h0
    exact h0
  · show HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * u S ^ (n + 1)) (-Real.log (1 - u S))
    have hu0 : 0 ≤ u S := (abs_nonneg _).trans (hvu S)
    have hlt : |u S| < 1 := by
      rw [abs_of_nonneg hu0]
      exact hu S
    have h0 := Real.hasSum_pow_div_log_of_abs_lt_one hlt
    have e1 : (fun n : ℕ ↦ u S ^ (n + 1) / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * u S ^ (n + 1) := by
      funext n
      ring
    rw [e1] at h0
    exact h0

end

end Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D
