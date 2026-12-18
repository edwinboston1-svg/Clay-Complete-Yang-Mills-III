/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D
import Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D

/-!
# The connected coefficients of the logarithm of a recursion with a pinned sum

Namespace `Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D`.

`ζ` and `K` are functions of the sets of blocks with `ζ ∅ = 1`, with
`ζ T = ζ (T.erase b) + ∑ X ⊆ T, b ∈ X, |X| ≥ 2, K X ζ (T \ X)` at every block `b` of every `T`,
and with `∑ X ∋ b, |X| ≥ 2, |K X| exp (a |X|) ≤ a` at every block (`PinnedRec ζ K a`). The
connected coefficient `conn ζ X` is the coefficient at `X` of `S ↦ log (ζ S)`, so that
`log (ζ S) = ∑ X ⊆ S, conn ζ X`: it is the sum of the terms of the expansion of the logarithm
in the activities whose clusters hold exactly the blocks of `X`.

A second pair `ζm`, `Km` with the same recursion, activities of the opposite sign and
`|K X| lam ^ (|X| - 1) ≤ -Km X` bounds the first: the connected coefficients of `ζ`, with the
weight `lam ^ (|X| - 1)`, are at most those of `-log ζm`, and the sum of these over the sets
through one block is the logarithm of a ratio of `ζm`, which is at most `am`.

## The statements
* `PinnedRec.ratioFn_eq`: for `b ∉ A`, `ζ (insert b (S ∩ A)) / ζ (S ∩ A)` is `1` plus the sum
  over the nonempty `Y ⊆ A` of `K (insert b Y)` times `quotFn ζ Y (A \ Y) S`.
* `quotFn_insert`, `quotFn_singleton`: the quotient of a set of blocks is the product of the
  quotients of its blocks, each over the environment with the earlier blocks added.
* `dom_single`, `dom_log_ratio`: the quotient at one block and the logarithm of the ratio at
  one block are dominated by `lam` times those of the second pair.
* `abs_conn_mul_pow_le`: `|conn ζ X| lam ^ |X| ≤ lam (-conn ζm X)` for every nonempty `X`.
* `sum_abs_conn_le`: `∑ X ⊆ S, b ∈ X, |conn ζ X| lam ^ |X| ≤ lam am` for every block `b` of `S`.
* `conn_image`, `conn_eq_zero_of_mul_split`: the connected coefficients are carried by an
  injective map of the blocks that carries the values of `ζ`, and vanish at a set over whose
  two parts `ζ` is a product.
-/

set_option autoImplicit false

namespace Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D

open scoped BigOperators
open Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D
open Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1. The recursion with a pinned sum -/

/-- `ζ` and `K` satisfy the recursion at every block of every set, and the sum of the activities
    of the clusters through one block, with the weight `exp (a |X|)`, is at most `a`. -/
structure PinnedRec (ζ K : Finset V → ℝ) (a : ℝ) : Prop where
  ha : 0 ≤ a
  h0 : ζ ∅ = 1
  hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
    ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X)
  hpin : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
    (fun X ↦ 2 ≤ X.card ∧ b ∈ X), |K X| * Real.exp (a * (X.card : ℝ)) ≤ a

variable {ζ K ζm Km : Finset V → ℝ} {a am lam : ℝ}

theorem PinnedRec.pos (h : PinnedRec ζ K a) (T : Finset V) : 0 < ζ T :=
  (ratio_bounds_of_pinned_sum ζ K h.ha h.h0 h.hrec h.hpin T).1

theorem PinnedRec.lower (h : PinnedRec ζ K a) {T : Finset V} {b : V} (hb : b ∈ T) :
    Real.exp (-a) * ζ (T.erase b) ≤ ζ T :=
  ((ratio_bounds_of_pinned_sum ζ K h.ha h.h0 h.hrec h.hpin T).2 b hb).1

theorem PinnedRec.upper (h : PinnedRec ζ K a) {T : Finset V} {b : V} (hb : b ∈ T) :
    ζ T ≤ Real.exp a * ζ (T.erase b) :=
  ((ratio_bounds_of_pinned_sum ζ K h.ha h.h0 h.hrec h.hpin T).2 b hb).2

/-- The ratio with one more block lies between `exp (-a)` and `exp a`. -/
theorem PinnedRec.ratio_bounds (h : PinnedRec ζ K a) {U : Finset V} {b : V} (hb : b ∉ U) :
    Real.exp (-a) ≤ ζ (insert b U) / ζ U ∧ ζ (insert b U) / ζ U ≤ Real.exp a := by
  have hU := h.pos U
  have h1 := h.lower (Finset.mem_insert_self b U)
  have h2 := h.upper (Finset.mem_insert_self b U)
  rw [Finset.erase_insert hb] at h1 h2
  exact ⟨(le_div_iff₀ hU).mpr h1, (div_le_iff₀ hU).mpr h2⟩

/-! ## Section 2. Two functions of the environment -/

/-- The ratio of the partition functions with and without the block `b`, over the part of `S`
    in `A`. -/
def ratioFn (ζ : Finset V → ℝ) (b : V) (A S : Finset V) : ℝ :=
  ζ (insert b (S ∩ A)) / ζ (S ∩ A)

/-- For `Y ⊆ S`: the partition function of the part of `S` in `A`, divided by the partition
    function of that part with the blocks of `Y` added; zero when `Y` is not inside `S`. -/
def quotFn (ζ : Finset V → ℝ) (Y A S : Finset V) : ℝ :=
  if Y ⊆ S then ζ (S ∩ A) / ζ (S ∩ A ∪ Y) else 0

omit [Fintype V] in
theorem union_singleton_eq_insert (U : Finset V) (b : V) : U ∪ {b} = insert b U := by
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

omit [Fintype V] in
theorem quotFn_empty (hpos : ∀ T, 0 < ζ T) (A S : Finset V) : quotFn ζ ∅ A S = 1 := by
  unfold quotFn
  rw [ite_eq_left (Finset.empty_subset S), Finset.union_empty, div_self (hpos _).ne']

omit [Fintype V] in
/-- The quotient at one block is the indicator of the block times the inverse of the ratio. -/
theorem quotFn_singleton (ζ : Finset V → ℝ) (b : V) (A S : Finset V) :
    quotFn ζ {b} A S = ind {b} S * (ratioFn ζ b A S)⁻¹ := by
  unfold quotFn ind ratioFn
  by_cases hb : ({b} : Finset V) ⊆ S
  · rw [ite_eq_left hb, ite_eq_left hb, one_mul, inv_div, union_singleton_eq_insert]
  · rw [ite_eq_right hb, ite_eq_right hb, zero_mul]

omit [Fintype V] in
/-- **The quotient of a set with one more block** is the quotient of the block times the
    quotient of the set over the environment with the block added. -/
theorem quotFn_insert (hpos : ∀ T, 0 < ζ T) (y : V) (Y A S : Finset V) :
    quotFn ζ (insert y Y) A S = quotFn ζ {y} A S * quotFn ζ Y (insert y A) S := by
  unfold quotFn
  by_cases hy : y ∈ S
  · have hyS : ({y} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hy
    have e1 : S ∩ insert y A = S ∩ A ∪ {y} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hx' | hx'⟩
        · exact Or.inr hx'
        · exact Or.inl ⟨hx, hx'⟩
      · rintro (⟨hx, hx'⟩ | hx')
        · exact ⟨hx, Or.inr hx'⟩
        · exact ⟨by rw [hx']; exact hy, Or.inl hx'⟩
    by_cases hY : Y ⊆ S
    · have hins : insert y Y ⊆ S := Finset.insert_subset hy hY
      have e2 : S ∩ A ∪ insert y Y = S ∩ A ∪ {y} ∪ Y := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [ite_eq_left hins, ite_eq_left hyS, ite_eq_left hY, e1, e2,
        div_mul_div_cancel₀ (hpos _).ne']
    · have hins : ¬ insert y Y ⊆ S := fun h ↦ hY ((Finset.subset_insert y Y).trans h)
      rw [ite_eq_right hins, ite_eq_right hY, mul_zero]
  · have hyS : ¬ ({y} : Finset V) ⊆ S := fun h ↦ hy (Finset.singleton_subset_iff.mp h)
    have hins : ¬ insert y Y ⊆ S := fun h ↦ hy (h (Finset.mem_insert_self y Y))
    rw [ite_eq_right hins, ite_eq_right hyS, zero_mul]

/-- **The ratio at a block as a sum over the clusters through the block.** For `b ∉ A`. -/
theorem PinnedRec.ratioFn_eq (h : PinnedRec ζ K a) {b : V} {A : Finset V} (hb : b ∉ A)
    (S : Finset V) :
    ratioFn ζ b A S = 1 + ∑ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
      K (insert b Y) * quotFn ζ Y (A \ Y) S := by
  have hbU : b ∉ S ∩ A := fun hh ↦ hb (Finset.mem_inter.mp hh).2
  have hU := h.pos (S ∩ A)
  have h1 := h.hrec (insert b (S ∩ A)) b (Finset.mem_insert_self b _)
  rw [Finset.erase_insert hbU] at h1
  have hidx : (insert b (S ∩ A)).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) =
      ((S ∩ A).powerset.filter (fun Y ↦ Y.Nonempty)).image (insert b) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hX, hbX, hX2⟩
      refine ⟨X.erase b, ⟨Finset.subset_insert_iff.mp hX, ?_⟩, Finset.insert_erase hbX⟩
      rw [← Finset.card_pos, Finset.card_erase_of_mem hbX]
      omega
    · rintro ⟨Y, ⟨hY, hYne⟩, rfl⟩
      have hbY : b ∉ Y := fun hh ↦ hbU (hY hh)
      refine ⟨Finset.insert_subset_insert b hY, Finset.mem_insert_self b Y, ?_⟩
      rw [Finset.card_insert_of_notMem hbY]
      have := Finset.card_pos.mpr hYne
      omega
  have hinj : ∀ Y ∈ (S ∩ A).powerset.filter (fun Y ↦ Y.Nonempty),
      ∀ Y' ∈ (S ∩ A).powerset.filter (fun Y ↦ Y.Nonempty),
      insert b Y = insert b Y' → Y = Y' := by
    intro Y hY Y' hY' hYY'
    have hbY : b ∉ Y := fun hh ↦
      hbU (Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1 hh)
    have hbY' : b ∉ Y' := fun hh ↦
      hbU (Finset.mem_powerset.mp (Finset.mem_filter.mp hY').1 hh)
    rw [← Finset.erase_insert hbY, ← Finset.erase_insert hbY', hYY']
  rw [hidx, Finset.sum_image hinj] at h1
  have hsd : ∀ Y ∈ (S ∩ A).powerset.filter (fun Y ↦ Y.Nonempty),
      K (insert b Y) * ζ (insert b (S ∩ A) \ insert b Y) =
        K (insert b Y) * ζ ((S ∩ A) \ Y) := by
    intro Y _
    have e : insert b (S ∩ A) \ insert b Y = (S ∩ A) \ Y := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun hh ↦ h2 (Or.inr hh)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (hh | hh)
        · exact hbU (hh ▸ h1)
        · exact h2 hh
    rw [e]
  rw [Finset.sum_congr rfl hsd] at h1
  have hfil : (S ∩ A).powerset.filter (fun Y ↦ Y.Nonempty) =
      (A.powerset.filter (fun Y ↦ Y.Nonempty)).filter (fun Y ↦ Y ⊆ S) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  rw [hfil, Finset.sum_filter] at h1
  unfold ratioFn
  rw [h1, add_div, div_self hU.ne', Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hYA := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
  unfold quotFn
  by_cases hYS : Y ⊆ S
  · have e1 : S ∩ (A \ Y) = (S ∩ A) \ Y := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have e2 : (S ∩ A) \ Y ∪ Y = S ∩ A :=
      Finset.sdiff_union_of_subset (Finset.subset_inter hYS hYA)
    rw [ite_eq_left hYS, ite_eq_left hYS, e1, e2, mul_div_assoc]
  · rw [ite_eq_right hYS, ite_eq_right hYS, zero_div, mul_zero]

/-! ## Section 3. Domination by the pair with the opposite sign -/

/-- The sum over the clusters through `b` is dominated, given the quotients. -/
theorem dom_ratio_sub_one (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    (hK : ∀ X : Finset V, |K X| * lam ^ (X.card - 1) ≤ -(Km X)) {b : V} {A : Finset V}
    (hb : b ∉ A)
    (hq : ∀ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
      Dom lam (quotFn ζ Y (A \ Y)) (fun S ↦ lam ^ Y.card * quotFn ζm Y (A \ Y) S)) :
    Dom lam (fun S ↦ ratioFn ζ b A S - 1) (fun S ↦ 1 - ratioFn ζm b A S) := by
  have e1 : ∀ S, ∑ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
      K (insert b Y) * quotFn ζ Y (A \ Y) S = ratioFn ζ b A S - 1 := fun S ↦ by
    rw [h.ratioFn_eq hb S]
    ring
  have e2 : ∀ S, ∑ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
      -(Km (insert b Y)) * quotFn ζm Y (A \ Y) S = 1 - ratioFn ζm b A S := fun S ↦ by
    have e3 : ∑ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
        -(Km (insert b Y)) * quotFn ζm Y (A \ Y) S =
        -∑ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
          Km (insert b Y) * quotFn ζm Y (A \ Y) S := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun Y _ ↦ by ring
    rw [e3, hm.ratioFn_eq hb S]
    ring
  refine Dom.congr (Dom.sum hl (A.powerset.filter (fun Y ↦ Y.Nonempty))
    (G := fun Y S ↦ K (insert b Y) * quotFn ζ Y (A \ Y) S)
    (F := fun Y S ↦ -(Km (insert b Y)) * quotFn ζm Y (A \ Y) S) (fun Y hY ↦ ?_)) e1 e2
  show Dom lam (fun S ↦ K (insert b Y) * quotFn ζ Y (A \ Y) S)
    (fun S ↦ -(Km (insert b Y)) * quotFn ζm Y (A \ Y) S)
  have hbY : b ∉ Y := fun hh ↦
    hb (Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1 hh)
  have hc : |K (insert b Y)| * lam ^ Y.card ≤ -(Km (insert b Y)) := by
    have h3 := hK (insert b Y)
    rwa [Finset.card_insert_of_notMem hbY, Nat.add_sub_cancel] at h3
  exact Dom.smul_of_le hl (pow_pos (zero_lt_one.trans_le hl) _) (hq Y hY) hc

/-- From the domination of the sum over the clusters through `b`: the quotient at `b` and the
    logarithm of the ratio at `b`. -/
theorem dom_single_of_dom_ratio (hl : 1 ≤ lam) (hm : PinnedRec ζm Km am) {b : V}
    {A : Finset V} (hb : b ∉ A)
    (hv : Dom lam (fun S ↦ ratioFn ζ b A S - 1) (fun S ↦ 1 - ratioFn ζm b A S)) :
    Dom lam (quotFn ζ {b} A) (fun S ↦ lam * quotFn ζm {b} A S) ∧
      Dom lam (fun S ↦ ind {b} S * Real.log (ratioFn ζ b A S))
        (fun S ↦ lam * (ind {b} S * -Real.log (ratioFn ζm b A S))) := by
  have hu : ∀ S, 1 - ratioFn ζm b A S < 1 := fun S ↦ by
    have hbU : b ∉ S ∩ A := fun hh ↦ hb (Finset.mem_inter.mp hh).2
    have h1 : Real.exp (-am) ≤ ratioFn ζm b A S := (hm.ratio_bounds hbU).1
    have h2 := Real.exp_pos (-am)
    linarith
  have hinv : Dom lam (fun S ↦ (ratioFn ζ b A S)⁻¹) (fun S ↦ (ratioFn ζm b A S)⁻¹) :=
    (Dom.inv_one_add hl hv hu).congr
      (fun S ↦ by rw [show (1 : ℝ) + (ratioFn ζ b A S - 1) = ratioFn ζ b A S by ring])
      (fun S ↦ by rw [show (1 : ℝ) - (1 - ratioFn ζm b A S) = ratioFn ζm b A S by ring])
  have hlog : Dom lam (fun S ↦ Real.log (ratioFn ζ b A S))
      (fun S ↦ -Real.log (ratioFn ζm b A S)) :=
    (Dom.log_one_add hl hv hu).congr
      (fun S ↦ by rw [show (1 : ℝ) + (ratioFn ζ b A S - 1) = ratioFn ζ b A S by ring])
      (fun S ↦ by rw [show (1 : ℝ) - (1 - ratioFn ζm b A S) = ratioFn ζm b A S by ring])
  have hind : Dom lam (ind ({b} : Finset V))
      (fun S ↦ lam ^ ({b} : Finset V).card * ind {b} S) := dom_ind {b}
  constructor
  · refine (Dom.mul hl hind hinv).congr (fun S ↦ (quotFn_singleton ζ b A S).symm) (fun S ↦ ?_)
    show lam ^ ({b} : Finset V).card * ind {b} S * (ratioFn ζm b A S)⁻¹ =
      lam * quotFn ζm {b} A S
    rw [quotFn_singleton, Finset.card_singleton, pow_one, mul_assoc]
  · refine (Dom.mul hl hind hlog).congr (fun S ↦ rfl) (fun S ↦ ?_)
    show lam ^ ({b} : Finset V).card * ind {b} S * -Real.log (ratioFn ζm b A S) =
      lam * (ind {b} S * -Real.log (ratioFn ζm b A S))
    rw [Finset.card_singleton, pow_one, mul_assoc]

/-- The quotients of the sets of blocks from the quotients of the single blocks over the
    environments of fewer than `n` blocks. -/
theorem dom_quotFn_of_single (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    {n : ℕ}
    (hP : ∀ (b : V) (A : Finset V), b ∉ A → A.card < n →
      Dom lam (quotFn ζ {b} A) (fun S ↦ lam * quotFn ζm {b} A S)) :
    ∀ (Y A : Finset V), Disjoint Y A → A.card + Y.card ≤ n →
      Dom lam (quotFn ζ Y A) (fun S ↦ lam ^ Y.card * quotFn ζm Y A S) := by
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro A _ _
    refine (dom_const (lam := lam) (V := V) 1 (le_of_eq abs_one)).congr
      (fun S ↦ (quotFn_empty h.pos A S).symm) (fun S ↦ ?_)
    rw [quotFn_empty hm.pos, Finset.card_empty, pow_zero, mul_one]
  | insert y Y hy ih =>
    intro A hdisj hcard
    obtain ⟨hyA, hYA⟩ := Finset.disjoint_insert_left.mp hdisj
    rw [Finset.card_insert_of_notMem hy] at hcard
    have h1 := hP y A hyA (by omega)
    have hdisj' : Disjoint Y (insert y A) := Finset.disjoint_insert_right.mpr ⟨hy, hYA⟩
    have h2 := ih (insert y A) hdisj' (by rw [Finset.card_insert_of_notMem hyA]; omega)
    refine (Dom.mul hl h1 h2).congr (fun S ↦ (quotFn_insert h.pos y Y A S).symm) (fun S ↦ ?_)
    show lam * quotFn ζm {y} A S * (lam ^ Y.card * quotFn ζm Y (insert y A) S) =
      lam ^ (insert y Y).card * quotFn ζm (insert y Y) A S
    rw [quotFn_insert hm.pos y Y A S, Finset.card_insert_of_notMem hy, pow_succ]
    ring

/-- **The quotient at one block is dominated**, over every environment. -/
theorem dom_single (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    (hK : ∀ X : Finset V, |K X| * lam ^ (X.card - 1) ≤ -(Km X)) :
    ∀ (n : ℕ) (b : V) (A : Finset V), b ∉ A → A.card < n →
      Dom lam (quotFn ζ {b} A) (fun S ↦ lam * quotFn ζm {b} A S) := by
  intro n
  induction n with
  | zero =>
    intro b A _ hA
    exact absurd hA (Nat.not_lt_zero _)
  | succ n ih =>
    intro b A hb hA
    have hq : ∀ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
        Dom lam (quotFn ζ Y (A \ Y)) (fun S ↦ lam ^ Y.card * quotFn ζm Y (A \ Y) S) := by
      intro Y hY
      have hYA := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
      refine dom_quotFn_of_single hl h hm ih Y (A \ Y) Finset.disjoint_sdiff ?_
      rw [Finset.card_sdiff_add_card_eq_card hYA]
      omega
    exact (dom_single_of_dom_ratio hl hm hb (dom_ratio_sub_one hl h hm hK hb hq)).1

/-- **The logarithm of the ratio at one block is dominated**, over every environment. -/
theorem dom_log_ratio (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    (hK : ∀ X : Finset V, |K X| * lam ^ (X.card - 1) ≤ -(Km X)) {b : V} {A : Finset V}
    (hb : b ∉ A) :
    Dom lam (fun S ↦ ind {b} S * Real.log (ratioFn ζ b A S))
      (fun S ↦ lam * (ind {b} S * -Real.log (ratioFn ζm b A S))) := by
  have hq : ∀ Y ∈ A.powerset.filter (fun Y ↦ Y.Nonempty),
      Dom lam (quotFn ζ Y (A \ Y)) (fun S ↦ lam ^ Y.card * quotFn ζm Y (A \ Y) S) := by
    intro Y hY
    have hYA := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
    refine dom_quotFn_of_single hl h hm (dom_single hl h hm hK A.card) Y (A \ Y)
      Finset.disjoint_sdiff ?_
    rw [Finset.card_sdiff_add_card_eq_card hYA]
  exact (dom_single_of_dom_ratio hl hm hb (dom_ratio_sub_one hl h hm hK hb hq)).2

/-! ## Section 4. The connected coefficients -/

/-- The connected coefficient at `X`: the coefficient at `X` of the logarithm of `ζ`. -/
def conn (ζ : Finset V → ℝ) (X : Finset V) : ℝ := mob (fun S ↦ Real.log (ζ S)) X

omit [Fintype V] in
/-- **The logarithm is the sum of the connected coefficients over the subsets.** -/
theorem sum_conn_powerset (ζ : Finset V → ℝ) (S : Finset V) :
    ∑ X ∈ S.powerset, conn ζ X = Real.log (ζ S) :=
  sum_mob_powerset (fun S ↦ Real.log (ζ S)) S

omit [Fintype V] in
/-- The sum of the connected coefficients over the subsets of `S` that hold `b`. -/
theorem sum_conn_filter_mem (ζ : Finset V → ℝ) (S : Finset V) (b : V) :
    ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), conn ζ X =
      Real.log (ζ S) - Real.log (ζ (S.erase b)) := by
  have h1 := sum_conn_powerset ζ S
  have h2 := sum_conn_powerset ζ (S.erase b)
  have hsplit := Finset.sum_filter_add_sum_filter_not S.powerset (fun X ↦ b ∈ X) (conn ζ)
  have hfil : S.powerset.filter (fun X ↦ ¬ b ∈ X) = (S.erase b).powerset := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hX, hbX⟩ x hx
      exact Finset.mem_erase.mpr ⟨fun hh ↦ hbX (hh ▸ hx), hX hx⟩
    · intro hX
      exact ⟨hX.trans (Finset.erase_subset b S),
        fun hbX ↦ (Finset.mem_erase.mp (hX hbX)).1 rfl⟩
  rw [hfil, h2] at hsplit
  linarith

omit [Fintype V] in
/-- **The connected coefficients are carried by an injective map of the blocks.** If
    `ζ' (Y.image f) = ζ Y` for every subset `Y` of `X`, the connected coefficient of `ζ'` at
    `X.image f` is that of `ζ` at `X`. -/
theorem conn_image {V' : Type*} [DecidableEq V'] {f : V → V'} (hf : Function.Injective f)
    (ζ : Finset V → ℝ) (ζ' : Finset V' → ℝ) {X : Finset V}
    (h : ∀ Y, Y ⊆ X → ζ' (Y.image f) = ζ Y) : conn ζ' (X.image f) = conn ζ X := by
  unfold conn
  exact mob_image hf (fun S ↦ Real.log (ζ S)) (fun S ↦ Real.log (ζ' S))
    (fun Y hY ↦ congrArg Real.log (h Y hY))

omit [Fintype V] in
/-- **No connected coefficient at a set over whose two parts the function is a product.** If
    `X` is the union of two nonempty disjoint sets `X₁`, `X₂`, and `ζ` is positive with
    `ζ Y = ζ (Y ∩ X₁) ζ (Y ∩ X₂)` on the subsets of `X`, then `conn ζ X = 0`. -/
theorem conn_eq_zero_of_mul_split (ζ : Finset V → ℝ) {X X₁ X₂ : Finset V}
    (hX : X = X₁ ∪ X₂) (hdisj : Disjoint X₁ X₂) (h1 : X₁.Nonempty) (h2 : X₂.Nonempty)
    (hpos : ∀ Y, Y ⊆ X → 0 < ζ Y)
    (hmul : ∀ Y, Y ⊆ X → ζ Y = ζ (Y ∩ X₁) * ζ (Y ∩ X₂)) : conn ζ X = 0 := by
  unfold conn
  refine mob_eq_zero_of_additive_split (fun S ↦ Real.log (ζ S)) hX hdisj h1 h2 fun Y hY ↦ ?_
  show Real.log (ζ Y) = Real.log (ζ (Y ∩ X₁)) + Real.log (ζ (Y ∩ X₂))
  have hY1 : Y ∩ X₁ ⊆ X := Finset.inter_subset_left.trans hY
  have hY2 : Y ∩ X₂ ⊆ X := Finset.inter_subset_left.trans hY
  rw [hmul Y hY, Real.log_mul (hpos _ hY1).ne' (hpos _ hY2).ne']

theorem ind_mul_log_ratioFn_univ_erase (hpos : ∀ T, 0 < ζ T) (b : V) (S : Finset V) :
    ind {b} S * Real.log (ratioFn ζ b (Finset.univ.erase b) S) =
      Real.log (ζ S) - Real.log (ζ (S ∩ Finset.univ.erase b)) := by
  have e : S ∩ Finset.univ.erase b = S.erase b := by
    rw [Finset.inter_erase, Finset.inter_univ]
  unfold ind ratioFn
  rw [e]
  by_cases hb : b ∈ S
  · rw [ite_eq_left (Finset.singleton_subset_iff.mpr hb), one_mul, Finset.insert_erase hb,
      Real.log_div (hpos _).ne' (hpos _).ne']
  · rw [ite_eq_right (fun hh ↦ hb (Finset.singleton_subset_iff.mp hh)), zero_mul,
      Finset.erase_eq_of_notMem hb, sub_self]

theorem mob_log_sub_log_erase (ζ : Finset V → ℝ) (b : V) (X : Finset V) :
    mob (fun S ↦ Real.log (ζ S) - Real.log (ζ (S ∩ Finset.univ.erase b))) X =
      if b ∈ X then conn ζ X else 0 := by
  rw [mob_sub (fun S ↦ Real.log (ζ S)) (fun S ↦ Real.log (ζ (S ∩ Finset.univ.erase b))),
    mob_restrict (fun S ↦ Real.log (ζ S)) (Finset.univ.erase b) X]
  unfold conn
  by_cases hb : b ∈ X
  · have hn : ¬ X ⊆ Finset.univ.erase b := fun hh ↦ (Finset.mem_erase.mp (hh hb)).1 rfl
    rw [ite_eq_right hn, ite_eq_left hb, sub_zero]
  · have hs : X ⊆ Finset.univ.erase b := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hh ↦ hb (hh ▸ hx), Finset.mem_univ x⟩
    rw [ite_eq_left hs, ite_eq_right hb, sub_self]

/-- **THE CONNECTED COEFFICIENTS ARE BOUNDED BY THOSE OF THE PAIR WITH THE OPPOSITE SIGN.** For
    `lam ≥ 1`, two pairs with the recursion and `|K X| lam ^ (|X| - 1) ≤ -Km X`, and every
    nonempty `X`: `|conn ζ X| lam ^ |X| ≤ lam (-conn ζm X)`. -/
theorem abs_conn_mul_pow_le (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    (hK : ∀ X : Finset V, |K X| * lam ^ (X.card - 1) ≤ -(Km X)) {X : Finset V} {b : V}
    (hb : b ∈ X) : |conn ζ X| * lam ^ X.card ≤ lam * -(conn ζm X) := by
  have hne : b ∉ Finset.univ.erase b := Finset.notMem_erase b _
  have hD := dom_log_ratio hl h hm hK hne X
  have e1 : (fun S ↦ ind {b} S * Real.log (ratioFn ζ b (Finset.univ.erase b) S)) =
      fun S ↦ Real.log (ζ S) - Real.log (ζ (S ∩ Finset.univ.erase b)) :=
    funext fun S ↦ ind_mul_log_ratioFn_univ_erase h.pos b S
  have e2 : (fun S ↦ lam * (ind {b} S * -Real.log (ratioFn ζm b (Finset.univ.erase b) S))) =
      fun S ↦ lam * -(Real.log (ζm S) - Real.log (ζm (S ∩ Finset.univ.erase b))) :=
    funext fun S ↦ by
      rw [← ind_mul_log_ratioFn_univ_erase hm.pos b S]
      ring
  rw [e1, e2, mob_log_sub_log_erase, ite_eq_left hb, mob_smul, mob_neg, mob_log_sub_log_erase,
    ite_eq_left hb] at hD
  exact hD

/-- The connected coefficients of the pair with the opposite sign are of one sign. -/
theorem neg_conn_nonneg (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    (hK : ∀ X : Finset V, |K X| * lam ^ (X.card - 1) ≤ -(Km X)) {X : Finset V}
    (hX : X.Nonempty) : 0 ≤ -(conn ζm X) := by
  obtain ⟨b, hb⟩ := hX
  have h1 := abs_conn_mul_pow_le hl h hm hK hb
  have h2 : 0 ≤ |conn ζ X| * lam ^ X.card :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hl) _)
  have h3 : 0 ≤ lam * -(conn ζm X) := h2.trans h1
  by_contra hneg
  have h4 := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hl) (not_le.mp hneg)
  linarith

/-- **THE SUM OF THE CONNECTED COEFFICIENTS THROUGH ONE BLOCK.** For `lam ≥ 1`, two pairs with
    the recursion and `|K X| lam ^ (|X| - 1) ≤ -Km X`, a set `S` and a block `b` of `S`:
    `∑ X ⊆ S, b ∈ X, |conn ζ X| lam ^ |X| ≤ lam am`. -/
theorem sum_abs_conn_le (hl : 1 ≤ lam) (h : PinnedRec ζ K a) (hm : PinnedRec ζm Km am)
    (hK : ∀ X : Finset V, |K X| * lam ^ (X.card - 1) ≤ -(Km X)) {S : Finset V} {b : V}
    (hb : b ∈ S) :
    ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), |conn ζ X| * lam ^ X.card ≤ lam * am := by
  have h1 : ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), |conn ζ X| * lam ^ X.card ≤
      ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), lam * -(conn ζm X) :=
    Finset.sum_le_sum fun X hX ↦
      abs_conn_mul_pow_le hl h hm hK (Finset.mem_filter.mp hX).2
  have h2 : ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), lam * -(conn ζm X) =
      lam * (Real.log (ζm (S.erase b)) - Real.log (ζm S)) := by
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, sum_conn_filter_mem ζm S b]
    ring
  have h3 : Real.log (ζm (S.erase b)) - Real.log (ζm S) ≤ am := by
    have h4 := hm.lower hb
    have hpos := hm.pos (S.erase b)
    have h5 : Real.log (Real.exp (-am) * ζm (S.erase b)) ≤ Real.log (ζm S) :=
      Real.log_le_log (mul_pos (Real.exp_pos _) hpos) h4
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h5
    linarith
  calc ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), |conn ζ X| * lam ^ X.card
      ≤ lam * (Real.log (ζm (S.erase b)) - Real.log (ζm S)) := h1.trans (le_of_eq h2)
    _ ≤ lam * am := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hl)

end

end Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
