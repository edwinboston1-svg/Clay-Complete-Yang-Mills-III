/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers

/-!
# A free tuple of entropy groups occurs if and only if each rank is at most the sum of the others

WHAT IT BINDS. The objects of the root
`EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers`: a subgroup `S` of a
finite product `∀ i, P i` of abelian groups, `loc S i` and `entropyGroup S i`. That root holds
the law: the entropy group of a party is isomorphic to a subgroup of the product of the entropy
groups of the others. Here the converse is held on the free tuples: for a group `G` and numbers
`d i`, the tuple of the groups of the functions `Fin (d i) → G`.

WHAT IT PROVES.
* `entropyGroup_eq_top`, `card_entropyGroup_of_onto_of_loc_eq_bot`,
  `nonempty_addEquiv_entropyGroup`: if every element of `P i` is the coordinate of an element of
  `S` and no element of `S` other than zero lives at the party `i` alone, the entropy group of
  `i` is the whole quotient, it has the order of `P i`, and it is isomorphic to `P i`.
* `restr`, `restrGroup`: for sets `A i` of a set `M`, the group of the tuples of the
  restrictions to the sets `A i` of the functions `M → G`.
* `exists_mem_restrGroup_apply_eq`, `loc_restrGroup_eq_bot`: every function on `A i` is the
  coordinate of an element of `restrGroup G A`; if every point of `A i` lies in some `A j`,
  `j ≠ i`, no element other than zero lives at `i` alone.
* `card_entropyGroup_restrGroup`, `nonempty_addEquiv_entropyGroup_restrGroup`: under that
  covering the entropy group of `i` has the order `(Nat.card G) ^ (A i).card` and is isomorphic
  to the group of the functions `A i → G`.
* `exists_cover`: in a finite set `T`, for sizes `d j ≤ T.card` and a part `C` of `T` with at
  most `∑ d j` elements, there are sets `B j` of `T` of the sizes `d j` whose union holds `C`.
* `exists_sets_of_polygon`: if every `d i` is at most the sum of the others there are sets
  `A i` of the sizes `d i` such that every point of every `A i` lies in another one.
* `exists_subgroup_entropyGroup_free`: SUFFICIENCY. If every `d i` is at most the sum of the
  others there is a subgroup whose entropy group at every party `i` is isomorphic to
  `Fin (d i) → G` and has the order `(Nat.card G) ^ d i`. No hypothesis is asked of `G`.
* `le_sum_of_card_entropyGroup_eq_pow`: NECESSITY. If the entropy groups of a subgroup of a
  finite product of finite abelian groups have the orders `q ^ d i`, `q > 1`, every `d i` is at
  most the sum of the others.
* `free_tuple_occurs_iff`: THE LAW ON THE FREE TUPLES. For `1 < Nat.card G`: the orders
  `(Nat.card G) ^ d i` are the orders of the entropy groups of a subgroup of a finite product of
  finite abelian groups if and only if every `d i` is at most the sum of the others.
* `ghz_orders`, `no_subgroup_of_orders_four_two_one`: the two sides on three parties: the orders
  2, 2, 2 occur; the orders 4, 2, 1 do not.

THE PROOF. Sufficiency: with `i₀` an index of the greatest `d` and `M = Fin (d i₀)`, take
`A i₀` the whole of `M` and, by `exists_cover`, sets `A j`, `j ≠ i₀`, of the sizes `d j` whose
union is `M` (their sizes add up to at least `d i₀`). Every point of `A i₀` lies in some `A j`
and every `A j` lies in `A i₀`. In the group of the restrictions an element that lives at `i`
alone is a function on `A i` that is the restriction of a function vanishing on every other
`A j`, hence zero. Necessity: the order of the entropy group of a party is at most the product of
the orders of the others (the root named above), and `q ^ a ≤ q ^ b` gives `a ≤ b` for `q > 1`.

THE FIELD IT WORKS TOWARDS. It is no step of the chain of the lattice gauge theory. With the law
of the root named above it settles which tuples of orders `q ^ d i` occur. The reading: at a
prime local dimension `p` the groups of the parties are powers of `ℤ/p`, every entropy group is
one too, and the entropies of the parties of a subgroup state, in units of `log p`, are the
tuples of natural numbers in which each is at most the sum of the others; that the orders are
then powers of `p` stands in this sentence and not among the statements.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

universe u

namespace Aperanton.FreeTupleOfEntropyGroupsOccursIffEachRankIsAtMostTheSumOfTheOthers

open Function
open Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers

/-! ## A party whose whole group is read and where nothing lives alone -/

section General

variable {ι : Type*} [DecidableEq ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)]

/-- If every element of `P i` is the coordinate of an element of `S`, the entropy group of the
party `i` is the whole quotient. -/
theorem entropyGroup_eq_top (S : AddSubgroup (∀ i, P i)) (i : ι)
    (h : ∀ y : P i, ∃ s ∈ S, s i = y) : entropyGroup S i = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨s, hs, rfl⟩ := h y
  exact AddMonoidHom.mem_range.mpr ⟨⟨s, hs⟩, rfl⟩

/-- If moreover no element of `S` other than zero lives at the party `i` alone, the entropy
group of `i` has the order of `P i`. -/
theorem card_entropyGroup_of_onto_of_loc_eq_bot (S : AddSubgroup (∀ i, P i)) (i : ι)
    (h : ∀ y : P i, ∃ s ∈ S, s i = y) (hloc : loc S i = ⊥) :
    Nat.card (entropyGroup S i) = Nat.card (P i) := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (loc S i)
  have h2 : Nat.card (loc S i) = 1 := by
    rw [hloc]
    exact AddSubgroup.card_bot
  rw [entropyGroup_eq_top S i h, AddSubgroup.card_top, h1, h2, mul_one]

/-- Under the same two hypotheses the entropy group of `i` is isomorphic to `P i`. -/
theorem nonempty_addEquiv_entropyGroup (S : AddSubgroup (∀ i, P i)) (i : ι)
    (h : ∀ y : P i, ∃ s ∈ S, s i = y) (hloc : loc S i = ⊥) :
    Nonempty (P i ≃+ entropyGroup S i) := by
  have htop := entropyGroup_eq_top S i h
  let φ : P i →+ entropyGroup S i :=
    (QuotientAddGroup.mk' (loc S i)).codRestrict (entropyGroup S i) fun y => by
      rw [htop]
      exact AddSubgroup.mem_top _
  have hinj : Injective φ := by
    intro a b hab
    have h1 : QuotientAddGroup.mk' (loc S i) a = QuotientAddGroup.mk' (loc S i) b :=
      congrArg Subtype.val hab
    have h3 : QuotientAddGroup.mk' (loc S i) (a - b) = 0 := by rw [map_sub, h1, sub_self]
    have h2 : a - b ∈ loc S i := (QuotientAddGroup.eq_zero_iff _).mp h3
    rw [hloc, AddSubgroup.mem_bot] at h2
    exact sub_eq_zero.mp h2
  have hsurj : Surjective φ := by
    intro q
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (q : P i ⧸ loc S i)
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨AddEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

end General

/-! ## The group of the restrictions -/

section Restriction

variable {ι : Type*} {M : Type*} (G : Type*) [AddCommGroup G] (A : ι → Finset M)

/-- The restrictions of a function `M → G` to the sets `A i`. -/
def restr : (M → G) →+ ∀ i, (A i → G) where
  toFun x _ t := x t.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restr_apply (x : M → G) (i : ι) (t : A i) : restr G A x i t = x t.1 :=
  rfl

/-- The group of the tuples of the restrictions to the sets `A i` of the functions `M → G`. -/
def restrGroup : AddSubgroup (∀ i, (A i → G)) :=
  (restr G A).range

/-- Every function on `A i` is the coordinate at `i` of an element of the group. -/
theorem exists_mem_restrGroup_apply_eq (i : ι) (y : A i → G) :
    ∃ s ∈ restrGroup G A, s i = y := by
  refine ⟨restr G A (Function.extend Subtype.val y 0), AddMonoidHom.mem_range.mpr ⟨_, rfl⟩, ?_⟩
  funext t
  rw [restr_apply]
  exact Subtype.val_injective.extend_apply y 0 t

/-- If every point of `A i` lies in another set, no element of the group other than zero lives
at the party `i` alone. -/
theorem loc_restrGroup_eq_bot [DecidableEq ι] (i : ι)
    (hcov : ∀ x ∈ A i, ∃ j, j ≠ i ∧ x ∈ A j) : loc (restrGroup G A) i = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [AddSubgroup.mem_bot]
  obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.mp ((mem_loc (restrGroup G A) i y).mp hy)
  funext t
  obtain ⟨j, hji, hj⟩ := hcov t.1 t.2
  have h1 : restr G A x i t = y t := by rw [hx, Pi.single_eq_same]
  have h2 : restr G A x j ⟨t.1, hj⟩ = 0 := by
    rw [hx, Pi.single_eq_of_ne hji, Pi.zero_apply]
  rw [restr_apply] at h1 h2
  exact h1.symm.trans h2

/-- Under the covering the entropy group of the party `i` has the order
`(Nat.card G) ^ (A i).card`. -/
theorem card_entropyGroup_restrGroup [DecidableEq ι] (i : ι)
    (hcov : ∀ x ∈ A i, ∃ j, j ≠ i ∧ x ∈ A j) :
    Nat.card (entropyGroup (restrGroup G A) i) = Nat.card G ^ (A i).card := by
  rw [card_entropyGroup_of_onto_of_loc_eq_bot (restrGroup G A) i
      (exists_mem_restrGroup_apply_eq G A i) (loc_restrGroup_eq_bot G A i hcov),
    Nat.card_fun, Nat.card_eq_finsetCard]

/-- Under the covering the entropy group of the party `i` is isomorphic to the group of the
functions on `A i`. -/
theorem nonempty_addEquiv_entropyGroup_restrGroup [DecidableEq ι] (i : ι)
    (hcov : ∀ x ∈ A i, ∃ j, j ≠ i ∧ x ∈ A j) :
    Nonempty ((A i → G) ≃+ entropyGroup (restrGroup G A) i) :=
  nonempty_addEquiv_entropyGroup (restrGroup G A) i (exists_mem_restrGroup_apply_eq G A i)
    (loc_restrGroup_eq_bot G A i hcov)

end Restriction

/-! ## Sets of given sizes that cover -/

/-- In a finite set `T`, for sizes `d j ≤ T.card`, `j ∈ J`, and a part `C` of `T` with at most
`∑ j ∈ J, d j` elements, there are sets `B j` of `T` of the sizes `d j` whose union holds `C`. -/
theorem exists_cover {κ : Type*} {U : Type*} [DecidableEq U] (T : Finset U) (d : κ → ℕ)
    (J : Finset κ) :
    (∀ j ∈ J, d j ≤ T.card) → ∀ C : Finset U, C ⊆ T → C.card ≤ ∑ j ∈ J, d j →
      ∃ B : κ → Finset U, (∀ j ∈ J, B j ⊆ T ∧ (B j).card = d j) ∧ C ⊆ J.biUnion B := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro _ C _ hC
    rw [Finset.sum_empty, Nat.le_zero, Finset.card_eq_zero] at hC
    exact ⟨fun _ => ∅, fun j hj => absurd hj (Finset.notMem_empty j), by
      rw [hC]
      exact Finset.empty_subset _⟩
  | insert a J ha ih =>
    intro hd C hCT hC
    rw [Finset.sum_insert ha] at hC
    obtain ⟨C₁, hC₁C, hC₁⟩ := Finset.exists_subset_card_eq (min_le_right (d a) C.card)
    obtain ⟨Ba, hC₁Ba, hBaT, hBa⟩ := Finset.exists_subsuperset_card_eq (hC₁C.trans hCT)
      (hC₁.trans_le (min_le_left (d a) C.card)) (hd a (Finset.mem_insert_self a J))
    have hrest : (C \ C₁).card ≤ ∑ j ∈ J, d j := by
      rw [Finset.card_sdiff_of_subset hC₁C, hC₁]
      omega
    obtain ⟨B, hB, hcov⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj)) (C \ C₁)
      (Finset.sdiff_subset.trans hCT) hrest
    refine ⟨Function.update B a Ba, fun j hj => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjJ
      · rw [Function.update_self]
        exact ⟨hBaT, hBa⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjJ ha)]
        exact hB j hjJ
    · rw [Finset.mem_biUnion]
      by_cases hx1 : x ∈ C₁
      · exact ⟨a, Finset.mem_insert_self a J, by
          rw [Function.update_self]
          exact hC₁Ba hx1⟩
      · obtain ⟨j, hjJ, hxj⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_sdiff.mpr ⟨hx, hx1⟩))
        exact ⟨j, Finset.mem_insert_of_mem hjJ, by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hjJ ha)]
          exact hxj⟩

/-- If every `d i` is at most the sum of the others, there are sets `A i` of the sizes `d i` in
`Fin m` such that every point of every `A i` lies in another one. -/
theorem exists_sets_of_polygon {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (hd : ∀ i, d i ≤ ∑ j ∈ Finset.univ.erase i, d j) :
    ∃ (m : ℕ) (A : ι → Finset (Fin m)), (∀ i, (A i).card = d i) ∧
      ∀ i, ∀ x ∈ A i, ∃ j, j ≠ i ∧ x ∈ A j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun _ => ∅, fun i => (hι.false i).elim, fun i => (hι.false i).elim⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hcard : (Finset.univ : Finset (Fin (d i₀))).card = d i₀ := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hle : ∀ j ∈ Finset.univ.erase i₀, d j ≤ (Finset.univ : Finset (Fin (d i₀))).card := by
    intro j _
    rw [hcard]
    exact hmax j (Finset.mem_univ j)
  have htot : (Finset.univ : Finset (Fin (d i₀))).card ≤ ∑ j ∈ Finset.univ.erase i₀, d j := by
    rw [hcard]
    exact hd i₀
  obtain ⟨B, hB, hcov⟩ := exists_cover (Finset.univ : Finset (Fin (d i₀))) d
    (Finset.univ.erase i₀) hle Finset.univ (Finset.Subset.refl _) htot
  refine ⟨d i₀, Function.update B i₀ Finset.univ, fun i => ?_, fun i x _ => ?_⟩
  · by_cases h : i = i₀
    · rw [h, Function.update_self, hcard]
    · rw [Function.update_of_ne h]
      exact (hB i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)).2
  · by_cases h : i = i₀
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_univ x))
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      refine ⟨j, ?_, ?_⟩
      · rw [h]
        exact hji
      · rw [Function.update_of_ne hji]
        exact hxj
    · refine ⟨i₀, fun h' => h h'.symm, ?_⟩
      rw [Function.update_self]
      exact Finset.mem_univ x

/-! ## The free tuples -/

/-- **Sufficiency.** If every `d i` is at most the sum of the others, there is a subgroup of a
product of powers of `G` whose entropy group at every party `i` is isomorphic to
`Fin (d i) → G` and has the order `(Nat.card G) ^ d i`. -/
theorem exists_subgroup_entropyGroup_free (G : Type*) [AddCommGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → ℕ) (hd : ∀ i, d i ≤ ∑ j ∈ Finset.univ.erase i, d j) :
    ∃ (m : ℕ) (A : ι → Finset (Fin m)),
      ∀ i, Nonempty ((Fin (d i) → G) ≃+ entropyGroup (restrGroup G A) i) ∧
        Nat.card (entropyGroup (restrGroup G A) i) = Nat.card G ^ d i := by
  obtain ⟨m, A, hA, hcov⟩ := exists_sets_of_polygon d hd
  refine ⟨m, A, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨e⟩ := nonempty_addEquiv_entropyGroup_restrGroup G A i (hcov i)
    exact ⟨(AddEquiv.arrowCongr (Finset.equivFinOfCardEq (hA i)) (AddEquiv.refl G)).symm.trans e⟩
  · rw [card_entropyGroup_restrGroup G A i (hcov i), hA i]

/-- **Necessity.** If the entropy groups of a subgroup of a finite product of finite abelian
groups have the orders `q ^ d i` with `q > 1`, every `d i` is at most the sum of the others. -/
theorem le_sum_of_card_entropyGroup_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i))
    {q : ℕ} (hq : 1 < q) (d : ι → ℕ) (h : ∀ i, Nat.card (entropyGroup S i) = q ^ d i) (i : ι) :
    d i ≤ ∑ j ∈ Finset.univ.erase i, d j := by
  have h1 := card_entropyGroup_le S i
  have h2 : ∏ j : {j : ι // j ≠ i}, Nat.card (entropyGroup S j.1) =
      q ^ ∑ j ∈ Finset.univ.erase i, d j :=
    calc ∏ j : {j : ι // j ≠ i}, Nat.card (entropyGroup S j.1)
        = ∏ j ∈ Finset.univ.erase i, Nat.card (entropyGroup S j) :=
          (Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (fun x => by simp)
            fun j => Nat.card (entropyGroup S j)).symm
      _ = ∏ j ∈ Finset.univ.erase i, q ^ d j := Finset.prod_congr rfl fun j _ => h j
      _ = q ^ ∑ j ∈ Finset.univ.erase i, d j := Finset.prod_pow_eq_pow_sum _ _ _
  rw [h i, h2] at h1
  exact (Nat.pow_le_pow_iff_right hq).mp h1

/-- **The law on the free tuples.** For a group `G` with `1 < Nat.card G`, the orders
`(Nat.card G) ^ d i` are the orders of the entropy groups of a subgroup of a finite product of
finite abelian groups if and only if every `d i` is at most the sum of the others. -/
theorem free_tuple_occurs_iff (G : Type u) [AddCommGroup G] (hG : 1 < Nat.card G) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    (∃ (P : ι → Type u) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Finite (P i))
        (S : AddSubgroup (∀ i, P i)), ∀ i, Nat.card (entropyGroup S i) = Nat.card G ^ d i) ↔
      ∀ i, d i ≤ ∑ j ∈ Finset.univ.erase i, d j := by
  constructor
  · rintro ⟨P, _, _, S, h⟩ i
    exact le_sum_of_card_entropyGroup_eq_pow S hG d h i
  · intro hd
    have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨m, A, hA⟩ := exists_subgroup_entropyGroup_free G d hd
    exact ⟨fun i => (A i → G), fun i => (inferInstance : AddCommGroup (A i → G)),
      fun i => (inferInstance : Finite (A i → G)), restrGroup G A, fun i => (hA i).2⟩

/-! ## The two sides on three parties -/

/-- **A known answer.** Over `ℤ/2` and three parties the orders 2, 2, 2 occur. -/
theorem ghz_orders : ∃ (m : ℕ) (A : Fin 3 → Finset (Fin m)),
    ∀ i, Nat.card (entropyGroup (restrGroup (ZMod 2) A) i) = 2 := by
  obtain ⟨m, A, hA⟩ := exists_subgroup_entropyGroup_free (ZMod 2) (fun _ : Fin 3 => 1)
    (fun i => by fin_cases i <;> decide)
  exact ⟨m, A, fun i => by simpa using (hA i).2⟩

/-- **The control.** No subgroup of a product of three finite abelian groups has entropy groups
of the orders 4, 2, 1. -/
theorem no_subgroup_of_orders_four_two_one {P : Fin 3 → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i)) :
    ¬ ∀ i, Nat.card (entropyGroup S i) = 2 ^ (![2, 1, 0] : Fin 3 → ℕ) i := by
  intro h
  have h0 := le_sum_of_card_entropyGroup_eq_pow S (by norm_num : 1 < 2) ![2, 1, 0] h 0
  revert h0
  decide

end Aperanton.FreeTupleOfEntropyGroupsOccursIffEachRankIsAtMostTheSumOfTheOthers
