/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups

/-!
# A tuple of towers of cyclic groups occurs if and only if the count holds at every level

WHAT IT BINDS. The towers of the root
`ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups`: for a base `q` and exponents
`a i x`, `x : Fin D`, the party `i` holds `∏ x, ℤ / q ^ (a i x)`. That root holds: if the
exponents of every party fall along the columns and, at every level `b ≥ 1`, the entries of a
party of exponent at least `b` are at most as many as those of the other parties (the count),
the towers are the entropy groups of a subgroup. The root
`EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers` holds the law: the
entropy group of a party is isomorphic to a subgroup of the product of the others.

WHAT IT PROVES.
* `layer q b G`: the elements of `G` killed by `q` among the multiples of `q ^ (b - 1)`;
  `card_layer_le` (an injective homomorphism does not lower its order), `card_layer_pi` (the
  layer of a product is the product of the layers).
* `layer_zmod_eq_bot`, `layer_zmod_eq_range`, `card_layer_zmod`, `card_layer_tower`: the layer
  of `ℤ / q ^ e` at the level `b ≥ 1` has the order `q` if `b ≤ e` and one otherwise; the layer
  of a tower has the order `q` to the number of its exponents that reach the level.
* `card_filter_others`, `level_count_of_injective`: THE COUNT FOLLOWS FROM AN EMBEDDING. For
  `q > 1`, if the tower of `i` has an injective homomorphism into the product of the towers of
  the other parties, the count holds for `i` at every level.
* `exists_injective_of_entropyGroup`, `level_count_of_entropyGroup`: if the towers are the
  entropy groups of a subgroup of a finite product of finite abelian groups, every tower has
  such a homomorphism, and the count holds.
* `tower_occurs_iff`: THE LAW ON THE TOWERS. For `q > 1` and exponents that fall along the
  columns: the towers are the entropy groups of a subgroup of their product if and only if the
  count holds at every level.
* `tower_occurs_iff_embeds`: THE EMBEDDING LAW AND ITS CONVERSE. Under the same hypotheses: the
  towers are the entropy groups of a subgroup of their product if and only if every tower has
  an injective homomorphism into the product of the others.

THE PROOF. An injective homomorphism carries the layer of its source into the layer of its
target. The layer of `ℤ / q ^ e` at a level `b ≤ e` is the image of `ℤ / q` under multiplication
by `q ^ (e - 1)`, and it is zero for `b > e`; so the order of the layer of a tower is `q` to the
number of the exponents at least `b`, and `q ^ m ≤ q ^ n` gives `m ≤ n` for `q > 1`.

THE FIELD IT WORKS TOWARDS. It is no step of the chain of the lattice gauge theory. With the two
roots named above it closes the question for the towers of one base: for `q` a prime these are,
up to isomorphism, all the tuples of finite abelian `q`-groups, the count at the level `b` is
the comparison of the numbers of the cyclic summands of order at least `q ^ b`, and a tuple
occurs exactly when each group is isomorphic to a subgroup of the product of the others. The
passage to all finite abelian groups (the structure theorem, and the primes one at a time) is
not among the statements of this module.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel

open Function
open Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers
open Aperanton.ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups

/-! ## The layer of a group at a level -/

section Layer

variable (q b : ℕ)

/-- The elements killed by `q` among the multiples of `q ^ (b - 1)`. -/
def layer (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {t | q • t = 0 ∧ ∃ s : G, q ^ (b - 1) • s = t}
  zero_mem' := ⟨smul_zero q, 0, smul_zero _⟩
  add_mem' := by
    rintro t t' ⟨h1, s, hs⟩ ⟨h1', s', hs'⟩
    exact ⟨by rw [smul_add, h1, h1', add_zero], s + s', by rw [smul_add, hs, hs']⟩
  neg_mem' := by
    rintro t ⟨h1, s, hs⟩
    exact ⟨by rw [smul_neg, h1, neg_zero], -s, by rw [smul_neg, hs]⟩

theorem mem_layer {G : Type*} [AddCommGroup G] {t : G} :
    t ∈ layer q b G ↔ q • t = 0 ∧ ∃ s : G, q ^ (b - 1) • s = t :=
  Iff.rfl

/-- An injective homomorphism does not lower the order of the layer. -/
theorem card_layer_le {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] [Finite G']
    (f : G →+ G') (hf : Injective f) : Nat.card (layer q b G) ≤ Nat.card (layer q b G') := by
  have hmem : ∀ t, t ∈ layer q b G → f t ∈ layer q b G' := by
    intro t ht
    obtain ⟨h1, s, hs⟩ := (mem_layer q b).mp ht
    exact (mem_layer q b).mpr ⟨by rw [← map_nsmul, h1, map_zero], f s, by rw [← map_nsmul, hs]⟩
  exact Nat.card_le_card_of_injective
    (fun t : layer q b G => (⟨f t.1, hmem t.1 t.2⟩ : layer q b G'))
    fun t t' h => Subtype.ext (hf (congrArg Subtype.val h))

/-- The layer of a product is the product of the layers. -/
theorem card_layer_pi {K : Type*} [Fintype K] (G : K → Type*) [∀ k, AddCommGroup (G k)] :
    Nat.card (layer q b (∀ k, G k)) = ∏ k, Nat.card (layer q b (G k)) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr
    { toFun := fun t k => ⟨t.1 k, (mem_layer q b).mpr
        ⟨congrFun ((mem_layer q b).mp t.2).1 k,
          Classical.choose ((mem_layer q b).mp t.2).2 k,
          congrFun (Classical.choose_spec ((mem_layer q b).mp t.2).2) k⟩⟩
      invFun := fun u => ⟨fun k => (u k).1, (mem_layer q b).mpr
        ⟨funext fun k => ((mem_layer q b).mp (u k).2).1,
          fun k => Classical.choose ((mem_layer q b).mp (u k).2).2,
          funext fun k => Classical.choose_spec ((mem_layer q b).mp (u k).2).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Layer

/-! ## The layer of a cyclic group and of a tower -/

section Cyclic

variable (q b : ℕ)

/-- Above the exponent the layer is trivial. -/
theorem layer_zmod_eq_bot {e : ℕ} (h : e < b) : layer q b (ZMod (q ^ e)) = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  obtain ⟨-, s, hs⟩ := (mem_layer q b).mp ht
  have h1 : ((q ^ (b - 1) : ℕ) : ZMod (q ^ e)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow q (by omega))
  rw [AddSubgroup.mem_bot, ← hs, nsmul_eq_mul, h1, zero_mul]

variable [NeZero q]

theorem mulEmb_eq_cast {e : ℕ} (h : 1 ≤ e) (u : ZMod (q ^ 1)) :
    mulEmb q 1 e h u = ((u.val * q ^ (e - 1) : ℕ) : ZMod (q ^ e)) := by
  rw [mulEmb_apply, Nat.cast_mul, Nat.cast_pow]

/-- Up to the exponent the layer is the image of `ℤ / q`. -/
theorem layer_zmod_eq_range (hb : 0 < b) {e : ℕ} (h : b ≤ e) :
    layer q b (ZMod (q ^ e)) = (mulEmb q 1 e (by omega)).range := by
  have he : q ^ e = q * q ^ (e - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine le_antisymm ?_ ?_
  · intro t ht
    obtain ⟨h1, -⟩ := (mem_layer q b).mp ht
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val t, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (NeZero.ne q))
      ((dvd_of_eq he.symm).trans h1)
    refine AddMonoidHom.mem_range.mpr ⟨(k : ZMod (q ^ 1)), ?_⟩
    rw [mulEmb_natCast, ← Nat.cast_pow, ← Nat.cast_mul, mul_comm, ← hk,
      ZMod.natCast_zmod_val]
  · rintro _ ⟨u, rfl⟩
    refine (mem_layer q b).mpr ⟨?_, ((u.val * q ^ (e - b) : ℕ) : ZMod (q ^ e)), ?_⟩
    · rw [mulEmb_eq_cast, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact (dvd_of_eq he).trans (Dvd.intro u.val (by ring))
    · have h6 : q ^ (e - 1) = q ^ (b - 1) * q ^ (e - b) := by
        rw [← pow_add]
        congr 1
        omega
      rw [mulEmb_eq_cast, nsmul_eq_mul, ← Nat.cast_mul, h6]
      congr 1
      ring

/-- The order of the layer of a cyclic group. -/
theorem card_layer_zmod (hb : 0 < b) (e : ℕ) :
    Nat.card (layer q b (ZMod (q ^ e))) = if b ≤ e then q else 1 := by
  split_ifs with h
  · rw [layer_zmod_eq_range q b hb h,
      ← Nat.card_congr (AddMonoidHom.ofInjective (mulEmb_injective q 1 e (by omega))).toEquiv,
      Nat.card_zmod, pow_one]
  · rw [layer_zmod_eq_bot q b (not_le.mp h), AddSubgroup.card_bot]

/-- The order of the layer of a tower: `q` to the number of the exponents that reach the
level. -/
theorem card_layer_tower (hb : 0 < b) {X : Type*} [Fintype X] (e : X → ℕ) :
    Nat.card (layer q b (∀ x, ZMod (q ^ e x))) =
      q ^ (Finset.univ.filter fun x => b ≤ e x).card := by
  rw [card_layer_pi, Finset.prod_congr rfl fun x _ => card_layer_zmod q b hb (e x),
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

end Cyclic

/-! ## The count from an embedding, and the law on the towers -/

section Law

variable (q : ℕ) [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
  (a : ι → Fin D → ℕ)

omit [NeZero q] in
/-- The entries of the other parties that reach a level, counted party by party. -/
theorem card_filter_others (i : ι) (b : ℕ) :
    (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card =
      ∑ j : {j : ι // j ≠ i}, (Finset.univ.filter fun x => b ≤ a j.1 x).card := by
  rw [← Finset.card_sigma]
  refine (Finset.card_bij
    (fun (s : (_ : {j : ι // j ≠ i}) × Fin D) _ => ((s.1.1, s.2) : ι × Fin D)) ?_ ?_ ?_).symm
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.1.2,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
  · intro s _ s' _ h
    exact Sigma.ext (Subtype.ext (congrArg Prod.fst h)) (heq_of_eq (congrArg Prod.snd h))
  · intro c hc
    obtain ⟨-, hc1, hc2⟩ := Finset.mem_filter.mp hc
    exact ⟨⟨⟨c.1, hc1⟩, c.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩⟩, rfl⟩

/-- **The count follows from an embedding.** If the tower of the party `i` has an injective
homomorphism into the product of the towers of the other parties, then at every level
`b ≥ 1` the entries of `i` of exponent at least `b` are at most as many as those of the other
parties. -/
theorem level_count_of_injective (hq : 1 < q) (i : ι)
    (f : (∀ x : Fin D, ZMod (q ^ a i x)) →+
      ((j : {j : ι // j ≠ i}) → ∀ x : Fin D, ZMod (q ^ a j.1 x)))
    (hf : Injective f) (b : ℕ) (hb : 0 < b) :
    (Finset.univ.filter fun x => b ≤ a i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card := by
  have h1 := card_layer_le q b f hf
  rw [card_layer_tower q b hb, card_layer_pi,
    Finset.prod_congr rfl fun j _ => card_layer_tower q b hb (a j.1),
    Finset.prod_pow_eq_pow_sum] at h1
  rw [card_filter_others]
  exact (Nat.pow_le_pow_iff_right hq).mp h1

omit [NeZero q] [Fintype ι] in
/-- If the towers are the entropy groups of a subgroup of a finite product of finite abelian
groups, every tower has an injective homomorphism into the product of the others. -/
theorem exists_injective_of_entropyGroup [Finite ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i))
    (e : ∀ i, (∀ x : Fin D, ZMod (q ^ a i x)) ≃+ entropyGroup S i) (i : ι) :
    ∃ f : (∀ x : Fin D, ZMod (q ^ a i x)) →+
      ((j : {j : ι // j ≠ i}) → ∀ x : Fin D, ZMod (q ^ a j.1 x)), Injective f := by
  obtain ⟨g, hg⟩ := entropyGroup_embeds S i
  exact ⟨(AddEquiv.piCongrRight fun j : {j : ι // j ≠ i} => (e j.1).symm).toAddMonoidHom.comp
      (g.comp (e i).toAddMonoidHom),
    (AddEquiv.piCongrRight fun j : {j : ι // j ≠ i} => (e j.1).symm).injective.comp
      (hg.comp (e i).injective)⟩

/-- **The count is necessary.** If the towers are the entropy groups of a subgroup of a finite
product of finite abelian groups and `q > 1`, the count holds at every level. -/
theorem level_count_of_entropyGroup (hq : 1 < q) {P : ι → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i))
    (e : ∀ i, (∀ x : Fin D, ZMod (q ^ a i x)) ≃+ entropyGroup S i) (i : ι) (b : ℕ)
    (hb : 0 < b) :
    (Finset.univ.filter fun x => b ≤ a i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card := by
  obtain ⟨f, hf⟩ := exists_injective_of_entropyGroup q a S e i
  exact level_count_of_injective q a hq i f hf b hb

/-- **The law on the towers.** For a base `q > 1` and exponents that fall along the columns,
the towers are the entropy groups of a subgroup of their product if and only if the count
holds at every level. -/
theorem tower_occurs_iff (hq : 1 < q) (hanti : ∀ i, Antitone (a i)) :
    (∃ S : AddSubgroup (∀ i, ∀ x : Fin D, ZMod (q ^ a i x)),
        ∀ i, Nonempty ((∀ x : Fin D, ZMod (q ^ a i x)) ≃+ entropyGroup S i)) ↔
      ∀ i b, 0 < b → (Finset.univ.filter fun x => b ≤ a i x).card ≤
        (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card := by
  constructor
  · rintro ⟨S, hS⟩ i b hb
    exact level_count_of_entropyGroup q a hq S (fun j => (hS j).some) i b hb
  · exact exists_subgroup_entropyGroup_tower q a hanti

omit [Fintype ι] in
/-- **The embedding law and its converse on the towers.** For a base `q > 1` and exponents
that fall along the columns, the towers are the entropy groups of a subgroup of their product
if and only if every tower has an injective homomorphism into the product of the others. -/
theorem tower_occurs_iff_embeds [Finite ι] (hq : 1 < q) (hanti : ∀ i, Antitone (a i)) :
    (∃ S : AddSubgroup (∀ i, ∀ x : Fin D, ZMod (q ^ a i x)),
        ∀ i, Nonempty ((∀ x : Fin D, ZMod (q ^ a i x)) ≃+ entropyGroup S i)) ↔
      ∀ i, ∃ f : (∀ x : Fin D, ZMod (q ^ a i x)) →+
        ((j : {j : ι // j ≠ i}) → ∀ x : Fin D, ZMod (q ^ a j.1 x)), Injective f := by
  cases nonempty_fintype ι
  constructor
  · rintro ⟨S, hS⟩ i
    exact exists_injective_of_entropyGroup q a S (fun j => (hS j).some) i
  · intro h
    refine (tower_occurs_iff q a hq hanti).mpr fun i b hb => ?_
    obtain ⟨f, hf⟩ := h i
    exact level_count_of_injective q a hq i f hf b hb

end Law

end Aperanton.TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel
