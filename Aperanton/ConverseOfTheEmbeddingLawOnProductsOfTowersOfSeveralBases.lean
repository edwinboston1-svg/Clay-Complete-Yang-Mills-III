/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel

/-!
# The converse of the embedding law on products of towers of several bases

WHAT IT BINDS. The towers of the roots
`ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups` and
`TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel`, which hold, for the towers of
one base, that a tuple is the tuple of the entropy groups of a subgroup if and only if the count
holds at every level, and if and only if every tower has an injective homomorphism into the
product of the others. Here the party `i` holds a product over bases:
`∏ k, ∏ x, ℤ / (q k) ^ (a k i x)`. With the bases distinct primes these are, up to isomorphism,
all the tuples of finite abelian groups (the structure theorem; that passage is not among the
statements of this module).

WHAT IT PROVES.
* `exists_spanning_tower`: under the two hypotheses of the converse on the towers of one base,
  the towers have injective homomorphisms into the tower of the heights such that, for every
  party, the images of the other parties make it up.
* `exists_spanning_towers`: the same for the groups `∏ k, ∏ x, ℤ / (q k) ^ (a k i x)` of the
  parties and the product over the bases of the towers of the heights, for bases `q k ≠ 0`,
  `k` in any set.
* `exists_subgroup_entropyGroup_towers`: THE CONVERSE ON THE PRODUCTS OF TOWERS. For bases
  `q k ≠ 0`, `k` in any set: if for every base the exponents fall along the columns and the
  count holds at every level, the groups `∏ k, ∏ x, ℤ / (q k) ^ (a k i x)` are the entropy
  groups of a subgroup of their product.
* `layer_zmod_eq_bot_of_coprime`, `card_layer_tower_of_coprime`, `card_layer_towers`: the layer
  at the base `q` of a cyclic group of an order coprime to `q` is trivial; the layer at one
  base of a product of towers of bases that are coprime in pairs is the layer of the tower of
  that base.
* `level_count_of_injective_towers`: for bases `q k > 1` that are coprime in pairs, an
  injective homomorphism of the group of a party into the product of the groups of the others
  gives the count for that party at every base and every level.
* `exists_injective_of_addEquiv_entropyGroup`: if groups `H i` are isomorphic to the entropy
  groups of a subgroup of a finite product of finite abelian groups, every `H i` has an
  injective homomorphism into the product of the others (the law of the root
  `EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers`, carried along the
  isomorphisms).
* `towers_occur_iff_embed`: THE EMBEDDING LAW AND ITS CONVERSE ON THE PRODUCTS OF TOWERS. For
  finitely many bases `q k > 1` that are coprime in pairs and exponents that fall along the
  columns: the groups `∏ k, ∏ x, ℤ / (q k) ^ (a k i x)` are the entropy groups of a subgroup of
  their product if and only if each of them has an injective homomorphism into the product of
  the others.

THE PROOF. Sufficiency: for each base the towers lie in the tower of the heights of that base,
with all the images but one making it up; the product over the bases of these maps has the
same two properties, base by base, and the subgroup is the kernel of the sum (the first root
named above). Necessity: an injective homomorphism does not lower the order of the layer at a
base; the layer at the base `q k` of the group of a party is the layer of its tower of that
base, since `q k` is a unit modulo a power of another base; the orders are then compared as
for one base.

THE FIELD IT WORKS TOWARDS. It is no step of the chain of the lattice gauge theory. It is the
converse of the law of the root
`EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers` for the tuples that are
not free, in the form of products of towers over bases coprime in pairs.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.ConverseOfTheEmbeddingLawOnProductsOfTowersOfSeveralBases

open Function
open Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers
open Aperanton.ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups
open Aperanton.TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel

/-! ## The towers of one base in one group -/

section One

variable (q : ℕ) [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
  (a : ι → Fin D → ℕ)

/-- Under the two hypotheses of the converse on the towers, the towers have injective
homomorphisms into the tower of the heights such that, for every party, the images of the
other parties make it up. -/
theorem exists_spanning_tower (hanti : ∀ i, Antitone (a i))
    (hH : ∀ i b, 0 < b → (Finset.univ.filter fun x => b ≤ a i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card) :
    ∃ φ : ∀ i, (∀ x : Fin D, ZMod (q ^ a i x)) →+ ∀ x : Fin D, ZMod (q ^ ht a x),
      (∀ i, Injective (φ i)) ∧
        ∀ i v, ∃ z : ∀ j, ∀ x : Fin D, ZMod (q ^ a j x), others φ i z = v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => (hι.false i).elim, fun i => (hι.false i).elim,
      fun i => (hι.false i).elim⟩
  have hex : ∀ i x, ∃ j, 0 < ht a x → ¬NeedyFor a i x → j ≠ i ∧ a j x = ht a x := by
    intro i x
    by_cases h : 0 < ht a x ∧ ¬NeedyFor a i x
    · obtain ⟨j, hj⟩ := exists_anchor a i x h.1 h.2
      exact ⟨j, fun _ _ => hj⟩
    · exact ⟨i, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose anc hanc using hex
  obtain ⟨δ, hδ0⟩ := exists_scheme a hanti hH anc i₀
  have hδ : ∀ i x, NeedyFor a i x →
      (δ x).1 ≠ i ∧ ht a x ≤ a (δ x).1 (δ x).2 ∧ (δ x).2 < x := by
    intro i x hn
    obtain ⟨g1, g2, -, -⟩ := hδ0 i x hn
    refine ⟨g1, g2, ?_⟩
    by_contra hge
    have h1 : a (δ x).1 (δ x).2 ≤ a (δ x).1 x := hanti (δ x).1 (not_lt.mp hge)
    have h2 : a (δ x).1 x < ht a x := hn.2 (δ x).1 g1
    omega
  have hinj : ∀ i x x', NeedyFor a i x → NeedyFor a i x' → x' ≠ x → δ x ≠ δ x' := by
    intro i x x' hn hn' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hδ0 i x hn).2.2.1 x' h hn'
    · exact fun h3 => (hδ0 i x' hn').2.2.1 x h hn h3.symm
  have havoid : ∀ i x x', NeedyFor a i x → ¬NeedyFor a i x' → δ x ≠ (anc i x', x') := by
    intro i x x' hn hn'
    by_cases h : x' < x
    · exact (hδ0 i x hn).2.2.2 x' h hn'
    · intro h3
      have h4 : (δ x).2 < x := (hδ i x hn).2.2
      rw [h3] at h4
      exact h h4
  let N : Fin D → Prop := fun x => ∃ i, NeedyFor a i x
  have hlt : ∀ x, N x → (δ x).2 < x := fun x hx => by
    obtain ⟨i', hi'⟩ := hx
    exact (hδ i' x hi').2.2
  exact ⟨emb q a N δ, fun j => emb_injective q a N δ hlt j,
    fun i' v => exists_others_eq q a N δ anc (fun _ => Iff.rfl) hanc hδ hinj havoid i' v⟩

end One

/-! ## The products of towers of several bases -/

section Several

variable {K : Type*} (q : K → ℕ) [∀ k, NeZero (q k)] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ℕ} (a : K → ι → Fin D → ℕ)

/-- Under the two hypotheses at every base, the groups of the parties have injective
homomorphisms into the product over the bases of the towers of the heights such that, for every
party, the images of the other parties make it up. -/
theorem exists_spanning_towers (hanti : ∀ k i, Antitone (a k i))
    (hH : ∀ k i b, 0 < b → (Finset.univ.filter fun x => b ≤ a k i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a k c.1 c.2).card) :
    ∃ Φ : ∀ i, (∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) →+
        ∀ k, ∀ x : Fin D, ZMod (q k ^ ht (a k) x),
      (∀ i, Injective (Φ i)) ∧
        ∀ i v, ∃ z : ∀ j, ∀ k, ∀ x : Fin D, ZMod (q k ^ a k j x), others Φ i z = v := by
  choose φ hφinj hφgen using fun k =>
    exists_spanning_tower (q k) (a k) (hanti k) (hH k)
  let Φ : ∀ i, (∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) →+
      ∀ k, ∀ x : Fin D, ZMod (q k ^ ht (a k) x) :=
    fun i => AddMonoidHom.pi fun k => (φ k i).comp (Pi.evalAddMonoidHom _ k)
  refine ⟨Φ, ?_, ?_⟩
  · intro j h h' hh
    funext k
    exact hφinj k j (congrFun hh k)
  · intro i' v
    choose z hz using fun k => hφgen k i' (v k)
    refine ⟨fun j k => z k j, ?_⟩
    funext k
    rw [others_apply, Finset.sum_apply, ← hz k, others_apply]
    rfl

/-- **The converse on the products of towers.** For bases `q k ≠ 0`, `k` in any set, and
exponents `a k i x`: if for every base the exponents of every party fall along the columns and
the count holds at every level, there is a subgroup of the product over the parties of the
groups `∏ k, ∏ x, ℤ / (q k) ^ (a k i x)` whose entropy group at every party is isomorphic to
the group of that party. -/
theorem exists_subgroup_entropyGroup_towers (hanti : ∀ k i, Antitone (a k i))
    (hH : ∀ k i b, 0 < b → (Finset.univ.filter fun x => b ≤ a k i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a k c.1 c.2).card) :
    ∃ S : AddSubgroup (∀ i, ∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)),
      ∀ i, Nonempty ((∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) ≃+ entropyGroup S i) := by
  obtain ⟨Φ, hinj, hgen⟩ := exists_spanning_towers q a hanti hH
  exact ⟨sumKer Φ, fun i => nonempty_addEquiv_entropyGroup_sumKer Φ hinj hgen i⟩

end Several

/-! ## The count from an embedding, for bases that are coprime in pairs -/

section Coprime

/-- The layer at the base `q` of a cyclic group whose order is coprime to `q` is trivial. -/
theorem layer_zmod_eq_bot_of_coprime (q b : ℕ) {n : ℕ} (h : Nat.Coprime q n) :
    layer q b (ZMod n) = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  obtain ⟨h1, -⟩ := (mem_layer q b).mp ht
  rw [nsmul_eq_mul] at h1
  exact AddSubgroup.mem_bot.mpr
    (((ZMod.isUnit_iff_coprime q n).mpr h).mul_right_eq_zero.mp h1)

/-- The layer at the base `q` of a tower of a base coprime to `q` is trivial. -/
theorem card_layer_tower_of_coprime (q b : ℕ) {q' : ℕ} (h : Nat.Coprime q q') {X : Type*}
    [Finite X] (e : X → ℕ) : Nat.card (layer q b (∀ x, ZMod (q' ^ e x))) = 1 := by
  cases nonempty_fintype X
  rw [card_layer_pi]
  refine Finset.prod_eq_one fun x _ => ?_
  rw [layer_zmod_eq_bot_of_coprime q b (Nat.Coprime.pow_right (e x) h), AddSubgroup.card_bot]

/-- The layer at one base of a product of towers of bases that are coprime in pairs: only the
tower of that base counts. -/
theorem card_layer_towers {K : Type*} [Finite K] (q : K → ℕ) [∀ k, NeZero (q k)]
    (hco : ∀ k k', k ≠ k' → Nat.Coprime (q k) (q k')) (k₀ : K) (b : ℕ) (hb : 0 < b)
    {X : Type*} [Fintype X] (e : K → X → ℕ) :
    Nat.card (layer (q k₀) b (∀ k, ∀ x, ZMod (q k ^ e k x))) =
      q k₀ ^ (Finset.univ.filter fun x => b ≤ e k₀ x).card := by
  cases nonempty_fintype K
  rw [card_layer_pi, Finset.prod_eq_single k₀]
  · exact card_layer_tower (q k₀) b hb (e k₀)
  · intro k _ hk
    exact card_layer_tower_of_coprime (q k₀) b (hco k₀ k (Ne.symm hk)) (e k)
  · intro h
    exact absurd (Finset.mem_univ k₀) h

/-- **The count follows from an embedding, base by base.** For bases `q k > 1` that are coprime
in pairs: if the group of the party `i` has an injective homomorphism into the product of the
groups of the other parties, the count holds for `i` at every base and every level. -/
theorem level_count_of_injective_towers {K : Type*} [Finite K] (q : K → ℕ)
    [∀ k, NeZero (q k)] (hq : ∀ k, 1 < q k)
    (hco : ∀ k k', k ≠ k' → Nat.Coprime (q k) (q k')) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (a : K → ι → Fin D → ℕ) (i : ι)
    (f : (∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) →+
      ((j : {j : ι // j ≠ i}) → ∀ k, ∀ x : Fin D, ZMod (q k ^ a k j.1 x)))
    (hf : Injective f) (k : K) (b : ℕ) (hb : 0 < b) :
    (Finset.univ.filter fun x => b ≤ a k i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a k c.1 c.2).card := by
  have h1 := card_layer_le (q k) b f hf
  rw [card_layer_towers q hco k b hb (fun k' => a k' i), card_layer_pi,
    Finset.prod_congr rfl fun j _ => card_layer_towers q hco k b hb (fun k' => a k' j.1),
    Finset.prod_pow_eq_pow_sum] at h1
  rw [card_filter_others]
  exact (Nat.pow_le_pow_iff_right (hq k)).mp h1

end Coprime

/-! ## The embedding law and its converse on the products of towers -/

section Law

/-- If the groups `H i` are isomorphic to the entropy groups of a subgroup of a finite product
of finite abelian groups, every `H i` has an injective homomorphism into the product of the
others. -/
theorem exists_injective_of_addEquiv_entropyGroup {ι : Type*} [Finite ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i))
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] (e : ∀ i, H i ≃+ entropyGroup S i) (i : ι) :
    ∃ f : H i →+ ((j : {j : ι // j ≠ i}) → H j.1), Injective f := by
  obtain ⟨g, hg⟩ := entropyGroup_embeds S i
  exact ⟨(AddEquiv.piCongrRight fun j : {j : ι // j ≠ i} => (e j.1).symm).toAddMonoidHom.comp
      (g.comp (e i).toAddMonoidHom),
    (AddEquiv.piCongrRight fun j : {j : ι // j ≠ i} => (e j.1).symm).injective.comp
      (hg.comp (e i).injective)⟩

/-- **The embedding law and its converse on the products of towers.** For bases `q k > 1`
that are coprime in pairs and exponents that fall along the columns: the groups
`∏ k, ∏ x, ℤ / (q k) ^ (a k i x)` are the entropy groups of a subgroup of their product if
and only if each of them has an injective homomorphism into the product of the others. -/
theorem towers_occur_iff_embed {K : Type*} [Finite K] (q : K → ℕ) [∀ k, NeZero (q k)]
    (hq : ∀ k, 1 < q k) (hco : ∀ k k', k ≠ k' → Nat.Coprime (q k) (q k')) {ι : Type*}
    [Finite ι] [DecidableEq ι] {D : ℕ} (a : K → ι → Fin D → ℕ)
    (hanti : ∀ k i, Antitone (a k i)) :
    (∃ S : AddSubgroup (∀ i, ∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)),
        ∀ i, Nonempty ((∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) ≃+ entropyGroup S i)) ↔
      ∀ i, ∃ f : (∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) →+
        ((j : {j : ι // j ≠ i}) → ∀ k, ∀ x : Fin D, ZMod (q k ^ a k j.1 x)), Injective f := by
  cases nonempty_fintype ι
  constructor
  · rintro ⟨S, hS⟩ i
    exact exists_injective_of_addEquiv_entropyGroup S (fun j => (hS j).some) i
  · intro h
    refine exists_subgroup_entropyGroup_towers q a hanti fun k i b hb => ?_
    obtain ⟨f, hf⟩ := h i
    exact level_count_of_injective_towers q hq hco a i f hf k b hb

end Law

end Aperanton.ConverseOfTheEmbeddingLawOnProductsOfTowersOfSeveralBases
