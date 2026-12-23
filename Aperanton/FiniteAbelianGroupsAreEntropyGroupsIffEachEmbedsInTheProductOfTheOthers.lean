/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConverseOfTheEmbeddingLawOnProductsOfTowersOfSeveralBases

/-!
# Finite abelian groups are entropy groups iff each embeds in the product of the others

WHAT IT BINDS. The root `EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers`
holds the law: for a subgroup `S` of a finite product of finite abelian groups, the entropy
group of a party is isomorphic to a subgroup of the product of the entropy groups of the other
parties. The root `ConverseOfTheEmbeddingLawOnProductsOfTowersOfSeveralBases` holds the
converse for the groups that are given as products of towers of cyclic groups over bases
coprime in pairs. Here the groups are any finite abelian groups.

WHAT IT PROVES.
* `tuple_occurs_iff_embeds`: THE EMBEDDING LAW AND ITS CONVERSE. For finitely many finite
  abelian groups `H i`: there is a subgroup `S` of the product of the `H i` whose entropy group
  at every party `i` is isomorphic to `H i` if and only if every `H i` has an injective
  homomorphism into the product of the `H j`, `j ≠ i`. No hypothesis of freeness is asked.
* `tuple_occurs_iff_card_layer`: THE LAW IN THE ORDERS OF THE LAYERS. The same holds if and only
  if, for every party `i`, every prime `p` and every level `b ≥ 1`, the order of the layer of
  `H i` at `(p, b)` (the elements killed by `p` among the multiples of `p ^ (b - 1)`) is at
  most the product over `j ≠ i` of the orders of the layers of the `H j`. For a product of
  towers of primes the order of the layer at `(p, b)` is `p` to the number of the exponents of
  the tower of `p` that are at least `b`.
* `exists_subgroup_of_card_layer`: the converse from the orders of the layers.
* `card_layer_le_prod_of_injective`, `card_layer_congr`: an injective homomorphism into a
  finite product of finite groups bounds the order of the layer by the product of the orders
  of the layers of the factors; the layers of isomorphic finite groups have the same order.
* `exists_subgroup_of_addEquiv_towers`: groups isomorphic to products of towers for which, at
  every base, the exponents fall and the count holds at every level, are the entropy groups
  of a subgroup of their product (bases `q k ≠ 0`, `k` in any set).
* `exists_addEquiv_towers`: FINITELY MANY FINITE ABELIAN GROUPS AS TOWERS OF THE SAME PRIMES.
  There are a finite set `s` of primes, a number `D` and exponents `a k i x` that fall along
  `x : Fin D`, such that every `H i` is isomorphic to the product over the primes `k` of `s`
  of the towers `∏ x : Fin D, ℤ / k ^ a k i x`.
* `exists_addEquiv_towers_of_directSum`: a group isomorphic to a direct sum over a finite
  index `T` of cyclic groups `ℤ / p t ^ e t`, whose bases are the values `q (κ t)` of a
  labelling, is isomorphic, for every `D` at least the number of the elements of `T`, to a
  product over the labels of towers whose exponents fall.
* `nonempty_addEquiv_fibres`: the factors of a product of groups, grouped by a labelling of
  the index.
* `exists_antitone_addEquiv`: a product over a finite index `F` of cyclic groups
  `ℤ / k ^ ε t` is isomorphic, for every `D` at least the number of the elements of `F`, to a
  tower `∏ x : Fin D, ℤ / k ^ a x` whose exponents fall.
* `exists_equiv_antitone`, `padExp`, `nonempty_addEquiv_padExp`: a function on a finite type
  with `D` elements read along a listing in falling order; the exponents with zeros added;
  the product with trivial factors added, read along a listing.

THE PROOF. The structure theorem of the library (`AddCommGroup.equiv_directSum_zmod_of_finite`)
gives every `H i` as a direct sum of cyclic groups of prime power order. The summands are
grouped by their primes; for each prime the exponents, with zeros added up to a common
number `D`, are listed in falling order (`Tuple.sort`), and a factor `ℤ / k ^ 0` has one
element. For the converse: an injective homomorphism does not lower the order of a layer, so
the given homomorphisms give the inequalities of the orders of the layers; the orders of the
layers of the `H i` are those of their towers, so the count holds at every prime and every
level; the spanning maps of the root on several bases, composed with the isomorphisms, are
injective homomorphisms of the `H i` into one group such that, for every party, the images of
the others make it up; the subgroup is the kernel of their sum (the root on the towers of one
base).

THE FIELD IT WORKS TOWARDS. It is no step of the chain of the lattice gauge theory. It closes
the converse of the law of the root
`EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers`: the tuples of finite
abelian groups that occur as the entropy groups of a subgroup of their product are those in
which each group is isomorphic to a subgroup of the product of the others.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.FiniteAbelianGroupsAreEntropyGroupsIffEachEmbedsInTheProductOfTheOthers

open Function
open scoped DirectSum
open Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers
open Aperanton.ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups
open Aperanton.TupleOfTowersOfCyclicGroupsOccursIffTheCountHoldsAtEveryLevel
open Aperanton.ConverseOfTheEmbeddingLawOnProductsOfTowersOfSeveralBases

/-! ## Exponents in falling order, with zeros added -/

section Falling

/-- A function on a finite type with `D` elements, read along a listing in falling order. -/
theorem exists_equiv_antitone {Y : Type*} [Fintype Y] (g : Y → ℕ) {D : ℕ}
    (h : Fintype.card Y = D) : ∃ τ : Fin D ≃ Y, Antitone fun x => g (τ x) := by
  refine ⟨(Fin.revPerm.trans
      (Tuple.sort fun x => g ((Fintype.equivFinOfCardEq h).symm x))).trans
      (Fintype.equivFinOfCardEq h).symm, fun x y hxy => ?_⟩
  exact Tuple.monotone_sort (fun x => g ((Fintype.equivFinOfCardEq h).symm x))
    (Fin.rev_le_rev.mpr hxy)

/-- The exponents `ε` with `m` zeros added. -/
def padExp {F : Type*} (ε : F → ℕ) (m : ℕ) : F ⊕ Fin m → ℕ :=
  Sum.elim ε fun _ => 0

/-- A product of cyclic groups `ℤ / k ^ ε t` is isomorphic to the same product with `m` trivial
factors added, read along any listing of the index with the added places. -/
theorem nonempty_addEquiv_padExp (k : ℕ) {F : Type*} (ε : F → ℕ) {m D : ℕ}
    (τ : Fin D ≃ F ⊕ Fin m) :
    Nonempty ((∀ t : F, ZMod (k ^ ε t)) ≃+ ∀ x : Fin D, ZMod (k ^ padExp ε m (τ x))) := by
  have : ∀ u : Fin m, Subsingleton (ZMod (k ^ padExp ε m (Sum.inr u))) := fun u =>
    ZMod.subsingleton_iff.mpr (show k ^ padExp ε m (Sum.inr u) = 1 from pow_zero k)
  have : Unique (∀ u : Fin m, ZMod (k ^ padExp ε m (Sum.inr u))) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  exact ⟨(AddEquiv.piCongrRight fun t : F =>
      (ZMod.ringEquivCongr (rfl : k ^ ε t = k ^ padExp ε m (Sum.inl t))).toAddEquiv).trans
    (((LinearEquiv.prodUnique (R := ℤ) (M := ∀ t : F, ZMod (k ^ padExp ε m (Sum.inl t)))
      (M₂ := ∀ u : Fin m, ZMod (k ^ padExp ε m (Sum.inr u)))).symm.trans
      (LinearEquiv.sumPiEquivProdPi ℤ F (Fin m) fun s => ZMod (k ^ padExp ε m s)).symm).trans
      (LinearEquiv.piCongrLeft ℤ (fun s => ZMod (k ^ padExp ε m s)) τ).symm).toAddEquiv⟩

/-- **Exponents in falling order.** A product over a finite index `F` of cyclic groups
`ℤ / k ^ ε t` is isomorphic, for every `D` at least the number of the elements of `F`, to a
tower `∏ x : Fin D, ℤ / k ^ a x` whose exponents fall. -/
theorem exists_antitone_addEquiv (k : ℕ) {F : Type*} [Fintype F] (ε : F → ℕ) {D : ℕ}
    (hD : Fintype.card F ≤ D) :
    ∃ a : Fin D → ℕ, Antitone a ∧
      Nonempty ((∀ t : F, ZMod (k ^ ε t)) ≃+ ∀ x : Fin D, ZMod (k ^ a x)) := by
  have hcard : Fintype.card (F ⊕ Fin (D - Fintype.card F)) = D := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨τ, hτ⟩ := exists_equiv_antitone (padExp ε (D - Fintype.card F)) hcard
  exact ⟨fun x => padExp ε (D - Fintype.card F) (τ x), hτ, nonempty_addEquiv_padExp k ε τ⟩

end Falling

/-! ## The factors grouped by their labels -/

section Fibres

/-- The factors of a product over `T` of groups `A t`, grouped by a labelling `κ` of `T`. -/
theorem nonempty_addEquiv_fibres {T K : Type*} (κ : T → K) (A : T → Type*)
    [∀ t, AddCommGroup (A t)] :
    Nonempty ((∀ t : T, A t) ≃+ ∀ k : K, ∀ t : {t : T // κ t = k}, A t.1) :=
  ⟨{ toFun := fun g _ t => g t.1
     invFun := fun h t => h (κ t) ⟨t, rfl⟩
     left_inv := fun _ => rfl
     right_inv := fun h => by
       funext k t
       obtain ⟨t, rfl⟩ := t
       rfl
     map_add' := fun _ _ => rfl }⟩

/-- **A finite abelian group as towers.** A group isomorphic to a direct sum over a finite
index `T` of cyclic groups `ℤ / p t ^ e t` whose bases `p t` are the values `q (κ t)` of a
labelling `κ`: for every `D` at least the number of the elements of `T`, the group is
isomorphic to a product over the labels `k` of towers `∏ x : Fin D, ℤ / q k ^ a k x` whose
exponents fall. -/
theorem exists_addEquiv_towers_of_directSum {G : Type*} [AddCommGroup G] {T : Type*}
    [Fintype T] (p e : T → ℕ) (hG : Nonempty (G ≃+ ⨁ t : T, ZMod (p t ^ e t))) {K : Type*}
    (q : K → ℕ) (κ : T → K) (hκ : ∀ t, q (κ t) = p t) {D : ℕ} (hD : Fintype.card T ≤ D) :
    ∃ a : K → Fin D → ℕ, (∀ k, Antitone (a k)) ∧
      Nonempty (G ≃+ ∀ k, ∀ x : Fin D, ZMod (q k ^ a k x)) := by
  classical
  have hD' : ∀ k, Fintype.card {t : T // κ t = k} ≤ D := fun k =>
    (Fintype.card_subtype_le _).trans hD
  choose a hanti ha using fun k =>
    exists_antitone_addEquiv (q k) (fun t : {t : T // κ t = k} => e t.1) (hD' k)
  obtain ⟨g⟩ := hG
  obtain ⟨r⟩ := nonempty_addEquiv_fibres κ fun t => ZMod (q (κ t) ^ e t)
  refine ⟨a, hanti, ⟨?_⟩⟩
  exact (((g.trans
    (DirectSum.linearEquivFunOnFintype ℤ T fun t => ZMod (p t ^ e t)).toAddEquiv).trans
    (AddEquiv.piCongrRight fun t =>
      (ZMod.ringEquivCongr (show p t ^ e t = q (κ t) ^ e t by rw [hκ t])).toAddEquiv)).trans
    r).trans
    (AddEquiv.piCongrRight fun k =>
      (AddEquiv.piCongrRight fun t : {t : T // κ t = k} =>
        (ZMod.ringEquivCongr
          (show q (κ t.1) ^ e t.1 = q k ^ e t.1 by rw [t.2])).toAddEquiv).trans (ha k).some)

end Fibres

/-! ## Finitely many finite abelian groups as towers of the same primes -/

section Structure

/-- **Finitely many finite abelian groups as towers of the same primes.** There are a finite
set `s` of primes, a number `D` and exponents `a k i x` that fall along `x : Fin D`, such that
every group `H i` of the family is isomorphic to the product over the primes `k` of `s` of the
towers `∏ x : Fin D, ℤ / k ^ a k i x`. -/
theorem exists_addEquiv_towers {ι : Type*} [Finite ι] (H : ι → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)] :
    ∃ (s : Finset ℕ) (D : ℕ) (a : {n : ℕ // n ∈ s} → ι → Fin D → ℕ),
      (∀ n ∈ s, n.Prime) ∧ (∀ k i, Antitone (a k i)) ∧
        ∀ i, Nonempty (H i ≃+ ∀ k : {n : ℕ // n ∈ s}, ∀ x : Fin D, ZMod (k.1 ^ a k i x)) := by
  classical
  cases nonempty_fintype ι
  choose T hT p hp e he using fun i => AddCommGroup.equiv_directSum_zmod_of_finite (H i)
  have : ∀ i, Fintype (T i) := hT
  obtain ⟨s, hs, hprime⟩ : ∃ s : Finset ℕ, (∀ i t, p i t ∈ s) ∧ ∀ n ∈ s, n.Prime := by
    refine ⟨Finset.univ.biUnion fun i => Finset.univ.image (p i), fun i t =>
      Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem (p i) (Finset.mem_univ t)⟩, ?_⟩
    intro n hn
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hi
    exact hp i t
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ i, Fintype.card (T i) ≤ D :=
    ⟨Finset.univ.sup fun i => Fintype.card (T i), fun i =>
      Finset.le_sup (f := fun i => Fintype.card (T i)) (Finset.mem_univ i)⟩
  choose a hanti ha using fun i =>
    exists_addEquiv_towers_of_directSum (p i) (e i) (he i)
      (fun k : {n : ℕ // n ∈ s} => k.1) (fun t => ⟨p i t, hs i t⟩) (fun _ => rfl) (hD i)
  exact ⟨s, D, fun k i => a i k, hprime, fun k i => hanti i k, fun i => ha i⟩

end Structure

/-! ## The embedding law and its converse -/

section Law

/-- The layers of isomorphic finite groups have the same order. -/
theorem card_layer_congr (q b : ℕ) {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    [Finite G] [Finite G'] (e : G ≃+ G') :
    Nat.card (layer q b G) = Nat.card (layer q b G') :=
  le_antisymm (card_layer_le q b e.toAddMonoidHom e.injective)
    (card_layer_le q b e.symm.toAddMonoidHom e.symm.injective)

/-- An injective homomorphism of a group into a finite product of finite groups: the order of
the layer of the group is at most the product of the orders of the layers of the factors. -/
theorem card_layer_le_prod_of_injective (p b : ℕ) {G : Type*} [AddCommGroup G] {J : Type*}
    [Fintype J] {P : J → Type*} [∀ j, AddCommGroup (P j)] [∀ j, Finite (P j)]
    (f : G →+ ∀ j, P j) (hf : Injective f) :
    Nat.card (layer p b G) ≤ ∏ j, Nat.card (layer p b (P j)) := by
  have h1 := card_layer_le p b f hf
  rwa [card_layer_pi] at h1

/-- **From towers to the groups.** Groups isomorphic to products of towers for which, at every
base, the exponents fall and the count holds at every level, are the entropy groups of a
subgroup of their product. -/
theorem exists_subgroup_of_addEquiv_towers {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] {K : Type*} (q : K → ℕ) [∀ k, NeZero (q k)]
    {D : ℕ} (a : K → ι → Fin D → ℕ) (hanti : ∀ k i, Antitone (a k i))
    (hH : ∀ k i b, 0 < b → (Finset.univ.filter fun x => b ≤ a k i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a k c.1 c.2).card)
    (e : ∀ i, H i ≃+ ∀ k, ∀ x : Fin D, ZMod (q k ^ a k i x)) :
    ∃ S : AddSubgroup (∀ i, H i), ∀ i, Nonempty (H i ≃+ entropyGroup S i) := by
  obtain ⟨Φ, hΦinj, hΦgen⟩ := exists_spanning_towers q a hanti hH
  have hinj : ∀ j, Injective ((Φ j).comp (e j).toAddMonoidHom) := fun j =>
    (hΦinj j).comp (e j).injective
  refine ⟨sumKer fun i => (Φ i).comp (e i).toAddMonoidHom, fun i =>
    nonempty_addEquiv_entropyGroup_sumKer (fun i => (Φ i).comp (e i).toAddMonoidHom) hinj
      ?_ i⟩
  intro i' v
  obtain ⟨z, hz⟩ := hΦgen i' v
  refine ⟨fun j => (e j).symm (z j), ?_⟩
  rw [← hz, others_apply, others_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (Φ j) ((e j).apply_symm_apply (z j))

/-- **The converse, from the orders of the layers.** Finitely many finite abelian groups such
that, for every party, every prime `p` and every level `b ≥ 1`, the order of the layer of the
group of the party is at most the product of the orders of the layers of the other groups, are
the entropy groups of a subgroup of their product. -/
theorem exists_subgroup_of_card_layer {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)]
    (h : ∀ i (p : ℕ), p.Prime → ∀ b, 0 < b →
      Nat.card (layer p b (H i)) ≤ ∏ j : {j : ι // j ≠ i}, Nat.card (layer p b (H j.1))) :
    ∃ S : AddSubgroup (∀ i, H i), ∀ i, Nonempty (H i ≃+ entropyGroup S i) := by
  obtain ⟨s, D, a, hprime, hanti, he⟩ := exists_addEquiv_towers H
  have : ∀ k : {n : ℕ // n ∈ s}, NeZero k.1 := fun k => ⟨(hprime k.1 k.2).ne_zero⟩
  have hq : ∀ k : {n : ℕ // n ∈ s}, 1 < k.1 := fun k => (hprime k.1 k.2).one_lt
  have hco : ∀ k k' : {n : ℕ // n ∈ s}, k ≠ k' → Nat.Coprime k.1 k'.1 := fun k k' hk =>
    (Nat.coprime_primes (hprime k.1 k.2) (hprime k'.1 k'.2)).mpr fun h' =>
      hk (Subtype.ext h')
  have e : ∀ i, H i ≃+ ∀ k : {n : ℕ // n ∈ s}, ∀ x : Fin D, ZMod (k.1 ^ a k i x) :=
    fun i => (he i).some
  have hcard : ∀ (k : {n : ℕ // n ∈ s}) (i : ι) (b : ℕ), 0 < b →
      Nat.card (layer k.1 b (H i)) =
        k.1 ^ (Finset.univ.filter fun x => b ≤ a k i x).card :=
    fun k i b hb => (card_layer_congr k.1 b (e i)).trans
      (card_layer_towers (fun k : {n : ℕ // n ∈ s} => k.1) hco k b hb fun k' => a k' i)
  refine exists_subgroup_of_addEquiv_towers (fun k : {n : ℕ // n ∈ s} => k.1) a hanti
    (fun k i b hb => ?_) e
  have h1 := h i k.1 (hprime k.1 k.2) b hb
  rw [hcard k i b hb,
    Finset.prod_congr rfl fun (j : {j : ι // j ≠ i}) _ => hcard k j.1 b hb,
    Finset.prod_pow_eq_pow_sum] at h1
  rw [card_filter_others]
  exact (Nat.pow_le_pow_iff_right (hq k)).mp h1

/-- **The embedding law and its converse.** Finitely many finite abelian groups are the entropy
groups of a subgroup of their product if and only if each of them has an injective homomorphism
into the product of the others. -/
theorem tuple_occurs_iff_embeds {ι : Type*} [Finite ι] [DecidableEq ι] (H : ι → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)] :
    (∃ S : AddSubgroup (∀ i, H i), ∀ i, Nonempty (H i ≃+ entropyGroup S i)) ↔
      ∀ i, ∃ f : H i →+ ((j : {j : ι // j ≠ i}) → H j.1), Injective f := by
  constructor
  · rintro ⟨S, hS⟩ i
    exact exists_injective_of_addEquiv_entropyGroup S (fun j => (hS j).some) i
  · intro h
    cases nonempty_fintype ι
    refine exists_subgroup_of_card_layer H fun i p _ b _ => ?_
    obtain ⟨f, hf⟩ := h i
    exact card_layer_le_prod_of_injective p b f hf

/-- **The law in the orders of the layers.** Finitely many finite abelian groups are the entropy
groups of a subgroup of their product if and only if, for every party, every prime `p` and
every level `b ≥ 1`, the order of the layer of the group of the party is at most the product of
the orders of the layers of the other groups. -/
theorem tuple_occurs_iff_card_layer {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)] :
    (∃ S : AddSubgroup (∀ i, H i), ∀ i, Nonempty (H i ≃+ entropyGroup S i)) ↔
      ∀ i (p : ℕ), p.Prime → ∀ b, 0 < b →
        Nat.card (layer p b (H i)) ≤
          ∏ j : {j : ι // j ≠ i}, Nat.card (layer p b (H j.1)) := by
  constructor
  · intro hocc i p _ b _
    obtain ⟨f, hf⟩ := (tuple_occurs_iff_embeds H).mp hocc i
    exact card_layer_le_prod_of_injective p b f hf
  · exact exists_subgroup_of_card_layer H

end Law

end Aperanton.FiniteAbelianGroupsAreEntropyGroupsIffEachEmbedsInTheProductOfTheOthers
