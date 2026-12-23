/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.Perron

/-!
# The entropy group of a party embeds in the product of the entropy groups of the others

WHAT IT BINDS. A subgroup `S` of a finite product `∀ i, P i` of abelian groups, the parties
being the indices `i`. Two readings of it: `S` the group of a subgroup state (the uniform
superposition of the configurations of `S`), and `S` the stabilizer group of a stabilizer state
(the `P i` the Pauli groups of the parties with the phases dropped). The objects:
* `loc S i`, the part of `S` at the party `i` alone: the `x : P i` with `Pi.single i x ∈ S`;
* `readAt S i : S →+ P i ⧸ loc S i`, the coordinate `i` of an element of `S` modulo `loc S i`;
* `entropyGroup S i`, the range of `readAt S i`: the projection of `S` to the party `i` modulo
  the part of `S` at `i` alone.
For a subgroup state the reduced state of the party `i` is the uniform mixture over the cosets
that `entropyGroup S i` counts, so its entropy is the logarithm of the order of this group; for
a stabilizer group the order is the square of the exponential of the entropy. The orders alone
are what the roots `BucketIdentityAndTheClassicalPlateau`,
`MeasurementDividesTheBondAndPrimeDimension`, `RealReadingsAreBlindToTorsionAndAPlaceSeesIt` and
`UncertaintyAsTheResidueOfTwoReadings` read.

WHAT IT PROVES.
* `exists_injective_of_surjective`: a quotient of a finite abelian group is isomorphic to a
  subgroup of it (from the duality of finite abelian groups).
* `exists_injective_range_of_ker_le`: if `f.ker ≤ g.ker` and the target of `f` is finite, the
  range of `g` is isomorphic to a subgroup of the range of `f`.
* `single_mem_of_others`, `ker_readOff_le`: an element of `S` whose coordinates at all the
  parties other than `i` are local is local at `i`.
* `entropyGroup_embeds`: THE LAW. For finite `P i` and every subgroup `S`, the group
  `entropyGroup S i` is isomorphic to a subgroup of the product of the groups
  `entropyGroup S j`, `j ≠ i`. No hypothesis is asked of `S`.
* `card_entropyGroup_le`: the order of the entropy group of a party is at most the product of
  the orders of the others (for the entropies: the entropy of a party of a pure state is at
  most the sum of the entropies of the others).
* `card_entropyGroup_eq_of_two`: with two parties the two orders are equal.
* `zmod_four_not_embeds`: THE CONTROL. `ℤ/4` and `(ℤ/2)²` have the same order and `ℤ/4` is
  not isomorphic to a subgroup of `(ℤ/2)²`: the triple of groups `ℤ/4`, `(ℤ/2)²`, `0` passes
  the inequality of the orders and is excluded by the law.
* `bell_entropyGroup_ne_bot`: the entropy group of the pair `{(a, a)}` over `ℤ/2` is not
  trivial: the definitions are not empty.

THE PROOF. The readings at the parties other than `i` form one map `readOff S i` into the
product of their entropy groups. If `readOff S i s = 0`, every coordinate `s j`, `j ≠ i`, lies
in `loc S j`, so `Pi.single j (s j) ∈ S`; subtracting these from `s` leaves
`Pi.single i (s i) ∈ S`, which is `readAt S i s = 0`. So the kernel of `readOff S i` lies in the
kernel of `readAt S i`, the entropy group of `i` is a quotient of the range of `readOff S i`,
and a quotient of a finite abelian group is isomorphic to a subgroup of it.

THE FIELD IT WORKS TOWARDS. It is no step of the chain of the lattice gauge theory. It is the
statement, for every number of parties and every local dimension, of which the four roots named
above hold instances by counts: the constraint on the entropies of the parties of a stabilizer
state is an embedding of groups and not only an inequality of their orders.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers

open Function

/-! ## A quotient of a finite abelian group is isomorphic to a subgroup of it -/

/-- The multiplicative form: the characters of the quotient are characters of the group. -/
theorem exists_injective_of_surjective_mul {G Q : Type*} [CommGroup G] [Finite G] [CommGroup Q]
    (q : G →* Q) (hq : Surjective q) : ∃ j : Q →* G, Injective j := by
  have hQ : Finite Q := Finite.of_surjective q hq
  have hG0 : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hQ0 : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨eG⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G Circle
  obtain ⟨eQ⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q Circle
  let pre : (Q →* Circleˣ) →* (G →* Circleˣ) :=
    MonoidHom.mk' (fun φ => φ.comp q) fun _ _ => MonoidHom.ext fun _ => rfl
  have hpre : Injective pre := by
    intro φ ψ h
    refine MonoidHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hq y
    exact DFunLike.congr_fun h x
  exact ⟨eG.toMonoidHom.comp (pre.comp eQ.symm.toMonoidHom),
    eG.injective.comp (hpre.comp eQ.symm.injective)⟩

/-- **A quotient embeds.** If `q : A →+ Q` is onto and `A` is a finite abelian group, there is
an injective homomorphism `Q →+ A`. -/
theorem exists_injective_of_surjective {A Q : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup Q] (q : A →+ Q) (hq : Surjective q) : ∃ j : Q →+ A, Injective j := by
  obtain ⟨j, hj⟩ := exists_injective_of_surjective_mul (AddMonoidHom.toMultiplicative q)
    (fun y => (hq (Multiplicative.toAdd y)).imp fun _ hx => congrArg Multiplicative.ofAdd hx)
  exact ⟨AddMonoidHom.toMultiplicative.symm j, fun a b h =>
    Multiplicative.ofAdd.injective
      (hj (a₁ := Multiplicative.ofAdd a) (a₂ := Multiplicative.ofAdd b) h)⟩

/-- **A quotient of a subgroup embeds.** If the kernel of `f` lies in the kernel of `g` and the
target of `f` is finite, the range of `g` is isomorphic to a subgroup of the range of `f`. -/
theorem exists_injective_range_of_ker_le {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Finite B] (f : A →+ B) (g : A →+ C) (h : f.ker ≤ g.ker) :
    ∃ j : g.range →+ f.range, Injective j := by
  have hfin : Finite (A ⧸ f.ker) :=
    Finite.of_equiv f.range (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
  let m : A ⧸ f.ker →+ A ⧸ g.ker :=
    QuotientAddGroup.map f.ker g.ker (AddMonoidHom.id A) (by simpa using h)
  have hm : Surjective m := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(a : A ⧸ f.ker), rfl⟩
  obtain ⟨j, hj⟩ := exists_injective_of_surjective m hm
  exact ⟨(QuotientAddGroup.quotientKerEquivRange f).toAddMonoidHom.comp
      (j.comp (QuotientAddGroup.quotientKerEquivRange g).symm.toAddMonoidHom),
    (QuotientAddGroup.quotientKerEquivRange f).injective.comp
      (hj.comp (QuotientAddGroup.quotientKerEquivRange g).symm.injective)⟩

/-! ## The entropy group of a party -/

variable {ι : Type*} [DecidableEq ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)]

/-- The part of `S` at the party `i` alone: the `x : P i` with `Pi.single i x ∈ S`. -/
def loc (S : AddSubgroup (∀ i, P i)) (i : ι) : AddSubgroup (P i) :=
  S.comap (AddMonoidHom.single P i)

theorem mem_loc (S : AddSubgroup (∀ i, P i)) (i : ι) (x : P i) :
    x ∈ loc S i ↔ Pi.single i x ∈ S :=
  Iff.rfl

/-- The coordinate `i` of an element of `S`, modulo the part of `S` at the party `i` alone. -/
def readAt (S : AddSubgroup (∀ i, P i)) (i : ι) : S →+ P i ⧸ loc S i :=
  (QuotientAddGroup.mk' (loc S i)).comp ((Pi.evalAddMonoidHom P i).comp S.subtype)

theorem readAt_eq_zero_iff (S : AddSubgroup (∀ i, P i)) (i : ι) (s : S) :
    readAt S i s = 0 ↔ Pi.single i ((s : ∀ k, P k) i) ∈ S := by
  change (((s : ∀ k, P k) i : P i) : P i ⧸ loc S i) = 0 ↔ (s : ∀ k, P k) i ∈ loc S i
  exact QuotientAddGroup.eq_zero_iff _

/-- **The entropy group of the party `i`**: the projection of `S` to the party `i` modulo the
part of `S` at `i` alone. -/
def entropyGroup (S : AddSubgroup (∀ i, P i)) (i : ι) : AddSubgroup (P i ⧸ loc S i) :=
  (readAt S i).range

/-- The readings of `S` at all the parties other than `i`. -/
def readOff (S : AddSubgroup (∀ i, P i)) (i : ι) :
    S →+ ((j : {j : ι // j ≠ i}) → entropyGroup S j.1) :=
  AddMonoidHom.pi fun j => (readAt S j.1).rangeRestrict

theorem readOff_apply_coe (S : AddSubgroup (∀ i, P i)) (i : ι) (s : S)
    (j : {j : ι // j ≠ i}) :
    ((readOff S i s j : entropyGroup S j.1) : P j.1 ⧸ loc S j.1) = readAt S j.1 s :=
  rfl

/-- An element of `S` whose coordinates at all the parties other than `i` are local is local
at `i`. -/
theorem single_mem_of_others [Finite ι] (S : AddSubgroup (∀ i, P i)) (i : ι) {s : ∀ k, P k}
    (hs : s ∈ S) (h : ∀ j, j ≠ i → Pi.single j (s j) ∈ S) : Pi.single i (s i) ∈ S := by
  cases nonempty_fintype ι
  have hsum : Pi.single i (s i) + ∑ j ∈ Finset.univ.erase i, Pi.single j (s j) = s :=
    (Finset.add_sum_erase Finset.univ (fun j => Pi.single j (s j)) (Finset.mem_univ i)).trans
      (Finset.univ_sum_single s)
  have hrest : ∑ j ∈ Finset.univ.erase i, Pi.single j (s j) ∈ S :=
    S.sum_mem fun j hj => h j (Finset.ne_of_mem_erase hj)
  have hsub : Pi.single i (s i) = s - ∑ j ∈ Finset.univ.erase i, Pi.single j (s j) :=
    eq_sub_of_add_eq hsum
  rw [hsub]
  exact S.sub_mem hs hrest

/-- The kernel of the readings at the other parties lies in the kernel of the reading at `i`. -/
theorem ker_readOff_le [Finite ι] (S : AddSubgroup (∀ i, P i)) (i : ι) :
    (readOff S i).ker ≤ (readAt S i).ker := by
  intro s hs
  rw [AddMonoidHom.mem_ker] at hs ⊢
  have h1 : ∀ j, j ≠ i → Pi.single j ((s : ∀ k, P k) j) ∈ S := by
    intro j hj
    have h2 : readOff S i s ⟨j, hj⟩ = 0 := congrFun hs ⟨j, hj⟩
    have h3 : readAt S j s = 0 := by
      rw [← readOff_apply_coe S i s ⟨j, hj⟩, h2]
      rfl
    exact (readAt_eq_zero_iff S j s).mp h3
  exact (readAt_eq_zero_iff S i s).mpr (single_mem_of_others S i s.2 h1)

/-- **The law.** For every subgroup `S` of a finite product of finite abelian groups, the
entropy group of a party is isomorphic to a subgroup of the product of the entropy groups of
the other parties. -/
theorem entropyGroup_embeds [Finite ι] [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i))
    (i : ι) :
    ∃ f : entropyGroup S i →+ ((j : {j : ι // j ≠ i}) → entropyGroup S j.1), Injective f := by
  obtain ⟨j, hj⟩ := exists_injective_range_of_ker_le (readOff S i) (readAt S i)
    (ker_readOff_le S i)
  exact ⟨(readOff S i).range.subtype.comp j, Subtype.val_injective.comp hj⟩

/-- The order of the entropy group of a party is at most the product of the orders of the
entropy groups of the others. -/
theorem card_entropyGroup_le [Fintype ι] [∀ i, Finite (P i)] (S : AddSubgroup (∀ i, P i))
    (i : ι) :
    Nat.card (entropyGroup S i) ≤ ∏ j : {j : ι // j ≠ i}, Nat.card (entropyGroup S j.1) := by
  obtain ⟨f, hf⟩ := entropyGroup_embeds S i
  exact (Nat.card_le_card_of_injective f hf).trans (le_of_eq Nat.card_pi)

/-- With two parties the order at one is at most the order at the other. -/
theorem card_entropyGroup_le_of_two [Finite ι] [∀ i, Finite (P i)]
    (S : AddSubgroup (∀ i, P i)) {i j : ι} (hij : j ≠ i) (h : ∀ k, k = i ∨ k = j) :
    Nat.card (entropyGroup S i) ≤ Nat.card (entropyGroup S j) := by
  cases nonempty_fintype ι
  refine (card_entropyGroup_le S i).trans (le_of_eq ?_)
  exact Fintype.prod_eq_single (⟨j, hij⟩ : {k : ι // k ≠ i}) fun k hk =>
    absurd (Subtype.ext ((h k.1).resolve_left k.2)) hk

/-- With two parties the two entropy groups have the same order. -/
theorem card_entropyGroup_eq_of_two [Finite ι] [∀ i, Finite (P i)]
    (S : AddSubgroup (∀ i, P i)) {i j : ι} (hij : j ≠ i) (h : ∀ k, k = i ∨ k = j) :
    Nat.card (entropyGroup S i) = Nat.card (entropyGroup S j) :=
  le_antisymm (card_entropyGroup_le_of_two S hij h)
    (card_entropyGroup_le_of_two S hij.symm fun k => (h k).symm)

/-! ## The control and a known answer -/

/-- **The control.** `ℤ/4` has the order of `(ℤ/2)²` and is not isomorphic to a subgroup of it:
an inequality of the orders does not give the embedding. -/
theorem zmod_four_not_embeds (f : ZMod 4 →+ ZMod 2 × ZMod 2) : ¬ Injective f := by
  intro hf
  have hv : ∀ v : ZMod 2 × ZMod 2, v + v = 0 := by decide
  have h2 : f 2 = 0 := by
    have h11 : (2 : ZMod 4) = 1 + 1 := by decide
    rw [h11, map_add]
    exact hv (f 1)
  have h0 : (2 : ZMod 4) = 0 := hf (h2.trans (map_zero f).symm)
  exact absurd h0 (by decide)

/-- The orders of the two groups of the control are equal. -/
theorem card_zmod_four_eq : Nat.card (ZMod 4) = Nat.card (ZMod 2 × ZMod 2) := by
  simp

/-- The group of the pair over `ℤ/2`: the configurations with equal coordinates. -/
def bell : AddSubgroup (Fin 2 → ZMod 2) where
  carrier := {x | x 0 = x 1}
  add_mem' := fun {a b} ha hb => by
    change (a + b) 0 = (a + b) 1
    rw [Pi.add_apply, Pi.add_apply, show a 0 = a 1 from ha, show b 0 = b 1 from hb]
  zero_mem' := rfl
  neg_mem' := fun {a} ha => by
    change (-a) 0 = (-a) 1
    rw [Pi.neg_apply, Pi.neg_apply, show a 0 = a 1 from ha]

/-- **A known answer.** The entropy group of a party of the pair over `ℤ/2` is not trivial. -/
theorem bell_entropyGroup_ne_bot : entropyGroup bell 0 ≠ ⊥ := by
  intro h
  have hmem : (fun _ : Fin 2 => (1 : ZMod 2)) ∈ bell := rfl
  have h1 : readAt bell 0 ⟨_, hmem⟩ ∈ entropyGroup bell 0 := AddMonoidHom.mem_range.mpr ⟨_, rfl⟩
  rw [h, AddSubgroup.mem_bot, readAt_eq_zero_iff] at h1
  have h2 : (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2) 0 =
      (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2) 1 := h1
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at h2
  exact absurd h2 (by decide)

end Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers
