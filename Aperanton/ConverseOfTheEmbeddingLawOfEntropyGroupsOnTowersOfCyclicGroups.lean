/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FreeTupleOfEntropyGroupsOccursIffEachRankIsAtMostTheSumOfTheOthers

/-!
# The converse of the embedding law of entropy groups on towers of cyclic groups

WHAT IT BINDS. The objects of the roots
`EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers` (a subgroup `S` of a
finite product of abelian groups, `loc S i`, `entropyGroup S i`, and the law: the entropy group
of a party is isomorphic to a subgroup of the product of the entropy groups of the others) and
`FreeTupleOfEntropyGroupsOccursIffEachRankIsAtMostTheSumOfTheOthers` (the converse on the free
tuples). Here the tuples are towers: for a base `q ≠ 0` and exponents `a i x`, `x : Fin D`, the
party `i` holds the group `∏ x, ℤ / q ^ (a i x)`. For `q` a prime these are, up to isomorphism,
all the tuples of finite abelian `q`-groups; a tower is free when its exponents are equal, and
`ℤ/4`, `(ℤ/2)²`, `ℤ/4` is a tuple of towers that is not free.

WHAT IT PROVES.
* `total`, `others`, `sumKer`, `nonempty_addEquiv_entropyGroup_sumKer`: THE KERNEL OF A SUM.
  For homomorphisms `φ i : H i →+ E`, every one injective, such that for every `i` the images
  of the parties other than `i` make up `E`, the entropy group at every party `i` of the kernel
  of `(h i) ↦ ∑ i, φ i (h i)` is isomorphic to `H i`.
* `mulEmb`, `mulEmb_injective`, `tiltHom`, `tiltHom_one`: multiplication by `q ^ (e - a)` from
  `ℤ / q ^ a` into `ℤ / q ^ e`, injective; the reduction `ℤ / q ^ b → ℤ / q ^ c` for `c ≤ b`.
* `ht`, `NeedyFor`, `emb`, `emb_injective`: `ht a x` is the greatest exponent of the column `x`;
  `NeedyFor a i x` says that the party `i` alone reaches it; `emb` maps the tower of a party
  into the tower of the heights `∏ x, ℤ / q ^ (ht a x)`: column by column by `mulEmb`, and, in
  a column that is tilted to that party, by adding the reduction of one earlier entry.
* `single_one_mem_range_others`, `exists_others_eq`: under the five conditions on the tilted
  columns, the images of the parties other than `i` make up the tower of the heights.
* `exists_anchor`, `exists_donor`, `exists_scheme`: THE COUNT. If the exponents of every party
  fall along the columns and, at every level `b ≥ 1`, the entries of a party of exponent at
  least `b` are at most as many as those of the other parties, the tilted columns can be
  chosen: a column where `i` alone reaches the height `b` has at least as many entries of the
  other parties of exponent at least `b`, all in earlier columns, as there are earlier columns
  and one more.
* `exists_subgroup_entropyGroup_tower`: THE CONVERSE ON THE TOWERS. Under those two hypotheses
  there is a subgroup of the product of the towers whose entropy group at every party is
  isomorphic to the tower of that party.
* `exists_subgroup_entropyGroup_exTower`, `exControl_level_count_fails`: the towers `ℤ/4`,
  `(ℤ/2)²`, `ℤ/4` are the entropy groups of a subgroup; for `ℤ/4`, `(ℤ/2)²`, `0` the count
  fails at the level two.

THE PROOF. In the tower of the heights the party `j` is placed column by column. In a column
where two parties reach the height, the unit of the column is the image of a unit of either. In
a column `x` where `i` alone reaches the height `b`, one entry `(j, y)` of another party, of
exponent at least `b`, in an earlier column, is tilted: the image of its unit gets the unit of
the column `x` added. The entry is chosen outside the entries already used for the party `i` in
the earlier columns (one for each earlier column: the entry of a party other than `i` that
reaches the height there, or the entry tilted to that column); the count leaves one. With `i`
left out, the units of the columns where another party reaches the height are found from the
last column down, then the units of the columns where `i` alone reaches it from the first one
up; with the units, every element. The maps are injective because a tilted column takes its
entry from an earlier one.

THE FIELD IT WORKS TOWARDS. It is no step of the chain of the lattice gauge theory. It is the
converse of the law of the first root named above for the tuples that are not free. That the
count at every level follows from the embeddings of that law, and the passage from the towers
of one base to all finite abelian groups, are not among the statements of this module.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups

open Function
open Aperanton.EntropyGroupOfAPartyEmbedsInTheProductOfTheEntropyGroupsOfTheOthers
open Aperanton.FreeTupleOfEntropyGroupsOccursIffEachRankIsAtMostTheSumOfTheOthers

/-! ## The kernel of a sum -/

section KernelOfSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  {E : Type*} [AddCommGroup E] (φ : ∀ i, H i →+ E)

/-- The sum of the images of the parties. -/
def total : (∀ i, H i) →+ E :=
  ∑ i, (φ i).comp (Pi.evalAddMonoidHom H i)

/-- The sum of the images of the parties other than `i`. -/
def others (i : ι) : (∀ i, H i) →+ E :=
  ∑ j ∈ Finset.univ.erase i, (φ j).comp (Pi.evalAddMonoidHom H j)

omit [DecidableEq ι] in
theorem total_apply (z : ∀ i, H i) : total φ z = ∑ i, φ i (z i) := by
  rw [total, AddMonoidHom.finsetSum_apply]
  rfl

theorem others_apply (i : ι) (z : ∀ i, H i) :
    others φ i z = ∑ j ∈ Finset.univ.erase i, φ j (z j) := by
  rw [others, AddMonoidHom.finsetSum_apply]
  rfl

theorem total_single (i : ι) (w : H i) : total φ (Pi.single i w) = φ i w := by
  rw [total_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem others_single (i j : ι) (hj : j ≠ i) (w : H j) :
    others φ i (Pi.single j w) = φ j w := by
  rw [others_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · intro h
    exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h

theorem total_eq_add_others (i : ι) (z : ∀ i, H i) :
    total φ z = φ i (z i) + others φ i z := by
  rw [total_apply, others_apply]
  exact (Finset.add_sum_erase Finset.univ (fun j => φ j (z j)) (Finset.mem_univ i)).symm

/-- The kernel of the sum of the images. -/
def sumKer : AddSubgroup (∀ i, H i) :=
  (total φ).ker

/-- If `φ i` is injective, no element of the kernel other than zero lives at `i` alone. -/
theorem loc_sumKer_eq_bot (i : ι) (hinj : Injective (φ i)) : loc (sumKer φ) i = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [AddSubgroup.mem_bot]
  have h1 : total φ (Pi.single i w) = 0 :=
    AddMonoidHom.mem_ker.mp ((mem_loc (sumKer φ) i w).mp hw)
  rw [total_single] at h1
  exact hinj (h1.trans (map_zero (φ i)).symm)

/-- If the images of the other parties make up `E`, every element of `H i` is the coordinate
of an element of the kernel. -/
theorem exists_mem_sumKer_apply_eq (i : ι)
    (hgen : ∀ v : E, ∃ z : ∀ j, H j, others φ i z = v) (y : H i) :
    ∃ s ∈ sumKer φ, s i = y := by
  obtain ⟨z, hz⟩ := hgen (φ i y)
  have h2 : others φ i (Function.update (-z) i y) = others φ i (-z) := by
    rw [others_apply, others_apply]
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  refine ⟨Function.update (-z) i y, AddMonoidHom.mem_ker.mpr ?_, Function.update_self i y (-z)⟩
  rw [total_eq_add_others φ i, Function.update_self, h2, map_neg, hz, add_neg_cancel]

/-- **The kernel of a sum.** If every `φ i : H i →+ E` is injective and, for every `i`, the
images of the parties other than `i` make up `E`, the entropy group of every party `i` of the
kernel of the sum is isomorphic to `H i`. -/
theorem nonempty_addEquiv_entropyGroup_sumKer (hinj : ∀ i, Injective (φ i))
    (hgen : ∀ i, ∀ v : E, ∃ z : ∀ j, H j, others φ i z = v) (i : ι) :
    Nonempty (H i ≃+ entropyGroup (sumKer φ) i) :=
  nonempty_addEquiv_entropyGroup (sumKer φ) i (exists_mem_sumKer_apply_eq φ i (hgen i))
    (loc_sumKer_eq_bot φ i (hinj i))

end KernelOfSum

/-! ## The maps between the cyclic groups of one base -/

section Maps

variable (q : ℕ)

/-- Multiplication by `q ^ (e - a)`, from `ℤ / q ^ a` into `ℤ / q ^ e`. -/
def mulEmb (a e : ℕ) (h : a ≤ e) : ZMod (q ^ a) →+ ZMod (q ^ e) :=
  ZMod.lift (q ^ a) ⟨zmultiplesHom (ZMod (q ^ e)) ((q : ZMod (q ^ e)) ^ (e - a)), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, Nat.cast_pow, ← pow_add,
      Nat.add_sub_cancel' h, ← Nat.cast_pow, ZMod.natCast_self]⟩

theorem mulEmb_natCast (a e : ℕ) (h : a ≤ e) (k : ℕ) :
    mulEmb q a e h (k : ZMod (q ^ a)) = (k : ZMod (q ^ e)) * (q : ZMod (q ^ e)) ^ (e - a) := by
  have h1 : (k : ZMod (q ^ a)) = ((k : ℤ) : ZMod (q ^ a)) := (Int.cast_natCast k).symm
  rw [h1, mulEmb, ZMod.lift_coe]
  exact (natCast_zsmul _ k).trans (nsmul_eq_mul k _)

theorem mulEmb_one (a e : ℕ) (h : a ≤ e) :
    mulEmb q a e h 1 = (q : ZMod (q ^ e)) ^ (e - a) := by
  have h1 := mulEmb_natCast q a e h 1
  rwa [Nat.cast_one, Nat.cast_one, one_mul] at h1

/-- The reduction `ℤ / q ^ b → ℤ / q ^ c` when `c ≤ b`, and zero otherwise. -/
def tiltHom (b c : ℕ) : ZMod (q ^ b) →+ ZMod (q ^ c) :=
  if h : c ≤ b then (ZMod.castHom (pow_dvd_pow q h) (ZMod (q ^ c))).toAddMonoidHom else 0

theorem tiltHom_one {b c : ℕ} (h : c ≤ b) : tiltHom q b c 1 = 1 := by
  have h1 : tiltHom q b c =
      (ZMod.castHom (pow_dvd_pow q h) (ZMod (q ^ c))).toAddMonoidHom := by
    simp only [tiltHom, h, ↓reduceDIte]
  rw [h1]
  exact map_one (ZMod.castHom (pow_dvd_pow q h) (ZMod (q ^ c)))

variable [NeZero q]

theorem mulEmb_apply (a e : ℕ) (h : a ≤ e) (t : ZMod (q ^ a)) :
    mulEmb q a e h t = (t.val : ZMod (q ^ e)) * (q : ZMod (q ^ e)) ^ (e - a) := by
  have h1 := mulEmb_natCast q a e h t.val
  rwa [ZMod.natCast_zmod_val] at h1

theorem mulEmb_injective (a e : ℕ) (h : a ≤ e) : Injective (mulEmb q a e h) := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  rw [mulEmb_apply, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at ht
  have h1 : q ^ a * q ^ (e - a) ∣ t.val * q ^ (e - a) := by
    rwa [← pow_add, Nat.add_sub_cancel' h]
  have h2 : q ^ a ∣ t.val :=
    Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (NeZero.ne _)) h1
  exact (ZMod.val_eq_zero t).mp (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt t))

end Maps

/-! ## The towers and their maps into the tower of the heights -/

section Towers

variable (q : ℕ) {ι : Type*} [Fintype ι] {D : ℕ} (a : ι → Fin D → ℕ)

/-- The height of the column `x`: the greatest exponent of a party there. -/
def ht (x : Fin D) : ℕ :=
  Finset.univ.sup fun j => a j x

theorem le_ht (j : ι) (x : Fin D) : a j x ≤ ht a x :=
  Finset.le_sup (f := fun j => a j x) (Finset.mem_univ j)

/-- The party `i` alone reaches the height of the column `x`, and the height is not zero. -/
def NeedyFor (i : ι) (x : Fin D) : Prop :=
  0 < ht a x ∧ ∀ j, j ≠ i → a j x < ht a x

theorem needyFor_eq_ht {i : ι} {x : Fin D} (h : NeedyFor a i x) : a i x = ht a x := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun j => a j x
  have h4 : ht a x = a j x := hj
  by_cases hji : j = i
  · rw [h4, hji]
  · have h3 : a j x < ht a x := h.2 j hji
    omega

theorem needyFor_unique {i i' : ι} {x : Fin D} (h : NeedyFor a i x) (h' : NeedyFor a i' x) :
    i = i' := by
  by_contra hne
  have h1 : a i x < ht a x := h'.2 i hne
  have h2 : a i x = ht a x := needyFor_eq_ht a h
  omega

variable (N : Fin D → Prop) [DecidablePred N] (δ : Fin D → ι × Fin D) [DecidableEq ι]

/-- The map of the tower of the party `j` into the tower of the heights: in the column `x` the
entry of `x` times `q ^ (ht a x - a j x)`, and, if the column `x` is tilted to the party `j`,
the reduction of the entry of the column `(δ x).2`. -/
def emb (j : ι) : (∀ x : Fin D, ZMod (q ^ a j x)) →+ ∀ x : Fin D, ZMod (q ^ ht a x) where
  toFun h x := mulEmb q (a j x) (ht a x) (le_ht a j x) (h x) +
    if N x ∧ (δ x).1 = j then tiltHom q (a j (δ x).2) (ht a x) (h (δ x).2) else 0
  map_zero' := by
    funext x
    simp
  map_add' h h' := by
    funext x
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel

theorem emb_apply (j : ι) (h : ∀ x : Fin D, ZMod (q ^ a j x)) (x : Fin D) :
    emb q a N δ j h x = mulEmb q (a j x) (ht a x) (le_ht a j x) (h x) +
      if N x ∧ (δ x).1 = j then tiltHom q (a j (δ x).2) (ht a x) (h (δ x).2) else 0 :=
  rfl

variable [NeZero q]

/-- If every tilted column takes its entry from an earlier column, the map of a party is
injective. -/
theorem emb_injective (hlt : ∀ x, N x → (δ x).2 < x) (j : ι) :
    Injective (emb q a N δ j) := by
  refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
  have key : ∀ n : ℕ, ∀ y : Fin D, y.val = n → h y = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy
      have h1 : emb q a N δ j h y = 0 := by
        rw [hh]
        rfl
      rw [emb_apply] at h1
      have h2 : (if N y ∧ (δ y).1 = j then
          tiltHom q (a j (δ y).2) (ht a y) (h (δ y).2) else 0) = 0 := by
        by_cases hc : N y ∧ (δ y).1 = j
        · have h3 : h (δ y).2 = 0 :=
            ih (δ y).2.val ((Fin.lt_def.mp (hlt y hc.1)).trans_eq hy) (δ y).2 rfl
          simp [h3]
        · simp [hc]
      rw [h2, add_zero] at h1
      exact mulEmb_injective q (a j y) (ht a y) (le_ht a j y) (h1.trans (map_zero _).symm)
  funext y
  exact key y.val y rfl

end Towers

/-! ## The columns of the image of a party -/

section Columns

variable (q : ℕ) {ι : Type*} [Fintype ι] {D : ℕ} (a : ι → Fin D → ℕ)

/-- If `g` lies in `M`, its entry in the column `x` is one and its other columns lie in `M`,
the unit of the column `x` lies in `M`. -/
theorem single_one_mem_of_coord (M : AddSubgroup (∀ x : Fin D, ZMod (q ^ ht a x)))
    {g : ∀ x : Fin D, ZMod (q ^ ht a x)} (hg : g ∈ M) (x : Fin D) (hgx : g x = 1)
    (hrest : ∀ x', x' ≠ x → (Pi.single x' (g x') : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ M) :
    (Pi.single x 1 : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ M := by
  have hsum : Pi.single x (g x) + ∑ x' ∈ Finset.univ.erase x, Pi.single x' (g x') = g :=
    (Finset.add_sum_erase Finset.univ (fun x' => Pi.single x' (g x')) (Finset.mem_univ x)).trans
      (Finset.univ_sum_single g)
  have hr : ∑ x' ∈ Finset.univ.erase x, Pi.single x' (g x') ∈ M :=
    M.sum_mem fun x' hx' => hrest x' (Finset.ne_of_mem_erase hx')
  rw [← hgx, eq_sub_of_add_eq hsum]
  exact M.sub_mem hg hr

/-- If the unit of the column `x` lies in `M`, the whole column does. -/
theorem single_mem_of_one [NeZero q] (M : AddSubgroup (∀ x : Fin D, ZMod (q ^ ht a x)))
    (x : Fin D) (h1 : (Pi.single x 1 : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ M)
    (c : ZMod (q ^ ht a x)) : (Pi.single x c : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ M := by
  have h2 : (Pi.single x c : ∀ x : Fin D, ZMod (q ^ ht a x)) =
      c.val • (Pi.single x 1 : ∀ x : Fin D, ZMod (q ^ ht a x)) :=
    calc (Pi.single x c : ∀ x : Fin D, ZMod (q ^ ht a x))
        = Pi.single x (c.val • (1 : ZMod (q ^ ht a x))) := by
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      _ = c.val • Pi.single x 1 :=
          map_nsmul (AddMonoidHom.single (fun x : Fin D => ZMod (q ^ ht a x)) x) c.val 1
  rw [h2]
  exact M.nsmul_mem h1 c.val

variable (N : Fin D → Prop) [DecidablePred N] (δ : Fin D → ι × Fin D) [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem tilt_single_one (j : ι) (y w : Fin D) (c : ℕ) (hw : w = y) (hle : c ≤ a j y) :
    tiltHom q (a j w) c ((Pi.single y 1 : ∀ x : Fin D, ZMod (q ^ a j x)) w) = 1 := by
  subst hw
  rw [Pi.single_eq_same]
  exact tiltHom_one q hle

/-- The entry in its own column of the image of the unit of the column `y` of the party `j`. -/
theorem emb_single_same (hlt : ∀ x, N x → (δ x).2 < x) (j : ι) (y : Fin D) :
    emb q a N δ j (Pi.single y 1) y = (q : ZMod (q ^ ht a y)) ^ (ht a y - a j y) := by
  have h2 : (if N y ∧ (δ y).1 = j then tiltHom q (a j (δ y).2) (ht a y)
      ((Pi.single y 1 : ∀ x : Fin D, ZMod (q ^ a j x)) (δ y).2) else 0) = 0 := by
    by_cases hc : N y ∧ (δ y).1 = j
    · simp [Pi.single_eq_of_ne (hlt y hc.1).ne]
    · simp [hc]
  rw [emb_apply, h2, add_zero, Pi.single_eq_same, mulEmb_one]

/-- The entry in another column is zero unless that column is tilted to `(j, y)`. -/
theorem emb_single_eq_zero (j : ι) (y x : Fin D) (hxy : x ≠ y)
    (h : ¬(N x ∧ δ x = (j, y))) : emb q a N δ j (Pi.single y 1) x = 0 := by
  rw [emb_apply, Pi.single_eq_of_ne hxy, map_zero, zero_add]
  by_cases hc : N x ∧ (δ x).1 = j
  · have h3 : (δ x).2 ≠ y := fun h4 => h ⟨hc.1, Prod.ext hc.2 h4⟩
    simp [Pi.single_eq_of_ne h3]
  · simp [hc]

/-- The entry in a column tilted to `(j, y)` is one. -/
theorem emb_single_eq_one (j : ι) (y x : Fin D) (hxy : x ≠ y) (hN : N x)
    (hδ : δ x = (j, y)) (hle : ht a x ≤ a j y) : emb q a N δ j (Pi.single y 1) x = 1 := by
  have h1 : (δ x).1 = j := by rw [hδ]
  have h2 : (δ x).2 = y := by rw [hδ]
  rw [emb_apply, Pi.single_eq_of_ne hxy, map_zero, zero_add]
  split_ifs with hc
  · exact tilt_single_one q a j y (δ x).2 (ht a x) h2 hle
  · exact absurd ⟨hN, h1⟩ hc

end Columns

/-! ## The images of all the parties but one make up the tower of the heights -/

section Generation

variable (q : ℕ) [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
  (a : ι → Fin D → ℕ) (N : Fin D → Prop) [DecidablePred N] (δ : Fin D → ι × Fin D)

/-- The images of the parties other than `i` hold the unit of every column. -/
theorem single_one_mem_range_others (anc : ι → Fin D → ι)
    (hN : ∀ x, N x ↔ ∃ i, NeedyFor a i x)
    (hanc : ∀ i x, 0 < ht a x → ¬NeedyFor a i x → anc i x ≠ i ∧ a (anc i x) x = ht a x)
    (hδ : ∀ i x, NeedyFor a i x →
      (δ x).1 ≠ i ∧ ht a x ≤ a (δ x).1 (δ x).2 ∧ (δ x).2 < x)
    (hinj : ∀ i x x', NeedyFor a i x → NeedyFor a i x' → x' ≠ x → δ x ≠ δ x')
    (havoid : ∀ i x x', NeedyFor a i x → ¬NeedyFor a i x' → δ x ≠ (anc i x', x'))
    (i : ι) (x : Fin D) :
    (Pi.single x 1 : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ (others (emb q a N δ) i).range := by
  have hlt : ∀ x, N x → (δ x).2 < x := fun x hx => by
    obtain ⟨i', hi'⟩ := (hN x).mp hx
    exact (hδ i' x hi').2.2
  have hmem : ∀ j, j ≠ i → ∀ w : ∀ x : Fin D, ZMod (q ^ a j x),
      emb q a N δ j w ∈ (others (emb q a N δ) i).range := fun j hj w =>
    AddMonoidHom.mem_range.mpr ⟨Pi.single j w, others_single (emb q a N δ) i j hj w⟩
  have step1 : ∀ n : ℕ, ∀ x : Fin D, D - 1 - x.val = n → ¬NeedyFor a i x →
      (Pi.single x 1 : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ (others (emb q a N δ) i).range := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hnx
      by_cases h0 : ht a x = 0
      · have h1 : (1 : ZMod (q ^ ht a x)) = 0 := by
          have h2 := (ZMod.natCast_eq_zero_iff 1 (q ^ ht a x)).mpr (by simp [h0])
          rwa [Nat.cast_one] at h2
        rw [h1, Pi.single_zero]
        exact AddSubgroup.zero_mem _
      · obtain ⟨hne, hmax⟩ := hanc i x (Nat.pos_of_ne_zero h0) hnx
        refine single_one_mem_of_coord q a _ (hmem (anc i x) hne (Pi.single x 1)) x ?_ ?_
        · rw [emb_single_same q a N δ hlt, hmax, Nat.sub_self, pow_zero]
        · intro x' hx'
          by_cases hc : N x' ∧ δ x' = (anc i x, x)
          · obtain ⟨i', hi'⟩ := (hN x').mp hc.1
            have hii : ¬NeedyFor a i x' := fun h => havoid i x' x h hnx hc.2
            have hxx : x < x' := by
              have h5 := (hδ i' x' hi').2.2
              rw [hc.2] at h5
              exact h5
            have hlt2 : D - 1 - x'.val < n := by
              have h6 := x'.isLt
              have h7 := Fin.lt_def.mp hxx
              omega
            exact single_mem_of_one q a _ x' (ih (D - 1 - x'.val) hlt2 x' rfl hii) _
          · rw [emb_single_eq_zero q a N δ (anc i x) x x' hx' hc, Pi.single_zero]
            exact AddSubgroup.zero_mem _
  have step2 : ∀ n : ℕ, ∀ x : Fin D, x.val = n → NeedyFor a i x →
      (Pi.single x 1 : ∀ x : Fin D, ZMod (q ^ ht a x)) ∈ (others (emb q a N δ) i).range := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hnx
      obtain ⟨hne, hle, hlt'⟩ := hδ i x hnx
      refine single_one_mem_of_coord q a _ (hmem (δ x).1 hne (Pi.single (δ x).2 1)) x ?_ ?_
      · exact emb_single_eq_one q a N δ (δ x).1 (δ x).2 x hlt'.ne' ((hN x).mpr ⟨i, hnx⟩)
          rfl hle
      · intro x' hx'
        by_cases hy : x' = (δ x).2
        · rw [hy]
          refine single_mem_of_one q a _ (δ x).2 ?_ _
          by_cases hn2 : NeedyFor a i (δ x).2
          · exact ih (δ x).2.val ((Fin.lt_def.mp hlt').trans_eq hx) (δ x).2 rfl hn2
          · exact step1 _ (δ x).2 rfl hn2
        · by_cases hc : N x' ∧ δ x' = ((δ x).1, (δ x).2)
          · have hii : ¬NeedyFor a i x' := fun h => hinj i x x' hnx h hx' hc.2.symm
            exact single_mem_of_one q a _ x' (step1 _ x' rfl hii) _
          · rw [emb_single_eq_zero q a N δ (δ x).1 (δ x).2 x' hy hc, Pi.single_zero]
            exact AddSubgroup.zero_mem _
  by_cases hnx : NeedyFor a i x
  · exact step2 x.val x rfl hnx
  · exact step1 _ x rfl hnx

/-- **The images of the parties other than `i` make up the tower of the heights.** -/
theorem exists_others_eq (anc : ι → Fin D → ι)
    (hN : ∀ x, N x ↔ ∃ i, NeedyFor a i x)
    (hanc : ∀ i x, 0 < ht a x → ¬NeedyFor a i x → anc i x ≠ i ∧ a (anc i x) x = ht a x)
    (hδ : ∀ i x, NeedyFor a i x →
      (δ x).1 ≠ i ∧ ht a x ≤ a (δ x).1 (δ x).2 ∧ (δ x).2 < x)
    (hinj : ∀ i x x', NeedyFor a i x → NeedyFor a i x' → x' ≠ x → δ x ≠ δ x')
    (havoid : ∀ i x x', NeedyFor a i x → ¬NeedyFor a i x' → δ x ≠ (anc i x', x'))
    (i : ι) (v : ∀ x : Fin D, ZMod (q ^ ht a x)) :
    ∃ z : ∀ j, ∀ x : Fin D, ZMod (q ^ a j x), others (emb q a N δ) i z = v := by
  have h1 : ∑ x, Pi.single x (v x) ∈ (others (emb q a N δ) i).range :=
    AddSubgroup.sum_mem _ fun x _ => single_mem_of_one q a _ x
      (single_one_mem_range_others q a N δ anc hN hanc hδ hinj havoid i x) (v x)
  rw [Finset.univ_sum_single] at h1
  exact AddMonoidHom.mem_range.mp h1

end Generation

/-! ## The choice of the tilted columns -/

section Scheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ} (a : ι → Fin D → ℕ)

omit [DecidableEq ι] in
/-- Where the party `i` does not alone reach the height, another party reaches it. -/
theorem exists_anchor (i : ι) (x : Fin D) (h0 : 0 < ht a x) (hn : ¬NeedyFor a i x) :
    ∃ j, j ≠ i ∧ a j x = ht a x := by
  by_contra hcon
  exact hn ⟨h0, fun j hj => lt_of_le_of_ne (le_ht a j x) fun h => hcon ⟨j, hj, h⟩⟩

/-- **The count.** In a column where `i` alone reaches the height, the entries of the other
parties that reach that height are more than the earlier columns. -/
theorem exists_donor (hanti : ∀ i, Antitone (a i))
    (hH : ∀ i b, 0 < b → (Finset.univ.filter fun x => b ≤ a i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card)
    (anc : ι → Fin D → ι) (δ : Fin D → ι × Fin D) (i : ι) (x : Fin D)
    (hn : NeedyFor a i x) :
    ∃ v : ι × Fin D, v.1 ≠ i ∧ ht a x ≤ a v.1 v.2 ∧
      (∀ x', x' < x → NeedyFor a i x' → v ≠ δ x') ∧
      (∀ x', x' < x → ¬NeedyFor a i x' → v ≠ (anc i x', x')) := by
  classical
  let f : Fin D → ι × Fin D := fun x' => if NeedyFor a i x' then δ x' else (anc i x', x')
  have hFcard : ((Finset.Iio x).image f).card ≤ x.val := by
    have h := Finset.card_image_le (s := Finset.Iio x) (f := f)
    rwa [Fin.card_Iio] at h
  have hCcard : x.val + 1 ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ ht a x ≤ a c.1 c.2).card := by
    refine le_trans ?_ (hH i (ht a x) hn.1)
    rw [← Fin.card_Iic]
    refine Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    rw [← needyFor_eq_ht a hn]
    exact hanti i (Finset.mem_Iic.mp hy)
  obtain ⟨v, hvC, hvF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt hFcard (Nat.lt_of_succ_le hCcard))
  obtain ⟨-, hv1, hv2⟩ := Finset.mem_filter.mp hvC
  refine ⟨v, hv1, hv2, fun x' hx' hn' hv => hvF ?_, fun x' hx' hn' hv => hvF ?_⟩
  · exact Finset.mem_image.mpr ⟨x', Finset.mem_Iio.mpr hx', by rw [hv]; simp [f, hn']⟩
  · exact Finset.mem_image.mpr ⟨x', Finset.mem_Iio.mpr hx', by rw [hv]; simp [f, hn']⟩

/-- The tilted columns, chosen column by column. -/
theorem exists_scheme (hanti : ∀ i, Antitone (a i))
    (hH : ∀ i b, 0 < b → (Finset.univ.filter fun x => b ≤ a i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card)
    (anc : ι → Fin D → ι) (i₀ : ι) :
    ∃ δ : Fin D → ι × Fin D, ∀ i x, NeedyFor a i x →
      (δ x).1 ≠ i ∧ ht a x ≤ a (δ x).1 (δ x).2 ∧
      (∀ x', x' < x → NeedyFor a i x' → δ x ≠ δ x') ∧
      (∀ x', x' < x → ¬NeedyFor a i x' → δ x ≠ (anc i x', x')) := by
  have key : ∀ t : ℕ, ∃ δ : Fin D → ι × Fin D, ∀ i x, x.val < t → NeedyFor a i x →
      (δ x).1 ≠ i ∧ ht a x ≤ a (δ x).1 (δ x).2 ∧
      (∀ x', x' < x → NeedyFor a i x' → δ x ≠ δ x') ∧
      (∀ x', x' < x → ¬NeedyFor a i x' → δ x ≠ (anc i x', x')) := by
    intro t
    induction t with
    | zero => exact ⟨fun x => (i₀, x), fun i x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨δ, hδ⟩ := ih
      by_cases ht' : t < D
      · by_cases hex : ∃ i, NeedyFor a i ⟨t, ht'⟩
        · obtain ⟨i₁, hi₁⟩ := hex
          obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_donor a hanti hH anc δ i₁ ⟨t, ht'⟩ hi₁
          refine ⟨Function.update δ ⟨t, ht'⟩ v, fun i x hx hn => ?_⟩
          by_cases hxt : x = ⟨t, ht'⟩
          · subst hxt
            have hii : i = i₁ := needyFor_unique a hn hi₁
            subst hii
            rw [Function.update_self]
            refine ⟨hv1, hv2, fun x' hx' hn' => ?_, fun x' hx' hn' => hv4 x' hx' hn'⟩
            rw [Function.update_of_ne hx'.ne]
            exact hv3 x' hx' hn'
          · have hx2 : x.val < t := by
              have h1 : x.val ≠ t := fun h => hxt (Fin.ext h)
              omega
            obtain ⟨g1, g2, g3, g4⟩ := hδ i x hx2 hn
            rw [Function.update_of_ne hxt]
            refine ⟨g1, g2, fun x' hx' hn' => ?_, g4⟩
            have hne : x' ≠ ⟨t, ht'⟩ := by
              intro h
              have h1 := Fin.lt_def.mp hx'
              have h2 : x'.val = t := congrArg Fin.val h
              omega
            rw [Function.update_of_ne hne]
            exact g3 x' hx' hn'
        · refine ⟨δ, fun i x hx hn => ?_⟩
          by_cases hx2 : x.val < t
          · exact hδ i x hx2 hn
          · have hxe : x = ⟨t, ht'⟩ := Fin.ext (show x.val = t by omega)
            subst hxe
            exact absurd ⟨i, hn⟩ hex
      · refine ⟨δ, fun i x hx hn => hδ i x ?_ hn⟩
        have h1 := x.isLt
        omega
  obtain ⟨δ, hδ⟩ := key D
  exact ⟨δ, fun i x hn => hδ i x x.isLt hn⟩

end Scheme

/-! ## The converse on the towers -/

section Converse

variable (q : ℕ) [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
  (a : ι → Fin D → ℕ)

/-- **The converse of the embedding law on the towers.** Let the exponents `a i x` of every
party fall along the columns, and let, for every party `i` and every level `b ≥ 1`, the number
of the entries of `i` of exponent at least `b` be at most the number of such entries of the
other parties. Then there is a subgroup of the product of the towers `∏ x, ℤ / q ^ (a i x)`
whose entropy group at every party `i` is isomorphic to the tower of `i`. -/
theorem exists_subgroup_entropyGroup_tower (hanti : ∀ i, Antitone (a i))
    (hH : ∀ i b, 0 < b → (Finset.univ.filter fun x => b ≤ a i x).card ≤
      (Finset.univ.filter fun c : ι × Fin D => c.1 ≠ i ∧ b ≤ a c.1 c.2).card) :
    ∃ S : AddSubgroup (∀ i, ∀ x : Fin D, ZMod (q ^ a i x)),
      ∀ i, Nonempty ((∀ x : Fin D, ZMod (q ^ a i x)) ≃+ entropyGroup S i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨⊥, fun i => (hι.false i).elim⟩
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
  exact ⟨sumKer (emb q a N δ), fun i =>
    nonempty_addEquiv_entropyGroup_sumKer (emb q a N δ)
      (fun j => emb_injective q a N δ hlt j)
      (fun i' v => exists_others_eq q a N δ anc (fun _ => Iff.rfl) hanc hδ hinj havoid i' v) i⟩

end Converse

/-! ## A known answer and the control -/

section KnownAnswer

/-- The exponents of the towers `ℤ/4`, `(ℤ/2)²`, `ℤ/4`. -/
def exTower : Fin 3 → Fin 2 → ℕ :=
  ![![2, 0], ![1, 1], ![2, 0]]

theorem exTower_le_two (i : Fin 3) (x : Fin 2) : exTower i x ≤ 2 := by
  have h : ∀ i : Fin 3, ∀ x : Fin 2, exTower i x ≤ 2 := by decide
  exact h i x

theorem exTower_antitone (i : Fin 3) : Antitone (exTower i) := by
  have h : ∀ i : Fin 3, ∀ x y : Fin 2, x ≤ y → exTower i y ≤ exTower i x := by decide
  exact fun x y hxy => h i x y hxy

theorem exTower_level_count (i : Fin 3) (b : ℕ) (hb : 0 < b) :
    (Finset.univ.filter fun x => b ≤ exTower i x).card ≤
      (Finset.univ.filter fun c : Fin 3 × Fin 2 => c.1 ≠ i ∧ b ≤ exTower c.1 c.2).card := by
  rcases Nat.lt_or_ge b 3 with h | h
  · have h12 : ∀ b' : Fin 3, ∀ i : Fin 3, 0 < b'.val →
        (Finset.univ.filter fun x => b'.val ≤ exTower i x).card ≤
          (Finset.univ.filter fun c : Fin 3 × Fin 2 =>
            c.1 ≠ i ∧ b'.val ≤ exTower c.1 c.2).card := by
      decide
    exact h12 ⟨b, h⟩ i hb
  · have h0 : (Finset.univ.filter fun x => b ≤ exTower i x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ => by
        have h2 := exTower_le_two i x
        omega
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _

/-- **A known answer.** The towers `ℤ/4`, `(ℤ/2)²`, `ℤ/4`, which are not free, are the entropy
groups of a subgroup. -/
theorem exists_subgroup_entropyGroup_exTower :
    ∃ S : AddSubgroup (∀ i : Fin 3, ∀ x : Fin 2, ZMod (2 ^ exTower i x)),
      ∀ i, Nonempty ((∀ x : Fin 2, ZMod (2 ^ exTower i x)) ≃+ entropyGroup S i) :=
  exists_subgroup_entropyGroup_tower 2 exTower exTower_antitone exTower_level_count

/-- The exponents of the towers `ℤ/4`, `(ℤ/2)²` and the trivial group. -/
def exControl : Fin 3 → Fin 2 → ℕ :=
  ![![2, 0], ![1, 1], ![0, 0]]

/-- **The control.** For the towers `ℤ/4`, `(ℤ/2)²`, `0` the count fails at the level two: the
party of `ℤ/4` has one entry of exponent two and the other parties have none. -/
theorem exControl_level_count_fails :
    ¬((Finset.univ.filter fun x => 2 ≤ exControl 0 x).card ≤
      (Finset.univ.filter fun c : Fin 3 × Fin 2 =>
        c.1 ≠ 0 ∧ 2 ≤ exControl c.1 c.2).card) := by
  decide

end KnownAnswer

end Aperanton.ConverseOfTheEmbeddingLawOfEntropyGroupsOnTowersOfCyclicGroups
