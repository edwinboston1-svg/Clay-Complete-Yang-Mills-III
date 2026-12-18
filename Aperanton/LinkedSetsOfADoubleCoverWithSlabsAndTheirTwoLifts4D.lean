/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# A double cover with slabs: the sets inside one window, the two lifts of a linked set, and the
# size of the linked sets outside the windows

Namespace `Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D`.

The blocks `F` of a cover lie over the blocks `B` of a base, two over each. Every block of the
cover lies in a slab, a residue modulo `2 n`; every block of the base lies in a slab, a residue
modulo `n`; the exchange of the two blocks over a block of the base moves a block by `n` slabs.
A window is `n - 1` slabs of the cover in a row. A set of blocks is linked by a relation when no
proper nonempty part of it is unrelated to the rest.

## The statements
* `int_eq_of_intCast_eq`: two integers at a distance less than `m` with one residue modulo `m`
  are equal.
* `SlabCover`: the cover. `InWin`, `InDom`: the `n - 1` slabs after a slab, the `n` slabs from a
  slab on. `inDom_add_iff`: of a slab and the slab `n` further on, exactly one lies among the
  `n` slabs from `c` on. `SlabCover.eq_of_inDom`: the projection is injective there.
* `windowSets`: the sets of blocks of the cover inside one window. `liftIn`: the blocks inside
  the window after `c` over a set of blocks of the base.
* `SlabCover.card_filter_image_eq_two`: if related blocks of the base lie in equal or
  neighbouring slabs, a nonempty linked set of blocks of the base that misses a slab is the
  image of exactly two sets inside one window.
* `SlabCover.filter_image_eq_empty_of_meets_every_slab`, `card_ge_of_meets_every_slab`: a set
  that meets every slab is the image of no set inside one window, and it holds at least `n`
  blocks. `SlabCover.card_filter_image`: the two cases together.
* `mem_windowSets_of_linked`: if related blocks of the cover lie in equal or neighbouring slabs,
  a linked set of fewer than `n` blocks of the cover lies inside one window.
  `card_ge_of_linked_of_notMem_windowSets`: a linked set outside the sets of one window holds
  at least `n` blocks.
* `exists_copyEquiv`: a double cover with a domain that holds exactly one point of each fibre is
  two copies of its base, the first copy being the domain.
-/

set_option autoImplicit false

namespace Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D

/-! ## Section 1. Integers and their residues -/

/-- Two integers at a distance less than `m` with one residue modulo `m` are equal. -/
theorem int_eq_of_intCast_eq {m : ℕ} {a b : ℤ} (h : |a - b| < (m : ℤ))
    (e : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd : (m : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp e.symm
  have h0 : a - b = 0 := Int.eq_zero_of_abs_lt_dvd hd h
  omega

/-- `n` is zero modulo `n`. -/
theorem intCast_self_eq_zero (n : ℕ) : (((n : ℕ) : ℤ) : ZMod n) = 0 := by
  rw [Int.cast_natCast]
  exact ZMod.natCast_self n

/-- Twice `n` is zero modulo `2 n`. -/
theorem natCast_add_natCast_eq_zero (n : ℕ) :
    (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  have h := ZMod.natCast_self (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [← two_mul]
  exact h

/-- `n` is not zero modulo `2 n` when `n` is positive. -/
theorem natCast_ne_zero_of_pos {n : ℕ} (hn : 0 < n) : (n : ZMod (2 * n)) ≠ 0 := by
  intro h
  have h1 := (ZMod.natCast_eq_zero_iff n (2 * n)).mp h
  have h2 := Nat.le_of_dvd hn h1
  omega

/-! ## Section 2. The cover, the windows and the `n` slabs from a slab on -/

section Cover

variable {B F : Type*}

/-- **A double cover with slabs.** `π` maps the blocks `F` of the cover onto the blocks `B` of
    the base; `τ` exchanges the two blocks over a block of the base; the slab of a block of the
    cover is a residue modulo `2 n` and the slab of a block of the base a residue modulo `n`;
    `τ` moves a block by `n` slabs; and the slab of the image of a block is the residue of its
    slab modulo `n`. -/
structure SlabCover (n : ℕ) (π : F → B) (τ : F → F) (σb : B → ZMod n)
    (σ : F → ZMod (2 * n)) : Prop where
  proj_tau : ∀ v, π (τ v) = π v
  fib : ∀ v v', π v = π v' → v' = v ∨ v' = τ v
  sur : Function.Surjective π
  slab_tau : ∀ v, σ (τ v) = σ v + (n : ZMod (2 * n))
  slab_proj : ∀ v (k : ℤ), σ v = (k : ZMod (2 * n)) → σb (π v) = (k : ZMod n)

/-- The slab `q` is one of the `n - 1` slabs after the slab `c`. -/
def InWin (n : ℕ) (c q : ZMod (2 * n)) : Prop :=
  ∃ u : ℤ, 0 < u ∧ u < n ∧ q = c + (u : ZMod (2 * n))

/-- The slab `q` is one of the `n` slabs from the slab `c` on. -/
def InDom (n : ℕ) (c q : ZMod (2 * n)) : Prop :=
  ∃ u : ℤ, 0 ≤ u ∧ u < n ∧ q = c + (u : ZMod (2 * n))

theorem InWin.inDom {n : ℕ} {c q : ZMod (2 * n)} (h : InWin n c q) : InDom n c q := by
  obtain ⟨u, h0, h1, e⟩ := h
  exact ⟨u, h0.le, h1, e⟩

/-- A slab and the slab `n` further on do not both lie among the `n` slabs from `c` on. -/
theorem InDom.not_add {n : ℕ} {c q : ZMod (2 * n)} (h : InDom n c q)
    (h' : InDom n c (q + (n : ZMod (2 * n)))) : False := by
  obtain ⟨u, hu0, hun, rfl⟩ := h
  obtain ⟨u', hu0', hun', e⟩ := h'
  have e1 : ((u + (n : ℤ) : ℤ) : ZMod (2 * n)) = ((u' : ℤ) : ZMod (2 * n)) := by
    push_cast
    linear_combination e
  have h2 := int_eq_of_intCast_eq (m := 2 * n)
    (by rw [abs_lt]; push_cast; constructor <;> omega) e1
  omega

/-- Every slab is the slab `c` moved by an integer `r` with `0 ≤ r < 2 n`. -/
theorem exists_offset {n : ℕ} (hn : 0 < n) (c q : ZMod (2 * n)) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 2 * (n : ℤ) ∧ q = c + (r : ZMod (2 * n)) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (q - c)
  have hpos : (0 : ℤ) < ((2 * n : ℕ) : ℤ) := by omega
  refine ⟨k % ((2 * n : ℕ) : ℤ), Int.emod_nonneg _ hpos.ne', ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos k hpos
    omega
  · rw [ZMod.intCast_mod, hk]
    ring

/-- **Of a slab and the slab `n` further on, exactly one lies among the `n` slabs from `c`
    on.** -/
theorem inDom_add_iff {n : ℕ} (hn : 0 < n) (c q : ZMod (2 * n)) :
    InDom n c (q + (n : ZMod (2 * n))) ↔ ¬ InDom n c q := by
  constructor
  · intro h' h
    exact h.not_add h'
  · intro h
    obtain ⟨r, hr0, hr1, rfl⟩ := exists_offset hn c q
    have hrn : (n : ℤ) ≤ r := by
      by_contra hlt
      exact h ⟨r, hr0, not_le.mp hlt, rfl⟩
    refine ⟨r - n, by omega, by omega, ?_⟩
    push_cast
    linear_combination natCast_add_natCast_eq_zero n

/-- **The projection is injective on the blocks in the `n` slabs from a slab on.** -/
theorem SlabCover.eq_of_inDom {n : ℕ} {π : F → B} {τ : F → F} {σb : B → ZMod n}
    {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) {c : ZMod (2 * n)} {v v' : F}
    (hv : InDom n c (σ v)) (hv' : InDom n c (σ v')) (e : π v = π v') : v = v' := by
  rcases h.fib v v' e with h1 | h1
  · exact h1.symm
  · exfalso
    rw [h1, h.slab_tau] at hv'
    exact hv.not_add hv'

/-- Two slabs are equal or next to each other. -/
def Near (m : ℕ) (p q : ZMod m) : Prop :=
  ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ p - q = (d : ZMod m)

theorem Near.symm {m : ℕ} {p q : ZMod m} (h : Near m p q) : Near m q p := by
  obtain ⟨d, h1, h2, e⟩ := h
  refine ⟨-d, by omega, by omega, ?_⟩
  push_cast
  linear_combination -e

/-- **Two blocks of one window whose images lie in equal or neighbouring slabs lie in the
    slabs at the same distance.** -/
theorem SlabCover.offset_sub_eq {n : ℕ} {π : F → B} {τ : F → F} {σb : B → ZMod n}
    {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) {c : ZMod (2 * n)} {v v' : F}
    {u u' d : ℤ} (hu0 : 0 < u) (hun : u < n) (hu0' : 0 < u') (hun' : u' < n)
    (hv : σ v = c + (u : ZMod (2 * n))) (hv' : σ v' = c + (u' : ZMod (2 * n)))
    (hd1 : -1 ≤ d) (hd2 : d ≤ 1) (hd : σb (π v) - σb (π v') = (d : ZMod n)) :
    u - u' = d := by
  obtain ⟨C, rfl⟩ := ZMod.intCast_surjective c
  have e1 : σb (π v) = ((C + u : ℤ) : ZMod n) :=
    h.slab_proj v (C + u) (by rw [hv, Int.cast_add])
  have e2 : σb (π v') = ((C + u' : ℤ) : ZMod n) :=
    h.slab_proj v' (C + u') (by rw [hv', Int.cast_add])
  have e3 : ((u - u' : ℤ) : ZMod n) = ((d : ℤ) : ZMod n) := by
    rw [← hd, e1, e2]
    push_cast
    ring
  exact int_eq_of_intCast_eq (by rw [abs_lt]; constructor <;> omega) e3

/-- Over a block of the base whose slab is not the residue of `C` there is a block of the
    cover in the window after `C`. -/
theorem SlabCover.exists_lift_inWin {n : ℕ} (hn : 0 < n) {π : F → B} {τ : F → F}
    {σb : B → ZMod n} {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) (C : ℤ) {x : B}
    (hx : σb x ≠ (C : ZMod n)) : ∃ v, π v = x ∧ InWin n (C : ZMod (2 * n)) (σ v) := by
  obtain ⟨v₀, rfl⟩ := h.sur x
  obtain ⟨r, hr0, hr1, hr⟩ := exists_offset hn (C : ZMod (2 * n)) (σ v₀)
  have e : σb (π v₀) = ((C + r : ℤ) : ZMod n) :=
    h.slab_proj v₀ (C + r) (by rw [hr, Int.cast_add])
  have hr_ne0 : r ≠ 0 := by
    intro h0
    apply hx
    rw [e, h0, add_zero]
  have hr_nen : r ≠ (n : ℤ) := by
    intro h0
    apply hx
    rw [e, h0, Int.cast_add, intCast_self_eq_zero, add_zero]
  by_cases hlt : r < n
  · exact ⟨v₀, rfl, r, by omega, hlt, hr⟩
  · refine ⟨τ v₀, h.proj_tau v₀, r - n, by omega, by omega, ?_⟩
    rw [h.slab_tau, hr]
    push_cast
    linear_combination natCast_add_natCast_eq_zero n

end Cover

/-! ## Section 3. The sets inside one window and the two lifts of a linked set -/

section Lifts

variable {B F : Type*}

/-- A set of blocks is linked by a relation when no proper nonempty part of it is unrelated
    to the rest. -/
def Linked {V : Type*} [DecidableEq V] (R : V → V → Prop) (X : Finset V) : Prop :=
  ∀ A : Finset V, A ⊆ X → A.Nonempty → (X \ A).Nonempty →
    ∃ a ∈ A, ∃ b ∈ X \ A, R a b ∨ R b a

open Classical in
/-- The sets of blocks of the cover inside one window. -/
noncomputable def windowSets [Fintype F] (n : ℕ) (σ : F → ZMod (2 * n)) : Finset (Finset F) :=
  Finset.univ.filter fun Y ↦ ∃ c : ZMod (2 * n), ∀ v ∈ Y, InWin n c (σ v)

theorem mem_windowSets [Fintype F] {n : ℕ} {σ : F → ZMod (2 * n)} {Y : Finset F} :
    Y ∈ windowSets n σ ↔ ∃ c : ZMod (2 * n), ∀ v ∈ Y, InWin n c (σ v) := by
  classical
  unfold windowSets
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- The blocks of the cover inside the window after `c` over a set of blocks of the base. -/
noncomputable def liftIn [Fintype F] (n : ℕ) (π : F → B) (σ : F → ZMod (2 * n)) (c : ZMod (2 * n))
    (X : Finset B) : Finset F :=
  Finset.univ.filter fun v ↦ π v ∈ X ∧ InWin n c (σ v)

theorem mem_liftIn [Fintype F] {n : ℕ} {π : F → B} {σ : F → ZMod (2 * n)}
    {c : ZMod (2 * n)} {X : Finset B} {v : F} :
    v ∈ liftIn n π σ c X ↔ π v ∈ X ∧ InWin n c (σ v) := by
  classical
  unfold liftIn
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

theorem liftIn_mem_windowSets [Fintype F] {n : ℕ} {π : F → B} {σ : F → ZMod (2 * n)}
    (c : ZMod (2 * n)) (X : Finset B) : liftIn n π σ c X ∈ windowSets n σ :=
  mem_windowSets.mpr ⟨c, fun _ hv ↦ (mem_liftIn.mp hv).2⟩

/-- The image of the blocks in the window after `C` over a set that misses the slab of `C` is
    the set. -/
theorem SlabCover.image_liftIn [Fintype F] [DecidableEq B] {n : ℕ} (hn : 0 < n) {π : F → B}
    {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) (C : ℤ)
    {X : Finset B} (hmiss : ∀ x ∈ X, σb x ≠ (C : ZMod n)) :
    (liftIn n π σ (C : ZMod (2 * n)) X).image π = X := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_liftIn.mp hv).1
  · intro hx
    obtain ⟨v, hv, hw⟩ := h.exists_lift_inWin hn C (hmiss x hx)
    exact ⟨v, mem_liftIn.mpr ⟨by rw [hv]; exact hx, hw⟩, hv⟩

/-- The exchange carries a set inside one window to a set inside one window. -/
theorem SlabCover.image_tau_mem_windowSets [Fintype F] [DecidableEq F] {n : ℕ} {π : F → B}
    {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ)
    {Y : Finset F} (hY : Y ∈ windowSets n σ) : Y.image τ ∈ windowSets n σ := by
  obtain ⟨c, hc⟩ := mem_windowSets.mp hY
  refine mem_windowSets.mpr ⟨c + (n : ZMod (2 * n)), fun v hv ↦ ?_⟩
  obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨u, hu0, hun, hu⟩ := hc v₁ hv₁
  refine ⟨u, hu0, hun, ?_⟩
  rw [h.slab_tau, hu]
  ring

/-- A set and its image under the exchange have one image in the base. -/
theorem SlabCover.image_image_tau [DecidableEq F] [DecidableEq B] {n : ℕ} {π : F → B}
    {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ)
    (Y : Finset F) : (Y.image τ).image π = Y.image π := by
  rw [Finset.image_image]
  exact Finset.image_congr fun v _ ↦ h.proj_tau v

/-- The blocks in the window after `C` over a nonempty set are not their own image under the
    exchange. -/
theorem SlabCover.liftIn_ne_image_tau [Fintype F] [DecidableEq F] {n : ℕ} (hn : 0 < n)
    {π : F → B} {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)}
    (h : SlabCover n π τ σb σ) (C : ℤ) {X : Finset B} (hX : X.Nonempty)
    (hmiss : ∀ x ∈ X, σb x ≠ (C : ZMod n)) :
    liftIn n π σ (C : ZMod (2 * n)) X ≠ (liftIn n π σ (C : ZMod (2 * n)) X).image τ := by
  intro heq
  obtain ⟨x, hx⟩ := hX
  obtain ⟨v, hv, hw⟩ := h.exists_lift_inWin hn C (hmiss x hx)
  have hv1 : v ∈ (liftIn n π σ (C : ZMod (2 * n)) X).image τ := by
    rw [← heq]
    exact mem_liftIn.mpr ⟨by rw [hv]; exact hx, hw⟩
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv1
  have hw' := (mem_liftIn.mp hv').2
  rw [h.slab_tau] at hw
  exact hw'.inDom.not_add hw.inDom

/-- **A set inside one window over a linked set that misses the slab of `C` is the set of the
    blocks in the window after `C` over it, or the image of that set under the exchange.** -/
theorem SlabCover.eq_liftIn_or_eq_image_tau [Fintype F] [DecidableEq F] [DecidableEq B]
    {n : ℕ} (hn : 0 < n) {π : F → B} {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)}
    (h : SlabCover n π τ σb σ) {R : B → B → Prop}
    (hR : ∀ x x', R x x' → Near n (σb x) (σb x')) {X : Finset B} (hlink : Linked R X) (C : ℤ)
    (hmiss : ∀ x ∈ X, σb x ≠ (C : ZMod n)) {Y : Finset F} (hYw : Y ∈ windowSets n σ)
    (hYimg : Y.image π = X) :
    Y = liftIn n π σ (C : ZMod (2 * n)) X ∨
      Y = (liftIn n π σ (C : ZMod (2 * n)) X).image τ := by
  classical
  obtain ⟨c', hc'⟩ := mem_windowSets.mp hYw
  have hinjY : Set.InjOn π (Y : Set F) := fun v hv v' hv' e ↦
    h.eq_of_inDom (hc' v (Finset.mem_coe.mp hv)).inDom (hc' v' (Finset.mem_coe.mp hv')).inDom e
  have hinj1 : Set.InjOn π (liftIn n π σ (C : ZMod (2 * n)) X : Set F) := fun v hv v' hv' e ↦
    h.eq_of_inDom (mem_liftIn.mp (Finset.mem_coe.mp hv)).2.inDom
      (mem_liftIn.mp (Finset.mem_coe.mp hv')).2.inDom e
  have himg1 : (liftIn n π σ (C : ZMod (2 * n)) X).image π = X := h.image_liftIn hn C hmiss
  have hcardY : Y.card = X.card := by
    have h1 := Finset.card_image_of_injOn hinjY
    rw [hYimg] at h1
    exact h1.symm
  have hcard1 : (liftIn n π σ (C : ZMod (2 * n)) X).card = X.card := by
    have h1 := Finset.card_image_of_injOn hinj1
    rw [himg1] at h1
    exact h1.symm
  have hYX : ∀ v ∈ Y, π v ∈ X := by
    intro v hv
    rw [← hYimg]
    exact Finset.mem_image_of_mem π hv
  -- the blocks of `X` whose block in `Y` lies in the window after `C`
  obtain ⟨A, hAdef⟩ : ∃ A : Finset B, A = X.filter fun x ↦
      ∃ v ∈ Y, v ∈ liftIn n π σ (C : ZMod (2 * n)) X ∧ π v = x := ⟨_, rfl⟩
  have hA : ∀ x, x ∈ A ↔
      x ∈ X ∧ ∃ v ∈ Y, v ∈ liftIn n π σ (C : ZMod (2 * n)) X ∧ π v = x := by
    intro x
    rw [hAdef, Finset.mem_filter]
  have hAsub : A ⊆ X := fun x hx ↦ ((hA x).mp hx).1
  by_cases hAX : A = X
  · left
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) (le_of_eq (hcard1.trans hcardY.symm))
    have hx : π v ∈ A := by
      rw [hAX]
      exact hYX v hv
    obtain ⟨v', hv', hv'1, e⟩ := ((hA _).mp hx).2
    have hvv : v' = v := hinjY (Finset.mem_coe.mpr hv') (Finset.mem_coe.mpr hv) e
    rw [← hvv]
    exact hv'1
  · by_cases hA0 : A = ∅
    · right
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
        (Finset.card_image_le.trans (le_of_eq (hcard1.trans hcardY.symm)))
      have hx : π v ∈ (liftIn n π σ (C : ZMod (2 * n)) X).image π := by
        rw [himg1]
        exact hYX v hv
      obtain ⟨v₁, hv₁, e⟩ := Finset.mem_image.mp hx
      rcases h.fib v₁ v e with h1 | h1
      · exfalso
        have hxA : π v ∈ A := (hA _).mpr ⟨hYX v hv, v, hv, by rw [h1]; exact hv₁, rfl⟩
        rw [hA0] at hxA
        exact Finset.notMem_empty _ hxA
      · exact Finset.mem_image.mpr ⟨v₁, hv₁, h1.symm⟩
    · exfalso
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
      have hXA : (X \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
        exact fun hsub ↦ hAX (Finset.Subset.antisymm hAsub hsub)
      obtain ⟨a, ha, b, hb, hab⟩ := hlink A hAsub hAne hXA
      have hnear : Near n (σb a) (σb b) := by
        rcases hab with hab | hab
        · exact hR a b hab
        · exact (hR b a hab).symm
      obtain ⟨d, hd1, hd2, hd⟩ := hnear
      rw [Finset.mem_sdiff] at hb
      obtain ⟨va, hvaY, hva1, hvaa⟩ := ((hA a).mp ha).2
      obtain ⟨vb, hvbY, hvbb⟩ : ∃ vb ∈ Y, π vb = b := by
        have hbY : b ∈ Y.image π := by
          rw [hYimg]
          exact hb.1
        exact Finset.mem_image.mp hbY
      obtain ⟨vb1, hvb1, e⟩ :
          ∃ vb1 ∈ liftIn n π σ (C : ZMod (2 * n)) X, π vb1 = b := by
        have hb1 : b ∈ (liftIn n π σ (C : ZMod (2 * n)) X).image π := by
          rw [himg1]
          exact hb.1
        exact Finset.mem_image.mp hb1
      have hvb : vb = τ vb1 := by
        rcases h.fib vb1 vb (e.trans hvbb.symm) with h1 | h1
        · exfalso
          exact hb.2 ((hA b).mpr ⟨hb.1, vb, hvbY, by rw [h1]; exact hvb1, hvbb⟩)
        · exact h1
      obtain ⟨u, hu0, hun, hu⟩ := hc' va hvaY
      obtain ⟨u', hu0', hun', hu'⟩ := hc' vb hvbY
      obtain ⟨w, hw0, hwn, hw⟩ := (mem_liftIn.mp hva1).2
      obtain ⟨w', hw0', hwn', hw'⟩ := (mem_liftIn.mp hvb1).2
      have k1 : u - u' = d :=
        h.offset_sub_eq hu0 hun hu0' hun' hu hu' hd1 hd2 (by rw [hvaa, hvbb]; exact hd)
      have k2 : w - w' = d :=
        h.offset_sub_eq hw0 hwn hw0' hwn' hw hw' hd1 hd2 (by rw [hvaa, e]; exact hd)
      have e1 : c' + (u : ZMod (2 * n)) = (C : ZMod (2 * n)) + (w : ZMod (2 * n)) :=
        hu.symm.trans hw
      have e2 : c' + (u' : ZMod (2 * n)) =
          (C : ZMod (2 * n)) + (w' : ZMod (2 * n)) + (n : ZMod (2 * n)) := by
        rw [← hu', hvb, h.slab_tau, hw']
      have e3 : ((u - u' : ℤ) : ZMod (2 * n)) = ((w - w' : ℤ) : ZMod (2 * n)) := by
        rw [k1, k2]
      push_cast at e3
      exact natCast_ne_zero_of_pos hn (by linear_combination e1 - e2 - e3)

/-- **THE TWO LIFTS OF A LINKED SET THAT MISSES A SLAB.** If related blocks of the base lie in
    equal or neighbouring slabs, a nonempty linked set `X` of blocks of the base that misses a
    slab is the image of exactly two sets of blocks of the cover inside one window. -/
theorem SlabCover.card_filter_image_eq_two [Fintype F] [DecidableEq B]
    {n : ℕ} (hn : 0 < n) {π : F → B} {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)}
    (h : SlabCover n π τ σb σ) {R : B → B → Prop}
    (hR : ∀ x x', R x x' → Near n (σb x) (σb x')) {X : Finset B} (hX : X.Nonempty)
    (hlink : Linked R X) {c₀ : ZMod n} (hmiss : ∀ x ∈ X, σb x ≠ c₀) :
    ((windowSets n σ).filter fun Y ↦ Y.image π = X).card = 2 := by
  classical
  obtain ⟨C, rfl⟩ := ZMod.intCast_surjective c₀
  have hfilter : ((windowSets n σ).filter fun Y ↦ Y.image π = X) =
      {liftIn n π σ (C : ZMod (2 * n)) X, (liftIn n π σ (C : ZMod (2 * n)) X).image τ} := by
    ext Y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hYw, hYimg⟩
      exact h.eq_liftIn_or_eq_image_tau hn hR hlink C hmiss hYw hYimg
    · rintro (rfl | rfl)
      · exact ⟨liftIn_mem_windowSets _ _, h.image_liftIn hn C hmiss⟩
      · exact ⟨h.image_tau_mem_windowSets (liftIn_mem_windowSets _ _),
          (h.image_image_tau _).trans (h.image_liftIn hn C hmiss)⟩
  rw [hfilter]
  exact Finset.card_pair (h.liftIn_ne_image_tau hn C hX hmiss)

/-- A set of blocks of the base that meets every slab holds at least `n` blocks. -/
theorem card_ge_of_meets_every_slab {n : ℕ} (hn : 0 < n) {σb : B → ZMod n} {X : Finset B}
    (hall : ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀) : n ≤ X.card := by
  have : NeZero n := ⟨hn.ne'⟩
  have himg : X.image σb = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro c₀
    obtain ⟨x, hx, e⟩ := hall c₀
    exact Finset.mem_image.mpr ⟨x, hx, e⟩
  have h1 : (X.image σb).card ≤ X.card := Finset.card_image_le
  rw [himg, Finset.card_univ, ZMod.card] at h1
  exact h1

/-- A set of blocks of the base that meets every slab is the image of no set inside one
    window. -/
theorem SlabCover.filter_image_eq_empty_of_meets_every_slab [Fintype F] [DecidableEq B]
    {n : ℕ} {π : F → B} {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)}
    (h : SlabCover n π τ σb σ) {X : Finset B} (hall : ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀) :
    ((windowSets n σ).filter fun Y ↦ Y.image π = X) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro Y hY hYimg
  obtain ⟨c', hc'⟩ := mem_windowSets.mp hY
  obtain ⟨C', rfl⟩ := ZMod.intCast_surjective c'
  obtain ⟨x, hx, e⟩ := hall (C' : ZMod n)
  rw [← hYimg] at hx
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx
  obtain ⟨u, hu0, hun, hu⟩ := hc' v hv
  have e1 : σb (π v) = ((C' + u : ℤ) : ZMod n) :=
    h.slab_proj v (C' + u) (by rw [hu, Int.cast_add])
  have e2 : ((u : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by
    rw [hvx, e] at e1
    push_cast at e1 ⊢
    linear_combination -e1
  have h0 := int_eq_of_intCast_eq (by rw [abs_lt]; constructor <;> omega) e2
  omega

/-- **THE COUNT OF THE SETS INSIDE ONE WINDOW OVER A LINKED SET.** A nonempty linked set of
    blocks of the base is the image of exactly two sets inside one window, or it holds at least
    `n` blocks and is the image of at most two. -/
theorem SlabCover.card_filter_image [Fintype F] [DecidableEq B] {n : ℕ}
    (hn : 0 < n) {π : F → B} {τ : F → F} {σb : B → ZMod n} {σ : F → ZMod (2 * n)}
    (h : SlabCover n π τ σb σ) {R : B → B → Prop}
    (hR : ∀ x x', R x x' → Near n (σb x) (σb x')) {X : Finset B} (hX : X.Nonempty)
    (hlink : Linked R X) :
    ((windowSets n σ).filter fun Y ↦ Y.image π = X).card = 2 ∨
      (n ≤ X.card ∧ ((windowSets n σ).filter fun Y ↦ Y.image π = X).card ≤ 2) := by
  by_cases hmiss : ∃ c₀ : ZMod n, ∀ x ∈ X, σb x ≠ c₀
  · obtain ⟨c₀, hc₀⟩ := hmiss
    exact Or.inl (h.card_filter_image_eq_two hn hR hX hlink hc₀)
  · right
    have hall : ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀ := by
      intro c₀
      by_contra hno
      exact hmiss ⟨c₀, fun x hx e ↦ hno ⟨x, hx, e⟩⟩
    refine ⟨card_ge_of_meets_every_slab hn hall, ?_⟩
    rw [h.filter_image_eq_empty_of_meets_every_slab hall, Finset.card_empty]
    exact Nat.zero_le 2

end Lifts

/-! ## Section 4. The linked sets of the cover outside the windows -/

section Outside

variable {F : Type*}

/-- **A LINKED SET OF FEWER THAN `n` BLOCKS OF THE COVER LIES INSIDE ONE WINDOW.** If related
    blocks of the cover lie in equal or neighbouring slabs. -/
theorem mem_windowSets_of_linked [Fintype F] [DecidableEq F] {n : ℕ} (hn : 0 < n)
    {σ : F → ZMod (2 * n)} {R : F → F → Prop}
    (hR : ∀ v v', R v v' → Near (2 * n) (σ v) (σ v')) {Y : Finset F} (hlink : Linked R Y)
    (hcard : Y.card < n) : Y ∈ windowSets n σ := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · exact mem_windowSets.mpr ⟨0, fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩
  have hYpos : 0 < Y.card := Finset.card_pos.mpr hYne
  have hne : NeZero (2 * n) := ⟨by omega⟩
  -- a slab that holds no block of `Y`
  obtain ⟨c, hc⟩ : ∃ c : ZMod (2 * n), ∀ v ∈ Y, σ v ≠ c := by
    by_contra hno
    have hno' : ∀ c : ZMod (2 * n), ∃ v ∈ Y, σ v = c := by
      intro c
      by_contra hc0
      exact hno ⟨c, fun v hv e ↦ hc0 ⟨v, hv, e⟩⟩
    have himg : Y.image σ = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro c
      obtain ⟨v, hv, e⟩ := hno' c
      exact Finset.mem_image.mpr ⟨v, hv, e⟩
    have h1 : (Y.image σ).card ≤ Y.card := Finset.card_image_le
    rw [himg, Finset.card_univ, ZMod.card] at h1
    omega
  -- the distance of a block from that slab
  obtain ⟨o, ho⟩ : ∃ o : F → ℕ, ∀ v, o v = (σ v - c).val := ⟨_, fun _ ↦ rfl⟩
  have ho_lt : ∀ v, o v < 2 * n := by
    intro v
    rw [ho]
    exact ZMod.val_lt _
  have ho_pos : ∀ v ∈ Y, 0 < o v := by
    intro v hv
    rw [Nat.pos_iff_ne_zero, ho, Ne, ZMod.val_eq_zero, sub_eq_zero]
    exact hc v hv
  have ho_eq : ∀ v, σ v = c + ((o v : ℤ) : ZMod (2 * n)) := by
    intro v
    rw [Int.cast_natCast, ho, ZMod.natCast_zmod_val]
    ring
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image Y o hYne
  -- the blocks at a distance at most `o v₀ + j` are all of `Y`, or more than `j` blocks
  have hgrow : ∀ j : ℕ, (Y.filter fun v ↦ o v ≤ o v₀ + j) = Y ∨
      j + 1 ≤ (Y.filter fun v ↦ o v ≤ o v₀ + j).card := by
    intro j
    induction j with
    | zero =>
      right
      have h0 : 0 < (Y.filter fun v ↦ o v ≤ o v₀ + 0).card :=
        Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, Nat.le_add_right _ _⟩⟩
      omega
    | succ j ih =>
      by_cases hfull : (Y.filter fun v ↦ o v ≤ o v₀ + j) = Y
      · left
        rw [Finset.filter_eq_self] at hfull ⊢
        intro v hv
        have h1 := hfull v hv
        omega
      · right
        have hcardj : j + 1 ≤ (Y.filter fun v ↦ o v ≤ o v₀ + j).card := by
          rcases ih with ih | ih
          · exact absurd ih hfull
          · exact ih
        have hAne : (Y.filter fun v ↦ o v ≤ o v₀ + j).Nonempty :=
          ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, Nat.le_add_right _ _⟩⟩
        have hrest : (Y \ Y.filter fun v ↦ o v ≤ o v₀ + j).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
          exact fun hsub ↦ hfull (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub)
        obtain ⟨a, ha, b, hb, hab⟩ := hlink _ (Finset.filter_subset _ _) hAne hrest
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_sdiff, Finset.mem_filter] at hb
        have hnear : Near (2 * n) (σ b) (σ a) := by
          rcases hab with hab | hab
          · exact (hR a b hab).symm
          · exact hR b a hab
        obtain ⟨d, hd1, hd2, hd⟩ := hnear
        have hob : o v₀ + j < o b := by
          by_contra hle
          exact hb.2 ⟨hb.1, not_lt.mp hle⟩
        have e3 : (((o b : ℤ) - (o a : ℤ) : ℤ) : ZMod (2 * n)) = ((d : ℤ) : ZMod (2 * n)) := by
          rw [← hd, ho_eq b, ho_eq a]
          push_cast
          ring
        have hpa := ho_pos a ha.1
        have hlb := ho_lt b
        have hoa := ha.2
        have k : (o b : ℤ) - (o a : ℤ) = d :=
          int_eq_of_intCast_eq (by rw [abs_lt]; push_cast; constructor <;> omega) e3
        have hb1 : b ∈ Y.filter fun v ↦ o v ≤ o v₀ + (j + 1) :=
          Finset.mem_filter.mpr ⟨hb.1, by omega⟩
        have hsub : (Y.filter fun v ↦ o v ≤ o v₀ + j) ⊆
            Y.filter fun v ↦ o v ≤ o v₀ + (j + 1) := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, by omega⟩
        have hlt : (Y.filter fun v ↦ o v ≤ o v₀ + j).card <
            (Y.filter fun v ↦ o v ≤ o v₀ + (j + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_def.mpr
            ⟨hsub, fun hsup ↦ hb.2 (Finset.mem_filter.mp (hsup hb1))⟩)
        omega
  -- every block of `Y` is at a distance at most `o v₀ + (Y.card - 1)`
  have hall : ∀ v ∈ Y, o v ≤ o v₀ + (Y.card - 1) := by
    have hf : (Y.filter fun v ↦ o v ≤ o v₀ + (Y.card - 1)) = Y := by
      rcases hgrow (Y.card - 1) with hg | hg
      · exact hg
      · exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    rw [Finset.filter_eq_self] at hf
    exact hf
  refine mem_windowSets.mpr ⟨c + (((o v₀ : ℤ) - 1 : ℤ) : ZMod (2 * n)), fun v hv ↦ ?_⟩
  refine ⟨(o v : ℤ) - (o v₀ : ℤ) + 1, ?_, ?_, ?_⟩
  · have h1 := hmin v hv
    omega
  · have h1 := hall v hv
    omega
  · rw [ho_eq v]
    push_cast
    ring

/-- **A LINKED SET OF BLOCKS OF THE COVER OUTSIDE THE SETS OF ONE WINDOW HOLDS AT LEAST `n`
    BLOCKS.** -/
theorem card_ge_of_linked_of_notMem_windowSets [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : 0 < n) {σ : F → ZMod (2 * n)} {R : F → F → Prop}
    (hR : ∀ v v', R v v' → Near (2 * n) (σ v) (σ v')) {Y : Finset F} (hlink : Linked R Y)
    (hnot : Y ∉ windowSets n σ) : n ≤ Y.card := by
  by_contra hlt
  exact hnot (mem_windowSets_of_linked hn hR hlink (not_le.mp hlt))

end Outside

/-! ## Section 5. The two copies of the base in a double cover -/

section Copies

variable {B F : Type*}

/-- **THE TWO COPIES OF THE BASE.** Let `π` map `F` onto `B` with `π ∘ τ = π`, let two points
    with one image be equal or exchanged by `τ`, and let `D` hold at exactly one of `v`, `τ v`
    for every `v`. Then `F` is two copies of `B`: the first copy is the set where `D` holds,
    and the second copy is its image under `τ`. -/
theorem exists_copyEquiv {π : F → B} {τ : F → F} (hpt : ∀ v, π (τ v) = π v)
    (hfib : ∀ v v', π v = π v' → v' = v ∨ v' = τ v) (hsur : Function.Surjective π)
    (D : F → Prop) (hD : ∀ v, D (τ v) ↔ ¬ D v) :
    ∃ e : B ⊕ B ≃ F, (∀ x, π (e (Sum.inl x)) = x) ∧ (∀ x, D (e (Sum.inl x))) ∧
      (∀ x, e (Sum.inr x) = τ (e (Sum.inl x))) ∧ (∀ v, D v → e (Sum.inl (π v)) = v) := by
  have hex : ∀ x, ∃ v, π v = x ∧ D v := by
    intro x
    obtain ⟨v₀, rfl⟩ := hsur x
    by_cases h0 : D v₀
    · exact ⟨v₀, rfl, h0⟩
    · exact ⟨τ v₀, hpt v₀, (hD v₀).mpr h0⟩
  choose s hs1 hs2 using hex
  have hs3 : ∀ v, D v → s (π v) = v := by
    intro v hv
    rcases hfib (s (π v)) v (hs1 (π v)) with h1 | h1
    · exact h1.symm
    · exfalso
      have h2 : D (τ (s (π v))) := by
        rw [← h1]
        exact hv
      exact (hD _).mp h2 (hs2 (π v))
  have hinj : Function.Injective (Sum.elim s fun x ↦ τ (s x)) := by
    rintro (x | x) (y | y) hxy
    · change s x = s y at hxy
      have h1 := congrArg π hxy
      rw [hs1, hs1] at h1
      rw [h1]
    · change s x = τ (s y) at hxy
      exfalso
      have h2 := hs2 x
      rw [hxy] at h2
      exact (hD _).mp h2 (hs2 y)
    · change τ (s x) = s y at hxy
      exfalso
      have h2 := hs2 y
      rw [← hxy] at h2
      exact (hD _).mp h2 (hs2 x)
    · change τ (s x) = τ (s y) at hxy
      have h1 := congrArg π hxy
      rw [hpt, hpt, hs1, hs1] at h1
      rw [h1]
  have hsurj : Function.Surjective (Sum.elim s fun x ↦ τ (s x)) := by
    intro v
    by_cases hv : D v
    · exact ⟨Sum.inl (π v), hs3 v hv⟩
    · refine ⟨Sum.inr (π v), ?_⟩
      rcases hfib (s (π v)) v (hs1 (π v)) with h1 | h1
      · exfalso
        apply hv
        rw [h1]
        exact hs2 (π v)
      · exact h1.symm
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun x ↦ hs1 x, fun x ↦ hs2 x, fun _ ↦ rfl, hs3⟩

end Copies

end Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D
