/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# Clusters of plaquettes and the recursion of a multiplicative weight of their sets

Namespace `Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D`.

A finite type `P` of plaquettes, each with a finite set `supp p` of coordinates of at least two
elements.

* `unionSupp supp C`: the union of the supports of the plaquettes of `C`.
* `Conn supp C`: `C` is nonempty and no proper nonempty part of `C` has supports disjoint from
  the supports of the rest (a cluster).
* `comp supp b Q`: the cluster of the coordinate `b` in the set `Q` of plaquettes, the least
  subset of `Q` that holds the plaquettes of `Q` through `b` and every plaquette of `Q` whose
  support meets its supports (`closed_comp`, `comp_subset_of_closed`, `conn_comp`,
  `comp_union`).
* `plaqIn supp T`: the plaquettes inside `T`; `clustersOf supp X`: the clusters whose supports
  have the union `X`.
* `total supp φ T`: the sum of `φ` over the sets of plaquettes inside `T`;
  `activity supp φ X`: the sum of `φ` over `clustersOf supp X`.
* `total_rec`: for a weight `φ` of the sets of plaquettes with `φ (C ∪ Q') = φ C * φ Q'`
  whenever the supports of `C` are disjoint from the supports of `Q'`, and every `b`:
  `total φ T = total φ (T.erase b) + ∑ X ⊆ T, b ∈ X, 2 ≤ |X|, activity φ X * total φ (T \ X)`.
* `prodWt x Q = ∏ p ∈ Q, x p`; `total_prodWt`: its total over `T` is the product of `1 + x p`
  over the plaquettes inside `T`.
* `sum_activity_prodWt_mul_pow_le`: for numbers `ε p ≥ 0`, `Ω ≥ 1`, `κ ≥ 0` with
  `∑ p ∋ c, ε p (Ω exp κ) ^ |supp p| ≤ κ` at every coordinate `c`:
  `∑ X ∋ b, 2 ≤ |X|, activity (prodWt ε) X * Ω ^ |X| ≤ κ` at every coordinate `b`.
-/

set_option autoImplicit false

namespace Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D

open scoped BigOperators

noncomputable section

/-! ## Section 1. Clusters and the cluster of a coordinate -/

section Clusters

variable {ι : Type*} [DecidableEq ι] {P : Type*} [DecidableEq P]

/-- The union of the supports of the plaquettes of `C`. -/
def unionSupp (supp : P → Finset ι) (C : Finset P) : Finset ι := C.biUnion supp

omit [DecidableEq P] in
theorem mem_unionSupp {supp : P → Finset ι} {C : Finset P} {i : ι} :
    i ∈ unionSupp supp C ↔ ∃ p ∈ C, i ∈ supp p := Finset.mem_biUnion

omit [DecidableEq P] in
theorem subset_unionSupp {supp : P → Finset ι} {C : Finset P} {p : P} (hp : p ∈ C) :
    supp p ⊆ unionSupp supp C := Finset.subset_biUnion_of_mem supp hp

omit [DecidableEq P] in
theorem unionSupp_mono {supp : P → Finset ι} {C D : Finset P} (h : C ⊆ D) :
    unionSupp supp C ⊆ unionSupp supp D := Finset.biUnion_subset_biUnion_of_subset_left supp h

/-- A cluster: a nonempty set of plaquettes with no proper nonempty part whose supports are
    disjoint from the supports of the rest. -/
def Conn (supp : P → Finset ι) (C : Finset P) : Prop :=
  C.Nonempty ∧ ∀ C₁ : Finset P, C₁ ⊆ C → C₁.Nonempty → C₁ ≠ C →
    ¬ Disjoint (unionSupp supp C₁) (unionSupp supp (C \ C₁))

/-- `C` holds the plaquettes of `Q` through `b` and every plaquette of `Q` whose support meets
    the supports of `C`. -/
def Closed (supp : P → Finset ι) (b : ι) (Q C : Finset P) : Prop :=
  (∀ p ∈ Q, b ∈ supp p → p ∈ C) ∧
    ∀ p ∈ Q, ¬ Disjoint (supp p) (unionSupp supp C) → p ∈ C

open Classical in
/-- The cluster of the coordinate `b` in the set `Q` of plaquettes. -/
def comp (supp : P → Finset ι) (b : ι) (Q : Finset P) : Finset P :=
  Q.filter (fun p ↦ ∀ C : Finset P, C ⊆ Q → Closed supp b Q C → p ∈ C)

theorem mem_comp {supp : P → Finset ι} {b : ι} {Q : Finset P} {p : P} :
    p ∈ comp supp b Q ↔ p ∈ Q ∧ ∀ C : Finset P, C ⊆ Q → Closed supp b Q C → p ∈ C := by
  classical
  unfold comp
  exact Finset.mem_filter

theorem comp_subset (supp : P → Finset ι) (b : ι) (Q : Finset P) : comp supp b Q ⊆ Q :=
  fun _ hp ↦ (mem_comp.mp hp).1

theorem comp_subset_of_closed {supp : P → Finset ι} {b : ι} {Q C : Finset P} (hC : C ⊆ Q)
    (hcl : Closed supp b Q C) : comp supp b Q ⊆ C :=
  fun _ hp ↦ (mem_comp.mp hp).2 C hC hcl

/-- The cluster of `b` in `Q` is closed in `Q`. -/
theorem closed_comp (supp : P → Finset ι) (b : ι) (Q : Finset P) :
    Closed supp b Q (comp supp b Q) := by
  refine ⟨fun p hp hb ↦ mem_comp.mpr ⟨hp, fun C _ hcl ↦ hcl.1 p hp hb⟩, fun p hp hnd ↦ ?_⟩
  refine mem_comp.mpr ⟨hp, fun C hC hcl ↦ hcl.2 p hp fun hd ↦ hnd ?_⟩
  exact Finset.disjoint_of_subset_right (unionSupp_mono (comp_subset_of_closed hC hcl)) hd

/-- A plaquette of `Q` outside the cluster of `b` has a support disjoint from the supports of
    the cluster. -/
theorem disjoint_of_notMem_comp {supp : P → Finset ι} {b : ι} {Q : Finset P} {p : P}
    (hp : p ∈ Q) (hn : p ∉ comp supp b Q) :
    Disjoint (supp p) (unionSupp supp (comp supp b Q)) := by
  by_contra h
  exact hn ((closed_comp supp b Q).2 p hp h)

/-- **THE CLUSTER OF `b` IS A CLUSTER.** When `Q` holds a plaquette through `b`, the cluster of
    `b` in `Q` is a cluster whose supports hold `b`. -/
theorem conn_comp {supp : P → Finset ι} {b : ι} {Q : Finset P}
    (hseed : ∃ p ∈ Q, b ∈ supp p) :
    Conn supp (comp supp b Q) ∧ b ∈ unionSupp supp (comp supp b Q) := by
  obtain ⟨p₀, hp₀, hb₀⟩ := hseed
  have hp₀c : p₀ ∈ comp supp b Q := (closed_comp supp b Q).1 p₀ hp₀ hb₀
  have key : ∀ D D' : Finset P, D ⊆ comp supp b Q →
      (∀ p ∈ comp supp b Q, p ∈ D ∨ p ∈ D') →
      Disjoint (unionSupp supp D) (unionSupp supp D') → p₀ ∈ D → comp supp b Q ⊆ D := by
    intro D D' hD hcov hdd hp₀D
    refine comp_subset_of_closed (hD.trans (comp_subset supp b Q))
      ⟨fun p hp hb ↦ ?_, fun p hp hnd ↦ ?_⟩
    · have hpc : p ∈ comp supp b Q := (closed_comp supp b Q).1 p hp hb
      rcases hcov p hpc with h | h
      · exact h
      · exact absurd (subset_unionSupp h hb)
          (Finset.disjoint_left.mp hdd (subset_unionSupp hp₀D hb₀))
    · have hpc : p ∈ comp supp b Q := (closed_comp supp b Q).2 p hp fun hd ↦
        hnd (Finset.disjoint_of_subset_right (unionSupp_mono hD) hd)
      rcases hcov p hpc with h | h
      · exact h
      · exact absurd (Finset.disjoint_of_subset_left (subset_unionSupp h) hdd.symm) hnd
  refine ⟨⟨⟨p₀, hp₀c⟩, fun C₁ hC₁ hne hneq hdisj ↦ ?_⟩, mem_unionSupp.mpr ⟨p₀, hp₀c, hb₀⟩⟩
  have hsplit : ∀ p ∈ comp supp b Q, p ∈ C₁ ∨ p ∈ comp supp b Q \ C₁ := fun p hp ↦ by
    by_cases h : p ∈ C₁
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hp, h⟩)
  by_cases h₀ : p₀ ∈ C₁
  · exact hneq (Finset.Subset.antisymm hC₁ (key C₁ _ hC₁ hsplit hdisj h₀))
  · have h₀' : p₀ ∈ comp supp b Q \ C₁ := Finset.mem_sdiff.mpr ⟨hp₀c, h₀⟩
    have hsub := key (comp supp b Q \ C₁) C₁ Finset.sdiff_subset
      (fun p hp ↦ (hsplit p hp).symm) hdisj.symm h₀'
    obtain ⟨q, hq⟩ := hne
    exact (Finset.mem_sdiff.mp (hsub (hC₁ hq))).2 hq

/-- **THE CLUSTER OF `b` IN A CLUSTER AND A SET AWAY FROM IT.** For a cluster `C` whose supports
    hold `b` and a set `Q'` of plaquettes with supports disjoint from the supports of `C`, the
    cluster of `b` in `C ∪ Q'` is `C`. -/
theorem comp_union {supp : P → Finset ι} {b : ι} {C Q' : Finset P} (hC : Conn supp C)
    (hb : b ∈ unionSupp supp C)
    (hQ' : ∀ p ∈ Q', Disjoint (supp p) (unionSupp supp C)) :
    comp supp b (C ∪ Q') = C := by
  have hclosed : Closed supp b (C ∪ Q') C := by
    refine ⟨fun p hp hbp ↦ ?_, fun p hp hnd ↦ ?_⟩
    · rcases Finset.mem_union.mp hp with h | h
      · exact h
      · exact absurd hb (Finset.disjoint_left.mp (hQ' p h) hbp)
    · rcases Finset.mem_union.mp hp with h | h
      · exact h
      · exact absurd (hQ' p h) hnd
  have hsub : comp supp b (C ∪ Q') ⊆ C :=
    comp_subset_of_closed Finset.subset_union_left hclosed
  refine Finset.Subset.antisymm hsub ?_
  by_contra hnot
  obtain ⟨p₁, hp₁, hbp₁⟩ := mem_unionSupp.mp hb
  have hp₁c : p₁ ∈ comp supp b (C ∪ Q') :=
    (closed_comp supp b (C ∪ Q')).1 p₁ (Finset.mem_union_left _ hp₁) hbp₁
  have hne : comp supp b (C ∪ Q') ≠ C := fun h ↦ hnot (by rw [h])
  refine hC.2 _ hsub ⟨p₁, hp₁c⟩ hne ?_
  unfold unionSupp
  rw [Finset.disjoint_biUnion_right]
  intro p hp
  have hp' := Finset.mem_sdiff.mp hp
  exact (disjoint_of_notMem_comp (Finset.mem_union_left _ hp'.1) hp'.2).symm

end Clusters

/-! ## Section 2. The recursion of a multiplicative weight -/

section Sums

variable {ι : Type*} [DecidableEq ι] {P : Type*} [Fintype P] [DecidableEq P]

/-- The plaquettes inside `T`. -/
def plaqIn (supp : P → Finset ι) (T : Finset ι) : Finset P :=
  Finset.univ.filter (fun p ↦ supp p ⊆ T)

omit [DecidableEq P] in
theorem mem_plaqIn {supp : P → Finset ι} {T : Finset ι} {p : P} :
    p ∈ plaqIn supp T ↔ supp p ⊆ T := by
  unfold plaqIn
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

open Classical in
/-- The clusters whose supports have the union `X`. -/
def clustersOf (supp : P → Finset ι) (X : Finset ι) : Finset (Finset P) :=
  (Finset.univ : Finset (Finset P)).filter (fun C ↦ Conn supp C ∧ unionSupp supp C = X)

theorem mem_clustersOf {supp : P → Finset ι} {X : Finset ι} {C : Finset P} :
    C ∈ clustersOf supp X ↔ Conn supp C ∧ unionSupp supp C = X := by
  classical
  unfold clustersOf
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ C, h⟩⟩

/-- The sum of `φ` over the sets of plaquettes inside `T`. -/
def total (supp : P → Finset ι) (φ : Finset P → ℝ) (T : Finset ι) : ℝ :=
  ∑ Q ∈ (plaqIn supp T).powerset, φ Q

/-- The sum of `φ` over the clusters whose supports have the union `X`. -/
def activity (supp : P → Finset ι) (φ : Finset P → ℝ) (X : Finset ι) : ℝ :=
  ∑ C ∈ clustersOf supp X, φ C

/-- **THE RECURSION OF THE TOTALS.** For a weight `φ` of the sets of plaquettes that is a product
    over two sets with disjoint supports, supports of at least two coordinates, and every `b`:
    the total of `T` is the total of `T` without `b` plus the sum, over the sets `X ⊆ T` of at
    least two coordinates through `b`, of the activity of `X` times the total of `T \ X`. -/
theorem total_rec {supp : P → Finset ι} (h2 : ∀ p, 2 ≤ (supp p).card) {φ : Finset P → ℝ}
    (hmul : ∀ C Q' : Finset P, Disjoint (unionSupp supp C) (unionSupp supp Q') →
      φ (C ∪ Q') = φ C * φ Q')
    (T : Finset ι) (b : ι) :
    total supp φ T = total supp φ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        activity supp φ X * total supp φ (T \ X) := by
  classical
  have hne : ∀ p, (supp p).Nonempty := fun p ↦
    Finset.card_pos.mp (by have := h2 p; omega)
  -- the sets of plaquettes inside `T`, with and without a plaquette through `b`
  have hsplit : total supp φ T =
      ∑ Q ∈ (plaqIn supp T).powerset.filter (fun Q ↦ ¬ ∃ p ∈ Q, b ∈ supp p), φ Q +
      ∑ Q ∈ (plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p), φ Q := by
    unfold total
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfirst : (plaqIn supp T).powerset.filter (fun Q ↦ ¬ ∃ p ∈ Q, b ∈ supp p) =
      (plaqIn supp (T.erase b)).powerset := by
    ext Q
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨hQ, hno⟩ p hp
      rw [mem_plaqIn]
      intro i hi
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hno ⟨p, hp, h ▸ hi⟩, mem_plaqIn.mp (hQ hp) hi⟩
    · intro hQ
      refine ⟨fun p hp ↦
        mem_plaqIn.mpr ((mem_plaqIn.mp (hQ hp)).trans (Finset.erase_subset _ _)), ?_⟩
      rintro ⟨p, hp, hbp⟩
      exact (Finset.mem_erase.mp (mem_plaqIn.mp (hQ hp) hbp)).1 rfl
  -- the clusters inside `T` whose supports hold `b`
  have hmaps : ∀ Q ∈ (plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p),
      comp supp b Q ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C) := by
    intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(comp_subset supp b Q).trans hQ.1, conn_comp hQ.2⟩
  have hfiber : ∀ C ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C),
      ∑ Q ∈ ((plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p)).filter
          (fun Q ↦ comp supp b Q = C), φ Q =
        φ C * total supp φ (T \ unionSupp supp C) := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    obtain ⟨hCA, hconn, hbC⟩ := hC
    have hQd : ∀ Q' ∈ (plaqIn supp (T \ unionSupp supp C)).powerset,
        ∀ p ∈ Q', Disjoint (supp p) (unionSupp supp C) := by
      intro Q' hQ' p hp
      rw [Finset.mem_powerset] at hQ'
      rw [Finset.disjoint_left]
      intro i hi hiC
      exact (Finset.mem_sdiff.mp (mem_plaqIn.mp (hQ' hp) hi)).2 hiC
    have hdisjC : ∀ Q' ∈ (plaqIn supp (T \ unionSupp supp C)).powerset, Disjoint C Q' := by
      intro Q' hQ'
      rw [Finset.disjoint_left]
      intro p hpC hpQ
      obtain ⟨i, hi⟩ := hne p
      exact Finset.disjoint_left.mp (hQd Q' hQ' p hpQ) hi (subset_unionSupp hpC hi)
    have himg : ((plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p)).filter
          (fun Q ↦ comp supp b Q = C) =
        ((plaqIn supp (T \ unionSupp supp C)).powerset).image (fun Q' ↦ C ∪ Q') := by
      ext Q
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨⟨hQT, _⟩, hcomp⟩
        have hCQ : C ⊆ Q := by
          rw [← hcomp]
          exact comp_subset supp b Q
        refine ⟨Q \ C, ?_, Finset.union_sdiff_of_subset hCQ⟩
        rw [Finset.mem_powerset]
        intro p hp
        have hp' := Finset.mem_sdiff.mp hp
        rw [mem_plaqIn]
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨mem_plaqIn.mp (hQT hp'.1) hi, fun hiC ↦ ?_⟩
        have hd : Disjoint (supp p) (unionSupp supp (comp supp b Q)) :=
          disjoint_of_notMem_comp hp'.1 (by rw [hcomp]; exact hp'.2)
        rw [hcomp] at hd
        exact Finset.disjoint_left.mp hd hi hiC
      · rintro ⟨Q', hQ', rfl⟩
        refine ⟨⟨?_, ?_⟩, comp_union hconn hbC (hQd Q' hQ')⟩
        · intro p hp
          rcases Finset.mem_union.mp hp with h | h
          · exact hCA h
          · exact mem_plaqIn.mpr
              ((mem_plaqIn.mp (Finset.mem_powerset.mp hQ' h)).trans Finset.sdiff_subset)
        · obtain ⟨p, hp, hbp⟩ := mem_unionSupp.mp hbC
          exact ⟨p, Finset.mem_union_left _ hp, hbp⟩
    rw [himg, Finset.sum_image]
    · unfold total
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' hQ' ↦ hmul C Q' ?_
      unfold unionSupp
      rw [Finset.disjoint_biUnion_right]
      intro p hp
      exact (hQd Q' hQ' p hp).symm
    · intro Q₁ hQ₁ Q₂ hQ₂ h
      have h' : C ∪ Q₁ = C ∪ Q₂ := h
      calc Q₁ = (C ∪ Q₁) \ C := (Finset.union_sdiff_cancel_left (hdisjC Q₁ hQ₁)).symm
        _ = (C ∪ Q₂) \ C := by rw [h']
        _ = Q₂ := Finset.union_sdiff_cancel_left (hdisjC Q₂ hQ₂)
  -- the clusters gathered by the union of their supports
  have hmapsX : ∀ C ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C),
      unionSupp supp C ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    obtain ⟨hCA, hconn, hbC⟩ := hC
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hbC, ?_⟩
    · intro i hi
      obtain ⟨p, hp, hip⟩ := mem_unionSupp.mp hi
      exact mem_plaqIn.mp (hCA hp) hip
    · obtain ⟨p, hp⟩ := hconn.1
      exact (h2 p).trans (Finset.card_le_card (subset_unionSupp hp))
  have hgroup : ∑ C ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C),
        φ C * total supp φ (T \ unionSupp supp C) =
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        activity supp φ X * total supp φ (T \ X) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapsX]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    have hset : ((plaqIn supp T).powerset.filter
          (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C)).filter
          (fun C ↦ unionSupp supp C = X) = clustersOf supp X := by
      ext C
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, mem_clustersOf]
      constructor
      · rintro ⟨⟨_, hconn, _⟩, hU⟩
        exact ⟨hconn, hU⟩
      · rintro ⟨hconn, hU⟩
        refine ⟨⟨fun p hp ↦ mem_plaqIn.mpr ?_, hconn, ?_⟩, hU⟩
        · exact (subset_unionSupp hp).trans (by rw [hU]; exact hX.1)
        · rw [hU]
          exact hX.2.1
    unfold activity
    rw [← hset, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [(Finset.mem_filter.mp hC).2]
  rw [hsplit, hfirst, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl hfiber,
    hgroup]
  rfl

end Sums

/-! ## Section 3. The weight that is a product of numbers, and the sum of its activities -/

section Constant

variable {ι : Type*} [DecidableEq ι] {P : Type*} [Fintype P] [DecidableEq P]

/-- The product of the numbers `x p` over the plaquettes of `Q`. -/
def prodWt (x : P → ℝ) (Q : Finset P) : ℝ := ∏ p ∈ Q, x p

omit [Fintype P] [DecidableEq P] in
theorem prodWt_nonneg {x : P → ℝ} (hx : ∀ p, 0 ≤ x p) (Q : Finset P) : 0 ≤ prodWt x Q :=
  Finset.prod_nonneg fun p _ ↦ hx p

omit [Fintype P] in
theorem prodWt_union {supp : P → Finset ι} (h2 : ∀ p, 2 ≤ (supp p).card) (x : P → ℝ)
    (C Q' : Finset P) (hd : Disjoint (unionSupp supp C) (unionSupp supp Q')) :
    prodWt x (C ∪ Q') = prodWt x C * prodWt x Q' := by
  have hCQ : Disjoint C Q' := by
    rw [Finset.disjoint_left]
    intro p hpC hpQ
    obtain ⟨i, hi⟩ : (supp p).Nonempty := Finset.card_pos.mp (by have := h2 p; omega)
    exact Finset.disjoint_left.mp hd (subset_unionSupp hpC hi) (subset_unionSupp hpQ hi)
  exact Finset.prod_union hCQ

omit [DecidableEq P] in
/-- The total of the product weight is the product of `1 + x p` over the plaquettes inside. -/
theorem total_prodWt (supp : P → Finset ι) (x : P → ℝ) (T : Finset ι) :
    total supp (prodWt x) T = ∏ p ∈ plaqIn supp T, (1 + x p) := by
  unfold total prodWt
  exact (Finset.prod_one_add _).symm

omit [DecidableEq P] in
theorem one_le_total_prodWt (supp : P → Finset ι) {x : P → ℝ} (hx : ∀ p, 0 ≤ x p)
    (T : Finset ι) : 1 ≤ total supp (prodWt x) T := by
  rw [total_prodWt]
  exact Finset.prod_induction _ (fun r ↦ (1 : ℝ) ≤ r)
    (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun p _ ↦ by linarith [hx p]

theorem activity_prodWt_nonneg (supp : P → Finset ι) {x : P → ℝ} (hx : ∀ p, 0 ≤ x p)
    (X : Finset ι) : 0 ≤ activity supp (prodWt x) X :=
  Finset.sum_nonneg fun C _ ↦ prodWt_nonneg hx C

/-- **THE SUM OF THE ACTIVITIES THROUGH ONE COORDINATE.** For numbers `ε p ≥ 0`, `Ω ≥ 1` and
    `κ ≥ 0` with `∑ p ∋ c, ε p (Ω exp κ) ^ |supp p| ≤ κ` at every coordinate `c`, the sum over
    the sets `X` of at least two coordinates through `b` of the activity of `X` for the weight
    `prodWt ε`, times `Ω ^ |X|`, is at most `κ`. -/
theorem sum_activity_prodWt_mul_pow_le [Fintype ι] {supp : P → Finset ι}
    (h2 : ∀ p, 2 ≤ (supp p).card) {ε : P → ℝ} (hε : ∀ p, 0 ≤ ε p) {Ω κ : ℝ} (hΩ : 1 ≤ Ω)
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (Ω * Real.exp κ) ^ (supp p).card ≤ κ) (b : ι) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      activity supp (prodWt ε) X * Ω ^ X.card ≤ κ := by
  classical
  have hρ1 : 1 ≤ Ω * Real.exp κ := by
    have h1 : (1 : ℝ) ≤ Real.exp κ := Real.one_le_exp hκ0
    nlinarith
  have hρ0 : 0 ≤ Ω * Real.exp κ := le_trans zero_le_one hρ1
  have hx0 : ∀ p, 0 ≤ ε p * (Ω * Real.exp κ) ^ (supp p).card := fun p ↦
    mul_nonneg (hε p) (pow_nonneg hρ0 _)
  -- the activities with the weight of the coordinates, against those of the larger numbers
  have hi : ∀ X : Finset ι, activity supp (prodWt ε) X * (Ω * Real.exp κ) ^ X.card ≤
      activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X := by
    intro X
    unfold activity
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun C hC ↦ ?_
    have hU : unionSupp supp C = X := (mem_clustersOf.mp hC).2
    have hcard : X.card ≤ ∑ p ∈ C, (supp p).card := by
      rw [← hU]
      exact Finset.card_biUnion_le
    have hprod : prodWt (fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) C =
        prodWt ε C * (Ω * Real.exp κ) ^ (∑ p ∈ C, (supp p).card) := by
      unfold prodWt
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hcard) (prodWt_nonneg hε C)
  -- the totals of the larger numbers
  have hrec := total_rec h2
    (prodWt_union h2 fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
    (Finset.univ : Finset ι) b
  have hZ1 : ∀ T : Finset ι,
      1 ≤ total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) T :=
    one_le_total_prodWt supp hx0
  have hK0 : ∀ X : Finset ι,
      0 ≤ activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X :=
    activity_prodWt_nonneg supp hx0
  have hexpprod : ∀ M : Finset P,
      ∏ p ∈ M, (1 + ε p * (Ω * Real.exp κ) ^ (supp p).card) ≤
        Real.exp (∑ p ∈ M, ε p * (Ω * Real.exp κ) ^ (supp p).card) := by
    intro M
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p _ ↦ by linarith [hx0 p])
      fun p _ ↦ by linarith [Real.add_one_le_exp (ε p * (Ω * Real.exp κ) ^ (supp p).card)]
  -- the total of all the coordinates against the total without `b`
  have hZb : total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) Finset.univ ≤
      total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
        (Finset.univ.erase b) * Real.exp κ := by
    rw [total_prodWt, total_prodWt]
    have h1 : plaqIn supp (Finset.univ : Finset ι) = Finset.univ := by
      ext p
      rw [mem_plaqIn]
      exact ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ Finset.subset_univ _⟩
    have h2' : plaqIn supp ((Finset.univ : Finset ι).erase b) =
        Finset.univ.filter (fun p ↦ ¬ b ∈ supp p) := by
      ext p
      rw [mem_plaqIn, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨Finset.mem_univ _, fun hb ↦ (Finset.mem_erase.mp (h hb)).1 rfl⟩
      · rintro ⟨_, hb⟩ i hi
        exact Finset.mem_erase.mpr ⟨fun h ↦ hb (h ▸ hi), Finset.mem_univ _⟩
    rw [h1, h2', ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ b ∈ supp p),
      mul_comm]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun p _ ↦ by linarith [hx0 p])
    exact (hexpprod _).trans (Real.exp_le_exp.mpr (hκ b))
  -- the total without `b` against the total without `X`
  have hratio : ∀ X : Finset ι, b ∈ X →
      total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
          (Finset.univ.erase b) ≤
        total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
          (Finset.univ \ X) * Real.exp (κ * ((X.card : ℝ) - 1)) := by
    intro X hbX
    rw [total_prodWt, total_prodWt]
    have hsub : plaqIn supp (Finset.univ \ X) ⊆
        plaqIn supp ((Finset.univ : Finset ι).erase b) := by
      intro p hp
      rw [mem_plaqIn] at hp ⊢
      intro i hi
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp (hp hi)).2 (h ▸ hbX), Finset.mem_univ _⟩
    rw [← Finset.prod_sdiff hsub, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun p _ ↦ by linarith [hx0 p])
    refine (hexpprod _).trans (Real.exp_le_exp.mpr ?_)
    calc ∑ p ∈ plaqIn supp ((Finset.univ : Finset ι).erase b) \ plaqIn supp (Finset.univ \ X),
          ε p * (Ω * Real.exp κ) ^ (supp p).card
        ≤ ∑ p ∈ plaqIn supp ((Finset.univ : Finset ι).erase b) \
              plaqIn supp (Finset.univ \ X),
            ∑ c ∈ X.erase b,
              if c ∈ supp p then ε p * (Ω * Real.exp κ) ^ (supp p).card else 0 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp' := Finset.mem_sdiff.mp hp
          have hnot : ¬ supp p ⊆ Finset.univ \ X := fun h ↦ hp'.2 (mem_plaqIn.mpr h)
          obtain ⟨c, hc, hcX⟩ : ∃ c ∈ supp p, c ∈ X := by
            by_contra hcon
            exact hnot fun i hi ↦
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiX ↦ hcon ⟨i, hi, hiX⟩⟩
          have hcb : c ≠ b := fun h ↦
            (Finset.mem_erase.mp (mem_plaqIn.mp hp'.1 (h ▸ hc))).1 rfl
          have hmem : c ∈ X.erase b := Finset.mem_erase.mpr ⟨hcb, hcX⟩
          calc ε p * (Ω * Real.exp κ) ^ (supp p).card
              = if c ∈ supp p then ε p * (Ω * Real.exp κ) ^ (supp p).card else 0 := by
                simp only [hc, ↓reduceIte]
            _ ≤ ∑ c' ∈ X.erase b,
                  if c' ∈ supp p then ε p * (Ω * Real.exp κ) ^ (supp p).card else 0 :=
                Finset.single_le_sum
                  (f := fun c' ↦
                    if c' ∈ supp p then ε p * (Ω * Real.exp κ) ^ (supp p).card else 0)
                  (fun c' _ ↦ by
                    split_ifs
                    exacts [hx0 p, le_rfl]) hmem
      _ = ∑ c ∈ X.erase b,
            ∑ p ∈ plaqIn supp ((Finset.univ : Finset ι).erase b) \
              plaqIn supp (Finset.univ \ X),
              if c ∈ supp p then ε p * (Ω * Real.exp κ) ^ (supp p).card else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _c ∈ X.erase b, κ := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [← Finset.sum_filter]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ hx0 p) (hκ c)
          intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      _ = κ * ((X.card : ℝ) - 1) := by
          have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨b, hbX⟩
          rw [Finset.sum_const, Finset.card_erase_of_mem hbX, nsmul_eq_mul,
            Nat.cast_sub hpos, Nat.cast_one]
          ring
  -- the sum of the activities of the larger numbers
  have hsum : ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
      activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
        total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
          (Finset.univ \ X) =
      total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) Finset.univ -
        total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
          (Finset.univ.erase b) := by
    rw [hrec]
    ring
  have hZpos : 0 < total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
      (Finset.univ.erase b) := lt_of_lt_of_le one_pos (hZ1 _)
  have hmain : ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
      activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
        Real.exp (-(κ * ((X.card : ℝ) - 1))) ≤ Real.exp κ - 1 := by
    refine le_of_mul_le_mul_left ?_ hZpos
    calc total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
            (Finset.univ.erase b) *
          ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
            activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
              Real.exp (-(κ * ((X.card : ℝ) - 1)))
        = ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
            activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
              (total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
                (Finset.univ.erase b) * Real.exp (-(κ * ((X.card : ℝ) - 1)))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun X _ ↦ by ring
      _ ≤ ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
            activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
              total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
                (Finset.univ \ X) := by
          refine Finset.sum_le_sum fun X hX ↦ mul_le_mul_of_nonneg_left ?_ (hK0 X)
          have hbX : b ∈ X := (Finset.mem_filter.mp hX).2.1
          have hexp : 0 < Real.exp (κ * ((X.card : ℝ) - 1)) := Real.exp_pos _
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp]
          exact hratio X hbX
      _ = total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) Finset.univ -
            total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
              (Finset.univ.erase b) := hsum
      _ ≤ total supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card)
            (Finset.univ.erase b) * (Real.exp κ - 1) := by
          linarith [hZb]
  have hsets : (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X) =
      (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) := by
    ext X
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨Finset.subset_univ _, h.2.2, h.2.1⟩,
      fun h ↦ ⟨Finset.mem_univ _, h.2.2, h.2.1⟩⟩
  rw [hsets]
  calc ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        activity supp (prodWt ε) X * Ω ^ X.card
      ≤ ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
          Real.exp (-κ) *
            (activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
              Real.exp (-(κ * ((X.card : ℝ) - 1)))) := by
        refine Finset.sum_le_sum fun X _ ↦ ?_
        have hΩpow : Ω ^ X.card =
            (Ω * Real.exp κ) ^ X.card * Real.exp (-(κ * (X.card : ℝ))) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          have h0 : (X.card : ℝ) * κ + -(κ * (X.card : ℝ)) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
        have hsp : Real.exp (-(κ * (X.card : ℝ))) =
            Real.exp (-κ) * Real.exp (-(κ * ((X.card : ℝ) - 1))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have he1 : 0 ≤ Real.exp (-κ) := (Real.exp_pos _).le
        have he2 : 0 ≤ Real.exp (-(κ * ((X.card : ℝ) - 1))) := (Real.exp_pos _).le
        rw [hΩpow, hsp]
        calc activity supp (prodWt ε) X * ((Ω * Real.exp κ) ^ X.card *
              (Real.exp (-κ) * Real.exp (-(κ * ((X.card : ℝ) - 1)))))
            = Real.exp (-κ) * ((activity supp (prodWt ε) X * (Ω * Real.exp κ) ^ X.card) *
                Real.exp (-(κ * ((X.card : ℝ) - 1)))) := by ring
          _ ≤ Real.exp (-κ) *
                (activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
                  Real.exp (-(κ * ((X.card : ℝ) - 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hi X) he2) he1
    _ = Real.exp (-κ) *
          ∑ X ∈ (Finset.univ : Finset ι).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
            activity supp (prodWt fun p ↦ ε p * (Ω * Real.exp κ) ^ (supp p).card) X *
              Real.exp (-(κ * ((X.card : ℝ) - 1))) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-κ) * (Real.exp κ - 1) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = 1 - Real.exp (-κ) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ κ := by linarith [Real.add_one_le_exp (-κ)]

end Constant

end

end Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D
