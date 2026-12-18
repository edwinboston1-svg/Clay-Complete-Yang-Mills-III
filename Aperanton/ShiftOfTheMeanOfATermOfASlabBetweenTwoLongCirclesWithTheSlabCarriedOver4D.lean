/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

/-!
# The shift of the mean of a term of a slab between two long circles, the slab carried over

Namespace `Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D`.

A closed time slab of the slices `a, …, a + w` of a circle of `L` stops, `w + 1 ≤ L`, is carried
to the slab of the slices `a', …, a' + w` of a circle of `L'` stops, `w + 1 ≤ L'`, by the map of
times `a + k ↦ a' + k`. A function `F` of the links of the first slab is read on the second
circle as `F ∘ pullConfig a a'`. The function of the two boundary slices of the slab
(`slabTwoSliceFn`: the conditional Wilson mean given the links outside the interior) is the same
for the two, at every plaquette function and every coupling. With the shift of the mean of a
function of two slices between two long circles this gives, with no further premise: for every
continuous gauge-invariant function `F` of the links of a closed slab of `n + 1` layers with
`|F| ≤ C`, the Wilson means of `F` on a circle `L₁ ≥ N + n + 1` and of its carried copy on a
circle `L₂ ≥ N + n + 1` differ by at most `3 C (exp A - 1)`, `A = exactAxis0Defect G R β N Ms`.

* `timeMap`, `siteMap`, `linkMap`, `plaqMap`, `pullConfig`: the map of times and the maps of
  sites, links, plaquettes and configurations it gives.
* `timeMap_add_natCast`, `timeMap_self`, `timeMap_timeMap`, `siteMap_siteMap`,
  `linkMap_linkMap`: the map on the times `a + k`, `k < L`, and the way back.
* `slabInterior_linkMap`, `slabClosed_linkMap`, `slabInterior_linkMap_iff`: the interior and
  the closed slab are carried to the interior and the closed slab.
* `siteMap_shift_succ`, `siteMap_shift_zero`, `holonomy_plaqMap`: the map of sites commutes
  with the shifts read by a plaquette of the slab, and the holonomy of a carried plaquette is
  the holonomy of the plaquette in the pulled-back configuration.
* `plaqReads_cases`, `plaqReads_plaqMap`, `plaqMap_plaqMap`: the plaquettes that read an
  interior link of the slab, on the two circles.
* `interiorEquiv`: the interior links of the two slabs, as an equivalence.
* `siteMap_shift_of_slabClosed`, `pullConfig_gaugeTransform4D`, `carried_local`,
  `carried_gauge`: the carried function reads only the closed slab of the other circle and is
  gauge invariant there.
* `slabTwoSliceFn_pullConfig`: the two functions of the boundary slices are equal.
* `wilson_slabTerm_mean_shift`: the shift of the mean between two long circles.
* `box_slabTerm_mean_shift_of_le`, `box_slabTerm_family_mean_shift_of_le`: at the side `2N`
  with the slice `slice4 N`, a term of the half box and its copies on the full box: the bound
  `3 C (exp (43 r) - 1)` where the box of the side `N` reads at most `r ≤ 1/40`, and for a
  finite family with two copies each `6 (∑ C i) (exp (43 r) - 1)`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.RegionConditionalExpectation4D Aperanton.SlabTwoSliceReduction4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
open Aperanton.TraceRung (slice4 kernel_box_facts)

noncomputable section

/-! ## Part 1. A slab of one circle carried to another circle -/

section Carry

variable {L L' : ℕ} {Ms : Fin 3 → ℕ}

/-- The map of times `a + k ↦ a' + k`, for `k < L`. -/
def timeMap (a : ZMod L) (a' : ZMod L') (t : ZMod L) : ZMod L' :=
  a' + (((t - a).val : ℕ) : ZMod L')

lemma timeMap_add_natCast (a : ZMod L) (a' : ZMod L') {k : ℕ} (hk : k < L) :
    timeMap a a' (a + (k : ZMod L)) = a' + (k : ZMod L') := by
  unfold timeMap
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk]

lemma timeMap_self [NeZero L] (a : ZMod L) (a' : ZMod L') : timeMap a a' a = a' := by
  simpa using timeMap_add_natCast a a' (k := 0) (NeZero.pos L)

/-- The times of a segment are carried to the times of the segment of the other circle. -/
lemma inSeg_timeMap {a : ZMod L} (a' : ZMod L') {n : ℕ} (hn : n ≤ L) {t : ZMod L}
    (ht : inSeg a n t) : inSeg a' n (timeMap a a' t) := by
  obtain ⟨k, hk, rfl⟩ := ht
  exact ⟨k, hk, timeMap_add_natCast a a' (lt_of_lt_of_le hk hn)⟩

lemma inSeg_succ_timeMap {a : ZMod L} (a' : ZMod L') {w : ℕ} (hw : w ≤ L) {t : ZMod L}
    (ht : inSeg (a + 1) (w - 1) t) : inSeg (a' + 1) (w - 1) (timeMap a a' t) := by
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨k, hk, ?_⟩
  have h1 : a + 1 + (k : ZMod L) = a + ((k + 1 : ℕ) : ZMod L) := by
    push_cast
    ring
  have h2 : a' + ((k + 1 : ℕ) : ZMod L') = a' + 1 + (k : ZMod L') := by
    push_cast
    ring
  rw [h1, timeMap_add_natCast a a' (by omega), h2]

/-- The way back: on the times of a segment no longer than either circle. -/
lemma timeMap_timeMap {a : ZMod L} {a' : ZMod L'} {n : ℕ} (hn : n ≤ L) (hn' : n ≤ L')
    {t : ZMod L} (ht : inSeg a n t) : timeMap a' a (timeMap a a' t) = t := by
  obtain ⟨k, hk, rfl⟩ := ht
  rw [timeMap_add_natCast a a' (lt_of_lt_of_le hk hn),
    timeMap_add_natCast a' a (lt_of_lt_of_le hk hn')]

/-- The map of sites: the time carried by `timeMap`, the point of the slice kept. -/
def siteMap (a : ZMod L) (a' : ZMod L') (z : Site4D (cons4 L Ms)) : Site4D (cons4 L' Ms) :=
  consSite4D (timeMap a a' (siteTime z)) (Fin.tail z)

lemma siteMap_cons (a : ZMod L) (a' : ZMod L') (t : ZMod L) (x : Site3D Ms) :
    siteMap a a' (consSite4D t x) = consSite4D (timeMap a a' t) x := by
  unfold siteMap siteTime
  rw [tail_consSite4D]
  rfl

lemma siteMap_siteMap {a : ZMod L} {a' : ZMod L'} {n : ℕ} (hn : n ≤ L) (hn' : n ≤ L')
    {z : Site4D (cons4 L Ms)} (hz : inSeg a n (siteTime z)) :
    siteMap a' a (siteMap a a' z) = z := by
  obtain ⟨t, x, rfl⟩ : ∃ (t : ZMod L) (x : Site3D Ms), z = consSite4D t x :=
    ⟨z 0, Fin.tail z, (consSite4D_self_tail z).symm⟩
  have ht : inSeg a n t := hz
  rw [siteMap_cons, siteMap_cons, timeMap_timeMap hn hn' ht]

/-- The map of sites commutes with a shift in a direction of the slice. -/
lemma siteMap_shift_succ (a : ZMod L) (a' : ZMod L') (z : Site4D (cons4 L Ms)) (b : Fin 3) :
    siteMap a a' (shiftSite4D z (Fin.succ b)) = shiftSite4D (siteMap a a' z) (Fin.succ b) := by
  obtain ⟨t, x, rfl⟩ : ∃ (t : ZMod L) (x : Site3D Ms), z = consSite4D t x :=
    ⟨z 0, Fin.tail z, (consSite4D_self_tail z).symm⟩
  rw [shiftSite4D_cons_succ, siteMap_cons, siteMap_cons, shiftSite4D_cons_succ]

/-- The map of sites commutes with the shift in time at the time `a + k`, `k + 1 < L`. -/
lemma siteMap_shift_zero (a : ZMod L) (a' : ZMod L') {k : ℕ} (hk : k + 1 < L)
    (x : Site3D Ms) :
    siteMap a a' (shiftSite4D (consSite4D (a + (k : ZMod L)) x) 0) =
      shiftSite4D (siteMap a a' (consSite4D (a + (k : ZMod L)) x)) 0 := by
  have h1 : a + (k : ZMod L) + 1 = a + ((k + 1 : ℕ) : ZMod L) := by
    push_cast
    ring
  have h2 : a' + ((k + 1 : ℕ) : ZMod L') = a' + (k : ZMod L') + 1 := by
    push_cast
    ring
  rw [shiftSite4D_cons_zero, siteMap_cons, siteMap_cons, shiftSite4D_cons_zero, h1,
    timeMap_add_natCast a a' hk, timeMap_add_natCast a a' (by omega), h2]

/-- The map of links: the site carried, the direction kept. -/
def linkMap (a : ZMod L) (a' : ZMod L') (e : Link4D (cons4 L Ms)) : Link4D (cons4 L' Ms) :=
  (siteMap a a' e.1, e.2)

/-- The map of plaquettes: the site carried, the plane kept. -/
def plaqMap (a : ZMod L) (a' : ZMod L') (p : Plaquette4D (cons4 L Ms)) :
    Plaquette4D (cons4 L' Ms) :=
  (siteMap a a' p.1, p.2)

/-- A configuration of the circle `L'` read on the circle `L` along the map of links. -/
def pullConfig {G : Type*} (a : ZMod L) (a' : ZMod L') (U : Link4D (cons4 L' Ms) → G) :
    Link4D (cons4 L Ms) → G :=
  fun e ↦ U (linkMap a a' e)

lemma pullConfig_apply {G : Type*} (a : ZMod L) (a' : ZMod L') (U : Link4D (cons4 L' Ms) → G)
    (e : Link4D (cons4 L Ms)) : pullConfig a a' U e = U (linkMap a a' e) := rfl

lemma continuous_pullConfig {G : Type*} [TopologicalSpace G] (a : ZMod L) (a' : ZMod L') :
    Continuous (pullConfig (G := G) (Ms := Ms) a a') :=
  continuous_pi fun e ↦ continuous_apply (linkMap a a' e)

/-- The interior of the slab is carried into the interior of the slab. -/
lemma slabInterior_linkMap {a : ZMod L} (a' : ZMod L') {w : ℕ} (hw : w ≤ L)
    {e : Link4D (cons4 L Ms)} (he : slabInterior a w e) :
    slabInterior a' w (linkMap a a' e) := by
  rcases he with ⟨h0, ht⟩ | ⟨hne, ht⟩
  · exact Or.inl ⟨h0, inSeg_timeMap a' hw ht⟩
  · exact Or.inr ⟨hne, inSeg_succ_timeMap a' hw ht⟩

/-- The closed slab is carried into the closed slab. -/
lemma slabClosed_linkMap {a : ZMod L} (a' : ZMod L') {w : ℕ} (hw : w + 1 ≤ L)
    {e : Link4D (cons4 L Ms)} (he : slabClosed a w e) : slabClosed a' w (linkMap a a' e) := by
  rcases he with ⟨h0, ht⟩ | ⟨hne, ht⟩
  · exact Or.inl ⟨h0, inSeg_timeMap a' (by omega) ht⟩
  · exact Or.inr ⟨hne, inSeg_timeMap a' hw ht⟩

lemma slabClosed_of_slabInterior {a : ZMod L} {w : ℕ} {e : Link4D (cons4 L Ms)}
    (he : slabInterior a w e) : slabClosed a w e := by
  rcases he with ⟨h0, ht⟩ | ⟨hne, ht⟩
  · exact Or.inl ⟨h0, ht⟩
  · exact Or.inr ⟨hne, inSeg_mono (Nat.le_succ w) (inSeg_of_succ ht)⟩

lemma inSeg_time_of_slabClosed {a : ZMod L} {w : ℕ} {e : Link4D (cons4 L Ms)}
    (he : slabClosed a w e) : inSeg a (w + 1) (linkTime e) := by
  rcases he with ⟨_, ht⟩ | ⟨_, ht⟩
  · exact inSeg_mono (Nat.le_succ w) ht
  · exact ht

/-- The way back, on the links of the closed slab. -/
lemma linkMap_linkMap {a : ZMod L} {a' : ZMod L'} {w : ℕ} (hw : w + 1 ≤ L) (hw' : w + 1 ≤ L')
    {e : Link4D (cons4 L Ms)} (he : slabClosed a w e) : linkMap a' a (linkMap a a' e) = e :=
  Prod.ext (siteMap_siteMap (z := e.1) hw hw' (inSeg_time_of_slabClosed he)) rfl

/-- A link of the closed slab is in the interior exactly when its carried copy is. -/
lemma slabInterior_linkMap_iff {a : ZMod L} {a' : ZMod L'} {w : ℕ} (hw : w + 1 ≤ L)
    (hw' : w + 1 ≤ L') {e : Link4D (cons4 L Ms)} (he : slabClosed a w e) :
    slabInterior a' w (linkMap a a' e) ↔ slabInterior a w e := by
  refine ⟨fun h ↦ ?_, fun h ↦ slabInterior_linkMap a' (by omega) h⟩
  have h2 := slabInterior_linkMap a (by omega : w ≤ L') h
  rwa [linkMap_linkMap hw hw' he] at h2

lemma plaqMap_inl (a : ZMod L) (a' : ZMod L') (t : ZMod L) (x : Site3D Ms) (b : Fin 3) :
    plaqMap a a' (plaqSplitEquiv L Ms (Sum.inl (t, (x, b)))) =
      plaqSplitEquiv L' Ms (Sum.inl (timeMap a a' t, (x, b))) := by
  rw [plaqSplitEquiv_inl, plaqSplitEquiv_inl]
  exact Prod.ext (siteMap_cons a a' t x) rfl

lemma plaqMap_inr (a : ZMod L) (a' : ZMod L') (t : ZMod L) (x : Site3D Ms)
    (ab : { pq : Fin 3 × Fin 3 // pq.1 < pq.2 }) :
    plaqMap a a' (plaqSplitEquiv L Ms (Sum.inr (t, (x, ab)))) =
      plaqSplitEquiv L' Ms (Sum.inr (timeMap a a' t, (x, ab))) := by
  rw [plaqSplitEquiv_inr, plaqSplitEquiv_inr]
  exact Prod.ext (siteMap_cons a a' t x) rfl

/-- **The plaquettes that read an interior link of the slab.** Such a plaquette is a plaquette
    with a time side at a time `a + k`, `k < w`, or a plaquette of a slice `a + 1 + k`,
    `k < w - 1`. -/
lemma plaqReads_cases {a : ZMod L} {w : ℕ} {p : Plaquette4D (cons4 L Ms)}
    (hp : plaqReads (slabInterior a w) p) :
    (∃ (k : ℕ) (x : Site3D Ms) (b : Fin 3), k < w ∧
        p = plaqSplitEquiv L Ms (Sum.inl (a + (k : ZMod L), (x, b)))) ∨
      (∃ (t : ZMod L) (x : Site3D Ms) (ab : { pq : Fin 3 × Fin 3 // pq.1 < pq.2 }),
        inSeg (a + 1) (w - 1) t ∧ p = plaqSplitEquiv L Ms (Sum.inr (t, (x, ab)))) := by
  obtain ⟨c, rfl⟩ := (plaqSplitEquiv L Ms).surjective p
  rcases c with ⟨t, x, b⟩ | ⟨t, x, ab⟩
  · left
    rw [plaqSplitEquiv_inl] at hp
    unfold plaqReads at hp
    dsimp only at hp
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ] at hp
    rw [slabInterior_temporal, slabInterior_spatial, slabInterior_temporal,
      slabInterior_spatial] at hp
    have ht : inSeg a w t := by
      rcases hp with h | h | h | h
      · exact h
      · exact inSeg_of_succ_succ h
      · exact h
      · exact inSeg_of_succ h
    obtain ⟨k, hk, rfl⟩ := ht
    exact ⟨k, x, b, hk, rfl⟩
  · right
    rw [plaqSplitEquiv_inr] at hp
    unfold plaqReads at hp
    dsimp only at hp
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ] at hp
    rw [slabInterior_spatial, slabInterior_spatial, slabInterior_spatial,
      slabInterior_spatial] at hp
    rcases hp with h | h | h | h <;> exact ⟨t, x, ab, h, rfl⟩

/-- A plaquette that reads the interior of the slab is carried to one that reads the interior
    of the slab of the other circle. -/
lemma plaqReads_plaqMap {a : ZMod L} (a' : ZMod L') {w : ℕ} (hw : w ≤ L)
    {p : Plaquette4D (cons4 L Ms)} (hp : plaqReads (slabInterior a w) p) :
    plaqReads (slabInterior a' w) (plaqMap a a' p) := by
  rcases plaqReads_cases hp with ⟨k, x, b, hk, rfl⟩ | ⟨t, x, ab, ht, rfl⟩
  · rw [plaqMap_inl, plaqSplitEquiv_inl]
    have h1 : inSeg a' w (timeMap a a' (a + (k : ZMod L))) :=
      inSeg_timeMap a' hw ⟨k, hk, rfl⟩
    exact Or.inl ((slabInterior_temporal a' w _ x).mpr h1)
  · rw [plaqMap_inr, plaqSplitEquiv_inr]
    have h1 : inSeg (a' + 1) (w - 1) (timeMap a a' t) := inSeg_succ_timeMap a' hw ht
    exact Or.inl ((slabInterior_spatial a' w _ x _).mpr h1)

/-- The way back, on the plaquettes that read the interior of the slab. -/
lemma plaqMap_plaqMap {a : ZMod L} {a' : ZMod L'} {w : ℕ} (hw : w + 1 ≤ L) (hw' : w + 1 ≤ L')
    {p : Plaquette4D (cons4 L Ms)} (hp : plaqReads (slabInterior a w) p) :
    plaqMap a' a (plaqMap a a' p) = p := by
  obtain ⟨hin, -, -, -⟩ := slab_plaqReads_inside a w p hp
  exact Prod.ext (siteMap_siteMap (z := p.1) hw hw' (inSeg_time_of_slabClosed hin)) rfl

lemma holonomy_plaqMap_inl {G : Type*} [Group G] (a : ZMod L) (a' : ZMod L') {k : ℕ}
    (hk : k + 1 < L) (x : Site3D Ms) (b : Fin 3) (U : Link4D (cons4 L' Ms) → G) :
    plaquetteHolonomy4D U
        (plaqMap a a' (plaqSplitEquiv L Ms (Sum.inl (a + (k : ZMod L), (x, b))))) =
      plaquetteHolonomy4D (pullConfig a a' U)
        (plaqSplitEquiv L Ms (Sum.inl (a + (k : ZMod L), (x, b)))) := by
  rw [plaqSplitEquiv_inl]
  unfold plaquetteHolonomy4D plaqMap pullConfig linkMap
  dsimp only
  rw [siteMap_shift_zero a a' hk x, siteMap_shift_succ]

lemma holonomy_plaqMap_inr {G : Type*} [Group G] (a : ZMod L) (a' : ZMod L') (t : ZMod L)
    (x : Site3D Ms) (ab : { pq : Fin 3 × Fin 3 // pq.1 < pq.2 })
    (U : Link4D (cons4 L' Ms) → G) :
    plaquetteHolonomy4D U (plaqMap a a' (plaqSplitEquiv L Ms (Sum.inr (t, (x, ab))))) =
      plaquetteHolonomy4D (pullConfig a a' U)
        (plaqSplitEquiv L Ms (Sum.inr (t, (x, ab)))) := by
  rw [plaqSplitEquiv_inr]
  unfold plaquetteHolonomy4D plaqMap pullConfig linkMap
  dsimp only
  rw [siteMap_shift_succ, siteMap_shift_succ]

/-- **The holonomy of a carried plaquette.** For a plaquette that reads the interior of the
    slab, `w + 1 ≤ L`: the holonomy of its carried copy in a configuration of the circle `L'` is
    its holonomy in the pulled-back configuration. -/
lemma holonomy_plaqMap {G : Type*} [Group G] {a : ZMod L} (a' : ZMod L') {w : ℕ}
    (hw : w + 1 ≤ L) {p : Plaquette4D (cons4 L Ms)} (hp : plaqReads (slabInterior a w) p)
    (U : Link4D (cons4 L' Ms) → G) :
    plaquetteHolonomy4D U (plaqMap a a' p) = plaquetteHolonomy4D (pullConfig a a' U) p := by
  rcases plaqReads_cases hp with ⟨k, x, b, hk, rfl⟩ | ⟨t, x, ab, -, rfl⟩
  · exact holonomy_plaqMap_inl a a' (by omega) x b U
  · exact holonomy_plaqMap_inr a a' t x ab U

/-- The interior links of the slab on the circle `L` and on the circle `L'`. -/
def interiorEquiv (a : ZMod L) (a' : ZMod L') {w : ℕ} (hw : w + 1 ≤ L) (hw' : w + 1 ≤ L') :
    Subtype (slabInterior (Ms := Ms) a w) ≃ Subtype (slabInterior (Ms := Ms) a' w) where
  toFun e := ⟨linkMap a a' e.1, slabInterior_linkMap a' (by omega) e.2⟩
  invFun e := ⟨linkMap a' a e.1, slabInterior_linkMap a (by omega) e.2⟩
  left_inv e := Subtype.ext (linkMap_linkMap hw hw' (slabClosed_of_slabInterior e.2))
  right_inv e := Subtype.ext (linkMap_linkMap hw' hw (slabClosed_of_slabInterior e.2))

/-- The map of sites commutes with the shift read by a link of the closed slab. -/
lemma siteMap_shift_of_slabClosed {a : ZMod L} (a' : ZMod L') {w : ℕ} (hw : w + 1 ≤ L)
    {e : Link4D (cons4 L Ms)} (he : slabClosed a w e) :
    siteMap a a' (shiftSite4D e.1 e.2) = shiftSite4D (siteMap a a' e.1) e.2 := by
  rcases link_cases e with ⟨t, x, rfl⟩ | ⟨t, x, b, rfl⟩
  · rw [slabClosed_temporal] at he
    obtain ⟨k, hk, rfl⟩ := he
    exact siteMap_shift_zero a a' (by omega) x
  · exact siteMap_shift_succ a a' _ b

/-- A gauge transformation of the circle `L'`, read on the circle `L`, is on the closed slab
    the gauge transformation of the pulled-back configuration by the carried gauge function. -/
lemma pullConfig_gaugeTransform4D {G : Type*} [Group G] {a : ZMod L} (a' : ZMod L') {w : ℕ}
    (hw : w + 1 ≤ L) (γ : Site4D (cons4 L' Ms) → G) (U : Link4D (cons4 L' Ms) → G)
    {e : Link4D (cons4 L Ms)} (he : slabClosed a w e) :
    pullConfig a a' (gaugeTransform4D γ U) e =
      gaugeTransform4D (fun z ↦ γ (siteMap a a' z)) (pullConfig a a' U) e := by
  unfold pullConfig gaugeTransform4D linkMap
  dsimp only
  rw [siteMap_shift_of_slabClosed a' hw he]

/-- **The carried function reads only the closed slab of the other circle.** -/
lemma carried_local {G : Type*} {a : ZMod L} (a' : ZMod L') {w : ℕ} (hw : w + 1 ≤ L)
    {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hloc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (U₁ U₂ : Link4D (cons4 L' Ms) → G)
    (hU : ∀ e : Link4D (cons4 L' Ms), slabClosed a' w e → U₁ e = U₂ e) :
    F (pullConfig a a' U₁) = F (pullConfig a a' U₂) :=
  hloc _ _ fun _ he ↦ hU _ (slabClosed_linkMap a' hw he)

/-- **The carried function is gauge invariant.** For `F` that reads only the closed slab and is
    invariant under the gauge transformations of the circle `L`: the function `F ∘ pullConfig`
    is invariant under the gauge transformations of the circle `L'`. -/
lemma carried_gauge {G : Type*} [Group G] {a : ZMod L} (a' : ZMod L') {w : ℕ}
    (hw : w + 1 ≤ L) {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hloc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hgauge : ∀ (γ : Site4D (cons4 L Ms) → G) (U : Link4D (cons4 L Ms) → G),
      F (gaugeTransform4D γ U) = F U)
    (γ : Site4D (cons4 L' Ms) → G) (U : Link4D (cons4 L' Ms) → G) :
    F (pullConfig a a' (gaugeTransform4D γ U)) = F (pullConfig a a' U) := by
  have h := hloc _ _ fun _ he ↦ pullConfig_gaugeTransform4D a' hw γ U he
  exact h.trans (hgauge _ _)

end Carry

/-! ## Part 2. The function of the two boundary slices does not depend on the circle -/

section Reduction

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {L L' : ℕ} [NeZero L] [NeZero L'] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [∀ a, NeZero (Ms a)] in
/-- **The two patched configurations agree on the closed slab.** The configuration of the circle
    `L'` with the two boundary slices `Va`, `Vb` and the interior links `u` carried over, read
    on the circle `L`, is on the closed slab the configuration of the circle `L` with the same
    boundary slices and the interior links `u`. -/
lemma pullConfig_patchLinks_twoSliceConfig (a : ZMod L) (a' : ZMod L') {w : ℕ} (hw1 : 1 ≤ w)
    (hw : w + 1 ≤ L) (hw' : w + 1 ≤ L') (Va Vb : Link3D Ms → G)
    (u : Subtype (slabInterior (Ms := Ms) a w) → G) (e : Link4D (cons4 L Ms))
    (he : slabClosed a w e) :
    pullConfig a a' (patchLinks (slabInterior a' w)
        (Equiv.piCongrLeft (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
          (interiorEquiv a a' hw hw') u)
        (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)) e =
      patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb) e := by
  rw [pullConfig_apply]
  by_cases hP : slabInterior a w e
  · have hP' : slabInterior a' w (linkMap a a' e) := slabInterior_linkMap a' (by omega) hP
    rw [patchLinks_of_mem (slabInterior a w) u _ hP,
      patchLinks_of_mem (slabInterior a' w) _ _ hP']
    exact Equiv.piCongrLeft_apply_apply (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
      (interiorEquiv a a' hw hw') u ⟨e, hP⟩
  · have hP' : ¬ slabInterior a' w (linkMap a a' e) := fun h ↦
      hP ((slabInterior_linkMap_iff hw hw' he).mp h)
    rw [patchLinks_of_not_mem (slabInterior a w) u _ hP,
      patchLinks_of_not_mem (slabInterior a' w) _ _ hP']
    obtain ⟨t, x, b, rfl, ht⟩ := slab_boundary_cases a w e he hP
    have hlm : linkMap a a' (consSite4D t x, Fin.succ b) =
        (consSite4D (timeMap a a' t) x, Fin.succ b) := Prod.ext (siteMap_cons a a' t x) rfl
    rw [hlm, twoSliceConfig_spatial, twoSliceConfig_spatial]
    rcases ht with rfl | rfl
    · rw [timeMap_self, twoSliceFamily_left, twoSliceFamily_left]
    · have hk : timeMap a a' (a + (w : ZMod L)) = a' + (w : ZMod L') :=
        timeMap_add_natCast a a' (by omega)
      rw [hk, twoSliceFamily_right G (slab_far_ne_near a' hw1 hw'),
        twoSliceFamily_right G (slab_far_ne_near a hw1 hw)]

/-- **The function of the two boundary slices does not depend on the circle.** Let `F` read only
    the links of the closed slab of the slices `a, …, a + w` of the circle `L`, `1 ≤ w`,
    `w + 1 ≤ L`, and let `a'` be a time of a circle `L'` with `w + 1 ≤ L'`. The function of the
    two boundary slices of the carried function `F ∘ pullConfig a a'` on the circle `L'` is the
    function of the two boundary slices of `F` on the circle `L`, for every plaquette function
    and every coupling. -/
theorem slabTwoSliceFn_pullConfig (s : G → ℝ) (β : ℝ) (a : ZMod L) (a' : ZMod L') {w : ℕ}
    (hw1 : 1 ≤ w) (hw : w + 1 ≤ L) (hw' : w + 1 ≤ L')
    {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (Va Vb : Link3D Ms → G) :
    slabTwoSliceFn G s β a' w (fun U ↦ F (pullConfig a a' U)) Va Vb =
      slabTwoSliceFn G s β a w F Va Vb := by
  have key : ∀ H : (Link4D (cons4 L Ms) → G) → ℝ,
      (∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
        (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∫ u', regionInnerWeight G s β (slabInterior a' w)
            (patchLinks (slabInterior a' w) u'
              (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)) *
          H (pullConfig a a' (patchLinks (slabInterior a' w) u'
            (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)))
          ∂(regionHaar G (cons4 L' Ms) (slabInterior a' w)) =
        ∫ u, regionInnerWeight G s β (slabInterior a w)
            (patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb)) *
          H (patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb))
          ∂(regionHaar G (cons4 L Ms) (slabInterior a w)) := by
    intro H hH
    have hΘ : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
          (interiorEquiv a a' hw hw'))
        (regionHaar G (cons4 L Ms) (slabInterior a w))
        (regionHaar G (cons4 L' Ms) (slabInterior a' w)) :=
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ probHaar G)
        (interiorEquiv a a' hw hw')
    refine (hΘ.integral_comp' (fun u' : Subtype (slabInterior (Ms := Ms) a' w) → G ↦
      regionInnerWeight G s β (slabInterior a' w)
          (patchLinks (slabInterior a' w) u'
            (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)) *
        H (pullConfig a a' (patchLinks (slabInterior a' w) u'
          (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb))))).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hA : ∀ e : Link4D (cons4 L Ms), slabClosed a w e →
        pullConfig a a' (patchLinks (slabInterior a' w)
          (Equiv.piCongrLeft (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
            (interiorEquiv a a' hw hw') u)
          (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)) e =
        patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb) e :=
      fun e he ↦ pullConfig_patchLinks_twoSliceConfig G a a' hw1 hw hw' Va Vb u e he
    change regionInnerWeight G s β (slabInterior a' w)
          (patchLinks (slabInterior a' w)
            (Equiv.piCongrLeft (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
              (interiorEquiv a a' hw hw') u)
            (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)) *
        H (pullConfig a a' (patchLinks (slabInterior a' w)
          (Equiv.piCongrLeft (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
            (interiorEquiv a a' hw hw') u)
          (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb))) =
      regionInnerWeight G s β (slabInterior a w)
          (patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb)) *
        H (patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb))
    rw [hH _ _ hA]
    congr 1
    unfold regionInnerWeight
    congr 2
    refine (Finset.sum_nbij' (plaqMap (Ms := Ms) a a') (plaqMap (Ms := Ms) a' a)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro p hp
      have hp' : plaqReads (slabInterior a w) p := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, plaqReads_plaqMap a' (by omega) hp'⟩
    · intro p hp
      have hp' : plaqReads (slabInterior a' w) p := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, plaqReads_plaqMap a (by omega) hp'⟩
    · intro p hp
      have hp' : plaqReads (slabInterior a w) p := (Finset.mem_filter.mp hp).2
      exact plaqMap_plaqMap hw hw' hp'
    · intro p hp
      have hp' : plaqReads (slabInterior a' w) p := (Finset.mem_filter.mp hp).2
      exact plaqMap_plaqMap hw' hw hp'
    · intro p hp
      have hp' : plaqReads (slabInterior a w) p := (Finset.mem_filter.mp hp).2
      have h1 : plaquetteHolonomy4D (patchLinks (slabInterior a' w)
            (Equiv.piCongrLeft (fun _ : Subtype (slabInterior (Ms := Ms) a' w) ↦ G)
              (interiorEquiv a a' hw hw') u)
            (twoSliceConfig G a' (a' + (w : ZMod L')) Va Vb)) (plaqMap a a' p) =
          plaquetteHolonomy4D
            (patchLinks (slabInterior a w) u (twoSliceConfig G a (a + (w : ZMod L)) Va Vb))
            p :=
        (holonomy_plaqMap a' hw hp' _).trans
          (plaquetteHolonomy4D_congr_inside hA (slab_plaqReads_inside a w p hp'))
      exact congrArg s h1.symm
  unfold slabTwoSliceFn
  rw [regionCondExpect_eq_inner, regionCondExpect_eq_inner]
  have hnum := key F hF_loc
  have hden := key (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [mul_one] at hden
  rw [hnum, hden]

end Reduction

/-! ## Part 3. The shift of the mean of a term of a slab, with no premise on the two functions
of the boundary slices -/

section Wilson

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The shift of the mean of a term of a closed time slab between two long circles.** On the
    circles `L₁`, `L₂` with `N + n + 1 ≤ L₁`, `N + n + 1 ≤ L₂`: let `F` be a continuous
    gauge-invariant function that reads only the links of the closed slab of the slices
    `a₁, …, a₁ + n + 1` of the circle `L₁`, with `|F| ≤ C`. The Wilson mean on the circle `L₂` of
    `F` carried to the slab of the slices `a₂, …, a₂ + n + 1` and the Wilson mean of `F` on the
    circle `L₁` differ by at most `3 C (exp A - 1)`, `A = exactAxis0Defect G R β N Ms`. -/
theorem wilson_slabTerm_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁]
    [NeZero L₂] (n : ℕ) (h₁ : N + (n + 1) ≤ L₁) (h₂ : N + (n + 1) ≤ L₂)
    (a₁ : ZMod L₁) (a₂ : ZMod L₂) {F : (Link4D (cons4 L₁ Ms) → G) → ℝ} (hF : Continuous F)
    (hloc : ∀ U₁ U₂ : Link4D (cons4 L₁ Ms) → G,
      (∀ e : Link4D (cons4 L₁ Ms), slabClosed a₁ (n + 1) e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hgauge : ∀ (γ : Site4D (cons4 L₁ Ms) → G) (U : Link4D (cons4 L₁ Ms) → G),
      F (gaugeTransform4D γ U) = F U)
    {C : ℝ} (hC : ∀ U, |F U| ≤ C) :
    |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (fun U ↦ F (pullConfig a₁ a₂ U)) -
        ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) F| ≤
      3 * (C * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
  have hNpos : 0 < N := NeZero.pos N
  refine wilson_slab_term_mean_shift G R hβ Ms N L₁ L₂ n h₁ h₂ a₁ a₂ hF
    (hF.comp (continuous_pullConfig a₁ a₂)) hloc ?_ hgauge hC ?_
  · intro U₁ U₂ hU
    exact carried_local a₂ (by omega) hloc U₁ U₂ hU
  · intro Va Vb
    exact slabTwoSliceFn_pullConfig G (charPlaq G R) β a₁ a₂ (by omega) (by omega) (by omega)
      hloc Va Vb

/-- **A term of the half box and its copy on the full box, where the box of the side `N` reads
    at most `r ≤ 1/40`.** At the side `2N` with the slice `slice4 N`: `cons4 (2N) (slice4 N)`
    is the half box and `cons4 (4N) (slice4 N)` the full box. For a continuous gauge-invariant
    function `F` of the links of the closed slab of the slices `q, …, q + n + 1` of the half
    box, `n + 1 ≤ N`, with `|F| ≤ C`: the mean on the full box of `F` carried to the slab at `p`
    and the mean of `F` on the half box differ by at most `3 C (exp (43 r) - 1)`. -/
theorem box_slabTerm_mean_shift_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40) (n : ℕ) (hn : n + 1 ≤ N)
    (q : ZMod (2 * N)) (p : ZMod (2 * (2 * N)))
    {F : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ} (hF : Continuous F)
    (hloc : ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed q (n + 1) e → U₁ e = U₂ e) →
        F U₁ = F U₂)
    (hgauge : ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F (gaugeTransform4D γ U) = F U)
    {C : ℝ} (hC : ∀ U, |F U| ≤ C) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun U ↦ F (pullConfig q p U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) F| ≤
      3 * (C * (Real.exp (43 * r) - 1)) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ ↦ 1))
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_mul hA0 (hr.trans hr40)
  have hlog : (11 : ℝ) * swapDefect4D G (charPlaq G R) β N ≤ Real.log 2 := by
    have := SwapDefectChain.two_fifths_lt_log_two
    linarith
  have h := wilson_slabTerm_mean_shift G R hβ (slice4 N) N (2 * N) (2 * (2 * N)) n (by omega)
    (by omega) q p hF hloc hgauge hC
  have hA : exactAxis0Defect G R β N (slice4 N) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
    (kernel_box_facts G R hβ N).2.2 (hq1.trans hlog)
  have he : Real.exp (exactAxis0Defect G R β N (slice4 N)) ≤ Real.exp (43 * r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul : C * (Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1) ≤
      C * (Real.exp (43 * r) - 1) := mul_le_mul_of_nonneg_left (by linarith) hC0
  linarith

/-- **A family of terms of slabs: (sum of the suprema) times the reading of the box of half the
    side.** At the side `2N` with the slice `slice4 N`: finitely many continuous gauge-invariant
    functions `F i` of the half box, each reading only the closed slab of the slices
    `q i, …, q i + n i + 1`, `n i + 1 ≤ N`, with `|F i| ≤ C i`, each carried to two slabs
    `p i`, `p' i` of the full box. Where the box of the side `N` reads at most `r ≤ 1/40`, the
    sum of the means of the copies on the full box less twice the sum of the means on the half
    box is at most `6 (∑ C i) (exp (43 r) - 1)` in absolute value. -/
theorem box_slabTerm_family_mean_shift_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40)
    {ι : Type*} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (q : ι → ZMod (2 * N)) (p p' : ι → ZMod (2 * (2 * N)))
    (F : ι → (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) :
    |∑ i ∈ S, (ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ F i (pullConfig (q i) (p i) U)) +
          ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ F i (pullConfig (q i) (p' i) U)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (F i))| ≤
      6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) := by
  have hterm : ∀ i ∈ S,
      |ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ F i (pullConfig (q i) (p i) U)) +
          ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ F i (pullConfig (q i) (p' i) U)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (F i)| ≤
        6 * (C i * (Real.exp (43 * r) - 1)) := by
    intro i hi
    have x := abs_le.mp (box_slabTerm_mean_shift_of_le G R hβ N hr hr40 (n i) (hn i hi) (q i)
      (p i) (hF i hi) (hloc i hi) (hgauge i hi) (hC i hi))
    have y := abs_le.mp (box_slabTerm_mean_shift_of_le G R hβ N hr hr40 (n i) (hn i hi) (q i)
      (p' i) (hF i hi) (hloc i hi) (hgauge i hi) (hC i hi))
    exact abs_le.mpr ⟨by linarith [x.1, y.1], by linarith [x.2, y.2]⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_mul, Finset.mul_sum]

end Wilson

end

end Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
