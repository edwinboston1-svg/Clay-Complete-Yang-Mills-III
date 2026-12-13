import Aperanton.SliceInsertionTrace4D
import Aperanton.RegionConditionalExpectation4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# A function of a time slab is, against everything outside the slab, a function of its two
  boundary slices (`Aperanton.SlabTwoSliceReduction4D`, `ST1`–`ST3`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9T
(commit `471a0b6e74`), module 3 of six. 2026-11-29.

On the torus `cons4 L Ms`, for a time `a` and a width `w`: the CLOSED SLAB is the spatial links
of the slices `a, …, a + w` and the time-like links of the layers `a, …, a + w − 1`; its
INTERIOR is the time-like links of those layers and the spatial links of the slices
`a + 1, …, a + w − 1`. The closed slab without the interior is the spatial links of the two
boundary slices `a` and `a + w`.

## What this file proves

- `ST1` (`slab_plaqReads_inside`): a plaquette that reads a link of the interior has its four
  links in the closed slab. No condition on the torus.
- `ST2` (`slabTwoSliceFn` with `continuous_slabTwoSliceFn`, `abs_slabTwoSliceFn_le`,
  `regionCondExpect_eq_slabTwoSliceFn`, `slabTwoSliceFn_gauge_left`,
  `slabTwoSliceFn_gauge_right`): for a continuous `F` that reads only the closed slab, the
  conditional expectation of `F` given the links outside the interior is a continuous function
  of the two boundary slices, bounded by the bound of `F`; if `F` is gauge invariant it is
  gauge invariant in each slice separately. Asked: `1 ≤ w` and `w + 1 ≤ L`.
- `ST3` (`ymExpect4D_mul_slab_eq`): for continuous `H` that does not read the interior,
  `E[H · F] = E[H · slabTwoSliceFn F (S_a) (S_{a+w})]`.

## What this file does not prove

No cluster inequality and no statement about a coupling. The function of the two slices is a
conditional expectation; nothing is said of its size beyond the bound of `F`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory

namespace Aperanton.SlabTwoSliceReduction4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.RegionConditionalExpectation4D

noncomputable section

/-! ## Section 1. Segments of times, the slab and its interior -/

section Slab

variable {L : ℕ} {Ms : Fin 3 → ℕ}

/-- The time `t` is one of `a, a + 1, …, a + n − 1`. -/
def inSeg (a : ZMod L) (n : ℕ) (t : ZMod L) : Prop := ∃ k : ℕ, k < n ∧ t = a + (k : ZMod L)

lemma inSeg_mono {a t : ZMod L} {n n' : ℕ} (h : n ≤ n') (ht : inSeg a n t) : inSeg a n' t := by
  obtain ⟨k, hk, rfl⟩ := ht
  exact ⟨k, lt_of_lt_of_le hk h, rfl⟩

lemma inSeg_of_succ {a t : ZMod L} {w : ℕ} (ht : inSeg (a + 1) (w - 1) t) : inSeg a w t := by
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨k + 1, by omega, ?_⟩
  push_cast
  ring

lemma inSeg_of_succ_succ {a t : ZMod L} {w : ℕ} (ht : inSeg (a + 1) (w - 1) (t + 1)) :
    inSeg a w t := by
  obtain ⟨k, hk, hkt⟩ := ht
  refine ⟨k, by omega, ?_⟩
  have h : t + 1 = a + (k : ZMod L) + 1 := by
    rw [hkt]
    ring
  exact add_right_cancel h

lemma inSeg_add_one {a t : ZMod L} {n : ℕ} (ht : inSeg a n t) : inSeg a (n + 1) (t + 1) := by
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨k + 1, by omega, ?_⟩
  push_cast
  ring

/-- The time of a site. -/
def siteTime (z : Site4D (cons4 L Ms)) : ZMod L := z 0

/-- The time of a link. -/
def linkTime (e : Link4D (cons4 L Ms)) : ZMod L := e.1 0

/-- The interior of the slab of the slices `a, …, a + w`. -/
def slabInterior (a : ZMod L) (w : ℕ) (e : Link4D (cons4 L Ms)) : Prop :=
  (e.2 = 0 ∧ inSeg a w (linkTime e)) ∨ (e.2 ≠ 0 ∧ inSeg (a + 1) (w - 1) (linkTime e))

/-- The closed slab of the slices `a, …, a + w`. -/
def slabClosed (a : ZMod L) (w : ℕ) (e : Link4D (cons4 L Ms)) : Prop :=
  (e.2 = 0 ∧ inSeg a w (linkTime e)) ∨ (e.2 ≠ 0 ∧ inSeg a (w + 1) (linkTime e))

instance instDecidablePredSlabInterior (a : ZMod L) (w : ℕ) :
    DecidablePred (slabInterior (Ms := Ms) a w) := fun _ ↦ Classical.propDecidable _

lemma slabInterior_temporal (a : ZMod L) (w : ℕ) (t : ZMod L) (x : Site3D Ms) :
    slabInterior a w (consSite4D t x, (0 : Fin 4)) ↔ inSeg a w t := by
  constructor
  · rintro (⟨_, h⟩ | ⟨hne, _⟩)
    · exact h
    · exact absurd rfl hne
  · intro h
    exact Or.inl ⟨rfl, h⟩

lemma slabInterior_spatial (a : ZMod L) (w : ℕ) (t : ZMod L) (x : Site3D Ms) (b : Fin 3) :
    slabInterior a w (consSite4D t x, Fin.succ b) ↔ inSeg (a + 1) (w - 1) t := by
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, h⟩)
    · exact absurd h0 (Fin.succ_ne_zero b)
    · exact h
  · intro h
    exact Or.inr ⟨Fin.succ_ne_zero b, h⟩

lemma slabClosed_temporal (a : ZMod L) (w : ℕ) (t : ZMod L) (x : Site3D Ms) :
    slabClosed a w (consSite4D t x, (0 : Fin 4)) ↔ inSeg a w t := by
  constructor
  · rintro (⟨_, h⟩ | ⟨hne, _⟩)
    · exact h
    · exact absurd rfl hne
  · intro h
    exact Or.inl ⟨rfl, h⟩

lemma slabClosed_spatial (a : ZMod L) (w : ℕ) (t : ZMod L) (x : Site3D Ms) (b : Fin 3) :
    slabClosed a w (consSite4D t x, Fin.succ b) ↔ inSeg a (w + 1) t := by
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, h⟩)
    · exact absurd h0 (Fin.succ_ne_zero b)
    · exact h
  · intro h
    exact Or.inr ⟨Fin.succ_ne_zero b, h⟩

/-- Every link is a time-like link or a spatial link of a slice. -/
lemma link_cases (e : Link4D (cons4 L Ms)) :
    (∃ (t : ZMod L) (x : Site3D Ms), e = (consSite4D t x, (0 : Fin 4))) ∨
      (∃ (t : ZMod L) (x : Site3D Ms) (b : Fin 3), e = (consSite4D t x, Fin.succ b)) := by
  obtain ⟨c, rfl⟩ := (linkSplitEquiv L Ms).surjective e
  rcases c with ⟨t, x⟩ | ⟨t, x, b⟩
  · exact Or.inl ⟨t, x, rfl⟩
  · exact Or.inr ⟨t, x, b, rfl⟩

/-- **`ST1`.** A plaquette that reads a link of the interior of the slab has its four links in
    the closed slab. -/
theorem slab_plaqReads_inside (a : ZMod L) (w : ℕ) (p : Plaquette4D (cons4 L Ms))
    (hp : plaqReads (slabInterior a w) p) : plaqInside (slabClosed a w) p := by
  obtain ⟨c, rfl⟩ := (plaqSplitEquiv L Ms).surjective p
  rcases c with ⟨t, x, b⟩ | ⟨t, x, ab⟩
  · rw [plaqSplitEquiv_inl] at hp ⊢
    unfold plaqReads at hp
    unfold plaqInside
    dsimp only at hp ⊢
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ] at hp ⊢
    rw [slabInterior_temporal, slabInterior_spatial, slabInterior_temporal,
      slabInterior_spatial] at hp
    rw [slabClosed_temporal, slabClosed_spatial, slabClosed_temporal, slabClosed_spatial]
    have ht : inSeg a w t := by
      rcases hp with h | h | h | h
      · exact h
      · exact inSeg_of_succ_succ h
      · exact h
      · exact inSeg_of_succ h
    exact ⟨ht, inSeg_add_one ht, ht, inSeg_mono (Nat.le_succ w) ht⟩
  · rw [plaqSplitEquiv_inr] at hp ⊢
    unfold plaqReads at hp
    unfold plaqInside
    dsimp only at hp ⊢
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ] at hp ⊢
    rw [slabInterior_spatial, slabInterior_spatial, slabInterior_spatial,
      slabInterior_spatial] at hp
    rw [slabClosed_spatial, slabClosed_spatial, slabClosed_spatial, slabClosed_spatial]
    have ht : inSeg a (w + 1) t := by
      rcases hp with h | h | h | h <;> exact inSeg_mono (Nat.le_succ w) (inSeg_of_succ h)
    exact ⟨ht, ht, ht, ht⟩

/-- A link of the closed slab outside the interior is a spatial link of the slice `a` or of the
    slice `a + w`. -/
lemma slab_boundary_cases (a : ZMod L) (w : ℕ) (e : Link4D (cons4 L Ms))
    (hQ : slabClosed a w e) (hP : ¬ slabInterior a w e) :
    ∃ (t : ZMod L) (x : Site3D Ms) (b : Fin 3),
      e = (consSite4D t x, Fin.succ b) ∧ (t = a ∨ t = a + (w : ZMod L)) := by
  rcases link_cases e with ⟨t, x, rfl⟩ | ⟨t, x, b, rfl⟩
  · rw [slabClosed_temporal] at hQ
    rw [slabInterior_temporal] at hP
    exact absurd hQ hP
  · rw [slabClosed_spatial] at hQ
    rw [slabInterior_spatial] at hP
    obtain ⟨k, hk, hkt⟩ := hQ
    refine ⟨t, x, b, rfl, ?_⟩
    by_cases h0 : k = 0
    · left
      rw [hkt, h0, Nat.cast_zero, add_zero]
    · by_cases hw : k = w
      · right
        rw [hkt, hw]
      · exfalso
        refine hP ⟨k - 1, by omega, ?_⟩
        have hk1 : ((k - 1 : ℕ) : ZMod L) + 1 = (k : ZMod L) := by
          have h1 : k - 1 + 1 = k := by omega
          exact_mod_cast congrArg (Nat.cast (R := ZMod L)) h1
        rw [hkt, ← hk1]
        ring

end Slab

/-! ## Section 2. The configuration of two slices -/

section TwoSlices

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {L : ℕ} {Ms : Fin 3 → ℕ}

/-- The family of slices with `Va` at the time `a`, `Vb` at the time `b`, and `1` elsewhere. -/
def twoSliceFamily (a b : ZMod L) (Va Vb : Link3D Ms → G) : ZMod L → Link3D Ms → G :=
  fun t ↦ if t = a then Va else if t = b then Vb else fun _ ↦ 1

lemma twoSliceFamily_left (a b : ZMod L) (Va Vb : Link3D Ms → G) :
    twoSliceFamily G a b Va Vb a = Va := by
  simp [twoSliceFamily]

lemma twoSliceFamily_right {a b : ZMod L} (hab : b ≠ a) (Va Vb : Link3D Ms → G) :
    twoSliceFamily G a b Va Vb b = Vb := by
  simp [twoSliceFamily, hab]

/-- The configuration with the two slices given, every time-like link `1`, every other slice
    `1`. -/
def twoSliceConfig (a b : ZMod L) (Va Vb : Link3D Ms → G) : Link4D (cons4 L Ms) → G :=
  sliceSplit G L Ms (fun _ _ ↦ 1, twoSliceFamily G a b Va Vb)

lemma twoSliceConfig_spatial (a b : ZMod L) (Va Vb : Link3D Ms → G) (t : ZMod L)
    (x : Site3D Ms) (c : Fin 3) :
    twoSliceConfig G a b Va Vb (consSite4D t x, Fin.succ c) =
      twoSliceFamily G a b Va Vb t (x, c) :=
  sliceSplit_succ G L Ms _ _ t x c

lemma continuous_twoSliceConfig (a b : ZMod L) :
    Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ twoSliceConfig G a b p.1 p.2) := by
  refine (continuous_sliceSplit G L Ms).comp (continuous_const.prodMk ?_)
  refine continuous_pi fun t ↦ ?_
  unfold twoSliceFamily
  by_cases hta : t = a
  · subst hta
    simp only [↓reduceIte]
    exact continuous_fst
  · by_cases htb : t = b
    · subst htb
      simp only [hta, ↓reduceIte]
      exact continuous_snd
    · simp only [hta, htb, ↓reduceIte]
      exact continuous_const

/-- The gauge function that is `g` on the slice `c` and `1` on every other slice. -/
def sliceGauge (c : ZMod L) (g : Site3D Ms → G) : Site4D (cons4 L Ms) → G :=
  fun z ↦ if siteTime z = c then g (Fin.tail z) else 1

lemma sliceGauge_cons (c : ZMod L) (g : Site3D Ms → G) (t : ZMod L) (x : Site3D Ms) :
    sliceGauge G c g (consSite4D t x) = if t = c then g x else 1 := by
  unfold sliceGauge siteTime
  rw [tail_consSite4D]
  rfl

/-- The gauge transformation by `sliceGauge c g` on a spatial link of the slice `t`. -/
lemma gaugeTransform4D_sliceGauge_spatial (c : ZMod L) (g : Site3D Ms → G)
    (W : Link4D (cons4 L Ms) → G) (t : ZMod L) (x : Site3D Ms) (b : Fin 3) :
    gaugeTransform4D (sliceGauge G c g) W (consSite4D t x, Fin.succ b) =
      if t = c then gauge3D g (sliceAt t W) (x, b) else W (consSite4D t x, Fin.succ b) := by
  unfold gaugeTransform4D
  dsimp only
  rw [shiftSite4D_cons_succ, sliceGauge_cons, sliceGauge_cons]
  by_cases h : t = c
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte, one_mul, inv_one, mul_one]

end TwoSlices

/-! ## Section 3 (`ST2`, `ST3`). The function of the two boundary slices -/

section Reduction

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- **`ST2`, the object.** The conditional expectation of `F` given the links outside the
    interior of the slab, read at the configuration of the two boundary slices. -/
def slabTwoSliceFn (s : G → ℝ) (β : ℝ) (a : ZMod L) (w : ℕ)
    (F : (Link4D (cons4 L Ms) → G) → ℝ) (Va Vb : Link3D Ms → G) : ℝ :=
  regionCondExpect G s β (slabInterior a w) F (twoSliceConfig G a (a + (w : ZMod L)) Va Vb)

/-- The far boundary slice is not the near one. -/
lemma slab_far_ne_near (a : ZMod L) {w : ℕ} (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) :
    a + (w : ZMod L) ≠ a := by
  intro h
  have h0 : (w : ZMod L) = 0 := by
    have h' : a + (w : ZMod L) = a + 0 := by rw [h, add_zero]
    exact add_left_cancel h'
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.le_of_dvd (by omega) h0
  omega

/-- **`ST2`, continuity.** -/
theorem continuous_slabTwoSliceFn {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ZMod L)
    (w : ℕ) {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F) :
    Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦
      slabTwoSliceFn G s β a w F p.1 p.2) :=
  (continuous_regionCondExpect G hs β (slabInterior a w) hF).2.comp
    (continuous_twoSliceConfig G a (a + (w : ZMod L)))

/-- **`ST2`, the bound.** -/
theorem abs_slabTwoSliceFn_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ZMod L)
    (w : ℕ) {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ U, |F U| ≤ B) (Va Vb : Link3D Ms → G) :
    |slabTwoSliceFn G s β a w F Va Vb| ≤ B :=
  abs_regionCondExpect_le G hs β (slabInterior a w) hF hB _

/-- **`ST2`, the representation.** For `F` that reads only the closed slab, the conditional
    expectation of `F` given the links outside the interior is the function of the two
    boundary slices. -/
theorem regionCondExpect_eq_slabTwoSliceFn (s : G → ℝ) (β : ℝ) (a : ZMod L) {w : ℕ}
    (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (U : Link4D (cons4 L Ms) → G) :
    regionCondExpect G s β (slabInterior a w) F U =
      slabTwoSliceFn G s β a w F (sliceAt a U) (sliceAt (a + (w : ZMod L)) U) := by
  unfold slabTwoSliceFn
  refine regionCondExpect_congr_closure G s β (slabInterior a w)
    (fun p hp ↦ slab_plaqReads_inside a w p hp) hF_loc fun e hQ hP ↦ ?_
  obtain ⟨t, x, b, rfl, ht⟩ := slab_boundary_cases a w e hQ hP
  rw [twoSliceConfig_spatial]
  rcases ht with rfl | rfl
  · rw [twoSliceFamily_left]
    rfl
  · rw [twoSliceFamily_right G (slab_far_ne_near a hw1 hwL)]
    rfl

/-- The function of the two slices does not see a gauge transformation of the slice `c`, for
    `c` one of the two boundary times. -/
lemma slabTwoSliceFn_sliceGauge {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ) (a : ZMod L) {w : ℕ}
    {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hF_gauge : ∀ (γ : Site4D (cons4 L Ms) → G) (U : Link4D (cons4 L Ms) → G),
      F (gaugeTransform4D γ U) = F U)
    (c : ZMod L) (g : Site3D Ms → G) (W W' : Link4D (cons4 L Ms) → G)
    (hWW' : ∀ (t : ZMod L) (x : Site3D Ms) (b : Fin 3),
      (t = a ∨ t = a + (w : ZMod L)) →
        gaugeTransform4D (sliceGauge G c g) W (consSite4D t x, Fin.succ b) =
          W' (consSite4D t x, Fin.succ b)) :
    regionCondExpect G s β (slabInterior a w) F W' =
      regionCondExpect G s β (slabInterior a w) F W := by
  have h1 : regionCondExpect G s β (slabInterior a w) F
      (gaugeTransform4D (sliceGauge G c g) W) =
      regionCondExpect G s β (slabInterior a w) F W := by
    rw [regionCondExpect_gaugeTransform4D G hs hs_conj β (slabInterior a w) hF]
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦
        F (gaugeTransform4D (sliceGauge G c g) U)) = F := funext fun U ↦ hF_gauge _ U
    rw [hfun]
  rw [← h1]
  refine regionCondExpect_congr_closure G s β (slabInterior a w)
    (fun p hp ↦ slab_plaqReads_inside a w p hp) hF_loc fun e hQ hP ↦ ?_
  obtain ⟨t, x, b, rfl, ht⟩ := slab_boundary_cases a w e hQ hP
  exact (hWW' t x b ht).symm

/-- **`ST2`, gauge invariance in the near slice.** -/
theorem slabTwoSliceFn_gauge_left {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ) (a : ZMod L) {w : ℕ}
    (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hF_gauge : ∀ (γ : Site4D (cons4 L Ms) → G) (U : Link4D (cons4 L Ms) → G),
      F (gaugeTransform4D γ U) = F U)
    (g : Site3D Ms → G) (Va Vb : Link3D Ms → G) :
    slabTwoSliceFn G s β a w F (gauge3D g Va) Vb = slabTwoSliceFn G s β a w F Va Vb := by
  have hne := slab_far_ne_near a hw1 hwL
  unfold slabTwoSliceFn
  refine slabTwoSliceFn_sliceGauge G hs hs_conj β a hF hF_loc hF_gauge a g _ _
    fun t x b ht ↦ ?_
  rw [gaugeTransform4D_sliceGauge_spatial, twoSliceConfig_spatial, twoSliceConfig_spatial]
  rcases ht with rfl | rfl
  · simp only [↓reduceIte]
    rw [twoSliceFamily_left]
    have hsl : sliceAt t (twoSliceConfig G t (t + (w : ZMod L)) Va Vb) = Va := by
      funext e
      exact (twoSliceConfig_spatial G t (t + (w : ZMod L)) Va Vb t e.1 e.2).trans
        (congrFun (twoSliceFamily_left G t (t + (w : ZMod L)) Va Vb) e)
    rw [hsl]
  · simp only [hne, ↓reduceIte]
    rw [twoSliceFamily_right G hne, twoSliceFamily_right G hne]

/-- **`ST2`, gauge invariance in the far slice.** -/
theorem slabTwoSliceFn_gauge_right {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ) (a : ZMod L) {w : ℕ}
    (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hF_gauge : ∀ (γ : Site4D (cons4 L Ms) → G) (U : Link4D (cons4 L Ms) → G),
      F (gaugeTransform4D γ U) = F U)
    (g : Site3D Ms → G) (Va Vb : Link3D Ms → G) :
    slabTwoSliceFn G s β a w F Va (gauge3D g Vb) = slabTwoSliceFn G s β a w F Va Vb := by
  have hne := slab_far_ne_near a hw1 hwL
  unfold slabTwoSliceFn
  refine slabTwoSliceFn_sliceGauge G hs hs_conj β a hF hF_loc hF_gauge (a + (w : ZMod L)) g
    _ _ fun t x b ht ↦ ?_
  rw [gaugeTransform4D_sliceGauge_spatial, twoSliceConfig_spatial, twoSliceConfig_spatial]
  rcases ht with rfl | rfl
  · simp only [hne.symm, ↓reduceIte]
    rw [twoSliceFamily_left, twoSliceFamily_left]
  · simp only [↓reduceIte]
    rw [twoSliceFamily_right G hne]
    have hsl : sliceAt (a + (w : ZMod L)) (twoSliceConfig G a (a + (w : ZMod L)) Va Vb) =
        Vb := by
      funext e
      exact (twoSliceConfig_spatial G a (a + (w : ZMod L)) Va Vb _ e.1 e.2).trans
        (congrFun (twoSliceFamily_right G hne Va Vb) e)
    rw [hsl]

/-- **`ST3`.** For continuous `H` that does not read the interior of the slab and continuous
    `F` that reads only the closed slab: against `H`, the function `F` is the function of its
    two boundary slices. -/
theorem ymExpect4D_mul_slab_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ZMod L) {w : ℕ}
    (hw1 : 1 ≤ w) (hwL : w + 1 ≤ L) {H F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F)
    (hH_ext : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), ¬ slabInterior a w e → U₁ e = U₂ e) → H U₁ = H U₂)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms) (fun U ↦ H U * F U) =
      ymExpect4D G s β (cons4 L Ms) (fun U ↦
        H U * slabTwoSliceFn G s β a w F (sliceAt a U) (sliceAt (a + (w : ZMod L)) U)) := by
  rw [ymExpect4D_mul_regionCondExpect_eq G hs β (slabInterior a w) hH hF hH_ext]
  congr 1
  funext U
  rw [regionCondExpect_eq_slabTwoSliceFn G s β a hw1 hwL hF_loc U]

end Reduction

end

#print axioms slab_plaqReads_inside
#print axioms continuous_slabTwoSliceFn
#print axioms abs_slabTwoSliceFn_le
#print axioms regionCondExpect_eq_slabTwoSliceFn
#print axioms slabTwoSliceFn_gauge_left
#print axioms slabTwoSliceFn_gauge_right
#print axioms ymExpect4D_mul_slab_eq

end Aperanton.SlabTwoSliceReduction4D
