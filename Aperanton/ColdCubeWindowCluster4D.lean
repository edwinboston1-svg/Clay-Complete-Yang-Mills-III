import Aperanton.SlabPolynomialAlgebra4D
import Aperanton.SlabTwoSliceReduction4D
import Aperanton.TwoSliceUniformDensity4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The cluster inequality of one cold box for every continuous gauge-invariant function of a time
  window, with the sup bound of the function as its constant
  (`Aperanton.ColdCubeWindowCluster4D`, `CW`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9T
(commit `471a0b6e74`), module 6 of six. 2026-11-29.

## What this file proves

- `ymExpect4D_window_eq_meanFn`, `ymExpect4D_window_pair_eq_pairFn`: for a continuous function
  `F` that reads only the slices `k₀' + 1, …, k₀' + n + 2` and the layers between them, the mean
  of `F` and the reflected pair of `F` at the shift `i` are the mean and the reflected pair of
  the function of its two boundary slices (`winTwoSlice`). Two uses of the pull-out of
  `Aperanton.SlabTwoSliceReduction4D`, each across a slab that the other factor does not read;
  the arithmetic asked is `2 (k₀' + 1) + 2 (n + 1) + i ≤ L`.
- `coldCube_twoSliceFn_variance_cluster`: the inequality `TD2` on the torus of side
  `2^(k+1) N₀` at the rate `17/20` of one cold box `N₀`.
- `CW` (`coldCube_window_variance_cluster`): THE CLOSING THEOREM. The statement of
  `Aperanton.SlabPolynomialAlgebra4D.coldCube_winPoly_variance_cluster` with its hypothesis
  that `F` is a polynomial of the plaquettes of the window replaced by: `F` is continuous,
  gauge invariant, reads only the closed slab of the window, and `|F| ≤ C`. The conclusion is
  the same, word for word. Asked in addition: `1 ≤ w`.

## What this file does not prove

It proves no cold box: `swapDefect4D ≤ 1/80` is a hypothesis. It is a statement at one coupling
on one torus; the mesh contraction of a family of fields, and the clustering clauses of the
Layer-3B bundle, are not in it.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.ColdCubeWindowCluster4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SlabPolynomialCluster4D
open Aperanton.ColdCubeVarianceRate4D Aperanton.SlabTwoSliceReduction4D
open Aperanton.TwoSliceVarianceCluster4D Aperanton.TwoSliceUniformDensity4D

noncomputable section

/-! ## Section 1. The mirror image of a window does not meet its interior -/

section Segments

variable {L : ℕ}

lemma natCast_ne_zero_of_lt {m : ℕ} (h0 : 0 < m) (hL : m < L) : ((m : ℕ) : ZMod L) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd h0 h
  omega

/-- The mirror image, shifted back by `i`, of a layer of the window is not a layer of it. -/
lemma temporal_image_not_interior {A w i : ℕ} (h : 2 * A + 2 * w + i ≤ L) {t : ZMod L}
    (ht : inSeg ((A : ℕ) : ZMod L) w t) :
    ¬ inSeg ((A : ℕ) : ZMod L) w (-t - 1 - (i : ZMod L)) := by
  rintro ⟨k', hk', hk'eq⟩
  obtain ⟨k, hk, rfl⟩ := ht
  have hz : ((A + k + 1 + i + A + k' : ℕ) : ZMod L) = 0 := by
    push_cast
    linear_combination (-1 : ZMod L) * hk'eq
  exact natCast_ne_zero_of_lt (by omega) (by omega) hz

/-- The mirror image, shifted back by `i`, of a slice of the window is not an inner slice of
it. -/
lemma spatial_image_not_interior {A w i : ℕ} (h : 2 * A + 2 * w + i ≤ L) (hw : 1 ≤ w)
    {t : ZMod L} (ht : inSeg ((A : ℕ) : ZMod L) (w + 1) t) :
    ¬ inSeg (((A : ℕ) : ZMod L) + 1) (w - 1) (-t - (i : ZMod L)) := by
  rintro ⟨k', hk', hk'eq⟩
  obtain ⟨k, hk, rfl⟩ := ht
  have hz : ((A + k + i + A + 1 + k' : ℕ) : ZMod L) = 0 := by
    push_cast
    linear_combination (-1 : ZMod L) * hk'eq
  exact natCast_ne_zero_of_lt (by omega) (by omega) hz

lemma neg_first_not_interior {A w i : ℕ} (h : 2 * A + 2 * w + i ≤ L) (hw : 1 ≤ w) :
    ¬ inSeg (((A : ℕ) : ZMod L) + 1) (w - 1) (-(((A : ℕ) : ZMod L) + (i : ZMod L))) := by
  rintro ⟨k', hk', hk'eq⟩
  have hz : ((A + i + A + 1 + k' : ℕ) : ZMod L) = 0 := by
    push_cast
    linear_combination (-1 : ZMod L) * hk'eq
  exact natCast_ne_zero_of_lt (by omega) (by omega) hz

lemma neg_second_not_interior {A w i : ℕ} (h : 2 * A + 2 * w + i ≤ L) (hw : 1 ≤ w) :
    ¬ inSeg (((A : ℕ) : ZMod L) + 1) (w - 1)
      (-(((A : ℕ) : ZMod L) + (w : ZMod L) + (i : ZMod L))) := by
  rintro ⟨k', hk', hk'eq⟩
  have hz : ((A + w + i + A + 1 + k' : ℕ) : ZMod L) = 0 := by
    push_cast
    linear_combination (-1 : ZMod L) * hk'eq
  exact natCast_ne_zero_of_lt (by omega) (by omega) hz

end Segments

/-! ## Section 2. The reflected and shifted configuration on a link -/

section Links

variable {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]

lemma refl_shift_neg_temporal (i : ℕ) (U : Link4D (cons4 L Ms) → G) (t : ZMod L)
    (x : Site3D Ms) :
    reflLinkConfig0 (shift0Conf (-(i : ℤ)) U) (consSite4D t x, (0 : Fin 4)) =
      (U (consSite4D (-t - 1 - (i : ZMod L)) x, (0 : Fin 4)))⁻¹ := by
  have e : (-t - 1 + ((-(i : ℤ) : ℤ) : ZMod L)) = -t - 1 - (i : ZMod L) := by
    rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
  simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte, shift0Conf]
  rw [update_consSite4D_neg, shift0Site_consSite4D, e]

lemma refl_shift_neg_spatial (i : ℕ) (U : Link4D (cons4 L Ms) → G) (t : ZMod L)
    (x : Site3D Ms) (c : Fin 3) :
    reflLinkConfig0 (shift0Conf (-(i : ℤ)) U) (consSite4D t x, Fin.succ c) =
      U (consSite4D (-t - (i : ZMod L)) x, Fin.succ c) := by
  have e : (-t + ((-(i : ℤ) : ℤ) : ZMod L)) = -t - (i : ZMod L) := by
    rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
  have h1 := congrFun (sliceAt_reflLinkConfig0 t (shift0Conf (-(i : ℤ)) U)) (x, c)
  have h2 := congrFun (sliceAt_shift0Conf (-(i : ℤ)) (-t) U) (x, c)
  rw [e] at h2
  exact h1.trans h2

end Links

/-! ## Section 3. A function of two slices on the window and on its mirror image -/

section Parts

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ℕ} {Ms : Fin 3 → ℕ}

/-- A function of two slices on the slices `A` and `A + n + 1`. -/
def directPart (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (A n : ℕ)
    (V : Link4D (cons4 L Ms) → G) : ℝ :=
  Φ (sliceAt ((A : ℕ) : ZMod L) V)
    (sliceAt (((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L)) V)

/-- A function of two slices on the mirror images, shifted back by `i`, of the slices `A` and
`A + n + 1`. -/
def mirrorPart (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (A n i : ℕ)
    (V : Link4D (cons4 L Ms) → G) : ℝ :=
  Φ (sliceAt (-(((A : ℕ) : ZMod L) + (i : ZMod L))) V)
    (sliceAt (-(((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) + (i : ZMod L))) V)

lemma continuous_directPart {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ}
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2)) (A n : ℕ) :
    Continuous (directPart (L := L) Φ A n) :=
  hΦ.comp ((continuous_sliceAt ((A : ℕ) : ZMod L)).prodMk
    (continuous_sliceAt (((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L))))

lemma continuous_mirrorPart {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ}
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2)) (A n i : ℕ) :
    Continuous (mirrorPart (L := L) Φ A n i) :=
  hΦ.comp ((continuous_sliceAt (-(((A : ℕ) : ZMod L) + (i : ZMod L)))).prodMk
    (continuous_sliceAt (-(((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) + (i : ZMod L)))))

/-- The mirror part, read on the reflected and shifted configuration, is the direct part. -/
lemma mirrorPart_refl_shift (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (A n i : ℕ)
    (U : Link4D (cons4 L Ms) → G) :
    mirrorPart Φ A n i (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U)) = directPart Φ A n U := by
  have q1 : -(-(((A : ℕ) : ZMod L) + (i : ZMod L))) + ((-(i : ℤ) : ℤ) : ZMod L) =
      ((A : ℕ) : ZMod L) := by
    push_cast
    ring
  have q2 : -(-(((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) + (i : ZMod L))) +
      ((-(i : ℤ) : ℤ) : ZMod L) = ((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) := by
    push_cast
    ring
  unfold mirrorPart directPart
  rw [sliceAt_reflLinkConfig0, sliceAt_reflLinkConfig0, sliceAt_shift0Conf, sliceAt_shift0Conf,
    q1, q2]

/-- The mirror part does not read the interior of the window. -/
lemma mirrorPart_ext (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) {A n i : ℕ}
    (h : 2 * A + 2 * (n + 1) + i ≤ L) (U₁ U₂ : Link4D (cons4 L Ms) → G)
    (hU : ∀ e : Link4D (cons4 L Ms),
      ¬ slabInterior ((A : ℕ) : ZMod L) (n + 1) e → U₁ e = U₂ e) :
    mirrorPart Φ A n i U₁ = mirrorPart Φ A n i U₂ := by
  have e1 : sliceAt (-(((A : ℕ) : ZMod L) + (i : ZMod L))) U₁ =
      sliceAt (-(((A : ℕ) : ZMod L) + (i : ZMod L))) U₂ := by
    funext e
    refine hU (consSite4D _ e.1, Fin.succ e.2) ?_
    rw [slabInterior_spatial]
    exact neg_first_not_interior h (by omega)
  have e2 : sliceAt (-(((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) + (i : ZMod L))) U₁ =
      sliceAt (-(((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) + (i : ZMod L))) U₂ := by
    funext e
    refine hU (consSite4D _ e.1, Fin.succ e.2) ?_
    rw [slabInterior_spatial]
    exact neg_second_not_interior h (by omega)
  unfold mirrorPart
  rw [e1, e2]

end Parts

/-! ## Section 4. The mean and the reflected pair of a window function -/

section Window

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The mean of the direct part is the mean on the slices `0` and `n + 1`. -/
lemma ymExpect4D_directPart (s : G → ℝ) (β : ℝ)
    (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (A n : ℕ) :
    ymExpect4D G s β (cons4 L Ms) (directPart Φ A n) =
      ymExpect4D G s β (cons4 L Ms) (meanFn Φ n) := by
  have hfun : directPart (L := L) Φ A n =
      fun U ↦ meanFn Φ n (shift0Conf ((A : ℕ) : ℤ) U) := by
    funext U
    have e1 : (0 : ZMod L) + (((A : ℕ) : ℤ) : ZMod L) = ((A : ℕ) : ZMod L) := by
      rw [zero_add, Int.cast_natCast]
    have e2 : ((n + 1 : ℕ) : ZMod L) + (((A : ℕ) : ℤ) : ZMod L) =
        ((A : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) := by
      rw [Int.cast_natCast, add_comm]
    unfold meanFn directPart
    rw [sliceAt_shift0Conf, sliceAt_shift0Conf, e1, e2]
  rw [hfun]
  exact ymExpect4D_shift0Conf G s β (cons4 L Ms) ((A : ℕ) : ℤ) (meanFn Φ n)

/-- The mean of the mirror part times the direct part of the window that starts at the slice
`k₀' + 1` is the mean of the reflected pair on the slices of `pairFn`. -/
lemma ymExpect4D_mirror_mul_direct (s : G → ℝ) (β : ℝ)
    (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (k₀' n i : ℕ) :
    ymExpect4D G s β (cons4 L Ms)
        (fun V ↦ mirrorPart Φ (k₀' + 1) n i V * directPart Φ (k₀' + 1) n V) =
      ymExpect4D G s β (cons4 L Ms) (pairFn Φ n (2 * k₀' + 1 + i)) := by
  have hfun : (fun V : Link4D (cons4 L Ms) → G ↦
      mirrorPart Φ (k₀' + 1) n i V * directPart Φ (k₀' + 1) n V) =
      fun V ↦ pairFn Φ n (2 * k₀' + 1 + i)
        (shift0Conf (-((k₀' + 1 + (n + 1) + i : ℕ) : ℤ)) V) := by
    funext V
    have p1 : ((n + 1 : ℕ) : ZMod L) + ((-((k₀' + 1 + (n + 1) + i : ℕ) : ℤ) : ℤ) : ZMod L) =
        -(((k₀' + 1 : ℕ) : ZMod L) + (i : ZMod L)) := by
      push_cast
      ring
    have p2 : (0 : ZMod L) + ((-((k₀' + 1 + (n + 1) + i : ℕ) : ℤ) : ℤ) : ZMod L) =
        -(((k₀' + 1 : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) + (i : ZMod L)) := by
      push_cast
      ring
    have p3 : ((n + 2 + (2 * k₀' + 1 + i) : ℕ) : ZMod L) +
        ((-((k₀' + 1 + (n + 1) + i : ℕ) : ℤ) : ℤ) : ZMod L) = ((k₀' + 1 : ℕ) : ZMod L) := by
      push_cast
      ring
    have p4 : ((2 * n + 3 + (2 * k₀' + 1 + i) : ℕ) : ZMod L) +
        ((-((k₀' + 1 + (n + 1) + i : ℕ) : ℤ) : ℤ) : ZMod L) =
        ((k₀' + 1 : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) := by
      push_cast
      ring
    unfold pairFn mirrorPart directPart
    rw [sliceAt_shift0Conf, sliceAt_shift0Conf, sliceAt_shift0Conf, sliceAt_shift0Conf, p1, p2,
      p3, p4]
  rw [hfun]
  exact ymExpect4D_shift0Conf G s β (cons4 L Ms) (-((k₀' + 1 + (n + 1) + i : ℕ) : ℤ))
    (pairFn Φ n (2 * k₀' + 1 + i))

/-- The function of the two boundary slices of a function of the window that starts at the
slice `k₀' + 1` and has `n + 2` slices. -/
def winTwoSlice (s : G → ℝ) (β : ℝ) (k₀' n : ℕ) (F : (Link4D (cons4 L Ms) → G) → ℝ) :
    (Link3D Ms → G) → (Link3D Ms → G) → ℝ :=
  slabTwoSliceFn G s β ((k₀' + 1 : ℕ) : ZMod L) (n + 1) F

lemma continuous_winTwoSlice {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k₀' n : ℕ)
    {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F) :
    Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦
      winTwoSlice G s β k₀' n F p.1 p.2) :=
  continuous_slabTwoSliceFn G hs β ((k₀' + 1 : ℕ) : ZMod L) (n + 1) hF

/-- The pull-out for a window: against a function that does not read its interior, a window
function is the direct part of the function of its two boundary slices. -/
theorem ymExpect4D_mul_window_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k₀' n : ℕ)
    (hwL : n + 1 + 1 ≤ L) {H F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F)
    (hH_ext : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms),
        ¬ slabInterior ((k₀' + 1 : ℕ) : ZMod L) (n + 1) e → U₁ e = U₂ e) → H U₁ = H U₂)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms),
        slabClosed ((k₀' + 1 : ℕ) : ZMod L) (n + 1) e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms) (fun U ↦ H U * F U) =
      ymExpect4D G s β (cons4 L Ms)
        (fun U ↦ H U * directPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n U) :=
  ymExpect4D_mul_slab_eq G hs β ((k₀' + 1 : ℕ) : ZMod L) (Nat.succ_le_succ (Nat.zero_le n)) hwL
    hH hF hH_ext hF_loc

/-- The mean of a window function is the mean of the function of its two boundary slices. -/
theorem ymExpect4D_window_eq_meanFn {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k₀' n : ℕ)
    (hwL : n + 1 + 1 ≤ L) {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms),
        slabClosed ((k₀' + 1 : ℕ) : ZMod L) (n + 1) e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms) F =
      ymExpect4D G s β (cons4 L Ms) (meanFn (winTwoSlice G s β k₀' n F) n) := by
  have h1 := ymExpect4D_mul_window_eq G hs β k₀' n hwL (H := fun _ ↦ (1 : ℝ))
    continuous_const hF (fun _ _ _ ↦ rfl) hF_loc
  have hfun1 : (fun U : Link4D (cons4 L Ms) → G ↦ (1 : ℝ) * F U) = F :=
    funext fun U ↦ one_mul _
  have hfun2 : (fun U : Link4D (cons4 L Ms) → G ↦
      (1 : ℝ) * directPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n U) =
      directPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n := funext fun U ↦ one_mul _
  rw [hfun1, hfun2] at h1
  rw [h1]
  exact ymExpect4D_directPart G s β (winTwoSlice G s β k₀' n F) (k₀' + 1) n

/-- The reflected pair of a window function at the shift `i` is the reflected pair of the
function of its two boundary slices. -/
theorem ymExpect4D_window_pair_eq_pairFn {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (k₀' n i : ℕ) (hi : 2 * (k₀' + 1) + 2 * (n + 1) + i ≤ L)
    {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms),
        slabClosed ((k₀' + 1 : ℕ) : ZMod L) (n + 1) e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms)
        (fun U ↦ F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
      ymExpect4D G s β (cons4 L Ms)
        (pairFn (winTwoSlice G s β k₀' n F) n (2 * k₀' + 1 + i)) := by
  have hwL : n + 1 + 1 ≤ L := by omega
  have hΦc := continuous_winTwoSlice G hs β k₀' n hF
  -- the other factor does not read the interior of the window
  have hH₁c : Continuous (fun U : Link4D (cons4 L Ms) → G ↦
      F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U))) :=
    hF.comp ((continuous_reflLinkConfig0 G).comp (continuous_shift0Conf G (-(i : ℤ))))
  have hH₁e : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms),
        ¬ slabInterior ((k₀' + 1 : ℕ) : ZMod L) (n + 1) e → U₁ e = U₂ e) →
      F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U₁)) =
        F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U₂)) := by
    intro U₁ U₂ hU
    refine hF_loc _ _ fun e he ↦ ?_
    rcases link_cases e with ⟨t, x, rfl⟩ | ⟨t, x, c, rfl⟩
    · rw [slabClosed_temporal] at he
      rw [refl_shift_neg_temporal, refl_shift_neg_temporal]
      refine congrArg Inv.inv (hU _ ?_)
      rw [slabInterior_temporal]
      exact temporal_image_not_interior hi he
    · rw [slabClosed_spatial] at he
      rw [refl_shift_neg_spatial, refl_shift_neg_spatial]
      refine hU _ ?_
      rw [slabInterior_spatial]
      exact spatial_image_not_interior hi (Nat.succ_le_succ (Nat.zero_le n)) he
  -- step 1: the shift by `i`
  have hfun1 : (fun U : Link4D (cons4 L Ms) → G ↦
      F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
      fun U ↦ (fun W : Link4D (cons4 L Ms) → G ↦
        F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) W)) * F W) (shift0Conf (i : ℤ) U) := by
    funext U
    change F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U) =
      F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) (shift0Conf (i : ℤ) U))) *
        F (shift0Conf (i : ℤ) U)
    rw [shift0Conf_shift0Conf, neg_add_cancel, shift0Conf_zero]
  have h1 : ymExpect4D G s β (cons4 L Ms)
      (fun U ↦ F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
      ymExpect4D G s β (cons4 L Ms)
        (fun U ↦ F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U)) * F U) :=
    (congrArg (ymExpect4D G s β (cons4 L Ms)) hfun1).trans
      (ymExpect4D_shift0Conf G s β (cons4 L Ms) (i : ℤ)
        (fun W ↦ F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) W)) * F W))
  -- step 2: the window function is pulled out
  have h2 := ymExpect4D_mul_window_eq G hs β k₀' n hwL
    (H := fun U ↦ F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U))) hH₁c hF hH₁e hF_loc
  -- step 3: the reflection and the shift back
  have hfun3 : (fun U : Link4D (cons4 L Ms) → G ↦
      F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U)) *
        directPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n U) =
      fun U ↦ (fun W : Link4D (cons4 L Ms) → G ↦
        (fun V : Link4D (cons4 L Ms) → G ↦
          F V * mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V)
          (reflLinkConfig0 W)) (shift0Conf (-(i : ℤ)) U) := by
    funext U
    exact congrArg (fun r ↦ F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U)) * r)
      (mirrorPart_refl_shift (winTwoSlice G s β k₀' n F) (k₀' + 1) n i U).symm
  have h3 : ymExpect4D G s β (cons4 L Ms)
      (fun U ↦ F (reflLinkConfig0 (shift0Conf (-(i : ℤ)) U)) *
        directPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n U) =
      ymExpect4D G s β (cons4 L Ms)
        (fun V ↦ F V * mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V) :=
    (congrArg (ymExpect4D G s β (cons4 L Ms)) hfun3).trans
      ((ymExpect4D_shift0Conf G s β (cons4 L Ms) (-(i : ℤ))
        (fun W ↦ (fun V : Link4D (cons4 L Ms) → G ↦
          F V * mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V)
          (reflLinkConfig0 W))).trans
        (ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β (cons4 L Ms)
          (fun V ↦ F V * mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V)))
  -- step 4: the window function is pulled out again
  have hfun4 : (fun V : Link4D (cons4 L Ms) → G ↦
      F V * mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V) =
      fun V ↦ mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V * F V :=
    funext fun V ↦ mul_comm _ _
  have h4 : ymExpect4D G s β (cons4 L Ms)
      (fun V ↦ F V * mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V) =
      ymExpect4D G s β (cons4 L Ms)
        (fun V ↦ mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i V *
          directPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n V) :=
    (congrArg (ymExpect4D G s β (cons4 L Ms)) hfun4).trans
      (ymExpect4D_mul_window_eq G hs β k₀' n hwL
        (H := mirrorPart (winTwoSlice G s β k₀' n F) (k₀' + 1) n i)
        (continuous_mirrorPart hΦc (k₀' + 1) n i) hF
        (mirrorPart_ext (winTwoSlice G s β k₀' n F) hi) hF_loc)
  -- step 5: the slices of the reflected pair
  exact h1.trans (h2.trans (h3.trans (h4.trans
    (ymExpect4D_mirror_mul_direct G s β (winTwoSlice G s β k₀' n F) k₀' n i))))

end Window

/-! ## Section 5. One cold box, every dyadic torus, one rate -/

section ColdCube

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The inequality `TD2` on the torus of side `2^(k+1) N₀`, at the rate of the cold side. -/
theorem coldCube_twoSliceFn_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (Φ : (Link3D (fun _ : Fin 3 ↦ 2 * M) → G) → (Link3D (fun _ : Fin 3 ↦ 2 * M) → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D (fun _ : Fin 3 ↦ 2 * M) → G) ×
      (Link3D (fun _ : Fin 3 ↦ 2 * M) → G) ↦ Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D (fun _ : Fin 3 ↦ 2 * M) → G)
      (Va Vb : Link3D (fun _ : Fin 3 ↦ 2 * M) → G), Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D (fun _ : Fin 3 ↦ 2 * M) → G)
      (Va Vb : Link3D (fun _ : Fin 3 ↦ 2 * M) → G), Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D (fun _ : Fin 3 ↦ 2 * M) → G, |Φ Va Vb| ≤ C)
    (n g h g' : ℕ) (hL : 2 * (n + 1 + 1) + g + h + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (pairFn Φ n (g + h)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (meanFn Φ n) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              (pairFn Φ n g) -
            ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              (meanFn Φ n) ^ 2) 0 +
        12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  obtain ⟨hA0, hA80, hAexp⟩ := coldCube_defect_le G R hcold k
  have hdef : exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M) =
      swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) := by
    rw [← swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ M, hM]
  have hA : exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M) < Real.log 2 := by
    rw [hdef]
    exact lt_log_two_of_le_bar hA80
  have hmain := wilson_twoSliceFn_variance_cluster G R hβ (fun _ : Fin 3 ↦ 2 * M) M (2 * M) hA
    Φ hΦ hΦl hΦr hC n g h g' hL hg'
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 := by
    rw [hdef]
    linarith [Real.add_one_le_exp (swapDefect4D G (charPlaq G R) β (2 ^ k * N₀))]
  have hηρ : Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 ≤
      (17 / 20 : ℝ) ^ (2 ^ k) := by
    rw [hdef]
    exact hAexp
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ,
      η = Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ,
      V = ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (pairFn Φ n g) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (meanFn Φ n) ^ 2 := ⟨_, rfl⟩
  rw [← hηdef] at hmain hη0 hηρ
  rw [← hVdef] at hmain
  rw [← hVdef]
  have hρ1 : (17 / 20 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hη1 : η ≤ 1 := le_trans hηρ hρ1
  have hrate : η ^ ((h : ℝ) / (M : ℝ)) ≤ (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) :=
    rpow_rate_le hN₀ k hM hη0 hηρ (Nat.cast_nonneg h)
  have hpow0 : 0 ≤ η ^ ((h : ℝ) / (M : ℝ)) := Real.rpow_nonneg hη0 _
  have hterm1 : η ^ ((h : ℝ) / (M : ℝ)) * V ≤
      (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) * max V 0 :=
    calc η ^ ((h : ℝ) / (M : ℝ)) * V ≤ η ^ ((h : ℝ) / (M : ℝ)) * max V 0 :=
          mul_le_mul_of_nonneg_left (le_max_left V 0) hpow0
      _ ≤ (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) * max V 0 :=
          mul_le_mul_of_nonneg_right hrate (le_max_right V 0)
  have hq1 : 1 ≤ (g' + 1) / M := (Nat.le_div_iff_mul_le (NeZero.pos M)).mpr (by omega)
  have hpow_le : η ^ ((g' + 1) / M) ≤ η := by
    calc η ^ ((g' + 1) / M) ≤ η ^ 1 := pow_le_pow_of_le_one hη0 hη1 hq1
      _ = η := pow_one η
  have hC0 : 0 ≤ 12 * C ^ 2 := by positivity
  have hterm2 : 12 * C ^ 2 * η ^ ((g' + 1) / M) ≤ 12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) :=
    mul_le_mul_of_nonneg_left (le_trans hpow_le hηρ) hC0
  linarith

/-- **`CW`. THE CLUSTER INEQUALITY OF THE COLD CUBE FOR A FUNCTION OF A WINDOW.**  One cold box
`N₀`, the torus of side `2^(k+1) N₀`, a continuous gauge-invariant function of the links of the
window that starts at the slice `k₀' + 1` (its slices `k₀' + 1, …, k₀' + 1 + w` and the layers
between them), bounded by `C`: its reflected pair at the shift `j` against its reflected pair at
the shift `0`, at the rate of the cold side. -/
theorem coldCube_window_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {k₀' w : ℕ} (hw : 1 ≤ w) {C : ℝ}
    {F : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hF : Continuous F)
    (hF_gauge : ∀ (γ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      F (gaugeTransform4D γ U) = F U)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
        slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hC : ∀ U, |F U| ≤ C) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
              F (reflLinkConfig0 U) * F U) -
            ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F ^ 2) 0 +
        12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hwL : n + 1 + 1 ≤ 2 * M := by omega
  have hmean := ymExpect4D_window_eq_meanFn G hs β k₀' n hwL hF hF_loc
  have hpair : ∀ i : ℕ, 2 * (k₀' + 1) + 2 * (n + 1) + i ≤ 2 * M →
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (pairFn (winTwoSlice G (charPlaq G R) β k₀' n F) n (2 * k₀' + 1 + i)) :=
    fun i hi ↦ ymExpect4D_window_pair_eq_pairFn G hs (charPlaq_conj G R) (charPlaq_inv G R) β
      k₀' n i hi hF hF_loc
  have hpair0 : ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
        (fun U ↦ F (reflLinkConfig0 U) * F U) =
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
        (pairFn (winTwoSlice G (charPlaq G R) β k₀' n F) n (2 * k₀' + 1)) := by
    have h0 := hpair 0 (by omega)
    have hfun0 : (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
        F (reflLinkConfig0 U) * F (shift0Conf ((0 : ℕ) : ℤ) U)) =
        fun U ↦ F (reflLinkConfig0 U) * F U := by
      funext U
      rw [Nat.cast_zero, shift0Conf_zero]
    rw [hfun0, Nat.add_zero] at h0
    exact h0
  have hcl := coldCube_twoSliceFn_variance_cluster G R hβ hN₀ hcold k M hM
    (winTwoSlice G (charPlaq G R) β k₀' n F)
    (continuous_winTwoSlice G hs β k₀' n hF)
    (fun g Va Vb ↦ slabTwoSliceFn_gauge_left G hs (charPlaq_conj G R) β _
      (Nat.succ_le_succ (Nat.zero_le n)) hwL hF hF_loc hF_gauge g Va Vb)
    (fun g Va Vb ↦ slabTwoSliceFn_gauge_right G hs (charPlaq_conj G R) β _
      (Nat.succ_le_succ (Nat.zero_le n)) hwL hF hF_loc hF_gauge g Va Vb)
    (fun Va Vb ↦ abs_slabTwoSliceFn_le G hs β _ _ hF hC Va Vb)
    n (2 * k₀' + 1) j g' hL hg'
  rw [hpair j (by omega), hpair0, hmean]
  exact hcl

end ColdCube

end

#print axioms ymExpect4D_window_eq_meanFn
#print axioms ymExpect4D_window_pair_eq_pairFn
#print axioms coldCube_twoSliceFn_variance_cluster
#print axioms coldCube_window_variance_cluster

end Aperanton.ColdCubeWindowCluster4D
