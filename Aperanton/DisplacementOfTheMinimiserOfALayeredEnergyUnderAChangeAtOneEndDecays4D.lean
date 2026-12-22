/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D
/-!
# The displacement of the minimiser of a layered energy under a change at one end

Namespace
`Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D`.

## What it binds

Midpoint convexity on a box with a modulus (`MidConvexOn`, root 868). The
statements of sections 1 to 3 use no other object of the library: a finite index type with a
map `lay` to the numbers of its layers, the vector with one layer replaced (`setLayer`), the
hybrid of two vectors over a set of layers (`hybrid`) and the distance of two vectors on one
layer (`layerDist`).

## What it proves

1. `le_weight_of_system`: WEIGHTED BOUNDS FROM A SYSTEM OF INEQUALITIES. For `a k ≥ 0` on a
   finite set of layers with `c * a k ≤ ∑ j ≠ k, T k j * a j + f k`, positive weights `w` with
   `∑ j ≠ k, T k j * w j ≤ q * w k`, `f k ≤ F * w k` and `q < c`:
   `a k ≤ F / (c - q) * w k`.
2. `LayerCrossOn`, `LayerForceOn`, `abs_layerIncrement_sub_le`: the mixed second difference
   of a function in two layers of a box at most a coupling `ℓ k j` times the two layer
   distances; a change of one layer changing a function by at most `Λ k` times the layer
   distance; the increment of one layer at two settings of the other layers differs by at
   most the layer distance times the sum of the couplings times the other layer distances.
3. `layer_displacement_system`: THE SYSTEM OF THE DISPLACEMENTS. For `F₀` with the couplings
   `ℓ`, `g` with the layer forces `Λ`, a point `x` of the box from which `F₀ + g` grows at
   least like `κ / 4` times the square of the distance and a point `y` from which `F₀` does:
   `κ / 2 * layerDist k x y ≤ ∑ j ≠ k, ℓ k j * layerDist j x y + Λ k` on every layer.
4. `layer_displacement_le_weight`: with weights as in 1 for the couplings and the forces,
   `layerDist k x y ≤ F' / (κ / 2 - q) * w k`: the displacement of the minimiser decays
   through the layers with the weights, and the bound holds no dimension of a layer and no
   number of layers.
5. `growth_of_midConvexOn_of_min`, `exists_min_with_growth`,
   `exists_minimisers_layer_le_weight`: a continuous function that is midpoint convex on a
   box with the modulus `κ` has a point of the box from which it grows at least like `κ / 4`
   times the square of the distance; for `W₀` and `W₀ + g` both such, the two points obey 4.

## The field it works towards

The law in the dial (`abs_natFreeSecondDiffFam_sub_le_of_chart_laws`, root 2066) is read on
three chart potentials, each in the frame of its own point of minimum, so that the defect of
a dilation holds no term of the first degree. The potentials of three coarse fields that
differ at one coarse link differ by a term that reads the links near that link: `g` with
layer forces at the first layers. Statement 4 bounds, layer by layer, the distance of the
frames: it is the first difference of the backgrounds that the forms of roots 2028, 2042 and
2046 take as the bounds `ε x` of their triples (the fields `h1` of
`frobNorm_mixed22_stapledPath_le` and of the plaquette statements), and through them the
hypothesis `hchart` of root 2066.

## Domain of the theorems

Statements 1 to 4 hold for every finite index type, every map to the layers, every box and
every pair of functions with the stated couplings; statement 5 on the boxes of `Fin D → ℝ`.
The weights are any positive numbers with the row condition; for couplings that fall
geometrically in the distance of the layers the powers of a ratio are such weights.
-/

set_option autoImplicit false

namespace Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D

noncomputable section

variable {ι : Type*}

/-! ## Section 1. A system of inequalities with weights -/

/-- **Weighted bounds from a system of inequalities.** For numbers `a k ≥ 0` on a finite set
    `L`, positive weights `w` and couplings `T k j ≥ 0`: if
    `c * a k ≤ ∑ j ∈ L.erase k, T k j * a j + f k`, the rows of the couplings obey
    `∑ j ∈ L.erase k, T k j * w j ≤ q * w k`, `f k ≤ F * w k` and `q < c`, then
    `a k ≤ F / (c - q) * w k` on `L`. -/
theorem le_weight_of_system {L : Finset ℕ} {a w f : ℕ → ℝ} {T : ℕ → ℕ → ℝ} {c q F : ℝ}
    (ha : ∀ k ∈ L, 0 ≤ a k) (hw : ∀ k ∈ L, 0 < w k) (hT : ∀ k ∈ L, ∀ j ∈ L, 0 ≤ T k j)
    (hqc : q < c)
    (hsys : ∀ k ∈ L, c * a k ≤ ∑ j ∈ L.erase k, T k j * a j + f k)
    (hrow : ∀ k ∈ L, ∑ j ∈ L.erase k, T k j * w j ≤ q * w k)
    (hf : ∀ k ∈ L, f k ≤ F * w k) :
    ∀ k ∈ L, a k ≤ F / (c - q) * w k := by
  intro k hk
  obtain ⟨m, hm, hmax⟩ := L.exists_max_image (fun j ↦ a j / w j) ⟨k, hk⟩
  have hwm : 0 < w m := hw m hm
  have hA0 : 0 ≤ a m / w m := div_nonneg (ha m hm) hwm.le
  have hle : ∀ j ∈ L, a j ≤ a m / w m * w j := by
    intro j hj
    have h := hmax j hj
    rwa [div_le_iff₀ (hw j hj)] at h
  have hcq : 0 < c - q := sub_pos.mpr hqc
  have hsum : ∑ j ∈ L.erase m, T m j * a j ≤ q * w m * (a m / w m) := by
    calc ∑ j ∈ L.erase m, T m j * a j
        ≤ ∑ j ∈ L.erase m, T m j * (a m / w m * w j) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hle j (Finset.mem_of_mem_erase hj))
              (hT m hm j (Finset.mem_of_mem_erase hj))
      _ = a m / w m * ∑ j ∈ L.erase m, T m j * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ a m / w m * (q * w m) := mul_le_mul_of_nonneg_left (hrow m hm) hA0
      _ = q * w m * (a m / w m) := by ring
  have ham : a m / w m * w m = a m := div_mul_cancel₀ (a m) hwm.ne'
  have h1 := hsys m hm
  have h2 := hf m hm
  have h3 : a m / w m * (c - q) * w m ≤ F * w m := by
    have e : a m / w m * (c - q) * w m = c * (a m / w m * w m) - q * w m * (a m / w m) := by
      ring
    rw [e, ham]
    linarith
  have hAle : a m / w m ≤ F / (c - q) := by
    rw [le_div_iff₀ hcq]
    exact le_of_mul_le_mul_right h3 hwm
  calc a k ≤ a m / w m * w k := hle k hk
    _ ≤ F / (c - q) * w k := mul_le_mul_of_nonneg_right hAle (hw k hk).le

/-! ## Section 2. The layers of a vector -/

/-- The vector `z` with its coordinates of the layer `k` replaced by those of `v`. -/
def setLayer (lay : ι → ℕ) (k : ℕ) (z v : ι → ℝ) : ι → ℝ :=
  fun i ↦ if lay i = k then v i else z i

/-- The vector that is `x` on the layers of `S` and `y` on the other layers. -/
def hybrid (lay : ι → ℕ) (S : Finset ℕ) (x y : ι → ℝ) : ι → ℝ :=
  fun i ↦ if lay i ∈ S then x i else y i

theorem setLayer_apply_eq (lay : ι → ℕ) {k : ℕ} (z v : ι → ℝ) {i : ι} (h : lay i = k) :
    setLayer lay k z v i = v i := ite_eq_left h

theorem setLayer_apply_ne (lay : ι → ℕ) {k : ℕ} (z v : ι → ℝ) {i : ι} (h : lay i ≠ k) :
    setLayer lay k z v i = z i := ite_eq_right h

theorem hybrid_apply_mem (lay : ι → ℕ) {S : Finset ℕ} (x y : ι → ℝ) {i : ι} (h : lay i ∈ S) :
    hybrid lay S x y i = x i := ite_eq_left h

theorem hybrid_apply_not_mem (lay : ι → ℕ) {S : Finset ℕ} (x y : ι → ℝ) {i : ι}
    (h : lay i ∉ S) : hybrid lay S x y i = y i := ite_eq_right h

/-- A box holds a vector with one layer replaced by that of another vector of the box. -/
theorem setLayer_mem (lay : ι → ℕ) (k : ℕ) {a b : ℝ} {z v : ι → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc a b) (hv : ∀ i, v i ∈ Set.Icc a b) :
    ∀ i, setLayer lay k z v i ∈ Set.Icc a b := by
  intro i
  by_cases h : lay i = k
  · rw [setLayer_apply_eq lay z v h]
    exact hv i
  · rw [setLayer_apply_ne lay z v h]
    exact hz i

/-- A box holds the hybrid of two of its vectors. -/
theorem hybrid_mem (lay : ι → ℕ) (S : Finset ℕ) {a b : ℝ} {x y : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) :
    ∀ i, hybrid lay S x y i ∈ Set.Icc a b := by
  intro i
  by_cases h : lay i ∈ S
  · rw [hybrid_apply_mem lay x y h]
    exact hx i
  · rw [hybrid_apply_not_mem lay x y h]
    exact hy i

theorem hybrid_empty (lay : ι → ℕ) (x y : ι → ℝ) : hybrid lay ∅ x y = y := by
  funext i
  exact hybrid_apply_not_mem lay x y (Finset.notMem_empty _)

theorem hybrid_eq_left (lay : ι → ℕ) {S : Finset ℕ} (hS : ∀ i, lay i ∈ S) (x y : ι → ℝ) :
    hybrid lay S x y = x := by
  funext i
  exact hybrid_apply_mem lay x y (hS i)

/-- The layer `k` of a hybrid replaced by that of `x`: the hybrid of the set with `k`. -/
theorem setLayer_hybrid_left (lay : ι → ℕ) (k : ℕ) (S : Finset ℕ) (x y : ι → ℝ) :
    setLayer lay k (hybrid lay S x y) x = hybrid lay (insert k S) x y := by
  funext i
  by_cases h : lay i = k
  · have hm : lay i ∈ insert k S := by
      rw [h]
      exact Finset.mem_insert_self k S
    rw [setLayer_apply_eq lay _ _ h, hybrid_apply_mem lay x y hm]
  · rw [setLayer_apply_ne lay _ _ h]
    by_cases hS : lay i ∈ S
    · have hm : lay i ∈ insert k S := Finset.mem_insert_of_mem hS
      rw [hybrid_apply_mem lay x y hS, hybrid_apply_mem lay x y hm]
    · have hm : lay i ∉ insert k S := fun hm ↦ (Finset.mem_insert.mp hm).elim h hS
      rw [hybrid_apply_not_mem lay x y hS, hybrid_apply_not_mem lay x y hm]

/-- The layer `k` of a hybrid replaced by that of `y`, for `k` outside the set: the hybrid. -/
theorem setLayer_hybrid_right (lay : ι → ℕ) {k : ℕ} {S : Finset ℕ} (hk : k ∉ S)
    (x y : ι → ℝ) : setLayer lay k (hybrid lay S x y) y = hybrid lay S x y := by
  funext i
  by_cases h : lay i = k
  · have hm : lay i ∉ S := by
      rw [h]
      exact hk
    rw [setLayer_apply_eq lay _ _ h, hybrid_apply_not_mem lay x y hm]
  · rw [setLayer_apply_ne lay _ _ h]

/-- `x` with its layer `k` replaced by that of `y`, as a hybrid. -/
theorem setLayer_eq_hybrid_erase (lay : ι → ℕ) {L : Finset ℕ} (hL : ∀ i, lay i ∈ L) (k : ℕ)
    (x y : ι → ℝ) : setLayer lay k x y = hybrid lay (L.erase k) x y := by
  funext i
  by_cases h : lay i = k
  · have hm : lay i ∉ L.erase k := fun hm ↦ (Finset.mem_erase.mp hm).1 h
    rw [setLayer_apply_eq lay _ _ h, hybrid_apply_not_mem lay x y hm]
  · have hm : lay i ∈ L.erase k := Finset.mem_erase.mpr ⟨h, hL i⟩
    rw [setLayer_apply_ne lay _ _ h, hybrid_apply_mem lay x y hm]

/-- `y` with its layer `k` replaced by that of `x`, as a hybrid. -/
theorem setLayer_eq_hybrid_singleton (lay : ι → ℕ) (k : ℕ) (x y : ι → ℝ) :
    setLayer lay k y x = hybrid lay {k} x y := by
  funext i
  by_cases h : lay i = k
  · have hm : lay i ∈ ({k} : Finset ℕ) := Finset.mem_singleton.mpr h
    rw [setLayer_apply_eq lay _ _ h, hybrid_apply_mem lay x y hm]
  · have hm : lay i ∉ ({k} : Finset ℕ) := fun hm ↦ h (Finset.mem_singleton.mp hm)
    rw [setLayer_apply_ne lay _ _ h, hybrid_apply_not_mem lay x y hm]

variable [Fintype ι]

/-- The square of the distance of two vectors on the layer `k`. -/
def layerSq (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) : ℝ :=
  ∑ i, if lay i = k then (u i - v i) ^ 2 else 0

/-- The distance of two vectors on the layer `k`. -/
def layerDist (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) : ℝ := Real.sqrt (layerSq lay k u v)

theorem layerSq_nonneg (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) : 0 ≤ layerSq lay k u v :=
  Finset.sum_nonneg fun i _ ↦ by
    by_cases h : lay i = k
    · rw [ite_eq_left h]
      exact sq_nonneg _
    · rw [ite_eq_right h]

theorem layerSq_comm (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) :
    layerSq lay k u v = layerSq lay k v u :=
  Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : lay i = k
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]

theorem layerDist_nonneg (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) : 0 ≤ layerDist lay k u v :=
  Real.sqrt_nonneg _

theorem layerDist_comm (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) :
    layerDist lay k u v = layerDist lay k v u := by
  unfold layerDist
  rw [layerSq_comm]

theorem layerDist_sq (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) :
    layerDist lay k u v ^ 2 = layerSq lay k u v :=
  Real.sq_sqrt (layerSq_nonneg lay k u v)

/-- The square of the distance from `z` of `z` with its layer `k` replaced by that of `v`. -/
theorem sum_sq_setLayer_sub (lay : ι → ℕ) (k : ℕ) (z v : ι → ℝ) :
    ∑ i, (setLayer lay k z v i - z i) ^ 2 = layerSq lay k v z :=
  Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : lay i = k
    · rw [setLayer_apply_eq lay z v h, ite_eq_left h]
    · rw [setLayer_apply_ne lay z v h, ite_eq_right h, sub_self]
      norm_num

/-! ## Section 3. The couplings of the layers and the system of the displacements -/

/-- The mixed second difference of `F` in two layers of a box is at most the coupling of the
    two layers times the two layer distances. -/
def LayerCrossOn (lay : ι → ℕ) (a b : ℝ) (F : (ι → ℝ) → ℝ) (ℓ : ℕ → ℕ → ℝ) : Prop :=
  ∀ k j : ℕ, j ≠ k → ∀ z u u' v v' : ι → ℝ,
    (∀ i, z i ∈ Set.Icc a b) → (∀ i, u i ∈ Set.Icc a b) → (∀ i, u' i ∈ Set.Icc a b) →
    (∀ i, v i ∈ Set.Icc a b) → (∀ i, v' i ∈ Set.Icc a b) →
    |(F (setLayer lay k (setLayer lay j z v') u') - F (setLayer lay k (setLayer lay j z v') u)) -
        (F (setLayer lay k (setLayer lay j z v) u') - F (setLayer lay k (setLayer lay j z v) u))| ≤
      ℓ k j * layerDist lay k u' u * layerDist lay j v' v

/-- A change of the layer `k` inside a box changes `g` by at most `Λ k` times the layer
    distance. -/
def LayerForceOn (lay : ι → ℕ) (a b : ℝ) (g : (ι → ℝ) → ℝ) (Λ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ z v : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) → (∀ i, v i ∈ Set.Icc a b) →
    |g (setLayer lay k z v) - g z| ≤ Λ k * layerDist lay k v z

/-- **The increment of one layer at two settings of the other layers.** For two vectors `x`,
    `y` of the box, a layer `k` and a finite set `S` of other layers: the increment of `F` when
    the layer `k` passes from `y` to `x`, with the layers of `S` at `x` and the others at `y`,
    differs from the same increment with all other layers at `y` by at most the layer distance
    of `k` times the sum over `S` of the couplings times the layer distances. -/
theorem abs_layerIncrement_sub_le (lay : ι → ℕ) {a b : ℝ} {F : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ}
    (hF : LayerCrossOn lay a b F ℓ) {x y : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hy : ∀ i, y i ∈ Set.Icc a b) (k : ℕ) (S : Finset ℕ) :
    k ∉ S →
      |(F (hybrid lay (insert k S) x y) - F (hybrid lay S x y)) -
          (F (hybrid lay {k} x y) - F (hybrid lay ∅ x y))| ≤
        layerDist lay k x y * ∑ j ∈ S, ℓ k j * layerDist lay j x y := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert j S hjS ih =>
    intro hk
    have hkS : k ∉ S := fun h ↦ hk (Finset.mem_insert_of_mem h)
    have hjk : j ≠ k := fun h ↦ hk (by rw [h]; exact Finset.mem_insert_self k S)
    have ih' := ih hkS
    have hz : ∀ i, hybrid lay S x y i ∈ Set.Icc a b := hybrid_mem lay S hx hy
    have hm := hF k j hjk (hybrid lay S x y) y x y x hz hy hx hy hx
    have e1 : setLayer lay k (setLayer lay j (hybrid lay S x y) x) x =
        hybrid lay (insert k (insert j S)) x y := by
      rw [setLayer_hybrid_left, setLayer_hybrid_left]
    have e2 : setLayer lay k (setLayer lay j (hybrid lay S x y) x) y =
        hybrid lay (insert j S) x y := by
      rw [setLayer_hybrid_left, setLayer_hybrid_right lay hk]
    have e3 : setLayer lay k (setLayer lay j (hybrid lay S x y) y) x =
        hybrid lay (insert k S) x y := by
      rw [setLayer_hybrid_right lay hjS, setLayer_hybrid_left]
    have e4 : setLayer lay k (setLayer lay j (hybrid lay S x y) y) y = hybrid lay S x y := by
      rw [setLayer_hybrid_right lay hjS, setLayer_hybrid_right lay hkS]
    rw [e1, e2, e3, e4] at hm
    have htri := abs_sub_le
      (F (hybrid lay (insert k (insert j S)) x y) - F (hybrid lay (insert j S) x y))
      (F (hybrid lay (insert k S) x y) - F (hybrid lay S x y))
      (F (hybrid lay {k} x y) - F (hybrid lay ∅ x y))
    rw [Finset.sum_insert hjS, mul_add]
    have e : layerDist lay k x y * (ℓ k j * layerDist lay j x y) =
        ℓ k j * layerDist lay k x y * layerDist lay j x y := by ring
    rw [e]
    linarith

/-- **THE SYSTEM OF THE DISPLACEMENTS OF A MINIMISER.** For `F₀` with the couplings `ℓ` of its
    layers on a box and `g` with the layer forces `Λ`, a point `x` of the box from which
    `F₀ + g` grows at least like `κ / 4` times the square of the distance, and a point `y` from
    which `F₀` does: on every layer `k`,
    `κ / 2 * layerDist k x y ≤ ∑ j ≠ k, ℓ k j * layerDist j x y + Λ k`. -/
theorem layer_displacement_system (lay : ι → ℕ) {F₀ g : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ}
    {Λ : ℕ → ℝ} {κ a b : ℝ} {x y : ι → ℝ}
    (hF : LayerCrossOn lay a b F₀ ℓ) (hg : LayerForceOn lay a b g Λ)
    (hℓ : ∀ k j, 0 ≤ ℓ k j) (hΛ : ∀ k, 0 ≤ Λ k)
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hminx : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ x + g x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ F₀ z + g z)
    (hminy : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ F₀ z)
    {L : Finset ℕ} (hL : ∀ i, lay i ∈ L) {k : ℕ} (hk : k ∈ L) :
    κ / 2 * layerDist lay k x y ≤ ∑ j ∈ L.erase k, ℓ k j * layerDist lay j x y + Λ k := by
  have hkS : k ∉ L.erase k := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hd0 : 0 ≤ layerDist lay k x y := layerDist_nonneg lay k x y
  have hsum0 : 0 ≤ ∑ j ∈ L.erase k, ℓ k j * layerDist lay j x y :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hℓ k j) (layerDist_nonneg lay j x y)
  have h1 := hminx _ (setLayer_mem lay k hx hy)
  have h2 := hminy _ (setLayer_mem lay k hy hx)
  rw [sum_sq_setLayer_sub, layerSq_comm, ← layerDist_sq] at h1
  rw [sum_sq_setLayer_sub, ← layerDist_sq] at h2
  have e1 : hybrid lay (L.erase k) x y = setLayer lay k x y :=
    (setLayer_eq_hybrid_erase lay hL k x y).symm
  have e2 : hybrid lay (insert k (L.erase k)) x y = x := by
    rw [Finset.insert_erase hk]
    exact hybrid_eq_left lay hL x y
  have e3 : hybrid lay {k} x y = setLayer lay k y x :=
    (setLayer_eq_hybrid_singleton lay k x y).symm
  have e4 : hybrid lay ∅ x y = y := hybrid_empty lay x y
  have htel := abs_layerIncrement_sub_le lay hF hx hy k (L.erase k) hkS
  rw [e2, e1, e3, e4] at htel
  have hgk := hg k x y hx hy
  rw [layerDist_comm lay k y x] at hgk
  have t1 := (abs_le.mp htel).1
  have t2 := (abs_le.mp hgk).2
  have hmain : κ / 2 * layerDist lay k x y ^ 2 ≤
      (∑ j ∈ L.erase k, ℓ k j * layerDist lay j x y + Λ k) * layerDist lay k x y := by
    have e : (∑ j ∈ L.erase k, ℓ k j * layerDist lay j x y + Λ k) * layerDist lay k x y =
        layerDist lay k x y * ∑ j ∈ L.erase k, ℓ k j * layerDist lay j x y +
          Λ k * layerDist lay k x y := by ring
    rw [e]
    linarith
  rcases hd0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact add_nonneg hsum0 (hΛ k)
  · have e : κ / 2 * layerDist lay k x y ^ 2 =
        κ / 2 * layerDist lay k x y * layerDist lay k x y := by ring
    rw [e] at hmain
    exact le_of_mul_le_mul_right hmain hpos

/-- **THE DISPLACEMENT OF A MINIMISER UNDER THE WEIGHTS.** Under the hypotheses of
    `layer_displacement_system`, with positive weights `w` on the layers for which the rows of
    the couplings obey `∑ j ≠ k, ℓ k j * w j ≤ q * w k`, the forces obey `Λ k ≤ F' * w k` and
    `q < κ / 2`: `layerDist k x y ≤ F' / (κ / 2 - q) * w k` on every layer. -/
theorem layer_displacement_le_weight (lay : ι → ℕ) {F₀ g : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ}
    {Λ : ℕ → ℝ} {κ a b : ℝ} {x y : ι → ℝ}
    (hF : LayerCrossOn lay a b F₀ ℓ) (hg : LayerForceOn lay a b g Λ)
    (hℓ : ∀ k j, 0 ≤ ℓ k j) (hΛ : ∀ k, 0 ≤ Λ k)
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hminx : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ x + g x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ F₀ z + g z)
    (hminy : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ F₀ z)
    {L : Finset ℕ} (hL : ∀ i, lay i ∈ L) {w : ℕ → ℝ} {q F' : ℝ}
    (hw : ∀ k ∈ L, 0 < w k)
    (hrow : ∀ k ∈ L, ∑ j ∈ L.erase k, ℓ k j * w j ≤ q * w k)
    (hΛw : ∀ k ∈ L, Λ k ≤ F' * w k) (hq : q < κ / 2) :
    ∀ k ∈ L, layerDist lay k x y ≤ F' / (κ / 2 - q) * w k :=
  le_weight_of_system (a := fun j ↦ layerDist lay j x y) (T := ℓ) (f := Λ)
    (fun j _ ↦ layerDist_nonneg lay j x y) hw (fun k _ j _ ↦ hℓ k j) hq
    (fun _ hk ↦ layer_displacement_system lay hF hg hℓ hΛ hx hy hminx hminy hL hk) hrow hΛw

/-! ## Section 4. Minimisers of midpoint convex functions on a box -/

/-- **The growth from a point of minimum.** A function that is midpoint convex on a box with
    the modulus `κ` grows from a point of minimum of the box at least like `κ / 4` times the
    square of the distance. -/
theorem growth_of_midConvexOn_of_min {D : ℕ} {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hmc : MidConvexOn D a b W κ) {x : Fin D → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hmin : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → W x ≤ W z)
    (z : Fin D → ℝ) (hz : ∀ i, z i ∈ Set.Icc a b) :
    W x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ W z := by
  have hm : ∀ i, (x i + z i) / 2 ∈ Set.Icc a b := fun i ↦
    ⟨by linarith [(hx i).1, (hz i).1], by linarith [(hx i).2, (hz i).2]⟩
  have h1 := hmc x z hx hz
  have h2 := hmin _ hm
  have e : ∑ i : Fin D, (x i - z i) ^ 2 = ∑ i : Fin D, (z i - x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e] at h1
  linarith

/-- **A point of minimum with its growth.** A continuous function that is midpoint convex on a
    box with the modulus `κ` has a point of the box from which it grows at least like `κ / 4`
    times the square of the distance. -/
theorem exists_min_with_growth {D : ℕ} {a b κ : ℝ} (hab : a ≤ b) {W : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hmc : MidConvexOn D a b W κ) :
    ∃ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) ∧
      ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
        W x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ W z := by
  have hS : IsCompact (Set.pi Set.univ fun _ : Fin D ↦ Set.Icc a b) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : (Set.pi Set.univ fun _ : Fin D ↦ Set.Icc a b).Nonempty :=
    ⟨fun _ ↦ a, fun _ _ ↦ ⟨le_refl a, hab⟩⟩
  obtain ⟨x, hxm, hxmin⟩ := hS.exists_isMinOn hne hW.continuousOn
  have hx : ∀ i, x i ∈ Set.Icc a b := fun i ↦ hxm i (Set.mem_univ i)
  exact ⟨x, hx, fun z hz ↦ growth_of_midConvexOn_of_min hmc hx
    (fun z' hz' ↦ hxmin (fun i _ ↦ hz' i)) z hz⟩

/-- **THE MINIMISERS OF A LAYERED ENERGY AND OF ITS CHANGE.** For continuous `W₀` and `g` on
    `Fin D → ℝ` with `W₀` and `W₀ + g` midpoint convex on a box with the modulus `κ`, the
    couplings `ℓ` of the layers of `W₀`, the layer forces `Λ` of `g`, and weights as in
    `layer_displacement_le_weight`: there are points `x`, `y` of the box from which `W₀ + g`
    and `W₀` grow at least like `κ / 4` times the square of the distance, with
    `layerDist k x y ≤ F' / (κ / 2 - q) * w k` on every layer. -/
theorem exists_minimisers_layer_le_weight {D : ℕ} (lay : Fin D → ℕ) {a b κ : ℝ}
    (hab : a ≤ b) {W₀ g : (Fin D → ℝ) → ℝ} (hW₀ : Continuous W₀) (hgc : Continuous g)
    (hmc₀ : MidConvexOn D a b W₀ κ) (hmc₁ : MidConvexOn D a b (fun z ↦ W₀ z + g z) κ)
    {ℓ : ℕ → ℕ → ℝ} {Λ : ℕ → ℝ} (hF : LayerCrossOn lay a b W₀ ℓ)
    (hg : LayerForceOn lay a b g Λ) (hℓ : ∀ k j, 0 ≤ ℓ k j) (hΛ : ∀ k, 0 ≤ Λ k)
    {L : Finset ℕ} (hL : ∀ i, lay i ∈ L) {w : ℕ → ℝ} {q F' : ℝ}
    (hw : ∀ k ∈ L, 0 < w k)
    (hrow : ∀ k ∈ L, ∑ j ∈ L.erase k, ℓ k j * w j ≤ q * w k)
    (hΛw : ∀ k ∈ L, Λ k ≤ F' * w k) (hq : q < κ / 2) :
    ∃ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) ∧ (∀ i, y i ∈ Set.Icc a b) ∧
      (∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
        W₀ x + g x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ W₀ z + g z) ∧
      (∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
        W₀ y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ W₀ z) ∧
      ∀ k ∈ L, layerDist lay k x y ≤ F' / (κ / 2 - q) * w k := by
  obtain ⟨x, hx, hminx⟩ := exists_min_with_growth hab (hW₀.add hgc) hmc₁
  obtain ⟨y, hy, hminy⟩ := exists_min_with_growth hab hW₀ hmc₀
  exact ⟨x, y, hx, hy, hminx, hminy,
    layer_displacement_le_weight lay hF hg hℓ hΛ hx hy hminx hminy hL hw hrow hΛw hq⟩

end

end Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
