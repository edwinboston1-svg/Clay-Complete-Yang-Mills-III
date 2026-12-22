/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
import Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
/-!
# A flat chain of layers in the layer format, and the couplings of its neighbouring layers

Namespace
`Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D`.

## What it binds

`flatDim`, `flatHead`, `flatTail`, `flatLayeredDensity` of root 871
(`BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D`) and `setLayer`, `layerDist`,
`LayerCrossOn` of root 2085
(`DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D`).

## What it proves

1. `flatLay`: the number of the layer of a coordinate of a flat vector of the layers
   `0, …, K`, with the head, the tail and the layer distances of a flat vector with one layer
   replaced (`flatHead_setLayer_top`, `flatHead_setLayer_of_ne`, `flatTail_setLayer`,
   `layerSq_flatLay_succ`, `layerSq_flatLay_head`).
2. Rules for the couplings of the layers: larger couplings serve (`layerCrossOn_mono`), a sum
   has the sums (`layerCrossOn_add`), a term that reads two layers has `pairCoupling`
   (`layerCrossOn_of_two_layers`), and a function of the tail has zero couplings with the top
   layer (`layerCrossOn_comp_flatTail`).
3. `layerCrossOn_flatLayeredDensity`, `layerCrossOn_flatChain`: THE COUPLINGS OF THE LAYERS OF
   A FLAT CHAIN. For couplings `A k` of the layers `k + 1` and `k` with
   `|(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤ c |y' - y| |x - x'|` on the boxes, the
   flat density `C (head z) + flatLayeredDensity D A B K t z` has the couplings
   `chainCoupling c`: `c` between two neighbouring layers and zero between all others.

## The field it works towards

The hypothesis `hF : LayerCrossOn lay a b F₀ ℓ` of `layer_displacement_system` (root 2085) and
of `layer_displacement_weighted` (root 2091). On the lattice the chart potential of a clean
ring group is a flat chain: `puncturedChart_flatChainConvex` (root 1988) gives, with no
hypothesis of its own, the joint midpoint convexity `FlatChainConvex` with the modulus
`kappaStapledChart` and the cross constant `annulusCleanCrossConst` of the couplings of two
neighbouring shells, in the form taken here as `hX`. With statement 3 the couplings of that
potential in the layer format are `chainCoupling` of that constant, and the rows of root 2091
hold two terms: for the weights `r ^ k` the row is `c (r - 1 / r)` on each side.

## Domain of the theorems

Every sequence `D` of dimensions of the layers, every box, all couplings `A k` with a cross
constant `c ≥ 0` on the boxes, every head potential `C` and outer potential `B`.
-/

set_option autoImplicit false

namespace Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

noncomputable section

/-! ## Section 1. Rules for the couplings of the layers -/

section General

variable {ι : Type*}

/-- Replacing two different layers in either order gives the same vector. -/
theorem setLayer_comm (lay : ι → ℕ) {k j : ℕ} (hkj : k ≠ j) (z u v : ι → ℝ) :
    setLayer lay k (setLayer lay j z v) u = setLayer lay j (setLayer lay k z u) v := by
  funext i
  by_cases hk : lay i = k
  · have hj : lay i ≠ j := fun h ↦ hkj (hk.symm.trans h)
    rw [setLayer_apply_eq lay _ _ hk, setLayer_apply_ne lay _ _ hj, setLayer_apply_eq lay _ _ hk]
  · rw [setLayer_apply_ne lay _ _ hk]
    by_cases hj : lay i = j
    · rw [setLayer_apply_eq lay _ _ hj, setLayer_apply_eq lay _ _ hj]
    · rw [setLayer_apply_ne lay _ _ hj, setLayer_apply_ne lay _ _ hj, setLayer_apply_ne lay _ _ hk]

/-- A layer with no coordinate: replacing it changes nothing. -/
theorem setLayer_eq_self_of_forall_ne (lay : ι → ℕ) {k : ℕ} (h : ∀ i, lay i ≠ k)
    (z v : ι → ℝ) : setLayer lay k z v = z :=
  funext fun i ↦ setLayer_apply_ne lay z v (h i)

variable [Fintype ι]

/-- Larger couplings serve. -/
theorem layerCrossOn_mono {lay : ι → ℕ} {a b : ℝ} {F : (ι → ℝ) → ℝ} {ℓ ℓ' : ℕ → ℕ → ℝ}
    (h : LayerCrossOn lay a b F ℓ) (hle : ∀ k j, ℓ k j ≤ ℓ' k j) :
    LayerCrossOn lay a b F ℓ' := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  refine (h k j hjk z u u' v v' hz hu hu' hv hv').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hle k j) (layerDist_nonneg lay k u' u))
    (layerDist_nonneg lay j v' v)

/-- The couplings of a sum are at most the sums of the couplings. -/
theorem layerCrossOn_add {lay : ι → ℕ} {a b : ℝ} {F G : (ι → ℝ) → ℝ} {ℓ ℓ' : ℕ → ℕ → ℝ}
    (hF : LayerCrossOn lay a b F ℓ) (hG : LayerCrossOn lay a b G ℓ') :
    LayerCrossOn lay a b (fun z ↦ F z + G z) (fun k j ↦ ℓ k j + ℓ' k j) := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  change |((F (setLayer lay k (setLayer lay j z v') u') +
            G (setLayer lay k (setLayer lay j z v') u')) -
          (F (setLayer lay k (setLayer lay j z v') u) +
            G (setLayer lay k (setLayer lay j z v') u))) -
        ((F (setLayer lay k (setLayer lay j z v) u') +
            G (setLayer lay k (setLayer lay j z v) u')) -
          (F (setLayer lay k (setLayer lay j z v) u) +
            G (setLayer lay k (setLayer lay j z v) u)))| ≤
      (ℓ k j + ℓ' k j) * layerDist lay k u' u * layerDist lay j v' v
  have h1 := abs_le.mp (hF k j hjk z u u' v v' hz hu hu' hv hv')
  have h2 := abs_le.mp (hG k j hjk z u u' v v' hz hu hu' hv hv')
  have e : (ℓ k j + ℓ' k j) * layerDist lay k u' u * layerDist lay j v' v =
      ℓ k j * layerDist lay k u' u * layerDist lay j v' v +
        ℓ' k j * layerDist lay k u' u * layerDist lay j v' v := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The coupling of a term that reads two layers `m₁`, `m₂`: `c` for this pair, zero for
    every other pair. -/
def pairCoupling (c : ℝ) (m₁ m₂ k j : ℕ) : ℝ :=
  if (k = m₁ ∧ j = m₂) ∨ (k = m₂ ∧ j = m₁) then c else 0

theorem pairCoupling_nonneg {c : ℝ} (hc : 0 ≤ c) (m₁ m₂ k j : ℕ) :
    0 ≤ pairCoupling c m₁ m₂ k j := by
  unfold pairCoupling
  by_cases h : (k = m₁ ∧ j = m₂) ∨ (k = m₂ ∧ j = m₁)
  · rw [ite_eq_left h]
    exact hc
  · rw [ite_eq_right h]

/-- **A term that reads two layers.** If `Ψ` does not change when a layer other than `m₁`,
    `m₂` is replaced, and its mixed second difference in the layers `m₁`, `m₂` of a box (in
    either order) is at most `c` times the two layer distances, then the couplings of the
    layers of `Ψ` are `pairCoupling c m₁ m₂`. -/
theorem layerCrossOn_of_two_layers (lay : ι → ℕ) {a b c : ℝ} (hc : 0 ≤ c) {m₁ m₂ : ℕ}
    {Ψ : (ι → ℝ) → ℝ}
    (hread : ∀ k : ℕ, k ≠ m₁ → k ≠ m₂ → ∀ z v : ι → ℝ, Ψ (setLayer lay k z v) = Ψ z)
    (h12 : ∀ z u u' v v' : ι → ℝ,
      (∀ i, z i ∈ Set.Icc a b) → (∀ i, u i ∈ Set.Icc a b) → (∀ i, u' i ∈ Set.Icc a b) →
      (∀ i, v i ∈ Set.Icc a b) → (∀ i, v' i ∈ Set.Icc a b) →
      |(Ψ (setLayer lay m₁ (setLayer lay m₂ z v') u') -
            Ψ (setLayer lay m₁ (setLayer lay m₂ z v') u)) -
          (Ψ (setLayer lay m₁ (setLayer lay m₂ z v) u') -
            Ψ (setLayer lay m₁ (setLayer lay m₂ z v) u))| ≤
        c * layerDist lay m₁ u' u * layerDist lay m₂ v' v)
    (h21 : ∀ z u u' v v' : ι → ℝ,
      (∀ i, z i ∈ Set.Icc a b) → (∀ i, u i ∈ Set.Icc a b) → (∀ i, u' i ∈ Set.Icc a b) →
      (∀ i, v i ∈ Set.Icc a b) → (∀ i, v' i ∈ Set.Icc a b) →
      |(Ψ (setLayer lay m₂ (setLayer lay m₁ z v') u') -
            Ψ (setLayer lay m₂ (setLayer lay m₁ z v') u)) -
          (Ψ (setLayer lay m₂ (setLayer lay m₁ z v) u') -
            Ψ (setLayer lay m₂ (setLayer lay m₁ z v) u))| ≤
        c * layerDist lay m₂ u' u * layerDist lay m₁ v' v) :
    LayerCrossOn lay a b Ψ (pairCoupling c m₁ m₂) := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  have hnn : 0 ≤ pairCoupling c m₁ m₂ k j * layerDist lay k u' u * layerDist lay j v' v :=
    mul_nonneg (mul_nonneg (pairCoupling_nonneg hc m₁ m₂ k j) (layerDist_nonneg lay k u' u))
      (layerDist_nonneg lay j v' v)
  by_cases hp : (k = m₁ ∧ j = m₂) ∨ (k = m₂ ∧ j = m₁)
  · have hval : pairCoupling c m₁ m₂ k j = c := ite_eq_left hp
    rw [hval]
    rcases hp with ⟨hk, hj⟩ | ⟨hk, hj⟩
    · rw [hk, hj]
      exact h12 z u u' v v' hz hu hu' hv hv'
    · rw [hk, hj]
      exact h21 z u u' v v' hz hu hu' hv hv'
  · by_cases hk : k = m₁ ∨ k = m₂
    · -- then the layer `j` is not read
      have hj1 : j ≠ m₁ := by
        rintro rfl
        rcases hk with h | h
        · exact hjk h.symm
        · exact hp (Or.inr ⟨h, rfl⟩)
      have hj2 : j ≠ m₂ := by
        rintro rfl
        rcases hk with h | h
        · exact hp (Or.inl ⟨h, rfl⟩)
        · exact hjk h.symm
      have hkj : k ≠ j := fun h ↦ hjk h.symm
      have e : ∀ w w' : ι → ℝ, Ψ (setLayer lay k (setLayer lay j z w) w') =
          Ψ (setLayer lay k z w') := fun w w' ↦ by
        rw [setLayer_comm lay hkj z w' w, hread j hj1 hj2]
      rw [e v' u', e v' u, e v u', e v u, sub_self, abs_zero]
      exact hnn
    · -- the layer `k` is not read
      have hk1 : k ≠ m₁ := fun h ↦ hk (Or.inl h)
      have hk2 : k ≠ m₂ := fun h ↦ hk (Or.inr h)
      rw [hread k hk1 hk2, hread k hk1 hk2, hread k hk1 hk2, hread k hk1 hk2, sub_self, sub_self,
        sub_self, abs_zero]
      exact hnn

end General

/-! ## Section 2. The layer of a coordinate of a flat chain -/

variable {D : ℕ → ℕ}

/-- The number of the layer of a coordinate of a flat vector of the layers `0, …, K`. -/
def flatLay (D : ℕ → ℕ) : (K : ℕ) → Fin (flatDim D K) → ℕ
  | 0 => fun _ ↦ 0
  | K + 1 => fun i ↦
      @Fin.addCases (D (K + 1)) (flatDim D K) (fun _ ↦ ℕ) (fun _ ↦ K + 1)
        (fun j ↦ flatLay D K j) i

theorem flatLay_zero (i : Fin (flatDim D 0)) : flatLay D 0 i = 0 := rfl

theorem flatLay_castAdd (K : ℕ) (i : Fin (D (K + 1))) :
    flatLay D (K + 1) (Fin.castAdd (flatDim D K) i) = K + 1 := by
  simp only [flatLay, Fin.addCases_left]

theorem flatLay_natAdd (K : ℕ) (j : Fin (flatDim D K)) :
    flatLay D (K + 1) (Fin.natAdd (D (K + 1)) j) = flatLay D K j := by
  simp only [flatLay, Fin.addCases_right]

theorem flatLay_le : ∀ (K : ℕ) (i : Fin (flatDim D K)), flatLay D K i ≤ K
  | 0, _ => le_refl 0
  | K + 1, i => by
      refine @Fin.addCases (D (K + 1)) (flatDim D K) (fun i ↦ flatLay D (K + 1) i ≤ K + 1)
        (fun i' ↦ ?_) (fun j ↦ ?_) i
      · exact le_of_eq (flatLay_castAdd K i')
      · exact (le_of_eq (flatLay_natAdd K j)).trans ((flatLay_le K j).trans (Nat.le_succ K))

theorem flatLay_ne_of_lt {K k : ℕ} (hk : K < k) (i : Fin (flatDim D K)) : flatLay D K i ≠ k :=
  fun h ↦ absurd (flatLay_le K i) (by rw [h]; exact not_le.mpr hk)

/-! ## Section 3. The head and the tail of a vector with one layer replaced -/

theorem flatHead_setLayer_top (K : ℕ) (z v : Fin (flatDim D (K + 1)) → ℝ) :
    flatHead D (K + 1) (setLayer (flatLay D (K + 1)) (K + 1) z v) = flatHead D (K + 1) v :=
  funext fun i ↦ setLayer_apply_eq (i := Fin.castAdd (flatDim D K) i) (flatLay D (K + 1)) z v
    (flatLay_castAdd K i)

theorem flatHead_setLayer_of_ne (K : ℕ) {k : ℕ} (hk : k ≠ K + 1)
    (z v : Fin (flatDim D (K + 1)) → ℝ) :
    flatHead D (K + 1) (setLayer (flatLay D (K + 1)) k z v) = flatHead D (K + 1) z :=
  funext fun i ↦ setLayer_apply_ne (i := Fin.castAdd (flatDim D K) i) (flatLay D (K + 1)) z v
    (fun h ↦ hk ((flatLay_castAdd K i).symm.trans h).symm)

theorem flatTail_setLayer (K k : ℕ) (z v : Fin (flatDim D (K + 1)) → ℝ) :
    flatTail D K (setLayer (flatLay D (K + 1)) k z v) =
      setLayer (flatLay D K) k (flatTail D K z) (flatTail D K v) := by
  funext j
  by_cases h : flatLay D K j = k
  · have h' : flatLay D (K + 1) (Fin.natAdd (D (K + 1)) j) = k := (flatLay_natAdd K j).trans h
    exact (setLayer_apply_eq (i := Fin.natAdd (D (K + 1)) j) (flatLay D (K + 1)) z v h').trans
      (setLayer_apply_eq (flatLay D K) (flatTail D K z) (flatTail D K v) h).symm
  · have h' : flatLay D (K + 1) (Fin.natAdd (D (K + 1)) j) ≠ k := fun e ↦
      h ((flatLay_natAdd K j).symm.trans e)
    exact (setLayer_apply_ne (i := Fin.natAdd (D (K + 1)) j) (flatLay D (K + 1)) z v h').trans
      (setLayer_apply_ne (flatLay D K) (flatTail D K z) (flatTail D K v) h).symm

/-- The head of a flat vector with its top layer replaced. -/
theorem flatHead_setLayer_self : ∀ (K : ℕ) (z v : Fin (flatDim D K) → ℝ),
    flatHead D K (setLayer (flatLay D K) K z v) = flatHead D K v
  | 0, z, v => by
      have h : setLayer (flatLay D 0) 0 z v = v :=
        funext fun i ↦ setLayer_apply_eq (flatLay D 0) z v (flatLay_zero i)
      rw [h]
  | K + 1, z, v => flatHead_setLayer_top K z v

/-- The head of a flat vector with a layer other than the top one replaced. -/
theorem flatHead_setLayer_other : ∀ (K k : ℕ), k ≠ K → ∀ z v : Fin (flatDim D K) → ℝ,
    flatHead D K (setLayer (flatLay D K) k z v) = flatHead D K z
  | 0, k, hk, z, v => by
      have h : setLayer (flatLay D 0) k z v = z :=
        setLayer_eq_self_of_forall_ne (flatLay D 0)
          (fun i e ↦ hk ((flatLay_zero i).symm.trans e).symm) z v
      rw [h]
  | K + 1, _, hk, z, v => flatHead_setLayer_of_ne K hk z v

/-! ## Section 4. The layer distances of a flat vector -/

/-- No coordinate of a flat vector of the layers `0, …, K` lies on a layer beyond `K`. -/
theorem layerSq_flatLay_of_lt {K k : ℕ} (hk : K < k) (u v : Fin (flatDim D K) → ℝ) :
    layerSq (flatLay D K) k u v = 0 :=
  Finset.sum_eq_zero fun i _ ↦ ite_eq_right (flatLay_ne_of_lt hk i)

theorem layerSq_flatLay_succ (K k : ℕ) (u v : Fin (flatDim D (K + 1)) → ℝ) :
    layerSq (flatLay D (K + 1)) k u v =
      (∑ i : Fin (D (K + 1)), if K + 1 = k then
          (flatHead D (K + 1) u i - flatHead D (K + 1) v i) ^ 2 else 0) +
        layerSq (flatLay D K) k (flatTail D K u) (flatTail D K v) := by
  have h : ∑ i : Fin (D (K + 1) + flatDim D K),
        (if flatLay D (K + 1) i = k then (u i - v i) ^ 2 else 0) =
      ∑ i : Fin (D (K + 1)),
          (if flatLay D (K + 1) (Fin.castAdd (flatDim D K) i) = k then
            (u (Fin.castAdd (flatDim D K) i) - v (Fin.castAdd (flatDim D K) i)) ^ 2 else 0) +
        ∑ j : Fin (flatDim D K),
          (if flatLay D (K + 1) (Fin.natAdd (D (K + 1)) j) = k then
            (u (Fin.natAdd (D (K + 1)) j) - v (Fin.natAdd (D (K + 1)) j)) ^ 2 else 0) :=
    Fin.sum_univ_add _
  unfold layerSq
  refine h.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [flatLay_castAdd]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [flatLay_natAdd]
    rfl

theorem layerSq_flatLay_top (K : ℕ) (u v : Fin (flatDim D (K + 1)) → ℝ) :
    layerSq (flatLay D (K + 1)) (K + 1) u v =
      ∑ i : Fin (D (K + 1)), (flatHead D (K + 1) u i - flatHead D (K + 1) v i) ^ 2 := by
  rw [layerSq_flatLay_succ, layerSq_flatLay_of_lt (Nat.lt_succ_self K), add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left rfl]

theorem layerSq_flatLay_below (K : ℕ) {k : ℕ} (hk : k ≠ K + 1)
    (u v : Fin (flatDim D (K + 1)) → ℝ) :
    layerSq (flatLay D (K + 1)) k u v =
      layerSq (flatLay D K) k (flatTail D K u) (flatTail D K v) := by
  have h0 : (∑ i : Fin (D (K + 1)), if K + 1 = k then
      (flatHead D (K + 1) u i - flatHead D (K + 1) v i) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hk h.symm
  rw [layerSq_flatLay_succ, h0, zero_add]

/-- The square of the layer distance on the top layer is the square of the distance of the
    heads. -/
theorem layerSq_flatLay_head : ∀ (K : ℕ) (u v : Fin (flatDim D K) → ℝ),
    layerSq (flatLay D K) K u v = ∑ i : Fin (D K), (flatHead D K u i - flatHead D K v i) ^ 2
  | 0, u, v => by
      unfold layerSq
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left (flatLay_zero i)]
      rfl
  | K + 1, u, v => layerSq_flatLay_top K u v

/-! ## Section 5. The couplings of the layers of a flat chain -/

/-- The coupling of two layers of a chain: `c` for two neighbouring layers, zero otherwise. -/
def chainCoupling (c : ℝ) (k j : ℕ) : ℝ := if k = j + 1 ∨ j = k + 1 then c else 0

theorem chainCoupling_nonneg {c : ℝ} (hc : 0 ≤ c) (k j : ℕ) : 0 ≤ chainCoupling c k j := by
  unfold chainCoupling
  by_cases h : k = j + 1 ∨ j = k + 1
  · rw [ite_eq_left h]
    exact hc
  · rw [ite_eq_right h]

/-- **The tail rule.** If `Q` on the flat vectors of the layers `0, …, K` has the couplings
    `ℓ`, then `Q` of the tail of a flat vector of the layers `0, …, K + 1` has the couplings
    `ℓ` between the layers up to `K` and zero couplings with the layer `K + 1`. -/
theorem layerCrossOn_comp_flatTail {a b : ℝ} (K : ℕ) {Q : (Fin (flatDim D K) → ℝ) → ℝ}
    {ℓ : ℕ → ℕ → ℝ} (hQ : LayerCrossOn (flatLay D K) a b Q ℓ) :
    LayerCrossOn (flatLay D (K + 1)) a b (fun w ↦ Q (flatTail D K w))
      (fun k j ↦ if k = K + 1 ∨ j = K + 1 then 0 else ℓ k j) := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  have hmem : ∀ w : Fin (flatDim D (K + 1)) → ℝ, (∀ i, w i ∈ Set.Icc a b) →
      ∀ i, flatTail D K w i ∈ Set.Icc a b := fun w hw i ↦ hw _
  have h := hQ k j hjk (flatTail D K z) (flatTail D K u) (flatTail D K u') (flatTail D K v)
    (flatTail D K v') (hmem z hz) (hmem u hu) (hmem u' hu') (hmem v hv) (hmem v' hv')
  have eT : ∀ w w' : Fin (flatDim D (K + 1)) → ℝ,
      flatTail D K (setLayer (flatLay D (K + 1)) k (setLayer (flatLay D (K + 1)) j z w) w') =
        setLayer (flatLay D K) k (setLayer (flatLay D K) j (flatTail D K z) (flatTail D K w))
          (flatTail D K w') := fun w w' ↦ by
    rw [flatTail_setLayer, flatTail_setLayer]
  change |(Q (flatTail D K (setLayer (flatLay D (K + 1)) k
            (setLayer (flatLay D (K + 1)) j z v') u')) -
          Q (flatTail D K (setLayer (flatLay D (K + 1)) k
            (setLayer (flatLay D (K + 1)) j z v') u))) -
        (Q (flatTail D K (setLayer (flatLay D (K + 1)) k
            (setLayer (flatLay D (K + 1)) j z v) u')) -
          Q (flatTail D K (setLayer (flatLay D (K + 1)) k
            (setLayer (flatLay D (K + 1)) j z v) u)))| ≤
      (if k = K + 1 ∨ j = K + 1 then 0 else ℓ k j) * layerDist (flatLay D (K + 1)) k u' u *
        layerDist (flatLay D (K + 1)) j v' v
  rw [eT v' u', eT v' u, eT v u', eT v u]
  by_cases hk : k = K + 1
  · -- the layer `K + 1` has no coordinate in the tails
    have hd : layerDist (flatLay D K) k (flatTail D K u') (flatTail D K u) = 0 := by
      unfold layerDist
      rw [layerSq_flatLay_of_lt (by rw [hk]; exact Nat.lt_succ_self K), Real.sqrt_zero]
    rw [hd, mul_zero, zero_mul] at h
    rw [ite_eq_left (Or.inl hk), zero_mul, zero_mul]
    exact h
  · by_cases hj : j = K + 1
    · have hd : layerDist (flatLay D K) j (flatTail D K v') (flatTail D K v) = 0 := by
        unfold layerDist
        rw [layerSq_flatLay_of_lt (by rw [hj]; exact Nat.lt_succ_self K), Real.sqrt_zero]
      rw [hd, mul_zero] at h
      rw [ite_eq_left (Or.inr hj), zero_mul, zero_mul]
      exact h
    · have hdk : layerDist (flatLay D (K + 1)) k u' u =
          layerDist (flatLay D K) k (flatTail D K u') (flatTail D K u) := by
        unfold layerDist
        rw [layerSq_flatLay_below K hk]
      have hdj : layerDist (flatLay D (K + 1)) j v' v =
          layerDist (flatLay D K) j (flatTail D K v') (flatTail D K v) := by
        unfold layerDist
        rw [layerSq_flatLay_below K hj]
      rw [ite_eq_right (fun h' : k = K + 1 ∨ j = K + 1 ↦ h'.elim hk hj), hdk, hdj]
      exact h

/-- **The term of two neighbouring layers.** For `A` with the cross constant `c` on the boxes
    of the layers `K + 1` and `K`: the term `A (head w) (head of the tail of w)` of a flat
    vector of the layers `0, …, K + 1` has the couplings `pairCoupling c (K + 1) K`. -/
theorem layerCrossOn_flatPairTerm {a b c : ℝ} (hc : 0 ≤ c) (K : ℕ)
    {A : (Fin (D (K + 1)) → ℝ) → (Fin (D K) → ℝ) → ℝ}
    (hX : ∀ y y' : Fin (D (K + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (D K) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) :
    LayerCrossOn (flatLay D (K + 1)) a b
      (fun w ↦ A (flatHead D (K + 1) w) (flatHead D K (flatTail D K w)))
      (pairCoupling c (K + 1) K) := by
  have hne : K ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_self K)
  have hne' : K + 1 ≠ K := fun h ↦ hne h.symm
  -- the heads and the heads of the tails of box vectors
  have hH : ∀ w : Fin (flatDim D (K + 1)) → ℝ, (∀ i, w i ∈ Set.Icc a b) →
      ∀ i, flatHead D (K + 1) w i ∈ Set.Icc a b := fun w hw i ↦ hw _
  have hT : ∀ w : Fin (flatDim D (K + 1)) → ℝ, (∀ i, w i ∈ Set.Icc a b) →
      ∀ i, flatTail D K w i ∈ Set.Icc a b := fun w hw i ↦ hw _
  have hHK : ∀ (K' : ℕ) (w : Fin (flatDim D K') → ℝ), (∀ i, w i ∈ Set.Icc a b) →
      ∀ i, flatHead D K' w i ∈ Set.Icc a b := by
    intro K' w hw i
    cases K' with
    | zero => exact hw i
    | succ K'' => exact hw _
  -- the two layer distances as distances of heads
  have dtop : ∀ u u' : Fin (flatDim D (K + 1)) → ℝ,
      layerDist (flatLay D (K + 1)) (K + 1) u' u =
        Real.sqrt (∑ i, (flatHead D (K + 1) u' i - flatHead D (K + 1) u i) ^ 2) := fun u u' ↦ by
    unfold layerDist
    rw [layerSq_flatLay_top]
  have dlow : ∀ v v' : Fin (flatDim D (K + 1)) → ℝ,
      layerDist (flatLay D (K + 1)) K v' v =
        Real.sqrt (∑ i, (flatHead D K (flatTail D K v') i -
          flatHead D K (flatTail D K v) i) ^ 2) := fun v v' ↦ by
    unfold layerDist
    rw [layerSq_flatLay_below K hne, layerSq_flatLay_head]
  refine layerCrossOn_of_two_layers (flatLay D (K + 1)) hc ?_ ?_ ?_
  · -- a layer other than `K + 1`, `K` is not read
    intro k hk1 hk2 z v
    rw [flatHead_setLayer_of_ne K hk1, flatTail_setLayer, flatHead_setLayer_other K k hk2]
  · -- the layer `K + 1` outside, the layer `K` inside
    intro z u u' v v' hz hu hu' hv hv'
    have e : ∀ w w' : Fin (flatDim D (K + 1)) → ℝ,
        A (flatHead D (K + 1) (setLayer (flatLay D (K + 1)) (K + 1)
            (setLayer (flatLay D (K + 1)) K z w) w'))
          (flatHead D K (flatTail D K (setLayer (flatLay D (K + 1)) (K + 1)
            (setLayer (flatLay D (K + 1)) K z w) w'))) =
        A (flatHead D (K + 1) w') (flatHead D K (flatTail D K w)) := fun w w' ↦ by
      rw [flatHead_setLayer_top, flatTail_setLayer, flatTail_setLayer,
        flatHead_setLayer_other K (K + 1) hne', flatHead_setLayer_self]
    change |(A _ _ - A _ _) - (A _ _ - A _ _)| ≤ _
    rw [e v' u', e v' u, e v u', e v u, dtop u u', dlow v v']
    exact hX _ _ (hH u hu) (hH u' hu') _ _ (hHK K _ (hT v' hv')) (hHK K _ (hT v hv))
  · -- the layer `K` outside, the layer `K + 1` inside
    intro z u u' v v' hz hu hu' hv hv'
    have e : ∀ w w' : Fin (flatDim D (K + 1)) → ℝ,
        A (flatHead D (K + 1) (setLayer (flatLay D (K + 1)) K
            (setLayer (flatLay D (K + 1)) (K + 1) z w) w'))
          (flatHead D K (flatTail D K (setLayer (flatLay D (K + 1)) K
            (setLayer (flatLay D (K + 1)) (K + 1) z w) w'))) =
        A (flatHead D (K + 1) w) (flatHead D K (flatTail D K w')) := fun w w' ↦ by
      rw [flatHead_setLayer_of_ne K hne, flatHead_setLayer_top, flatTail_setLayer,
        flatHead_setLayer_self]
    change |(A _ _ - A _ _) - (A _ _ - A _ _)| ≤ _
    rw [e v' u', e v' u, e v u', e v u, dtop v v', dlow u u']
    have h := hX _ _ (hH v hv) (hH v' hv') _ _ (hHK K _ (hT u' hu')) (hHK K _ (hT u hu))
    have e2 : (A (flatHead D (K + 1) v') (flatHead D K (flatTail D K u')) -
          A (flatHead D (K + 1) v') (flatHead D K (flatTail D K u))) -
        (A (flatHead D (K + 1) v) (flatHead D K (flatTail D K u')) -
          A (flatHead D (K + 1) v) (flatHead D K (flatTail D K u))) =
        (A (flatHead D (K + 1) v') (flatHead D K (flatTail D K u')) -
          A (flatHead D (K + 1) v) (flatHead D K (flatTail D K u'))) -
        (A (flatHead D (K + 1) v') (flatHead D K (flatTail D K u)) -
          A (flatHead D (K + 1) v) (flatHead D K (flatTail D K u))) := by ring
    rw [e2]
    calc _ ≤ c * Real.sqrt (∑ j, (flatHead D (K + 1) v' j - flatHead D (K + 1) v j) ^ 2) *
          Real.sqrt (∑ i, (flatHead D K (flatTail D K u') i -
            flatHead D K (flatTail D K u) i) ^ 2) := h
      _ = _ := by ring

/-- **THE COUPLINGS OF THE LAYERS OF A FLAT CHAIN.** For couplings `A k` of the layers `k + 1`
    and `k` with the cross constant `c ≥ 0` on the boxes (`k < K`): the flat density of the
    layers `0, …, K` has the couplings `chainCoupling c`: `c` between two neighbouring layers
    and zero between all other layers. -/
theorem layerCrossOn_flatLayeredDensity {a b c : ℝ} (hc : 0 ≤ c)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) :
    ∀ K : ℕ,
      (∀ k < K, ∀ y y' : Fin (D (k + 1)) → ℝ,
        (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
        ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
          c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
      LayerCrossOn (flatLay D K) a b (flatLayeredDensity D A B K t) (chainCoupling c) := by
  intro K
  induction K with
  | zero =>
    intro _ k j hjk z u u' v v' _ _ _ _ _
    have hnn : 0 ≤ chainCoupling c k j * layerDist (flatLay D 0) k u' u *
        layerDist (flatLay D 0) j v' v :=
      mul_nonneg (mul_nonneg (chainCoupling_nonneg hc k j) (layerDist_nonneg _ k u' u))
        (layerDist_nonneg _ j v' v)
    by_cases hk : k = 0
    · have hj : j ≠ 0 := fun h ↦ hjk (h.trans hk.symm)
      have e : ∀ w w' : Fin (flatDim D 0) → ℝ, setLayer (flatLay D 0) j w w' = w :=
        fun w w' ↦ setLayer_eq_self_of_forall_ne (flatLay D 0)
          (fun i e ↦ hj ((flatLay_zero i).symm.trans e).symm) w w'
      rw [e z v', e z v, sub_self, abs_zero]
      exact hnn
    · have e : ∀ w w' : Fin (flatDim D 0) → ℝ, setLayer (flatLay D 0) k w w' = w :=
        fun w w' ↦ setLayer_eq_self_of_forall_ne (flatLay D 0)
          (fun i e ↦ hk ((flatLay_zero i).symm.trans e).symm) w w'
      rw [e _ u', e _ u, e _ u', e _ u, sub_self, sub_self, sub_self, abs_zero]
      exact hnn
  | succ K ih =>
    intro hX
    have hQ := ih fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)
    have hP := layerCrossOn_flatPairTerm (A := A K) hc K (hX K (Nat.lt_succ_self K))
    have hsum := layerCrossOn_add hP (layerCrossOn_comp_flatTail K hQ)
    refine layerCrossOn_mono (F := flatLayeredDensity D A B (K + 1) t) hsum ?_
    intro k j
    by_cases hp : (k = K + 1 ∧ j = K) ∨ (k = K ∧ j = K + 1)
    · have h1 : pairCoupling c (K + 1) K k j = c := ite_eq_left hp
      have h2 : (if k = K + 1 ∨ j = K + 1 then (0 : ℝ) else chainCoupling c k j) = 0 :=
        ite_eq_left (hp.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2))
      have h3 : chainCoupling c k j = c :=
        ite_eq_left (by omega : k = j + 1 ∨ j = k + 1)
      exact le_of_eq (by rw [h1, h2, h3, add_zero])
    · have h1 : pairCoupling c (K + 1) K k j = 0 := ite_eq_right hp
      rw [h1, zero_add]
      by_cases hq : k = K + 1 ∨ j = K + 1
      · rw [ite_eq_left hq]
        exact chainCoupling_nonneg hc k j
      · exact le_of_eq (ite_eq_right hq)

/-- **The same with a potential of the top layer.** The flat density with a term `C` of the
    head has the couplings `chainCoupling c`. -/
theorem layerCrossOn_flatChain {a b c : ℝ} (hc : 0 ≤ c)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ)
    (hX : ∀ k < K, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) :
    LayerCrossOn (flatLay D K) a b
      (fun z ↦ C (flatHead D K z) + flatLayeredDensity D A B K t z) (chainCoupling c) := by
  have hC : LayerCrossOn (flatLay D K) a b (fun z ↦ C (flatHead D K z))
      (pairCoupling 0 K K) := by
    refine layerCrossOn_of_two_layers (flatLay D K) (le_refl 0) ?_ ?_ ?_
    · intro k hk _ z v
      rw [flatHead_setLayer_other K k hk]
    · intro z u u' v v' _ _ _ _ _
      rw [flatHead_setLayer_self, flatHead_setLayer_self, flatHead_setLayer_self,
        flatHead_setLayer_self]
      simp
    · intro z u u' v v' _ _ _ _ _
      rw [flatHead_setLayer_self, flatHead_setLayer_self, flatHead_setLayer_self,
        flatHead_setLayer_self]
      simp
  have hsum := layerCrossOn_add hC (layerCrossOn_flatLayeredDensity hc A B t K hX)
  refine layerCrossOn_mono hsum ?_
  intro k j
  have h0 : pairCoupling 0 K K k j = 0 := by
    unfold pairCoupling
    exact ite_self _
  exact le_of_eq (by rw [h0, zero_add])

end

end Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
