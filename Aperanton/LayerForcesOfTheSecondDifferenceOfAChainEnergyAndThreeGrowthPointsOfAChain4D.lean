/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D
/-!
# The layer forces of the second difference of a chain energy, and three growth points of a chain

Namespace
`Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`setLayer`, `hybrid`, `layerSq`, `layerDist`, `LayerCrossOn`, `LayerForceOn`,
`abs_layerIncrement_sub_le` of root 2085; `layerNorm` of root 2088; `abs_tail_force_le` of
root 2091; `layerDist_of_half`, `second_difference_of_growth_points_weighted` of root 2159.

## What it proves

1. `layerIncrement_eq_of_agree`: for an energy with the couplings `ℓ` of its layers on a box,
   two points that agree off layers whose coupling with the layer `k` is zero have the same
   increment when their layer `k` is replaced. `eq_of_hybrid_of_layer_invariant`: a function
   that no single layer of a set changes is not changed by the layers of the set together.
2. `nearPart`, `sum_sq_nearPart_le`, `layerForceOn_secondDiff`: THE LAYER FORCES OF THE SECOND
   DIFFERENCE OF A CHAIN ENERGY. If the couplings of `E0` vanish between layers that are
   neither equal nor neighbours, and its mixed third difference is at most
   `C₃ (∑ h i ^ 2) sqrt (∑ e i ^ 2)` at all points of the box, then for `|h i| ≤ ρ` the
   function `z ↦ E0 (z + h) + E0 (z - h) - 2 E0 z` has, on the box shrunk by `ρ`, the layer
   forces `C₃ (layerSq (k - 1) h 0 + layerSq k h 0 + layerSq (k + 1) h 0)`. The global bound of
   the third difference is used at the part of `h` on three layers alone: the chain supplies
   the locality, and no count of the terms of a layer enters.
3. `second_difference_of_chain_growth_points`: for `E0` as in 2 and two changes `gp`, `gm` that
   read the layer `0` alone, three growth points `x0`, `xp`, `xm` of `E0`, `E0 + gp`,
   `E0 + gm` in the shrunk box, and the two increments of `gp`, `gm` at most
   `1 / 2 γ layerNorm 0 D`: with `D = xp + xm - 2 x0`, `h = (xp - xm) / 2` and
   `Λ k = C₃ (layerSq (k - 1) h 0 + layerSq k h 0 + layerSq (k + 1) h 0) + (γ at k = 0)`,
   `(κ / 2 - δ) ^ 2 ∑ (w k layerNorm k D) ^ 2 ≤ ∑ (w k Λ k) ^ 2` and
   `layerNorm k D ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ / 2 - δ) w k)`.

## The field it works towards

The second differences of the frames of three coarse fields (the fields `h2` of
`frobNorm_mixed22_stapledPath_le`, root 2046, and of the plaquette statement at three
backgrounds, root 2042; the sum `Up + Um` of `MovingStep`, root 2153), and through them the
hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).
The first differences `h` of the frames fall with the layers (roots 2149, 2150), so the
sources `Λ k` fall like their squares and the weighted sum on the right is finite with no
number of layers in it.

## Domain of the theorems

Every finite index type with a map to the numbers of its layers below `n`, every box, all
functions on it with the stated properties.
-/

set_option autoImplicit false

namespace Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## Section 1. The increment of a layer does not read a layer with a zero coupling -/

/-- **The increment of a layer at two base points that agree off layers with a zero
    coupling.** For `F` with the couplings `ℓ` of its layers on a box, a layer `k` and a set
    `S` of other layers with `ℓ k j = 0` for `j ∈ S`: two points `P`, `P'` of the box that
    agree on every coordinate whose layer is not in `S` have the same increment of `F` when
    their layer `k` is replaced by that of a vector `v` of the box. -/
theorem layerIncrement_eq_of_agree (lay : ι → ℕ) {a b : ℝ} {F : (ι → ℝ) → ℝ}
    {ℓ : ℕ → ℕ → ℝ} (hF : LayerCrossOn lay a b F ℓ) {k : ℕ} {S : Finset ℕ} (hkS : k ∉ S)
    (hℓ : ∀ j ∈ S, ℓ k j = 0) {P P' v : ι → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc a b) (hP' : ∀ i, P' i ∈ Set.Icc a b)
    (hv : ∀ i, v i ∈ Set.Icc a b) (hagree : ∀ i, lay i ∉ S → P' i = P i) :
    F (setLayer lay k P' v) - F P' = F (setLayer lay k P v) - F P := by
  have hx : ∀ i, setLayer lay k P' v i ∈ Set.Icc a b := setLayer_mem lay k hP' hv
  have h := abs_layerIncrement_sub_le lay hF hx hP k S hkS
  have e0 : hybrid lay ∅ (setLayer lay k P' v) P = P := hybrid_empty lay _ P
  have e1 : hybrid lay {k} (setLayer lay k P' v) P = setLayer lay k P v := by
    rw [← setLayer_eq_hybrid_singleton]
    funext i
    by_cases hi : lay i = k
    · rw [setLayer_apply_eq lay _ _ hi, setLayer_apply_eq lay _ _ hi,
        setLayer_apply_eq lay _ _ hi]
    · rw [setLayer_apply_ne lay _ _ hi, setLayer_apply_ne lay _ _ hi]
  have e2 : hybrid lay S (setLayer lay k P' v) P = P' := by
    funext i
    by_cases hi : lay i ∈ S
    · have hik : lay i ≠ k := fun h' ↦ hkS (h' ▸ hi)
      rw [hybrid_apply_mem lay _ _ hi, setLayer_apply_ne lay _ _ hik]
    · rw [hybrid_apply_not_mem lay _ _ hi, hagree i hi]
  have e3 : hybrid lay (insert k S) (setLayer lay k P' v) P = setLayer lay k P' v := by
    funext i
    by_cases hi : lay i = k
    · have hm : lay i ∈ insert k S := by
        rw [hi]
        exact Finset.mem_insert_self k S
      rw [hybrid_apply_mem lay _ _ hm]
    · by_cases hS : lay i ∈ S
      · rw [hybrid_apply_mem lay _ _ (Finset.mem_insert_of_mem hS)]
      · have hm : lay i ∉ insert k S := fun hm ↦ (Finset.mem_insert.mp hm).elim hi hS
        rw [hybrid_apply_not_mem lay _ _ hm, setLayer_apply_ne lay _ _ hi, hagree i hS]
  rw [e0, e1, e2, e3] at h
  have hz : ∑ j ∈ S, ℓ k j * layerDist lay j (setLayer lay k P' v) P = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hℓ j hj, zero_mul]
  rw [hz, mul_zero] at h
  have h0 := abs_nonpos_iff.mp h
  linarith

omit [Fintype ι] in
/-- A function that does not change when a layer of a set is replaced does not change when
    the layers of the set are replaced together. -/
theorem eq_of_hybrid_of_layer_invariant (lay : ι → ℕ) {g : (ι → ℝ) → ℝ} (S : Finset ℕ)
    (hg : ∀ k ∈ S, ∀ z v : ι → ℝ, g (setLayer lay k z v) = g z) (T P : ι → ℝ) :
    g (hybrid lay S T P) = g P := by
  induction S using Finset.induction_on with
  | empty => rw [hybrid_empty]
  | insert k S _ ih =>
    rw [← setLayer_hybrid_left, hg k (Finset.mem_insert_self k S)]
    exact ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)

/-! ## Section 2. The layer forces of the second difference of a chain energy -/

/-- The part of a vector on the layers `k - 1`, `k`, `k + 1`. -/
def nearPart (lay : ι → ℕ) (k : ℕ) (h : ι → ℝ) : ι → ℝ :=
  fun i ↦ if lay i + 1 = k ∨ lay i = k ∨ lay i = k + 1 then h i else 0

omit [Fintype ι] in
theorem nearPart_of_layer (lay : ι → ℕ) {k : ℕ} (h : ι → ℝ) {i : ι} (hi : lay i = k) :
    nearPart lay k h i = h i :=
  ite_eq_left (Or.inr (Or.inl hi))

omit [Fintype ι] in
theorem abs_nearPart_le (lay : ι → ℕ) (k : ℕ) (h : ι → ℝ) (i : ι) :
    |nearPart lay k h i| ≤ |h i| := by
  unfold nearPart
  by_cases hi : lay i + 1 = k ∨ lay i = k ∨ lay i = k + 1
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, abs_zero]
    exact abs_nonneg _

/-- The sum of the squares of the near part is at most the sum of the squares of the vector
    on the three layers. -/
theorem sum_sq_nearPart_le (lay : ι → ℕ) (k : ℕ) (h : ι → ℝ) :
    ∑ i, nearPart lay k h i ^ 2 ≤
      layerSq lay (k - 1) h 0 + layerSq lay k h 0 + layerSq lay (k + 1) h 0 := by
  unfold layerSq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.zero_apply, sub_zero]
  have hsq : 0 ≤ h i ^ 2 := sq_nonneg _
  have hnn : ∀ (p : Prop) [Decidable p], 0 ≤ (if p then h i ^ 2 else 0) := by
    intro p _
    by_cases q : p
    · rw [ite_eq_left q]
      exact hsq
    · exact le_of_eq (ite_eq_right q).symm
  have t1 := hnn (lay i = k - 1)
  have t2 := hnn (lay i = k)
  have t3 := hnn (lay i = k + 1)
  unfold nearPart
  by_cases hc : lay i + 1 = k ∨ lay i = k ∨ lay i = k + 1
  · rw [ite_eq_left hc]
    rcases hc with h1 | h2 | h3
    · have h1' : lay i = k - 1 := by omega
      rw [ite_eq_left h1']
      linarith
    · rw [ite_eq_left h2]
      linarith
    · rw [ite_eq_left h3]
      linarith
  · rw [ite_eq_right hc]
    have e : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [e]
    linarith

/-- **THE LAYER FORCES OF THE SECOND DIFFERENCE OF A CHAIN ENERGY.** Let `E0` on a box have
    couplings `ℓ` of its layers that vanish between two layers that are neither equal nor
    neighbours, and let its mixed third difference (a second difference in `h` of a first
    difference in `e`) be at most `C₃ (∑ h i ^ 2) sqrt (∑ e i ^ 2)` at all points of the box.
    Then for every vector `h` with `|h i| ≤ ρ` the second difference
    `z ↦ E0 (z + h) + E0 (z - h) - 2 E0 z` has, on the box shrunk by `ρ`, the layer forces
    `C₃ (layerSq (k - 1) h 0 + layerSq k h 0 + layerSq (k + 1) h 0)`: the change of a layer
    is felt through the lengths of `h` on that layer and its two neighbours alone. -/
theorem layerForceOn_secondDiff (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n)
    {E0 : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {C₃ a b ρ : ℝ}
    (hchain : LayerCrossOn lay a b E0 ℓ)
    (hfar : ∀ k j, k < n → j < n → ¬(j + 1 = k ∨ j = k ∨ j = k + 1) → ℓ k j = 0)
    (hC₃ : 0 ≤ C₃) (hρ : 0 ≤ ρ)
    (hT3 : ∀ u h e : ι → ℝ, (∀ i, u i ∈ Set.Icc a b) → (∀ i, u i + h i ∈ Set.Icc a b) →
      (∀ i, u i - h i ∈ Set.Icc a b) → (∀ i, u i + e i ∈ Set.Icc a b) →
      (∀ i, u i + e i + h i ∈ Set.Icc a b) → (∀ i, u i + e i - h i ∈ Set.Icc a b) →
      |(E0 (fun i ↦ u i + e i + h i) + E0 (fun i ↦ u i + e i - h i) -
          2 * E0 (fun i ↦ u i + e i)) -
        (E0 (fun i ↦ u i + h i) + E0 (fun i ↦ u i - h i) - 2 * E0 u)| ≤
        C₃ * (∑ i, h i ^ 2) * Real.sqrt (∑ i, e i ^ 2))
    (h : ι → ℝ) (hh : ∀ i, |h i| ≤ ρ) :
    LayerForceOn lay (a + ρ) (b - ρ)
      (fun z ↦ E0 (fun i ↦ z i + h i) + E0 (fun i ↦ z i - h i) - 2 * E0 z)
      (fun k ↦ C₃ *
        (layerSq lay (k - 1) h 0 + layerSq lay k h 0 + layerSq lay (k + 1) h 0)) := by
  intro k z v hz hv
  change |(E0 (fun i ↦ setLayer lay k z v i + h i) + E0 (fun i ↦ setLayer lay k z v i - h i) -
        2 * E0 (setLayer lay k z v)) -
      (E0 (fun i ↦ z i + h i) + E0 (fun i ↦ z i - h i) - 2 * E0 z)| ≤
    C₃ * (layerSq lay (k - 1) h 0 + layerSq lay k h 0 + layerSq lay (k + 1) h 0) *
      layerDist lay k v z
  have hΛ : 0 ≤ C₃ *
      (layerSq lay (k - 1) h 0 + layerSq lay k h 0 + layerSq lay (k + 1) h 0) :=
    mul_nonneg hC₃ (add_nonneg (add_nonneg (layerSq_nonneg _ _ _ _) (layerSq_nonneg _ _ _ _))
      (layerSq_nonneg _ _ _ _))
  by_cases hk : k < n
  swap
  · have hne : ∀ i, lay i ≠ k := fun i hi ↦ hk (hi ▸ hlay i)
    have e : setLayer lay k z v = z := funext fun i ↦ setLayer_apply_ne lay z v (hne i)
    rw [e, sub_self, abs_zero]
    exact mul_nonneg hΛ (layerDist_nonneg lay k v z)
  have hbig : ∀ w g : ι → ℝ, (∀ i, w i ∈ Set.Icc (a + ρ) (b - ρ)) → (∀ i, |g i| ≤ ρ) →
      (∀ i, w i + g i ∈ Set.Icc a b) ∧ (∀ i, w i - g i ∈ Set.Icc a b) ∧
        (∀ i, w i ∈ Set.Icc a b) := by
    intro w g hw hg
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 := abs_le.mp (hg i)
      have h2 := hw i
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    · have h1 := abs_le.mp (hg i)
      have h2 := hw i
      exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    · have h2 := hw i
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hnb : ∀ i, |nearPart lay k h i| ≤ ρ := fun i ↦ (abs_nearPart_le lay k h i).trans (hh i)
  have hw : ∀ i, setLayer lay k z v i ∈ Set.Icc (a + ρ) (b - ρ) := setLayer_mem lay k hz hv
  obtain ⟨hzp, hzm, hz0⟩ := hbig z h hz hh
  obtain ⟨hzp', hzm', -⟩ := hbig z (nearPart lay k h) hz hnb
  obtain ⟨hvp, hvm, -⟩ := hbig v h hv hh
  obtain ⟨hwp', hwm', hw0⟩ := hbig (setLayer lay k z v) (nearPart lay k h) hw hnb
  -- the far layers
  have hkS : k ∉ (Finset.univ.image lay).filter
      (fun j ↦ ¬(j + 1 = k ∨ j = k ∨ j = k + 1)) := fun hmem ↦
    (Finset.mem_filter.mp hmem).2 (Or.inr (Or.inl rfl))
  have hℓS : ∀ j ∈ (Finset.univ.image lay).filter
      (fun j ↦ ¬(j + 1 = k ∨ j = k ∨ j = k + 1)), ℓ k j = 0 := fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj1
    exact hfar k j hk (hi ▸ hlay i) hj2
  have hnear : ∀ i, lay i ∉ (Finset.univ.image lay).filter
      (fun j ↦ ¬(j + 1 = k ∨ j = k ∨ j = k + 1)) → nearPart lay k h i = h i := fun i hi ↦ by
    have hc : lay i + 1 = k ∨ lay i = k ∨ lay i = k + 1 := by
      by_contra hcon
      exact hi (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem lay (Finset.mem_univ i), hcon⟩)
    exact ite_eq_left hc
  have incp := layerIncrement_eq_of_agree lay hchain hkS hℓS
    (P := fun i ↦ z i + h i) (P' := fun i ↦ z i + nearPart lay k h i)
    (v := fun i ↦ v i + h i) hzp hzp' hvp (fun i hi ↦ by rw [hnear i hi])
  have incm := layerIncrement_eq_of_agree lay hchain hkS hℓS
    (P := fun i ↦ z i - h i) (P' := fun i ↦ z i - nearPart lay k h i)
    (v := fun i ↦ v i - h i) hzm hzm' hvm (fun i hi ↦ by rw [hnear i hi])
  -- the points of the third difference
  have f1 : E0 (fun i ↦ z i + (setLayer lay k z v i - z i) + nearPart lay k h i) =
      E0 (setLayer lay k (fun i ↦ z i + nearPart lay k h i) (fun i ↦ v i + h i)) :=
    congrArg E0 (funext fun i ↦ by
      by_cases hi : lay i = k
      · rw [setLayer_apply_eq lay _ _ hi, setLayer_apply_eq lay _ _ hi,
          nearPart_of_layer lay h hi]
        ring
      · rw [setLayer_apply_ne lay _ _ hi, setLayer_apply_ne lay _ _ hi]
        ring)
  have f2 : E0 (fun i ↦ z i + (setLayer lay k z v i - z i) - nearPart lay k h i) =
      E0 (setLayer lay k (fun i ↦ z i - nearPart lay k h i) (fun i ↦ v i - h i)) :=
    congrArg E0 (funext fun i ↦ by
      by_cases hi : lay i = k
      · rw [setLayer_apply_eq lay _ _ hi, setLayer_apply_eq lay _ _ hi,
          nearPart_of_layer lay h hi]
        ring
      · rw [setLayer_apply_ne lay _ _ hi, setLayer_apply_ne lay _ _ hi]
        ring)
  have f3 : E0 (fun i ↦ z i + (setLayer lay k z v i - z i)) = E0 (setLayer lay k z v) :=
    congrArg E0 (funext fun i ↦ by ring)
  have g1 : E0 (fun i ↦ setLayer lay k z v i + h i) =
      E0 (setLayer lay k (fun i ↦ z i + h i) (fun i ↦ v i + h i)) :=
    congrArg E0 (funext fun i ↦ by
      by_cases hi : lay i = k
      · rw [setLayer_apply_eq lay _ _ hi, setLayer_apply_eq lay _ _ hi]
      · rw [setLayer_apply_ne lay _ _ hi, setLayer_apply_ne lay _ _ hi])
  have g2 : E0 (fun i ↦ setLayer lay k z v i - h i) =
      E0 (setLayer lay k (fun i ↦ z i - h i) (fun i ↦ v i - h i)) :=
    congrArg E0 (funext fun i ↦ by
      by_cases hi : lay i = k
      · rw [setLayer_apply_eq lay _ _ hi, setLayer_apply_eq lay _ _ hi]
      · rw [setLayer_apply_ne lay _ _ hi, setLayer_apply_ne lay _ _ hi])
  have hwe : ∀ i, z i + (setLayer lay k z v i - z i) ∈ Set.Icc a b := fun i ↦ by
    have e : z i + (setLayer lay k z v i - z i) = setLayer lay k z v i := by ring
    rw [e]
    exact hw0 i
  have hwep : ∀ i, z i + (setLayer lay k z v i - z i) + nearPart lay k h i ∈ Set.Icc a b :=
    fun i ↦ by
      have e : z i + (setLayer lay k z v i - z i) + nearPart lay k h i =
          setLayer lay k z v i + nearPart lay k h i := by ring
      rw [e]
      exact hwp' i
  have hwem : ∀ i, z i + (setLayer lay k z v i - z i) - nearPart lay k h i ∈ Set.Icc a b :=
    fun i ↦ by
      have e : z i + (setLayer lay k z v i - z i) - nearPart lay k h i =
          setLayer lay k z v i - nearPart lay k h i := by ring
      rw [e]
      exact hwm' i
  have t := hT3 z (nearPart lay k h) (fun i ↦ setLayer lay k z v i - z i) hz0 hzp' hzm' hwe
    hwep hwem
  have heq : (E0 (fun i ↦ setLayer lay k z v i + h i) +
          E0 (fun i ↦ setLayer lay k z v i - h i) - 2 * E0 (setLayer lay k z v)) -
        (E0 (fun i ↦ z i + h i) + E0 (fun i ↦ z i - h i) - 2 * E0 z) =
      (E0 (fun i ↦ z i + (setLayer lay k z v i - z i) + nearPart lay k h i) +
          E0 (fun i ↦ z i + (setLayer lay k z v i - z i) - nearPart lay k h i) -
          2 * E0 (fun i ↦ z i + (setLayer lay k z v i - z i))) -
        (E0 (fun i ↦ z i + nearPart lay k h i) + E0 (fun i ↦ z i - nearPart lay k h i) -
          2 * E0 z) := by
    rw [f1, f2, f3, g1, g2]
    linarith
  rw [heq]
  refine t.trans ?_
  rw [sum_sq_setLayer_sub lay k z v]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_sq_nearPart_le lay k h) hC₃) (Real.sqrt_nonneg _)

/-! ## Section 3. Three growth points of a chain whose head potential changes -/

/-- **THE SECOND DIFFERENCE OF THREE GROWTH POINTS OF A CHAIN WHOSE HEAD POTENTIAL CHANGES.**
    Let `E0` on a box have couplings `ℓ ≥ 0` of its layers below `n` that vanish between two
    layers that are neither equal nor neighbours, with the mixed third difference bounded by
    `C₃ (∑ h i ^ 2) sqrt (∑ e i ^ 2)`, and let `gp`, `gm` be functions that do not change when
    a layer other than the layer `0` is replaced. Let `x0`, `xp`, `xm` be points of the box
    shrunk by `ρ`, with `|(xp - xm) / 2| ≤ ρ` in every coordinate, from which `E0`, `E0 + gp`,
    `E0 + gm` grow at least like `κ / 4` times the square of the distance, and let the two
    increments of `gp` and `gm` from `xp`, `xm` to `x0 ± (xp - xm) / 2` be at most
    `1 / 2 γ layerNorm 0 D`, `D = xp + xm - 2 x0`. Then, with `h = (xp - xm) / 2` and
    `Λ k = C₃ (layerSq (k - 1) h 0 + layerSq k h 0 + layerSq (k + 1) h 0) + (γ at k = 0)`:
    `(κ / 2 - δ) ^ 2 ∑ (w k layerNorm k D) ^ 2 ≤ ∑ (w k Λ k) ^ 2` and
    `layerNorm k D ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ / 2 - δ) w k)`, for weights and rows as in
    root 2091. -/
theorem second_difference_of_chain_growth_points (lay : ι → ℕ) {n : ℕ}
    (hlay : ∀ i, lay i < n)
    {E0 gp gm : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {C₃ γ κ a b ρ : ℝ} {x0 xp xm : ι → ℝ}
    (hchain : LayerCrossOn lay a b E0 ℓ) (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hfar : ∀ k j, k < n → j < n → ¬(j + 1 = k ∨ j = k ∨ j = k + 1) → ℓ k j = 0)
    (hC₃ : 0 ≤ C₃) (hγ0 : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hT3 : ∀ u h e : ι → ℝ, (∀ i, u i ∈ Set.Icc a b) → (∀ i, u i + h i ∈ Set.Icc a b) →
      (∀ i, u i - h i ∈ Set.Icc a b) → (∀ i, u i + e i ∈ Set.Icc a b) →
      (∀ i, u i + e i + h i ∈ Set.Icc a b) → (∀ i, u i + e i - h i ∈ Set.Icc a b) →
      |(E0 (fun i ↦ u i + e i + h i) + E0 (fun i ↦ u i + e i - h i) -
          2 * E0 (fun i ↦ u i + e i)) -
        (E0 (fun i ↦ u i + h i) + E0 (fun i ↦ u i - h i) - 2 * E0 u)| ≤
        C₃ * (∑ i, h i ^ 2) * Real.sqrt (∑ i, e i ^ 2))
    (hgp : ∀ k, k ≠ 0 → ∀ z v : ι → ℝ, gp (setLayer lay k z v) = gp z)
    (hgm : ∀ k, k ≠ 0 → ∀ z v : ι → ℝ, gm (setLayer lay k z v) = gm z)
    (hx0 : ∀ i, x0 i ∈ Set.Icc (a + ρ) (b - ρ)) (hxp : ∀ i, xp i ∈ Set.Icc (a + ρ) (b - ρ))
    (hxm : ∀ i, xm i ∈ Set.Icc (a + ρ) (b - ρ))
    (hh : ∀ i, |(xp i - xm i) / 2| ≤ ρ)
    (hmin0 : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 x0 + κ / 4 * ∑ i, (z i - x0 i) ^ 2 ≤ E0 z)
    (hminp : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 xp + gp xp + κ / 4 * ∑ i, (z i - xp i) ^ 2 ≤ E0 z + gp z)
    (hminm : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 xm + gm xm + κ / 4 * ∑ i, (z i - xm i) ^ 2 ≤ E0 z + gm z)
    (hγ : (gp (fun i ↦ x0 i + (xp i - xm i) / 2) - gp xp) +
        (gm (fun i ↦ x0 i - (xp i - xm i) / 2) - gm xm) ≤
      1 / 2 * (γ * layerNorm lay 0 (fun i ↦ xp i + xm i - 2 * x0 i)))
    {w : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {δ : ℝ}
    (hw : ∀ k, 0 < w k) (hwmono : ∀ k, w k ≤ w (k + 1))
    (hs0 : ∀ k j, 0 ≤ s k j)
    (hs : ∀ k j, j < k → w k ^ 2 - w j ^ 2 ≤ s k j * (w k * w j))
    (hrow : ∀ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
        (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0) ≤ 2 * δ)
    (hδ : δ < κ / 2) :
    (κ / 2 - δ) ^ 2 * ∑ k ∈ Finset.range n,
        (w k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i)) ^ 2 ≤
        ∑ k ∈ Finset.range n, (w k *
          (C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
            if k = 0 then γ else 0)) ^ 2 ∧
      ∀ k ∈ Finset.range n, layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        Real.sqrt (∑ j ∈ Finset.range n, (w j *
          (C₃ * (layerSq lay (j - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay j (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay (j + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
            if j = 0 then γ else 0)) ^ 2) / ((κ / 2 - δ) * w k) := by
  -- the boxes
  have hsub : ∀ w' : ι → ℝ, (∀ i, w' i ∈ Set.Icc (a + ρ) (b - ρ)) →
      ∀ i, w' i ∈ Set.Icc a b := fun w' hw' i ↦
    ⟨by linarith [(hw' i).1], by linarith [(hw' i).2]⟩
  have hx0' := hsub x0 hx0
  have hxp' := hsub xp hxp
  have hxm' := hsub xm hxm
  have hrp : ∀ i, x0 i + (xp i - xm i) / 2 ∈ Set.Icc a b := fun i ↦ by
    have h1 := abs_le.mp (hh i)
    have h2 := hx0 i
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hrm : ∀ i, x0 i - (xp i - xm i) / 2 ∈ Set.Icc a b := fun i ↦ by
    have h1 := abs_le.mp (hh i)
    have h2 := hx0 i
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  have hcs : ∀ i, (fun i ↦ (xp i + xm i) / 2) i ∈ Set.Icc (a + ρ) (b - ρ) := fun i ↦ by
    have h1 := hxp i
    have h2 := hxm i
    exact ⟨by change a + ρ ≤ (xp i + xm i) / 2; linarith [h1.1, h2.1],
      by change (xp i + xm i) / 2 ≤ b - ρ; linarith [h1.2, h2.2]⟩
  -- the layer forces of the second difference
  have hforce := layerForceOn_secondDiff lay hlay hchain hfar hC₃ hρ hT3
    (fun i ↦ (xp i - xm i) / 2) hh
  have hhc : ∀ i, ((fun i ↦ (xp i + xm i) / 2) i - x0 i) ^ 2 =
      (fun i ↦ xp i + xm i - 2 * x0 i) i ^ 2 / 4 := fun i ↦ by
    change ((xp i + xm i) / 2 - x0 i) ^ 2 = (xp i + xm i - 2 * x0 i) ^ 2 / 4
    ring
  refine second_difference_of_growth_points_weighted lay hlay
    (Ep := fun z ↦ E0 z + gp z) (Em := fun z ↦ E0 z + gm z) hchain hℓ hx0' hxp' hxm' hrp hrm
    hmin0 hminp hminm ?_ hw hwmono hs0 hs hrow hδ
  intro m hm
  have hmn : m ≤ n := (Finset.mem_range.mp hm).le
  -- the three moved points, read from the midpoint
  have ep : hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp =
      fun i ↦ hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0 i +
        (xp i - xm i) / 2 := by
    funext i
    by_cases hi : lay i < m
    · have h1 : lay i ∉ Finset.Ico m n := fun hmem ↦
        absurd (Finset.mem_Ico.mp hmem).1 (not_le.mpr hi)
      rw [hybrid_apply_not_mem lay _ _ h1,
        hybrid_apply_mem lay _ _ (Finset.mem_range.mpr hi)]
      ring
    · have h1 : lay i ∈ Finset.Ico m n := Finset.mem_Ico.mpr ⟨not_lt.mp hi, hlay i⟩
      have h2 : lay i ∉ Finset.range m := fun hmem ↦ hi (Finset.mem_range.mp hmem)
      rw [hybrid_apply_mem lay _ _ h1, hybrid_apply_not_mem lay _ _ h2]
  have em : hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm =
      fun i ↦ hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0 i -
        (xp i - xm i) / 2 := by
    funext i
    by_cases hi : lay i < m
    · have h1 : lay i ∉ Finset.Ico m n := fun hmem ↦
        absurd (Finset.mem_Ico.mp hmem).1 (not_le.mpr hi)
      rw [hybrid_apply_not_mem lay _ _ h1,
        hybrid_apply_mem lay _ _ (Finset.mem_range.mpr hi)]
      ring
    · have h1 : lay i ∈ Finset.Ico m n := Finset.mem_Ico.mpr ⟨not_lt.mp hi, hlay i⟩
      have h2 : lay i ∉ Finset.range m := fun hmem ↦ hi (Finset.mem_range.mp hmem)
      rw [hybrid_apply_mem lay _ _ h1, hybrid_apply_not_mem lay _ _ h2]
  have exp : xp = fun i ↦ (xp i + xm i) / 2 + (xp i - xm i) / 2 :=
    funext fun i ↦ by ring
  have exm : xm = fun i ↦ (xp i + xm i) / 2 - (xp i - xm i) / 2 :=
    funext fun i ↦ by ring
  -- the second difference between the midpoint and the moved midpoint
  have hx' : hybrid lay (Finset.range n) (fun i ↦ (xp i + xm i) / 2) x0 =
      fun i ↦ (xp i + xm i) / 2 :=
    hybrid_eq_left lay (fun i ↦ Finset.mem_range.mpr (hlay i)) _ x0
  have hΨ := abs_tail_force_le lay hforce hcs hx0 hmn
  simp only [hx'] at hΨ
  have hΨ' := (abs_le.mp hΨ).1
  have hsum : ∑ k ∈ Finset.Ico m n,
        C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) *
          layerDist lay k (fun i ↦ (xp i + xm i) / 2) x0 =
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) *
          layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [layerDist_of_half lay k hhc]
    ring
  rw [hsum] at hΨ'
  -- the two changes of the head
  have hG : (gp (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) - gp xp) +
      (gm (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) - gm xm) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        (if k = 0 then γ else 0) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) := by
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico m n,
        (if k = 0 then γ else 0) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (by
          by_cases h0 : k = 0
          · rw [ite_eq_left h0]
            exact hγ0
          · exact le_of_eq (ite_eq_right h0).symm)
        (layerNorm_nonneg lay k _)
    by_cases hm0 : m = 0
    · subst hm0
      have hall : ∀ i, lay i ∈ Finset.Ico 0 n := fun i ↦
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlay i⟩
      rw [hybrid_eq_left lay hall, hybrid_eq_left lay hall]
      have h0n : 0 ∈ Finset.Ico 0 n := Finset.mem_Ico.mpr ⟨le_refl 0, Finset.mem_range.mp hm⟩
      have hone : (if (0 : ℕ) = 0 then γ else 0) *
            layerNorm lay 0 (fun i ↦ xp i + xm i - 2 * x0 i) ≤
          ∑ k ∈ Finset.Ico 0 n,
            (if k = 0 then γ else 0) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) :=
        Finset.single_le_sum (f := fun k ↦ (if k = 0 then γ else 0) *
            layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i))
          (fun k _ ↦ mul_nonneg
            (by
              by_cases h0 : k = 0
              · rw [ite_eq_left h0]
                exact hγ0
              · exact le_of_eq (ite_eq_right h0).symm)
            (layerNorm_nonneg lay k _)) h0n
      rw [ite_eq_left rfl] at hone
      linarith
    · have hinv : ∀ k ∈ Finset.Ico m n, k ≠ 0 := fun k hk hk0 ↦
        hm0 (Nat.le_zero.mp (hk0 ▸ (Finset.mem_Ico.mp hk).1))
      rw [eq_of_hybrid_of_layer_invariant lay (Finset.Ico m n)
          (fun k hk z v ↦ hgp k (hinv k hk) z v),
        eq_of_hybrid_of_layer_invariant lay (Finset.Ico m n)
          (fun k hk z v ↦ hgm k (hinv k hk) z v), sub_self, sub_self, add_zero]
      linarith
  -- the sum of the two parts
  have hsplit : 1 / 2 * ∑ k ∈ Finset.Ico m n,
        (C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
          if k = 0 then γ else 0) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) =
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) *
          layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) +
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        (if k = 0 then γ else 0) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit]
  change (E0 (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) +
        gp (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) -
        (E0 xp + gp xp)) +
      (E0 (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) +
        gm (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) -
        (E0 xm + gm xm)) -
      2 * (E0 (hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0) -
        E0 (fun i ↦ (xp i + xm i) / 2)) ≤ _
  have e1 : E0 (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) =
      E0 (fun i ↦ hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0 i +
        (xp i - xm i) / 2) := congrArg E0 ep
  have e2 : E0 (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) =
      E0 (fun i ↦ hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0 i -
        (xp i - xm i) / 2) := congrArg E0 em
  have e3 : E0 xp = E0 (fun i ↦ (xp i + xm i) / 2 + (xp i - xm i) / 2) := congrArg E0 exp
  have e4 : E0 xm = E0 (fun i ↦ (xp i + xm i) / 2 - (xp i - xm i) / 2) := congrArg E0 exm
  linarith

end

end Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
