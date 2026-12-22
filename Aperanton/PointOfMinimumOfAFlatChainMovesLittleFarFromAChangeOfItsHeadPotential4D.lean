/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
import Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
/-!
# The point of minimum of a flat chain moves little far from a change of its head potential

Namespace
`Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D`.

## What it binds

`flatLay`, `chainCoupling`, `layerCrossOn_flatChain` and the heads of a flat vector with one
layer replaced, of root 2098; `layer_displacement_weighted`, `geom_weight_sq_sub`,
`geom_weight_gap_nonneg` of root 2091; `exists_min_with_growth`, `LayerCrossOn`,
`LayerForceOn` of root 2085; `MidConvexOn` of root 868; the flat chain of root 871.

## What it proves

1. `revLay`, `layerCrossOn_revLay`, `layerForceOn_revLay`: the couplings and the forces of
   the layers counted from the top layer.
2. `layerForceOn_comp_flatHead`: a term `G (head z)` with `G` Lipschitz on the box has its
   layer force on the top layer alone.
3. `chain_rows_le`: for the couplings `chainCoupling c` and the weights `r ^ m` counted from
   the head, every row of root 2091 is at most `2 (c (r - r⁻¹))`.
4. `flatChain_minimiser_displacement`: THE POINT OF MINIMUM OF A FLAT CHAIN UNDER A CHANGE OF
   ITS HEAD POTENTIAL. For a flat chain of the layers `0, …, K` with couplings of the cross
   constant `c ≥ 0`, two head potentials `J`, `J'` with both chains continuous and jointly
   midpoint convex with the modulus `κ`, `J' - J` Lipschitz on the box with the constant
   `Λ₀`, and `r ≥ 1` with `c (r - r⁻¹) < κ / 2`: the two chains have points of minimum `x`,
   `y` of the box (with the growth `κ / 4`), and on the `m`-th layer from the head
   `layerDist (K - m) x y ≤ Λ₀ / ((κ / 2 - c (r - r⁻¹)) r ^ m)`.

## The field it works towards

The bounds of the first differences of the backgrounds at two coarse fields: the fields `h1`
of `frobNorm_mixed22_stapledPath_le` (root 2046) and of the plaquette statements of roots
2028 and 2042, and through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). The hypotheses of statement 4 are
typed as `puncturedChart_flatChainConvex` (root 1988) gives them on the lattice with no
hypothesis of its own: `hX` with the cross constant `annulusCleanCrossConst`, and the joint
midpoint convexity `FlatChainConvex`, which is `MidConvexOn` of the chain, with the modulus
`kappaStapledChart`. The rate `r` is fixed by the ratio of these two constants: it holds no
size of the ring group and no number of its shells.

## Domain of the theorems

Every sequence `D` of dimensions of the layers, every box, all couplings with a cross constant
`c ≥ 0`, all head potentials with the stated continuity, convexity and Lipschitz bound.
-/

set_option autoImplicit false

namespace Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D

noncomputable section

/-! ## Section 1. The layers counted from the top -/

section General

variable {ι : Type*}

/-- The layers counted from the top layer `K`: the layer `K - lay i`. -/
def revLay (lay : ι → ℕ) (K : ℕ) : ι → ℕ := fun i ↦ K - lay i

theorem setLayer_revLay (lay : ι → ℕ) {K k : ℕ} (hlay : ∀ i, lay i ≤ K) (hk : k ≤ K)
    (z v : ι → ℝ) : setLayer (revLay lay K) k z v = setLayer lay (K - k) z v := by
  funext i
  have hi := hlay i
  by_cases h : lay i = K - k
  · have h' : revLay lay K i = k := by
      change K - lay i = k
      omega
    rw [setLayer_apply_eq (revLay lay K) z v h', setLayer_apply_eq lay z v h]
  · have h' : revLay lay K i ≠ k := by
      change K - lay i ≠ k
      omega
    rw [setLayer_apply_ne (revLay lay K) z v h', setLayer_apply_ne lay z v h]

theorem setLayer_revLay_of_lt (lay : ι → ℕ) {K k : ℕ} (hk : K < k) (z v : ι → ℝ) :
    setLayer (revLay lay K) k z v = z :=
  funext fun i ↦ setLayer_apply_ne (revLay lay K) z v (by
    change K - lay i ≠ k
    omega)

variable [Fintype ι]

theorem layerDist_revLay (lay : ι → ℕ) {K k : ℕ} (hlay : ∀ i, lay i ≤ K) (hk : k ≤ K)
    (u v : ι → ℝ) : layerDist (revLay lay K) k u v = layerDist lay (K - k) u v := by
  unfold layerDist layerSq
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hlay i
  by_cases h : lay i = K - k
  · have h' : revLay lay K i = k := by
      change K - lay i = k
      omega
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : revLay lay K i ≠ k := by
      change K - lay i ≠ k
      omega
    rw [ite_eq_right h', ite_eq_right h]

/-- **The couplings of the layers counted from the top.** -/
theorem layerCrossOn_revLay (lay : ι → ℕ) {K : ℕ} (hlay : ∀ i, lay i ≤ K) {a b : ℝ}
    {F : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (h : LayerCrossOn lay a b F ℓ) :
    LayerCrossOn (revLay lay K) a b F (fun k j ↦ ℓ (K - k) (K - j)) := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  change |(F (setLayer (revLay lay K) k (setLayer (revLay lay K) j z v') u') -
          F (setLayer (revLay lay K) k (setLayer (revLay lay K) j z v') u)) -
        (F (setLayer (revLay lay K) k (setLayer (revLay lay K) j z v) u') -
          F (setLayer (revLay lay K) k (setLayer (revLay lay K) j z v) u))| ≤
      ℓ (K - k) (K - j) * layerDist (revLay lay K) k u' u * layerDist (revLay lay K) j v' v
  have hnn : 0 ≤ ℓ (K - k) (K - j) * layerDist (revLay lay K) k u' u *
      layerDist (revLay lay K) j v' v :=
    mul_nonneg (mul_nonneg (hℓ _ _) (layerDist_nonneg _ k u' u)) (layerDist_nonneg _ j v' v)
  by_cases hk : k ≤ K
  · by_cases hj : j ≤ K
    · have hne : K - j ≠ K - k := by omega
      have h0 := h (K - k) (K - j) hne z u u' v v' hz hu hu' hv hv'
      simp only [setLayer_revLay lay hlay hj, setLayer_revLay lay hlay hk,
        layerDist_revLay lay hlay hk, layerDist_revLay lay hlay hj]
      exact h0
    · simp only [setLayer_revLay_of_lt lay (not_le.mp hj), sub_self, abs_zero]
      exact hnn
  · simp only [setLayer_revLay_of_lt lay (not_le.mp hk), sub_self, abs_zero]
    exact hnn

/-- **The forces of the layers counted from the top.** -/
theorem layerForceOn_revLay (lay : ι → ℕ) {K : ℕ} (hlay : ∀ i, lay i ≤ K) {a b : ℝ}
    {g : (ι → ℝ) → ℝ} {Λ : ℕ → ℝ} (hΛ : ∀ k, 0 ≤ Λ k) (h : LayerForceOn lay a b g Λ) :
    LayerForceOn (revLay lay K) a b g (fun k ↦ Λ (K - k)) := by
  intro k z v hz hv
  change |g (setLayer (revLay lay K) k z v) - g z| ≤
    Λ (K - k) * layerDist (revLay lay K) k v z
  by_cases hk : k ≤ K
  · rw [setLayer_revLay lay hlay hk, layerDist_revLay lay hlay hk]
    exact h (K - k) z v hz hv
  · rw [setLayer_revLay_of_lt lay (not_le.mp hk), sub_self, abs_zero]
    exact mul_nonneg (hΛ _) (layerDist_nonneg _ k v z)

/-- A sum with one member that is not zero. -/
theorem sum_ite_eq_le (s : Finset ℕ) (p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∑ j ∈ s, (if j = p then C else 0) ≤ C := by
  by_cases hp : p ∈ s
  · rw [Finset.sum_eq_single_of_mem p hp fun j _ hj ↦ ite_eq_right hj]
    exact le_of_eq (ite_eq_left rfl)
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun h : j = p ↦ hp (h ▸ hj)]
    exact hC

end General

/-! ## Section 2. The force of a term of the head, and the rows of a chain -/

variable {D : ℕ → ℕ}

theorem flatHead_mem {a b : ℝ} : ∀ (K : ℕ) (w : Fin (flatDim D K) → ℝ),
    (∀ i, w i ∈ Set.Icc a b) → ∀ i, flatHead D K w i ∈ Set.Icc a b
  | 0, _, hw, i => hw i
  | _ + 1, _, hw, _ => hw _

/-- **The force of a term of the head.** A term `G (head z)` with `G` Lipschitz on the box
    with the constant `Λ₀` has the layer force `Λ₀` on the top layer and zero on the others. -/
theorem layerForceOn_comp_flatHead {a b Λ₀ : ℝ} (K : ℕ) {G : (Fin (D K) → ℝ) → ℝ}
    (hG : ∀ y y' : Fin (D K) → ℝ, (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      |G y - G y'| ≤ Λ₀ * Real.sqrt (∑ i, (y i - y' i) ^ 2)) :
    LayerForceOn (flatLay D K) a b (fun z ↦ G (flatHead D K z))
      (fun k ↦ if k = K then Λ₀ else 0) := by
  intro k z v hz hv
  change |G (flatHead D K (setLayer (flatLay D K) k z v)) - G (flatHead D K z)| ≤
    (if k = K then Λ₀ else 0) * layerDist (flatLay D K) k v z
  by_cases hk : k = K
  · have hd : layerDist (flatLay D K) K v z =
        Real.sqrt (∑ i, (flatHead D K v i - flatHead D K z i) ^ 2) := by
      unfold layerDist
      rw [layerSq_flatLay_head]
    rw [hk, flatHead_setLayer_self, ite_eq_left rfl, hd]
    exact hG _ _ (flatHead_mem K v hv) (flatHead_mem K z hz)
  · rw [flatHead_setLayer_other K k hk, sub_self, abs_zero, ite_eq_right hk]
    exact le_of_eq (zero_mul _).symm

/-- **The rows of a chain under the weights `r ^ m` counted from the top.** For the couplings
    `chainCoupling c` of a chain of the layers `0, …, K`, counted from the top, and the numbers
    `r ^ e - r⁻¹ ^ e` of the weights `r ^ m` (`r ≥ 1`): every row is at most
    `2 (c (r - r⁻¹))`. -/
theorem chain_rows_le {c r : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ r) (K : ℕ) {k : ℕ}
    (hk : k ∈ Finset.range (K + 1)) :
    (∑ j ∈ Finset.range (K + 1), if j < k then
        chainCoupling c (K - k) (K - j) * (r ^ (k - j) - r⁻¹ ^ (k - j)) else 0) +
      (∑ j ∈ Finset.range (K + 1), if k < j then
        chainCoupling c (K - j) (K - k) * (r ^ (j - k) - r⁻¹ ^ (j - k)) else 0) ≤
      2 * (c * (r - r⁻¹)) := by
  have hgap : 0 ≤ r - r⁻¹ := by
    have h := geom_weight_gap_nonneg hr 1
    rw [pow_one, pow_one] at h
    exact h
  have hC : 0 ≤ c * (r - r⁻¹) := mul_nonneg hc hgap
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnn : ∀ (p : Prop) [Decidable p], 0 ≤ (if p then c * (r - r⁻¹) else 0) := by
    intro p _
    by_cases h : p
    · rw [ite_eq_left h]
      exact hC
    · exact le_of_eq (ite_eq_right h).symm
  have h1 : (∑ j ∈ Finset.range (K + 1), if j < k then
      chainCoupling c (K - k) (K - j) * (r ^ (k - j) - r⁻¹ ^ (k - j)) else 0) ≤
      c * (r - r⁻¹) := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_ite_eq_le _ (k - 1) hC)
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjk : j < k
    · rw [ite_eq_left hjk]
      by_cases hs : k = j + 1
      · have hcc : chainCoupling c (K - k) (K - j) = c :=
          ite_eq_left (by omega : K - k = K - j + 1 ∨ K - j = K - k + 1)
        have he : k - j = 1 := by omega
        exact le_of_eq (by
          rw [hcc, he, pow_one, pow_one, ite_eq_left (by omega : j = k - 1)])
      · have hcc : chainCoupling c (K - k) (K - j) = 0 :=
          ite_eq_right (by omega : ¬(K - k = K - j + 1 ∨ K - j = K - k + 1))
        rw [hcc, zero_mul]
        exact hnn _
    · rw [ite_eq_right hjk]
      exact hnn _
  have h2 : (∑ j ∈ Finset.range (K + 1), if k < j then
      chainCoupling c (K - j) (K - k) * (r ^ (j - k) - r⁻¹ ^ (j - k)) else 0) ≤
      c * (r - r⁻¹) := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_ite_eq_le _ (k + 1) hC)
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hkj : k < j
    · rw [ite_eq_left hkj]
      by_cases hs : j = k + 1
      · have hcc : chainCoupling c (K - j) (K - k) = c :=
          ite_eq_left (by omega : K - j = K - k + 1 ∨ K - k = K - j + 1)
        have he : j - k = 1 := by omega
        exact le_of_eq (by rw [hcc, he, pow_one, pow_one, ite_eq_left hs])
      · have hcc : chainCoupling c (K - j) (K - k) = 0 :=
          ite_eq_right (by omega : ¬(K - j = K - k + 1 ∨ K - k = K - j + 1))
        rw [hcc, zero_mul]
        exact hnn _
    · rw [ite_eq_right hkj]
      exact hnn _
  linarith

/-! ## Section 3. The points of minimum of a chain at two head potentials -/

/-- **THE POINT OF MINIMUM OF A FLAT CHAIN UNDER A CHANGE OF ITS HEAD POTENTIAL.** For a flat
    chain of the layers `0, …, K` with couplings of the cross constant `c ≥ 0` on the box, two
    head potentials `J`, `J'` with both chains continuous and jointly midpoint convex with the
    modulus `κ`, the difference `J' - J` Lipschitz on the box with the constant `Λ₀`, and
    `r ≥ 1` with `c (r - r⁻¹) < κ / 2`: there are points `x`, `y` of the box from which the
    chain with `J'` and the chain with `J` grow at least like `κ / 4` times the square of the
    distance, and on the `m`-th layer from the head (`m ≤ K`)
    `layerDist (K - m) x y ≤ Λ₀ / ((κ / 2 - c (r - r⁻¹)) r ^ m)`. -/
theorem flatChain_minimiser_displacement {a b c κ Λ₀ r : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (hΛ₀ : 0 ≤ Λ₀) (hr : 1 ≤ r)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (K : ℕ) {J J' : (Fin (D K) → ℝ) → ℝ}
    (hX : ∀ k < K, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2))
    (hQc : Continuous fun z ↦ J (flatHead D K z) + flatLayeredDensity D A B K t z)
    (hQ'c : Continuous fun z ↦ J' (flatHead D K z) + flatLayeredDensity D A B K t z)
    (hmc : MidConvexOn (flatDim D K) a b
      (fun z ↦ J (flatHead D K z) + flatLayeredDensity D A B K t z) κ)
    (hmc' : MidConvexOn (flatDim D K) a b
      (fun z ↦ J' (flatHead D K z) + flatLayeredDensity D A B K t z) κ)
    (hlip : ∀ y y' : Fin (D K) → ℝ, (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      |(J' y - J y) - (J' y' - J y')| ≤ Λ₀ * Real.sqrt (∑ i, (y i - y' i) ^ 2))
    (hδ : c * (r - r⁻¹) < κ / 2) :
    ∃ x y : Fin (flatDim D K) → ℝ, (∀ i, x i ∈ Set.Icc a b) ∧ (∀ i, y i ∈ Set.Icc a b) ∧
      (∀ z : Fin (flatDim D K) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
        J' (flatHead D K x) + flatLayeredDensity D A B K t x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤
          J' (flatHead D K z) + flatLayeredDensity D A B K t z) ∧
      (∀ z : Fin (flatDim D K) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
        J (flatHead D K y) + flatLayeredDensity D A B K t y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤
          J (flatHead D K z) + flatLayeredDensity D A B K t z) ∧
      ∀ m ≤ K, layerDist (flatLay D K) (K - m) x y ≤
        Λ₀ / ((κ / 2 - c * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨x, hx, hgx⟩ := exists_min_with_growth hab hQ'c hmc'
  obtain ⟨y, hy, hgy⟩ := exists_min_with_growth hab hQc hmc
  have hgx' : ∀ z : Fin (flatDim D K) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      J' (flatHead D K x) + flatLayeredDensity D A B K t x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤
        J' (flatHead D K z) + flatLayeredDensity D A B K t z := hgx
  have hgy' : ∀ z : Fin (flatDim D K) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      J (flatHead D K y) + flatLayeredDensity D A B K t y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤
        J (flatHead D K z) + flatLayeredDensity D A B K t z := hgy
  refine ⟨x, y, hx, hy, hgx', hgy', ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hlayK : ∀ i, flatLay D K i ≤ K := flatLay_le K
  -- the couplings and the forces, counted from the head
  have hF := layerCrossOn_revLay (flatLay D K) hlayK (chainCoupling_nonneg hc)
    (layerCrossOn_flatChain hc A B t K J hX)
  have hforce := layerForceOn_revLay (flatLay D K) hlayK
    (fun k ↦ (by
      by_cases h : k = K
      · rw [ite_eq_left h]
        exact hΛ₀
      · exact le_of_eq (ite_eq_right h).symm : (0 : ℝ) ≤ if k = K then Λ₀ else 0))
    (layerForceOn_comp_flatHead (G := fun y ↦ J' y - J y) K hlip)
  have hlt : ∀ i, revLay (flatLay D K) K i < K + 1 := fun i ↦ by
    change K - flatLay D K i < K + 1
    omega
  have hminx : ∀ z : Fin (flatDim D K) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      (J (flatHead D K x) + flatLayeredDensity D A B K t x) +
          (J' (flatHead D K x) - J (flatHead D K x)) + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤
        (J (flatHead D K z) + flatLayeredDensity D A B K t z) +
          (J' (flatHead D K z) - J (flatHead D K z)) := fun z hz ↦ by
    have h := hgx' z hz
    linarith
  have hmain := (layer_displacement_weighted (revLay (flatLay D K) K) hlt hF hforce
    (fun k j ↦ chainCoupling_nonneg hc (K - k) (K - j)) hx hy hminx hgy'
    (w := fun m ↦ r ^ m) (s := fun k j ↦ r ^ (k - j) - r⁻¹ ^ (k - j))
    (δ := c * (r - r⁻¹))
    (fun m ↦ pow_pos hr0 m) (fun m ↦ pow_le_pow_right₀ hr (Nat.le_succ m))
    (fun k j ↦ geom_weight_gap_nonneg hr (k - j))
    (fun k j hjk ↦ le_of_eq (geom_weight_sq_sub hr0 hjk))
    (fun k hk ↦ chain_rows_le hc hr K hk) hδ).2
  intro m hm
  have hmr : m ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have h1 := hmain m hmr
  rw [layerDist_revLay (flatLay D K) hlayK hm] at h1
  -- the forces: one member, at the head
  have hsum : ∑ j ∈ Finset.range (K + 1),
      (r ^ j * (if K - j = K then Λ₀ else 0)) ^ 2 ≤ Λ₀ ^ 2 := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_ite_eq_le _ 0 (sq_nonneg Λ₀))
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h0 : j = 0
    · exact le_of_eq (by
        rw [h0, ite_eq_left (Nat.sub_zero K), ite_eq_left rfl, pow_zero, one_mul])
    · have hne : ¬ K - j = K := by omega
      exact le_of_eq (by rw [ite_eq_right hne, ite_eq_right h0, mul_zero, zero_pow two_ne_zero])
  have hsq : Real.sqrt (∑ j ∈ Finset.range (K + 1),
      (r ^ j * (if K - j = K then Λ₀ else 0)) ^ 2) ≤ Λ₀ := by
    have h := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_sq hΛ₀] at h
    exact h
  have hden : 0 ≤ (κ / 2 - c * (r - r⁻¹)) * r ^ m :=
    mul_nonneg (sub_nonneg.mpr hδ.le) (pow_pos hr0 m).le
  exact h1.trans (div_le_div_of_nonneg_right hsq hden)

end

end Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
