/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
import Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
/-!
# The displacement and the second difference of the growth points of a chain, with forces on
# every layer

Namespace
`Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`setLayer`, `hybrid`, `layerSq`, `layerDist`, `LayerCrossOn`, `LayerForceOn` (root 2085);
`layerNorm` (root 2088); `sum_eq_sum_layers`, `sum_Ico_eq_sum_range_ite`,
`layer_displacement_weighted`, the weights `r ^ m` (root 2091);
`second_difference_of_growth_points_weighted` (root 2159); `layerForceOn_secondDiff` and the
proof of `second_difference_of_chain_growth_points` (root 2162); `chainCoupling` (root 2098);
`chain_rows_le` (root 2102).

## What it proves

1. `maskLayers lay Q z`: a vector with the coordinates of the layers that fail `Q` put to
   zero; `sum_sq_maskLayers` (the sum of its squares, layer by layer);
   `layerSq_neg_tailHalf`; `sqrt_sum_sq_le_sum_nonneg`; `sum_mul_half_sum_ite`.
2. `layerForceOn_sum_of_local`: THE LAYER FORCES OF A SUM OF LOCAL TERMS. If each term `f ℓ`
   takes one value at two vectors that agree on the layers with `Q ℓ` and is Lipschitz on
   the box with the constant `c ℓ`, the sum has the layer forces `∑ ℓ, (c ℓ if Q ℓ k)`.
3. `pairSource_sum_of_local`: THE PAIR SOURCE OF TWO SUMS OF LOCAL TERMS. With the same
   locality and the combination `(fp ℓ (u + s + t) - fp ℓ (u + s)) + (fm ℓ (u + t) - fm ℓ u)`
   at most `(c₁ ℓ + c₂ ℓ |s|) |t|`: for three points `x0`, `xp`, `xm` and every cut `m`, the
   increments of the two sums from `xp`, `xm` to the points with the layers from `m` on moved
   to `x0 ± (xp - xm) / 2` are together at most `1 / 2 ∑_{k ≥ m} γ k layerNorm k D`,
   `γ k = ∑ ℓ, (c₁ ℓ + c₂ ℓ Hs if Q ℓ k)`, `D = xp + xm - 2 x0`.
4. `second_difference_of_chain_growth_points_of_sources`: the statement of root 2162 on three
   growth points of `E0`, `E0 + gp`, `E0 + gm` with ANY two changes `gp`, `gm` whose pair
   source at every cut is at most `1 / 2 ∑_{k ≥ m} γ k layerNorm k D`: the sources are
   `Λ k = C₃ (layerSq (k - 1) h 0 + layerSq k h 0 + layerSq (k + 1) h 0) + γ k`.
5. `chain_displacement_of_layer_forces`, `chain_second_difference_of_sources`: for the
   couplings of a chain of the layers `0, …, K` and the weights `r ^ m`, `r ≥ 1`,
   `c (r - r⁻¹) < κ / 2`: `layerDist m x y` and `layerNorm m D` are at most
   `sqrt (∑ (r ^ j Λ j) ^ 2) / ((κ / 2 - c (r - r⁻¹)) r ^ m)`.

## The fields it works towards

The hypothesis `hg` of `layer_displacement_weighted` (root 2091) and the hypothesis `hsrc` of
`second_difference_of_growth_points_weighted` (root 2159) for the classical chain of a ring
group at coarse fields that differ on the links of EVERY shell: the difference of two
classical chains is a sum over the coarse links of link actions (root 2176,
`classicalChain_sub_eq_linkActM`), and a link action reads the two blocks of its link, so
two layers of the chain. Statements 2 and 3 turn such a sum into a force and a pair source
on every layer; statements 4 and 5 are the forms of roots 2102 and 2162 that take them.
Roots 2102 and 2162 hold the case of a change that reads the head layer alone (coarse fields
that differ on the innermost shell, roots 2146 to 2235).

## The constant at the values its hypotheses force

No constant is added: the forces and the sources are the sums of the constants of the terms
that read the layer. For a source on the layers up to `ρ` and the weights `r ^ j`, the
weighted sum `sqrt (∑ (r ^ j Λ j) ^ 2)` is at most `r ^ ρ ∑ Λ j`: the price of a source at
the depth `ρ` in the bound that falls like `r ^ (-m)` from the layer `0`.

## Domain of the theorems

Every finite index type with a map to the numbers of its layers, every box, every finite
family of terms with the stated locality; statements 4 and 5 for layers below `n` (below
`K + 1`).
-/

set_option autoImplicit false

namespace Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D
open Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D

noncomputable section

/-! ## Section 1. A vector with the coordinates of some layers put to zero -/

section Mask

variable {ι : Type*}

/-- A vector with the coordinates of the layers that fail a property put to zero. -/
def maskLayers (lay : ι → ℕ) (Q : ℕ → Prop) [DecidablePred Q] (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ if Q (lay i) then z i else 0

theorem maskLayers_of (lay : ι → ℕ) (Q : ℕ → Prop) [DecidablePred Q] (z : ι → ℝ) {i : ι}
    (h : Q (lay i)) : maskLayers lay Q z i = z i := ite_eq_left h

theorem maskLayers_of_not (lay : ι → ℕ) (Q : ℕ → Prop) [DecidablePred Q] (z : ι → ℝ) {i : ι}
    (h : ¬ Q (lay i)) : maskLayers lay Q z i = 0 := ite_eq_right h

theorem abs_maskLayers_le (lay : ι → ℕ) (Q : ℕ → Prop) [DecidablePred Q] (z : ι → ℝ)
    (i : ι) : |maskLayers lay Q z i| ≤ |z i| := by
  by_cases h : Q (lay i)
  · rw [maskLayers_of lay Q z h]
  · rw [maskLayers_of_not lay Q z h, abs_zero]
    exact abs_nonneg _

/-- The root of the sum of the squares of numbers that are not negative is at most their
    sum. -/
theorem sqrt_sum_sq_le_sum_nonneg {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ k ∈ s, 0 ≤ x k) : Real.sqrt (∑ k ∈ s, x k ^ 2) ≤ ∑ k ∈ s, x k := by
  have hsq : ∑ k ∈ s, x k ^ 2 ≤ (∑ k ∈ s, x k) ^ 2 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have ha : 0 ≤ x a := hx a (Finset.mem_cons_self a t)
      have ht : ∀ k ∈ t, 0 ≤ x k := fun k hk ↦ hx k (Finset.mem_cons_of_mem hk)
      have hsum : 0 ≤ ∑ k ∈ t, x k := Finset.sum_nonneg ht
      have hih := ih ht
      nlinarith [mul_nonneg ha hsum]
  rw [Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg hx, hsq⟩

/-- A sum over a set of terms, each with half of a sum over the layers it reads, as half of a
    sum over the layers. -/
theorem sum_mul_half_sum_ite {α : Type*} (S : Finset α) (s : Finset ℕ) (Q : α → ℕ → Prop)
    [∀ ℓ, DecidablePred (Q ℓ)] (c : α → ℝ) (N : ℕ → ℝ) :
    ∑ ℓ ∈ S, c ℓ * (1 / 2 * ∑ k ∈ s, if Q ℓ k then N k else 0) =
      1 / 2 * ∑ k ∈ s, (∑ ℓ ∈ S, if Q ℓ k then c ℓ else 0) * N k := by
  calc ∑ ℓ ∈ S, c ℓ * (1 / 2 * ∑ k ∈ s, if Q ℓ k then N k else 0)
      = ∑ ℓ ∈ S, ∑ k ∈ s, 1 / 2 * ((if Q ℓ k then c ℓ else 0) * N k) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hQ : Q ℓ k
        · rw [ite_eq_left hQ, ite_eq_left hQ]
          ring
        · rw [ite_eq_right hQ, ite_eq_right hQ]
          ring
    _ = ∑ k ∈ s, ∑ ℓ ∈ S, 1 / 2 * ((if Q ℓ k then c ℓ else 0) * N k) := Finset.sum_comm
    _ = 1 / 2 * ∑ k ∈ s, (∑ ℓ ∈ S, if Q ℓ k then c ℓ else 0) * N k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]

end Mask

variable {ι : Type*} [Fintype ι]

/-- The sum of the squares of a mask, layer by layer. -/
theorem sum_sq_maskLayers (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n) (Q : ℕ → Prop)
    [DecidablePred Q] (z : ι → ℝ) :
    ∑ i, maskLayers lay Q z i ^ 2 =
      ∑ k ∈ Finset.range n, if Q k then layerSq lay k z 0 else 0 := by
  refine (sum_eq_sum_layers lay hlay fun i ↦ maskLayers lay Q z i ^ 2).trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hQ : Q k
  · rw [ite_eq_left hQ]
    unfold layerSq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : lay i = k
    · have hQi : Q (lay i) := by
        rw [hi]
        exact hQ
      rw [ite_eq_left hi, ite_eq_left hi, maskLayers_of lay Q z hQi, Pi.zero_apply, sub_zero]
    · rw [ite_eq_right hi, ite_eq_right hi]
  · rw [ite_eq_right hQ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : lay i = k
    · have hQi : ¬ Q (lay i) := by
        rw [hi]
        exact hQ
      rw [ite_eq_left hi, maskLayers_of_not lay Q z hQi]
      norm_num
    · exact ite_eq_right hi

/-- The square on a layer of the length of minus the tail of half of a vector. -/
theorem layerSq_neg_tailHalf (lay : ι → ℕ) (m k : ℕ) {T D : ι → ℝ}
    (hT : ∀ i, T i = if m ≤ lay i then D i / 2 else 0) :
    layerSq lay k (fun i ↦ -T i) 0 = if m ≤ k then (layerNorm lay k D / 2) ^ 2 else 0 := by
  have hsq : (layerNorm lay k D / 2) ^ 2 = layerSq lay k D 0 / 4 := by
    unfold layerNorm layerDist
    rw [div_pow, Real.sq_sqrt (layerSq_nonneg lay k D 0)]
    norm_num
  by_cases hk : m ≤ k
  · rw [ite_eq_left hk, hsq]
    unfold layerSq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : lay i = k
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp only [Pi.zero_apply, sub_zero]
      rw [hT i, ite_eq_left (hk.trans_eq hi.symm)]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi, zero_div]
  · rw [ite_eq_right hk]
    unfold layerSq
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : lay i = k
    · rw [ite_eq_left hi]
      simp only [Pi.zero_apply, sub_zero]
      rw [hT i, ite_eq_right (fun h : m ≤ lay i ↦ hk (h.trans_eq hi))]
      norm_num
    · exact ite_eq_right hi

/-! ## Section 2. The layer forces of a sum of terms that read a few layers -/

/-- **THE LAYER FORCES OF A SUM OF LOCAL TERMS.** Let each term `f ℓ` of a finite sum take one
    value at two vectors that agree on the layers with the property `Q ℓ`, and let it be
    Lipschitz on the box with the constant `c ℓ` in the Euclidean distance. Then the sum has
    on the box the layer forces `∑ ℓ, (c ℓ if Q ℓ k)`: a layer feels the terms that read it
    alone. -/
theorem layerForceOn_sum_of_local {α : Type*} (lay : ι → ℕ) {a b : ℝ} (S : Finset α)
    (f : α → (ι → ℝ) → ℝ) (Q : α → ℕ → Prop) [∀ ℓ, DecidablePred (Q ℓ)] (c : α → ℝ)
    (hloc : ∀ ℓ ∈ S, ∀ z z' : ι → ℝ, (∀ i, Q ℓ (lay i) → z i = z' i) → f ℓ z = f ℓ z')
    (hlip : ∀ ℓ ∈ S, ∀ z z' : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |f ℓ z' - f ℓ z| ≤ c ℓ * Real.sqrt (∑ i, (z' i - z i) ^ 2)) :
    LayerForceOn lay a b (fun z ↦ ∑ ℓ ∈ S, f ℓ z)
      (fun k ↦ ∑ ℓ ∈ S, if Q ℓ k then c ℓ else 0) := by
  intro k z v hz hv
  change |∑ ℓ ∈ S, f ℓ (setLayer lay k z v) - ∑ ℓ ∈ S, f ℓ z| ≤
    (∑ ℓ ∈ S, if Q ℓ k then c ℓ else 0) * layerDist lay k v z
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
  by_cases hQ : Q ℓ k
  · rw [ite_eq_left hQ]
    have h := hlip ℓ hℓ z (setLayer lay k z v) hz (setLayer_mem lay k hz hv)
    rw [sum_sq_setLayer_sub lay k z v] at h
    exact h
  · have e : f ℓ (setLayer lay k z v) = f ℓ z := hloc ℓ hℓ _ _ fun i hi ↦
      setLayer_apply_ne lay z v fun h : lay i = k ↦ hQ (h ▸ hi)
    rw [ite_eq_right hQ, zero_mul, e, sub_self, abs_zero]

/-! ## Section 3. The pair source of two sums of terms that read a few layers -/

/-- **THE PAIR SOURCE OF TWO SUMS OF LOCAL TERMS.** Let the terms `fp ℓ`, `fm ℓ` of two finite
    sums take one value at two vectors that agree on the layers with the property `Q ℓ`, and
    let the combination `(fp ℓ (u + s + t) - fp ℓ (u + s)) + (fm ℓ (u + t) - fm ℓ u)` be at most
    `(c₁ ℓ + c₂ ℓ |s|) |t|` in absolute value for vectors with `|u|, |u + s| ≤ R` and
    `|s|, |t| ≤ 2 R` in every coordinate. Then for three points `x0`, `xp`, `xm` with
    coordinates of size at most `R`, `h = (xp - xm) / 2`, `D = xp + xm - 2 x0`, and every cut
    `m ≤ n` of the layers: the increments of the two sums from `xp`, `xm` to the points with
    the layers from `m` on moved to `x0 ± h` are together at most
    `1 / 2 ∑_{k ≥ m} γ k layerNorm k D`, `γ k = ∑ ℓ, (c₁ ℓ + c₂ ℓ Hs if Q ℓ k)`, where `Hs`
    bounds the length of `xp - xm` on the layers of every term. -/
theorem pairSource_sum_of_local {α : Type*} (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n)
    {R Hs : ℝ} (hR : 0 ≤ R) (S : Finset α) (fp fm : α → (ι → ℝ) → ℝ)
    (Q : α → ℕ → Prop) [∀ ℓ, DecidablePred (Q ℓ)] (c₁ c₂ : α → ℝ)
    (hc₁ : ∀ ℓ ∈ S, 0 ≤ c₁ ℓ) (hc₂ : ∀ ℓ ∈ S, 0 ≤ c₂ ℓ)
    (hlocp : ∀ ℓ ∈ S, ∀ z z' : ι → ℝ, (∀ i, Q ℓ (lay i) → z i = z' i) → fp ℓ z = fp ℓ z')
    (hlocm : ∀ ℓ ∈ S, ∀ z z' : ι → ℝ, (∀ i, Q ℓ (lay i) → z i = z' i) → fm ℓ z = fm ℓ z')
    (hcomb : ∀ ℓ ∈ S, ∀ u s t : ι → ℝ, (∀ i, |u i| ≤ R) → (∀ i, |u i + s i| ≤ R) →
      (∀ i, |s i| ≤ 2 * R) → (∀ i, |t i| ≤ 2 * R) →
      |(fp ℓ (fun i ↦ u i + s i + t i) - fp ℓ (fun i ↦ u i + s i)) +
          (fm ℓ (fun i ↦ u i + t i) - fm ℓ u)| ≤
        (c₁ ℓ + c₂ ℓ * Real.sqrt (∑ i, s i ^ 2)) * Real.sqrt (∑ i, t i ^ 2))
    {x0 xp xm : ι → ℝ} (hx0 : ∀ i, |x0 i| ≤ R) (hxp : ∀ i, |xp i| ≤ R)
    (hxm : ∀ i, |xm i| ≤ R)
    (hHs : ∀ ℓ ∈ S,
      Real.sqrt (∑ i, maskLayers lay (Q ℓ) (fun i ↦ xp i - xm i) i ^ 2) ≤ Hs)
    {m : ℕ} :
    (∑ ℓ ∈ S, fp ℓ (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) -
          ∑ ℓ ∈ S, fp ℓ xp) +
        (∑ ℓ ∈ S, fm ℓ (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) -
          ∑ ℓ ∈ S, fm ℓ xm) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        (∑ ℓ ∈ S, if Q ℓ k then c₁ ℓ + c₂ ℓ * Hs else 0) *
          layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) := by
  -- the tail of half of the second difference
  obtain ⟨T, hT⟩ : ∃ T : ι → ℝ, T = fun i ↦
      if m ≤ lay i then (xp i + xm i - 2 * x0 i) / 2 else 0 := ⟨_, rfl⟩
  have hTi : ∀ i, T i = if m ≤ lay i then (xp i + xm i - 2 * x0 i) / 2 else 0 := fun i ↦ by
    rw [hT]
  have hTabs : ∀ i, |T i| ≤ 2 * R := fun i ↦ by
    rw [hTi i]
    by_cases h : m ≤ lay i
    · rw [ite_eq_left h]
      have a0 := abs_le.mp (hx0 i)
      have a1 := abs_le.mp (hxp i)
      have a2 := abs_le.mp (hxm i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right h, abs_zero]
      linarith
  have ep : hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp =
      fun i ↦ xp i - T i := by
    funext i
    by_cases hi : m ≤ lay i
    · rw [hybrid_apply_mem lay _ _ (Finset.mem_Ico.mpr ⟨hi, hlay i⟩), hTi i, ite_eq_left hi]
      ring
    · rw [hybrid_apply_not_mem lay _ _ (fun h ↦ hi (Finset.mem_Ico.mp h).1), hTi i,
        ite_eq_right hi, sub_zero]
  have em : hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm =
      fun i ↦ xm i - T i := by
    funext i
    by_cases hi : m ≤ lay i
    · rw [hybrid_apply_mem lay _ _ (Finset.mem_Ico.mpr ⟨hi, hlay i⟩), hTi i, ite_eq_left hi]
      ring
    · rw [hybrid_apply_not_mem lay _ _ (fun h ↦ hi (Finset.mem_Ico.mp h).1), hTi i,
        ite_eq_right hi, sub_zero]
  -- one term
  have hterm : ∀ ℓ ∈ S,
      (fp ℓ (fun i ↦ xp i - T i) - fp ℓ xp) + (fm ℓ (fun i ↦ xm i - T i) - fm ℓ xm) ≤
        (c₁ ℓ + c₂ ℓ * Hs) * (1 / 2 * ∑ k ∈ Finset.Ico m n,
          if Q ℓ k then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) else 0) := by
    intro ℓ hℓ
    obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, u = maskLayers lay (Q ℓ) xm := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, s = maskLayers lay (Q ℓ) (fun i ↦ xp i - xm i) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ι → ℝ, t = maskLayers lay (Q ℓ) (fun i ↦ -T i) := ⟨_, rfl⟩
    have e1 : fp ℓ (fun i ↦ xp i - T i) = fp ℓ (fun i ↦ u i + s i + t i) :=
      hlocp ℓ hℓ _ _ fun i hi ↦ by
        rw [hu, hs, ht, maskLayers_of lay (Q ℓ) _ hi, maskLayers_of lay (Q ℓ) _ hi,
          maskLayers_of lay (Q ℓ) _ hi]
        ring
    have e2 : fp ℓ xp = fp ℓ (fun i ↦ u i + s i) :=
      hlocp ℓ hℓ _ _ fun i hi ↦ by
        rw [hu, hs, maskLayers_of lay (Q ℓ) _ hi, maskLayers_of lay (Q ℓ) _ hi]
        ring
    have e3 : fm ℓ (fun i ↦ xm i - T i) = fm ℓ (fun i ↦ u i + t i) :=
      hlocm ℓ hℓ _ _ fun i hi ↦ by
        rw [hu, ht, maskLayers_of lay (Q ℓ) _ hi, maskLayers_of lay (Q ℓ) _ hi]
        ring
    have e4 : fm ℓ xm = fm ℓ u :=
      hlocm ℓ hℓ _ _ fun i hi ↦ by
        rw [hu, maskLayers_of lay (Q ℓ) _ hi]
    have hu_b : ∀ i, |u i| ≤ R := fun i ↦ by
      rw [hu]
      exact (abs_maskLayers_le lay (Q ℓ) xm i).trans (hxm i)
    have hus_b : ∀ i, |u i + s i| ≤ R := fun i ↦ by
      rw [hu, hs]
      by_cases hi : Q ℓ (lay i)
      · rw [maskLayers_of lay (Q ℓ) _ hi, maskLayers_of lay (Q ℓ) _ hi]
        have e : xm i + (xp i - xm i) = xp i := by ring
        rw [e]
        exact hxp i
      · rw [maskLayers_of_not lay (Q ℓ) _ hi, maskLayers_of_not lay (Q ℓ) _ hi, add_zero,
          abs_zero]
        exact hR
    have hs_b : ∀ i, |s i| ≤ 2 * R := fun i ↦ by
      rw [hs]
      refine (abs_maskLayers_le lay (Q ℓ) _ i).trans ?_
      have a1 := abs_le.mp (hxp i)
      have a2 := abs_le.mp (hxm i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_b : ∀ i, |t i| ≤ 2 * R := fun i ↦ by
      rw [ht]
      refine (abs_maskLayers_le lay (Q ℓ) _ i).trans ?_
      rw [abs_neg]
      exact hTabs i
    have hc := hcomb ℓ hℓ u s t hu_b hus_b hs_b ht_b
    have hsq_s : Real.sqrt (∑ i, s i ^ 2) ≤ Hs := by
      rw [hs]
      exact hHs ℓ hℓ
    have hsumt : ∑ i, t i ^ 2 = ∑ k ∈ Finset.Ico m n,
        (if Q ℓ k then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) / 2 else 0) ^ 2 := by
      rw [ht, sum_sq_maskLayers lay hlay, sum_Ico_eq_sum_range_ite]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [layerSq_neg_tailHalf lay m k hTi]
      by_cases hQ : Q ℓ k
      · rw [ite_eq_left hQ, ite_eq_left hQ]
      · rw [ite_eq_right hQ, ite_eq_right hQ]
        by_cases hk : m ≤ k
        · rw [ite_eq_left hk]
          norm_num
        · rw [ite_eq_right hk]
    have hsq_t : Real.sqrt (∑ i, t i ^ 2) ≤ 1 / 2 * ∑ k ∈ Finset.Ico m n,
        if Q ℓ k then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) else 0 := by
      rw [hsumt]
      refine (sqrt_sum_sq_le_sum_nonneg _ _ fun k _ ↦ ?_).trans (le_of_eq ?_)
      · by_cases hQ : Q ℓ k
        · rw [ite_eq_left hQ]
          exact div_nonneg (layerNorm_nonneg lay k _) (by norm_num)
        · exact le_of_eq (ite_eq_right hQ).symm
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hQ : Q ℓ k
        · rw [ite_eq_left hQ, ite_eq_left hQ]
          ring
        · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero]
    have hpos : 0 ≤ c₁ ℓ + c₂ ℓ * Real.sqrt (∑ i, s i ^ 2) :=
      add_nonneg (hc₁ ℓ hℓ) (mul_nonneg (hc₂ ℓ hℓ) (Real.sqrt_nonneg _))
    have hle1 : c₁ ℓ + c₂ ℓ * Real.sqrt (∑ i, s i ^ 2) ≤ c₁ ℓ + c₂ ℓ * Hs := by
      have h := mul_le_mul_of_nonneg_left hsq_s (hc₂ ℓ hℓ)
      linarith
    rw [e1, e2, e3, e4]
    exact (le_abs_self _).trans (hc.trans
      (mul_le_mul hle1 hsq_t (Real.sqrt_nonneg _) (hpos.trans hle1)))
  -- the sum over the terms
  rw [ep, em, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  exact sum_mul_half_sum_ite S (Finset.Ico m n) Q (fun ℓ ↦ c₁ ℓ + c₂ ℓ * Hs)
    (fun k ↦ layerNorm lay k fun i ↦ xp i + xm i - 2 * x0 i)

/-! ## Section 4. Three growth points of an energy with a source on every layer -/

/-- **THE SECOND DIFFERENCE OF THREE GROWTH POINTS OF A CHAIN WITH A SOURCE ON EVERY LAYER.** Let
    `E0` on a box have couplings `ℓ ≥ 0` of its layers below `n` that vanish between two
    layers that are neither equal nor neighbours, with the mixed third difference bounded by
    `C₃ (∑ h i ^ 2) sqrt (∑ e i ^ 2)`, and let `gp`, `gm` be any two functions. Let `x0`, `xp`,
    `xm` be points of the box shrunk by `ρ`, with `|(xp - xm) / 2| ≤ ρ` in every coordinate,
    from which `E0`, `E0 + gp`, `E0 + gm` grow at least like `κ / 4` times the square of the
    distance, and at every cut `m` let the two increments of `gp` and `gm` from `xp`, `xm` to
    the points with the layers from `m` on moved to `x0 ± (xp - xm) / 2` be together at most
    `1 / 2 ∑_{k ≥ m} γ k layerNorm k D`, `D = xp + xm - 2 x0`. Then, with `h = (xp - xm) / 2`
    and `Λ k = C₃ (layerSq (k - 1) h 0 + layerSq k h 0 + layerSq (k + 1) h 0) + γ k`:
    `(κ / 2 - δ) ^ 2 ∑ (w k layerNorm k D) ^ 2 ≤ ∑ (w k Λ k) ^ 2` and
    `layerNorm k D ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ / 2 - δ) w k)`, for weights and rows as in
    root 2091. -/
theorem second_difference_of_chain_growth_points_of_sources (lay : ι → ℕ) {n : ℕ}
    (hlay : ∀ i, lay i < n)
    {E0 gp gm : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {C₃ κ a b ρ : ℝ} {γ : ℕ → ℝ} {x0 xp xm : ι → ℝ}
    (hchain : LayerCrossOn lay a b E0 ℓ) (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hfar : ∀ k j, k < n → j < n → ¬(j + 1 = k ∨ j = k ∨ j = k + 1) → ℓ k j = 0)
    (hC₃ : 0 ≤ C₃) (hρ : 0 ≤ ρ)
    (hT3 : ∀ u h e : ι → ℝ, (∀ i, u i ∈ Set.Icc a b) → (∀ i, u i + h i ∈ Set.Icc a b) →
      (∀ i, u i - h i ∈ Set.Icc a b) → (∀ i, u i + e i ∈ Set.Icc a b) →
      (∀ i, u i + e i + h i ∈ Set.Icc a b) → (∀ i, u i + e i - h i ∈ Set.Icc a b) →
      |(E0 (fun i ↦ u i + e i + h i) + E0 (fun i ↦ u i + e i - h i) -
          2 * E0 (fun i ↦ u i + e i)) -
        (E0 (fun i ↦ u i + h i) + E0 (fun i ↦ u i - h i) - 2 * E0 u)| ≤
        C₃ * (∑ i, h i ^ 2) * Real.sqrt (∑ i, e i ^ 2))
    (hx0 : ∀ i, x0 i ∈ Set.Icc (a + ρ) (b - ρ)) (hxp : ∀ i, xp i ∈ Set.Icc (a + ρ) (b - ρ))
    (hxm : ∀ i, xm i ∈ Set.Icc (a + ρ) (b - ρ))
    (hh : ∀ i, |(xp i - xm i) / 2| ≤ ρ)
    (hmin0 : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 x0 + κ / 4 * ∑ i, (z i - x0 i) ^ 2 ≤ E0 z)
    (hminp : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 xp + gp xp + κ / 4 * ∑ i, (z i - xp i) ^ 2 ≤ E0 z + gp z)
    (hminm : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 xm + gm xm + κ / 4 * ∑ i, (z i - xm i) ^ 2 ≤ E0 z + gm z)
    (hG : ∀ m ∈ Finset.range n,
      (gp (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) - gp xp) +
        (gm (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) - gm xm) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        γ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i))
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
            γ k)) ^ 2 ∧
      ∀ k ∈ Finset.range n, layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        Real.sqrt (∑ j ∈ Finset.range n, (w j *
          (C₃ * (layerSq lay (j - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay j (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay (j + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
            γ j)) ^ 2) / ((κ / 2 - δ) * w k) := by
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
  have hG := hG m hm
  -- the sum of the two parts
  have hsplit : 1 / 2 * ∑ k ∈ Finset.Ico m n,
        (C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
          γ k) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) =
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        C₃ * (layerSq lay (k - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 +
            layerSq lay (k + 1) (fun i ↦ (xp i - xm i) / 2) 0) *
          layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) +
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        (γ k) * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) := by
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

/-! ## Section 5. A chain under the weights `r ^ m` -/

/-- **THE DISPLACEMENT OF THE GROWTH POINT OF A CHAIN UNDER A CHANGE WITH FORCES ON EVERY
    LAYER.** For layers numbered `0, …, K`, an energy `F₀` with the couplings of a chain (`c`
    between two neighbouring layers, zero between the others), a change `g` with the layer
    forces `Λ`, growth points `x` of `F₀ + g` and `y` of `F₀` in the box, and `r ≥ 1` with
    `c (r - r⁻¹) < κ / 2`: on every layer `m ≤ K`
    `layerDist m x y ≤ sqrt (∑ (r ^ j Λ j) ^ 2) / ((κ / 2 - c (r - r⁻¹)) r ^ m)`. -/
theorem chain_displacement_of_layer_forces (lay : ι → ℕ) {K : ℕ} (hlay : ∀ i, lay i < K + 1)
    {F₀ g : (ι → ℝ) → ℝ} {Λ : ℕ → ℝ} {c κ a b r : ℝ} {x y : ι → ℝ} (hc : 0 ≤ c) (hr : 1 ≤ r)
    (hF : LayerCrossOn lay a b F₀ (fun k j ↦ chainCoupling c (K - k) (K - j)))
    (hg : LayerForceOn lay a b g Λ)
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hminx : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ x + g x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ F₀ z + g z)
    (hminy : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ F₀ z)
    (hδ : c * (r - r⁻¹) < κ / 2) :
    ∀ m ∈ Finset.range (K + 1), layerDist lay m x y ≤
      Real.sqrt (∑ j ∈ Finset.range (K + 1), (r ^ j * Λ j) ^ 2) /
        ((κ / 2 - c * (r - r⁻¹)) * r ^ m) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  exact (layer_displacement_weighted lay hlay hF hg
    (fun k j ↦ chainCoupling_nonneg hc (K - k) (K - j)) hx hy hminx hminy
    (w := fun m ↦ r ^ m) (s := fun k j ↦ r ^ (k - j) - r⁻¹ ^ (k - j))
    (δ := c * (r - r⁻¹))
    (fun m ↦ pow_pos hr0 m) (fun m ↦ pow_le_pow_right₀ hr (Nat.le_succ m))
    (fun k j ↦ geom_weight_gap_nonneg hr (k - j))
    (fun k j hjk ↦ le_of_eq (geom_weight_sq_sub hr0 hjk))
    (fun k hk ↦ chain_rows_le hc hr K hk) hδ).2

/-- **THE SECOND DIFFERENCE OF THREE GROWTH POINTS OF A CHAIN WITH A SOURCE ON EVERY LAYER, UNDER
    THE WEIGHTS `r ^ m`.** Under the hypotheses of
    `second_difference_of_chain_growth_points_of_sources` for layers numbered `0, …, K` and the
    couplings of a chain, with `r ≥ 1` and `c (r - r⁻¹) < κ / 2`: on every layer `m ≤ K`
    `layerNorm m D ≤ sqrt (∑ (r ^ j Λ j) ^ 2) / ((κ / 2 - c (r - r⁻¹)) r ^ m)`,
    `Λ j = C₃ (layerSq (j - 1) h 0 + layerSq j h 0 + layerSq (j + 1) h 0) + γ j`. -/
theorem chain_second_difference_of_sources (lay : ι → ℕ) {K : ℕ}
    (hlay : ∀ i, lay i < K + 1)
    {E0 gp gm : (ι → ℝ) → ℝ} {C₃ c κ a b ρ r : ℝ} {γ : ℕ → ℝ} {x0 xp xm : ι → ℝ}
    (hc : 0 ≤ c) (hr : 1 ≤ r)
    (hchain : LayerCrossOn lay a b E0 (fun k j ↦ chainCoupling c (K - k) (K - j)))
    (hC₃ : 0 ≤ C₃) (hρ : 0 ≤ ρ)
    (hT3 : ∀ u h e : ι → ℝ, (∀ i, u i ∈ Set.Icc a b) → (∀ i, u i + h i ∈ Set.Icc a b) →
      (∀ i, u i - h i ∈ Set.Icc a b) → (∀ i, u i + e i ∈ Set.Icc a b) →
      (∀ i, u i + e i + h i ∈ Set.Icc a b) → (∀ i, u i + e i - h i ∈ Set.Icc a b) →
      |(E0 (fun i ↦ u i + e i + h i) + E0 (fun i ↦ u i + e i - h i) -
          2 * E0 (fun i ↦ u i + e i)) -
        (E0 (fun i ↦ u i + h i) + E0 (fun i ↦ u i - h i) - 2 * E0 u)| ≤
        C₃ * (∑ i, h i ^ 2) * Real.sqrt (∑ i, e i ^ 2))
    (hx0 : ∀ i, x0 i ∈ Set.Icc (a + ρ) (b - ρ)) (hxp : ∀ i, xp i ∈ Set.Icc (a + ρ) (b - ρ))
    (hxm : ∀ i, xm i ∈ Set.Icc (a + ρ) (b - ρ))
    (hh : ∀ i, |(xp i - xm i) / 2| ≤ ρ)
    (hmin0 : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 x0 + κ / 4 * ∑ i, (z i - x0 i) ^ 2 ≤ E0 z)
    (hminp : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 xp + gp xp + κ / 4 * ∑ i, (z i - xp i) ^ 2 ≤ E0 z + gp z)
    (hminm : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 xm + gm xm + κ / 4 * ∑ i, (z i - xm i) ^ 2 ≤ E0 z + gm z)
    (hG : ∀ m ∈ Finset.range (K + 1),
      (gp (hybrid lay (Finset.Ico m (K + 1)) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) - gp xp) +
        (gm (hybrid lay (Finset.Ico m (K + 1)) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) -
          gm xm) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m (K + 1),
        γ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i))
    (hδ : c * (r - r⁻¹) < κ / 2) :
    ∀ m ∈ Finset.range (K + 1), layerNorm lay m (fun i ↦ xp i + xm i - 2 * x0 i) ≤
      Real.sqrt (∑ j ∈ Finset.range (K + 1), (r ^ j *
          (C₃ * (layerSq lay (j - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay j (fun i ↦ (xp i - xm i) / 2) 0 +
              layerSq lay (j + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
            γ j)) ^ 2) / ((κ / 2 - c * (r - r⁻¹)) * r ^ m) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hfar : ∀ k j, k < K + 1 → j < K + 1 → ¬(j + 1 = k ∨ j = k ∨ j = k + 1) →
      chainCoupling c (K - k) (K - j) = 0 := by
    intro k j hk hj hne
    unfold chainCoupling
    exact ite_eq_right (by omega)
  exact (second_difference_of_chain_growth_points_of_sources lay hlay hchain
    (fun k j ↦ chainCoupling_nonneg hc (K - k) (K - j)) hfar hC₃ hρ hT3 hx0 hxp hxm hh hmin0
    hminp hminm hG
    (w := fun j ↦ r ^ j) (s := fun k j ↦ r ^ (k - j) - r⁻¹ ^ (k - j))
    (δ := c * (r - r⁻¹))
    (fun j ↦ pow_pos hr0 j) (fun j ↦ pow_le_pow_right₀ hr (Nat.le_succ j))
    (fun k j ↦ geom_weight_gap_nonneg hr (k - j))
    (fun k j hjk ↦ le_of_eq (geom_weight_sq_sub hr0 hjk))
    (fun k hk ↦ chain_rows_le hc hr K hk) hδ).2

end

end Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D
