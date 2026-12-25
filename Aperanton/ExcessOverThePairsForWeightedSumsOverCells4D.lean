/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D

/-!
# The excess of a third cumulant over its pairs for weighted sums over cells

Namespace `Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D`.

## What it binds

The excess from the bounds of the pairs and of the third cumulant in the units of the coupling
(`scaled_excess`, the module of the excess at the scale of the lattice) and finite sums
with nonnegative weights.

## What it holds

1. THE EXCESS WITH WEIGHTS (`weighted_excess`). The statement of `scaled_excess` for numbers
   that carry weights: with `ω ≥ 0` the product of the total weights of the two fields of the
   reflected pair and `W ≥ 0` the total weight of the third field, if
   `A B u ≤ lam² α² ω²`, `C C' v ≤ lam² α² ω²`, `0 ≤ Dd`, `Dd w ≤ 10 α W²`,
   `Fl ω W ≤ 2 P Kk`, `δ' v = κ ≥ 0` and `40 P² (κ u + lam² (u + v)) ≤ cf² u v w`, then
   `(δ' α² ω² + A B + C C') Dd ≤ Kk²`.
2. WEIGHTED SUMS (`wsum_le_wsum`, `wsum2_le`, `wsum2_ge`, `wsum2_const_mul`, `wsum3_ge`,
   `wsum3_const_mul`). For nonnegative weights, a bound of the numbers at the indices of
   nonzero weight passes to the weighted sum, the double sum and the triple sum, with the
   product of the total weights; a constant factor leaves the sums.
3. THE EXCESS OVER CELLS (`excess_of_cell_bounds`). For nonnegative weights `p₀`, `p₁` (the
   two fields of the pair at the reflected cells), `q₀`, `q₁` (the same fields at the cells),
   `e`, `e'` (the third field at the cells and at the reflected cells) with the totals `W₀`,
   `W₁`, `W₂`, numbers `Ac σ τ` of the pairs of cells of the first kind, `Dc σ τ` of the pairs
   of cells of the third field and `Kc σ τ ρ` of the triples: if at the cells of nonzero
   weight `0 ≤ Ac`, `ua Ac ≤ lam α` (first field with itself), `ub Ac ≤ lam α` (second field
   with itself), `|uc Ac| ≤ lam α` (the two mixed pairs), `0 ≤ Dc`, `w Dc ≤ 10 α` and
   `Fl ≤ 2 P Kc`, and the comparison of the distances of 1 holds at `u = ua ub`, `v = uc²`,
   then the sum of the pairs of the third field is nonnegative and

   `(δ' α² (W₀ W₁)² + S_A S_B + S_C S_C') S_D ≤ S_K²`,

   `S_A`, `S_B`, `S_C`, `S_C'`, `S_D` the weighted double sums of the pairs and `S_K` the
   weighted triple sum.

## The hypotheses

The bounds of 3 are asked only at cells of nonzero weight: for weights supported in three
tubes they are bounds over the tubes, with `ua`, `ub`, `uc`, `w` the fourth powers of the least
squared distances between the tubes and `P` the square of the largest product of the three
squared distances. The statements are of real numbers and finite sums; no field enters.

## The controls

With one cell of weight one in each sum, 3 is `scaled_excess` (`weighted_excess` at
`ω = W = 1`). The weights enter the two sides with the same degree: the left side holds
`(W₀ W₁)²` times the weight `W₂²` of the pair of the third field, the right side
`(W₀ W₁ W₂)²`.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): the three numbers of the conjunct at a rung are sums
over cells with the cell integrals of the symbols as weights (the module of the rung numbers
as sums over the cells), and 3 turns the laws of the cell pairs and of the cell triples, at the
scale of the lattice or at a level of a ladder, into the excess for the smeared fields.
-/

set_option autoImplicit false

namespace Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D

/-! ## Section 1. The excess with weights -/

/-- **THE EXCESS WITH WEIGHTS.** The excess from the bounds of the pairs and of the third
    cumulant, for numbers that carry the total weights `ω` (of the two fields of the pair) and
    `W` (of the third field). -/
theorem weighted_excess {A B C C' Dd Kk δ' κ lam α cf u v w P Fl ω W : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hP : 0 < P) (hα : 0 ≤ α) (hκ0 : 0 ≤ κ)
    (hω : 0 ≤ ω) (hW : 0 ≤ W) (hFl0 : 0 ≤ Fl) (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3)
    (hκ : δ' * v = κ)
    (hAB : A * B * u ≤ lam ^ 2 * α ^ 2 * ω ^ 2)
    (hCC : C * C' * v ≤ lam ^ 2 * α ^ 2 * ω ^ 2)
    (hD0 : 0 ≤ Dd) (hD : Dd * w ≤ 10 * α * W ^ 2) (hK : Fl * (ω * W) ≤ 2 * P * Kk)
    (hG : 40 * P ^ 2 * (κ * u + lam ^ 2 * (u + v)) ≤ cf ^ 2 * (u * v * w)) :
    (δ' * α ^ 2 * ω ^ 2 + A * B + C * C') * Dd ≤ Kk ^ 2 := by
  have hY0 : 0 ≤ κ * u + lam ^ 2 * (u + v) :=
    add_nonneg (mul_nonneg hκ0 hu.le) (mul_nonneg (sq_nonneg lam) (add_pos hu hv).le)
  have h1 : (δ' * α ^ 2 * ω ^ 2 + A * B + C * C') * (u * v) ≤
      α ^ 2 * ω ^ 2 * (κ * u + lam ^ 2 * (u + v)) := by
    have e1 := mul_le_mul_of_nonneg_right hAB hv.le
    have e2 := mul_le_mul_of_nonneg_right hCC hu.le
    have e3 : δ' * α ^ 2 * ω ^ 2 * (u * v) = α ^ 2 * ω ^ 2 * (κ * u) := by
      rw [← hκ]
      ring
    linarith [e1, e2, e3]
  have hDw0 : 0 ≤ Dd * w := mul_nonneg hD0 hw.le
  have hαY : 0 ≤ α ^ 2 * ω ^ 2 * (κ * u + lam ^ 2 * (u + v)) :=
    mul_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg ω)) hY0
  have h2 : (δ' * α ^ 2 * ω ^ 2 + A * B + C * C') * (u * v) * (Dd * w) ≤
      α ^ 2 * ω ^ 2 * (κ * u + lam ^ 2 * (u + v)) * (10 * α * W ^ 2) :=
    (mul_le_mul_of_nonneg_right h1 hDw0).trans (mul_le_mul_of_nonneg_left hD hαY)
  have huvw : 0 < u * v * w := mul_pos (mul_pos hu hv) hw
  have h4P : (0 : ℝ) < 4 * P ^ 2 := mul_pos (by norm_num) (pow_pos hP 2)
  have h3 : (δ' * α ^ 2 * ω ^ 2 + A * B + C * C') * Dd * (4 * P ^ 2) * (u * v * w) ≤
      cf ^ 2 * α ^ 3 * (ω * W) ^ 2 * (u * v * w) := by
    have hc : 0 ≤ α ^ 3 * (ω * W) ^ 2 := mul_nonneg (pow_nonneg hα 3) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left hG hc
    have h5 := mul_le_mul_of_nonneg_left h2 h4P.le
    linarith [h4, h5]
  have h6 : (δ' * α ^ 2 * ω ^ 2 + A * B + C * C') * Dd * (4 * P ^ 2) ≤
      cf ^ 2 * α ^ 3 * (ω * W) ^ 2 := le_of_mul_le_mul_right h3 huvw
  have hFW0 : 0 ≤ Fl * (ω * W) := mul_nonneg hFl0 (mul_nonneg hω hW)
  have h7 : (Fl * (ω * W)) ^ 2 ≤ (2 * P * Kk) ^ 2 := pow_le_pow_left₀ hFW0 hK 2
  have h8 : (δ' * α ^ 2 * ω ^ 2 + A * B + C * C') * Dd * (4 * P ^ 2) ≤
      Kk ^ 2 * (4 * P ^ 2) := by
    have e : (Fl * (ω * W)) ^ 2 = cf ^ 2 * α ^ 3 * (ω * W) ^ 2 := by
      rw [mul_pow, hFl]
    rw [← e] at h6
    linarith [h6, h7]
  exact le_of_mul_le_mul_right h8 h4P

/-! ## Section 2. Weighted sums -/

/-- A weighted sum is monotone in its numbers at the indices of nonzero weight. -/
theorem wsum_le_wsum {ι : Type*} (s : Finset ι) (p f g : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∀ i ∈ s, p i ≠ 0 → f i ≤ g i) :
    ∑ i ∈ s, p i * f i ≤ ∑ i ∈ s, p i * g i := by
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases h0 : p i = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i hi h0) (hp i hi)

/-- A weighted double sum of numbers bounded above at the indices of nonzero weight. -/
theorem wsum2_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (f : ι → ι → ℝ) {M : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hf : ∀ i ∈ s, ∀ j ∈ s, p i ≠ 0 → q j ≠ 0 → f i j ≤ M) :
    ∑ i ∈ s, p i * ∑ j ∈ s, q j * f i j ≤ (∑ i ∈ s, p i) * ((∑ j ∈ s, q j) * M) :=
  (wsum_le_wsum s p (fun i ↦ ∑ j ∈ s, q j * f i j) (fun _ ↦ (∑ j ∈ s, q j) * M) hp
    (fun i hi hpi ↦
      (wsum_le_wsum s q (f i) (fun _ ↦ M) hq (fun j hj hqj ↦ hf i hi j hj hpi hqj)).trans_eq
        (Finset.sum_mul _ _ _).symm)).trans_eq
    (Finset.sum_mul _ _ _).symm

/-- A weighted double sum of numbers bounded below at the indices of nonzero weight. -/
theorem wsum2_ge {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (f : ι → ι → ℝ) {m : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hf : ∀ i ∈ s, ∀ j ∈ s, p i ≠ 0 → q j ≠ 0 → m ≤ f i j) :
    (∑ i ∈ s, p i) * ((∑ j ∈ s, q j) * m) ≤ ∑ i ∈ s, p i * ∑ j ∈ s, q j * f i j :=
  (Finset.sum_mul _ _ _).trans_le
    (wsum_le_wsum s p (fun _ ↦ (∑ j ∈ s, q j) * m) (fun i ↦ ∑ j ∈ s, q j * f i j) hp
      (fun i hi hpi ↦ (Finset.sum_mul _ _ _).trans_le
        (wsum_le_wsum s q (fun _ ↦ m) (f i) hq (fun j hj hqj ↦ hf i hi j hj hpi hqj))))

/-- A constant factor leaves a weighted double sum. -/
theorem wsum2_const_mul {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (f : ι → ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, p i * ∑ j ∈ s, q j * (c * f i j) =
      c * ∑ i ∈ s, p i * ∑ j ∈ s, q j * f i j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : ∑ j ∈ s, q j * (c * f i j) = c * ∑ j ∈ s, q j * f i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  ring

/-- A weighted triple sum of numbers bounded below at the indices of nonzero weight. -/
theorem wsum3_ge {ι : Type*} (s : Finset ι) (e p₁ p₀ : ι → ℝ) (Kc : ι → ι → ι → ℝ) {c : ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) (hp₁ : ∀ i ∈ s, 0 ≤ p₁ i) (hp₀ : ∀ i ∈ s, 0 ≤ p₀ i)
    (hK : ∀ σ ∈ s, ∀ τ ∈ s, ∀ ρ ∈ s, p₀ σ ≠ 0 → p₁ τ ≠ 0 → e ρ ≠ 0 → c ≤ Kc σ τ ρ) :
    (∑ ρ ∈ s, e ρ) * ((∑ τ ∈ s, p₁ τ) * ((∑ σ ∈ s, p₀ σ) * c)) ≤
      ∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ :=
  (Finset.sum_mul _ _ _).trans_le
    (wsum_le_wsum s e (fun _ ↦ (∑ τ ∈ s, p₁ τ) * ((∑ σ ∈ s, p₀ σ) * c))
      (fun ρ ↦ ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ) he
      (fun ρ hρ heρ ↦ wsum2_ge s p₁ p₀ (fun τ σ ↦ Kc σ τ ρ) hp₁ hp₀
        (fun τ hτ σ hσ hpτ hpσ ↦ hK σ hσ τ hτ ρ hρ hpσ hpτ heρ)))

/-- A constant factor leaves a weighted triple sum. -/
theorem wsum3_const_mul {ι : Type*} (s : Finset ι) (e p₁ p₀ : ι → ℝ) (Kc : ι → ι → ι → ℝ)
    (c : ℝ) :
    ∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * (c * Kc σ τ ρ) =
      c * ∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [wsum2_const_mul s p₁ p₀ (fun τ σ ↦ Kc σ τ ρ) c]
  ring

/-! ## Section 3. The excess over cells -/

/-- **THE EXCESS OVER CELLS.** For nonnegative weights of the two fields of the pair at the
    reflected cells (`p₀`, `p₁`) and at the cells (`q₀`, `q₁`) and of the third field (`e`,
    `e'`), with the totals `W₀`, `W₁`, `W₂`: if at the cells of nonzero weight the numbers of
    the pairs and of the triples have the bounds of the laws, and the comparison of the
    distances holds, then the weighted sum of the pairs of the third field is nonnegative and
    the weighted sums satisfy the excess. -/
theorem excess_of_cell_bounds {ι : Type*} (s : Finset ι)
    (p₀ p₁ q₀ q₁ e e' : ι → ℝ) (Ac Dc : ι → ι → ℝ) (Kc : ι → ι → ι → ℝ)
    {δ' κ lam α cf ua ub uc w P Fl W₀ W₁ W₂ : ℝ}
    (hua : 0 < ua) (hub : 0 < ub) (huc : 0 < uc) (hw : 0 < w) (hP : 0 < P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hκ0 : 0 ≤ κ) (hFl0 : 0 ≤ Fl)
    (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3) (hκ : δ' * uc ^ 2 = κ)
    (hp₀ : ∀ i ∈ s, 0 ≤ p₀ i) (hp₁ : ∀ i ∈ s, 0 ≤ p₁ i) (hq₀ : ∀ i ∈ s, 0 ≤ q₀ i)
    (hq₁ : ∀ i ∈ s, 0 ≤ q₁ i) (he : ∀ i ∈ s, 0 ≤ e i) (he' : ∀ i ∈ s, 0 ≤ e' i)
    (sp₀ : ∑ i ∈ s, p₀ i = W₀) (sq₀ : ∑ i ∈ s, q₀ i = W₀)
    (sp₁ : ∑ i ∈ s, p₁ i = W₁) (sq₁ : ∑ i ∈ s, q₁ i = W₁)
    (se : ∑ i ∈ s, e i = W₂) (se' : ∑ i ∈ s, e' i = W₂)
    (hA : ∀ σ ∈ s, ∀ τ ∈ s, p₀ σ ≠ 0 → q₀ τ ≠ 0 → 0 ≤ Ac σ τ ∧ ua * Ac σ τ ≤ lam * α)
    (hB : ∀ σ ∈ s, ∀ τ ∈ s, p₁ σ ≠ 0 → q₁ τ ≠ 0 → 0 ≤ Ac σ τ ∧ ub * Ac σ τ ≤ lam * α)
    (hC : ∀ σ ∈ s, ∀ τ ∈ s, p₀ σ ≠ 0 → q₁ τ ≠ 0 → |uc * Ac σ τ| ≤ lam * α)
    (hC' : ∀ σ ∈ s, ∀ τ ∈ s, p₁ σ ≠ 0 → q₀ τ ≠ 0 → |uc * Ac σ τ| ≤ lam * α)
    (hD : ∀ σ ∈ s, ∀ τ ∈ s, e' σ ≠ 0 → e τ ≠ 0 → 0 ≤ Dc σ τ ∧ w * Dc σ τ ≤ 10 * α)
    (hK : ∀ σ ∈ s, ∀ τ ∈ s, ∀ ρ ∈ s, p₀ σ ≠ 0 → p₁ τ ≠ 0 → e ρ ≠ 0 →
      Fl ≤ 2 * P * Kc σ τ ρ)
    (hG : 40 * P ^ 2 * (κ * (ua * ub) + lam ^ 2 * (ua * ub + uc ^ 2)) ≤
      cf ^ 2 * (ua * ub * uc ^ 2 * w)) :
    0 ≤ ∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ * Dc σ τ ∧
      (δ' * α ^ 2 * (W₀ * W₁) ^ 2 +
            (∑ σ ∈ s, p₀ σ * ∑ τ ∈ s, q₀ τ * Ac σ τ) *
              (∑ σ ∈ s, p₁ σ * ∑ τ ∈ s, q₁ τ * Ac σ τ) +
            (∑ σ ∈ s, p₀ σ * ∑ τ ∈ s, q₁ τ * Ac σ τ) *
              (∑ σ ∈ s, p₁ σ * ∑ τ ∈ s, q₀ τ * Ac σ τ)) *
          (∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ * Dc σ τ) ≤
        (∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ) ^ 2 := by
  obtain ⟨SA, hSA⟩ : ∃ x : ℝ, x = ∑ σ ∈ s, p₀ σ * ∑ τ ∈ s, q₀ τ * Ac σ τ := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ x : ℝ, x = ∑ σ ∈ s, p₁ σ * ∑ τ ∈ s, q₁ τ * Ac σ τ := ⟨_, rfl⟩
  obtain ⟨SC, hSC⟩ : ∃ x : ℝ, x = ∑ σ ∈ s, p₀ σ * ∑ τ ∈ s, q₁ τ * Ac σ τ := ⟨_, rfl⟩
  obtain ⟨SC', hSC'⟩ : ∃ x : ℝ, x = ∑ σ ∈ s, p₁ σ * ∑ τ ∈ s, q₀ τ * Ac σ τ := ⟨_, rfl⟩
  obtain ⟨SD, hSD⟩ : ∃ x : ℝ, x = ∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ * Dc σ τ := ⟨_, rfl⟩
  obtain ⟨SK, hSK⟩ : ∃ x : ℝ,
      x = ∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ * Kc σ τ ρ := ⟨_, rfl⟩
  rw [← hSA, ← hSB, ← hSC, ← hSC', ← hSD, ← hSK]
  have hW₀ : 0 ≤ W₀ := by
    rw [← sp₀]
    exact Finset.sum_nonneg hp₀
  have hW₁ : 0 ≤ W₁ := by
    rw [← sp₁]
    exact Finset.sum_nonneg hp₁
  have hW₂ : 0 ≤ W₂ := by
    rw [← se]
    exact Finset.sum_nonneg he
  have hlα : 0 ≤ lam * α := mul_nonneg hlam hα
  -- the pair of the first field with itself
  have hA0 : 0 ≤ SA := by
    have h := wsum2_ge s p₀ q₀ Ac (m := 0) hp₀ hq₀
      (fun σ hσ τ hτ h1 h2 ↦ (hA σ hσ τ hτ h1 h2).1)
    rw [mul_zero, mul_zero] at h
    rw [hSA]
    exact h
  have hA1 : ua * SA ≤ W₀ * (W₀ * (lam * α)) := by
    have h := wsum2_le s p₀ q₀ (fun σ τ ↦ ua * Ac σ τ) hp₀ hq₀
      (fun σ hσ τ hτ h1 h2 ↦ (hA σ hσ τ hτ h1 h2).2)
    rw [wsum2_const_mul s p₀ q₀ Ac ua, sp₀, sq₀] at h
    rw [hSA]
    exact h
  -- the pair of the second field with itself
  have hB0 : 0 ≤ SB := by
    have h := wsum2_ge s p₁ q₁ Ac (m := 0) hp₁ hq₁
      (fun σ hσ τ hτ h1 h2 ↦ (hB σ hσ τ hτ h1 h2).1)
    rw [mul_zero, mul_zero] at h
    rw [hSB]
    exact h
  have hB1 : ub * SB ≤ W₁ * (W₁ * (lam * α)) := by
    have h := wsum2_le s p₁ q₁ (fun σ τ ↦ ub * Ac σ τ) hp₁ hq₁
      (fun σ hσ τ hτ h1 h2 ↦ (hB σ hσ τ hτ h1 h2).2)
    rw [wsum2_const_mul s p₁ q₁ Ac ub, sp₁, sq₁] at h
    rw [hSB]
    exact h
  -- the two mixed pairs
  have hC1 : uc * SC ≤ W₀ * (W₁ * (lam * α)) := by
    have h := wsum2_le s p₀ q₁ (fun σ τ ↦ uc * Ac σ τ) hp₀ hq₁
      (fun σ hσ τ hτ h1 h2 ↦ (abs_le.mp (hC σ hσ τ hτ h1 h2)).2)
    rw [wsum2_const_mul s p₀ q₁ Ac uc, sp₀, sq₁] at h
    rw [hSC]
    exact h
  have hC2 : -(W₀ * (W₁ * (lam * α))) ≤ uc * SC := by
    have h := wsum2_ge s p₀ q₁ (fun σ τ ↦ uc * Ac σ τ) (m := -(lam * α)) hp₀ hq₁
      (fun σ hσ τ hτ h1 h2 ↦ (abs_le.mp (hC σ hσ τ hτ h1 h2)).1)
    rw [wsum2_const_mul s p₀ q₁ Ac uc, sp₀, sq₁] at h
    rw [hSC]
    linarith [h]
  have hC1' : uc * SC' ≤ W₀ * (W₁ * (lam * α)) := by
    have h := wsum2_le s p₁ q₀ (fun σ τ ↦ uc * Ac σ τ) hp₁ hq₀
      (fun σ hσ τ hτ h1 h2 ↦ (abs_le.mp (hC' σ hσ τ hτ h1 h2)).2)
    rw [wsum2_const_mul s p₁ q₀ Ac uc, sp₁, sq₀] at h
    rw [hSC']
    linarith [h]
  have hC2' : -(W₀ * (W₁ * (lam * α))) ≤ uc * SC' := by
    have h := wsum2_ge s p₁ q₀ (fun σ τ ↦ uc * Ac σ τ) (m := -(lam * α)) hp₁ hq₀
      (fun σ hσ τ hτ h1 h2 ↦ (abs_le.mp (hC' σ hσ τ hτ h1 h2)).1)
    rw [wsum2_const_mul s p₁ q₀ Ac uc, sp₁, sq₀] at h
    rw [hSC']
    linarith [h]
  -- the pair of the third field
  have hD0 : 0 ≤ SD := by
    have h := wsum2_ge s e' e Dc (m := 0) he' he
      (fun σ hσ τ hτ h1 h2 ↦ (hD σ hσ τ hτ h1 h2).1)
    rw [mul_zero, mul_zero] at h
    rw [hSD]
    exact h
  have hD1 : w * SD ≤ W₂ * (W₂ * (10 * α)) := by
    have h := wsum2_le s e' e (fun σ τ ↦ w * Dc σ τ) he' he
      (fun σ hσ τ hτ h1 h2 ↦ (hD σ hσ τ hτ h1 h2).2)
    rw [wsum2_const_mul s e' e Dc w, se', se] at h
    rw [hSD]
    exact h
  -- the triples
  have hK1 : Fl * (W₀ * W₁ * W₂) ≤ 2 * P * SK := by
    have h := wsum3_ge s e p₁ p₀ (fun σ τ ρ ↦ 2 * P * Kc σ τ ρ) he hp₁ hp₀ hK
    rw [wsum3_const_mul s e p₁ p₀ Kc (2 * P), se, sp₁, sp₀] at h
    rw [hSK]
    linarith [h]
  -- the hypotheses of the excess with weights
  have hABm : SA * SB * (ua * ub) ≤ lam ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 := by
    have hB0' : 0 ≤ ub * SB := mul_nonneg hub.le hB0
    have hc : 0 ≤ W₀ * (W₀ * (lam * α)) := mul_nonneg hW₀ (mul_nonneg hW₀ hlα)
    have h := mul_le_mul hA1 hB1 hB0' hc
    have e1 : SA * SB * (ua * ub) = ua * SA * (ub * SB) := by ring
    have e2 : lam ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 =
        W₀ * (W₀ * (lam * α)) * (W₁ * (W₁ * (lam * α))) := by ring
    rw [e1, e2]
    exact h
  have hCCm : SC * SC' * uc ^ 2 ≤ lam ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 := by
    have hb : 0 ≤ W₀ * (W₁ * (lam * α)) := mul_nonneg hW₀ (mul_nonneg hW₁ hlα)
    have a1 : |uc * SC| ≤ W₀ * (W₁ * (lam * α)) := abs_le.mpr ⟨hC2, hC1⟩
    have a2 : |uc * SC'| ≤ W₀ * (W₁ * (lam * α)) := abs_le.mpr ⟨hC2', hC1'⟩
    have h : uc * SC * (uc * SC') ≤ W₀ * (W₁ * (lam * α)) * (W₀ * (W₁ * (lam * α))) :=
      calc uc * SC * (uc * SC') ≤ |uc * SC * (uc * SC')| := le_abs_self _
        _ = |uc * SC| * |uc * SC'| := abs_mul _ _
        _ ≤ W₀ * (W₁ * (lam * α)) * (W₀ * (W₁ * (lam * α))) :=
            mul_le_mul a1 a2 (abs_nonneg _) hb
    have e1 : SC * SC' * uc ^ 2 = uc * SC * (uc * SC') := by ring
    have e2 : lam ^ 2 * α ^ 2 * (W₀ * W₁) ^ 2 =
        W₀ * (W₁ * (lam * α)) * (W₀ * (W₁ * (lam * α))) := by ring
    rw [e1, e2]
    exact h
  have hDm : SD * w ≤ 10 * α * W₂ ^ 2 := by linarith [hD1]
  exact ⟨hD0, weighted_excess (mul_pos hua hub) (pow_pos huc 2) hw hP hα hκ0
    (mul_nonneg hW₀ hW₁) hW₂ hFl0 hFl hκ hABm hCCm hD0 hDm hK1 hG⟩

end Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D
