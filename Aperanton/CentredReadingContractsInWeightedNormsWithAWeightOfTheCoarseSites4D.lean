/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChainFromTheTopCurrentAndTheNormsOfThePotentials4D

/-!
# The centred reading contracts in weighted norms, with a weight of the coarse sites

Namespace `Aperanton.WeightedContractionOfTheCentredReading4D`.

Root 1545 holds that the centred reading at the identity is a contraction on real fields, with
the squared norm at most `17/36`, through its adjoint: on the 64 links of the block of a coarse
site `y` the adjoint of a coarse field `Y` has the sum of squares at most
`Σ_μ (43/144 Y(y, μ)² + 25/144 Y(y - e_μ, μ)²)`. That bound is one block at a time, so it holds
with a weight of the coarse sites, and the duality carries it to the centred reading.

## The statements

1. `sum_block_centredAdjR_sq_le`: the bound of the adjoint on the links of one block.
2. `sum_weight_centredReadR_sq_le`: for a weight `ω` of the coarse sites with positive values
   and `ω (y - e_μ) ≤ Λ ω y` at every site and direction, and every real fine field `x`,

       Σ_y ω y Σ_μ (centredReadR x y μ)²
         ≤ (43/144 + (25/144) Λ) Σ_y ω y Σ_{links of the block of y} x².

## From which hypotheses

A lattice and the lattice with doubled sides, in the block coordinates of root 1545
(`blockSiteEquiv`); real fine fields; a weight with positive values and the bound of its steps
back along every direction.

## The constants at the values the hypotheses force

At `Λ = 1` the constant is `43/144 + 25/144 = 17/36`, the constant of root 1545. For
`ω y = exp (γ 2^(-k) δ y)` at the level `k`, with `δ` changing by at most one along a link:
`Λ = exp (γ 2^(-k))` and the constant is at most `17/36 + (25/144) (exp (γ 2^(-k)) - 1)`, below
`1/2` for `γ ≤ 1/7` at every level.

## The controls

At a constant weight the statement is `sum_centredReadR_sq_le` of root 1545. For the field
`x = 0` both sides are zero.

## The row

Root 1545 holds the quadratic form of a cell (`cell_quadratic`), the adjoint of the centred
reading in a block (`centredAdjR_block`), the duality (`centred_duality`) and the contraction
with no weight. Root 2653 holds the bound of a sum of products with a signed coefficient
(`sq_sum_mul_mul_le`). Here the adjoint is bounded one block at a time and the duality is used
with the weight on the two sides.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): the weighted curls of the potentials of the levels between the coarsest and the
finest are bounded through the induction of root 2477, whose step is the contraction of the
stapled average modulo gradients; this module gives that contraction in weighted norms with a
constant below one at every level. It is read by the step of the expansion and of the stiffness
of the class of a level, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371),
the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_block_centredAdjR_sq_le`; `sum_weight_centredReadR_sq_le`.
-/

set_option autoImplicit false

namespace Aperanton.WeightedContractionOfTheCentredReading4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D

noncomputable section

open scoped BigOperators

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE ADJOINT OF THE CENTRED READING ON THE LINKS OF ONE BLOCK:** the sum of its squares
    over the 64 links of the block of `y` is at most
    `Σ_μ (43/144 Y(y, μ)² + 25/144 Y(y - e_μ, μ)²)`. -/
theorem sum_block_centredAdjR_sq_le (Y : Torus4D N → Fin 4 → ℝ) (y : Torus4D N) :
    ∑ p : Cube 4 × Fin 4, centredAdjR Y (blockSiteEquiv (y, p.1), p.2) ^ 2 ≤
      ∑ μ : Fin 4, (43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2) := by
  have hre : ∑ p : Cube 4 × Fin 4, centredAdjR Y (blockSiteEquiv (y, p.1), p.2) ^ 2 =
      ∑ p : Cube 4 × Fin 4, (Y y p.2 / 8 + ∑ μ : Fin 4, rowCoef μ p.1 p.2
        * (Y y μ - Y ((stepEquiv μ).symm y) μ)) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [centredAdjR_block]
  rw [hre]
  have hq := cell_quadratic (Y y) (fun μ ↦ Y y μ - Y ((stepEquiv μ).symm y) μ)
  have hκ : 0 ≤ 25 / 1152 * (∑ μ : Fin 4, (Y y μ - Y ((stepEquiv μ).symm y) μ)) ^ 2 := by
    positivity
  have hμ : ∀ μ : Fin 4, 1 / 4 * Y y μ ^ 2
        - 1 / 8 * (Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ))
        + 17 / 144 * (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2
      ≤ 43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2 := by
    intro μ
    nlinarith [sq_nonneg (Y y μ + Y ((stepEquiv μ).symm y) μ)]
  have hs : ∑ μ : Fin 4, (1 / 4 * Y y μ ^ 2
        - 1 / 8 * (Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ))
        + 17 / 144 * (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2)
      ≤ ∑ μ : Fin 4, (43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2) :=
    Finset.sum_le_sum fun μ _ ↦ hμ μ
  have hL : ∑ μ : Fin 4, (1 / 4 * Y y μ ^ 2
        - 1 / 8 * (Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ))
        + 17 / 144 * (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2)
      = 1 / 4 * ∑ ν : Fin 4, Y y ν ^ 2
        - 1 / 8 * ∑ μ : Fin 4, Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ)
        + 17 / 144 * ∑ μ : Fin 4, (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  rw [hq]
  linarith

/-- **THE CENTRED READING CONTRACTS IN WEIGHTED NORMS.** For a weight `ω` of the coarse sites
    with positive values and `ω (y - e_μ) ≤ Λ ω y` at every site and direction:

      `Σ_y ω y Σ_μ (centredReadR x y μ)² ≤ (43/144 + (25/144) Λ) Σ_y ω y Σ_{block of y} x²`. -/
theorem sum_weight_centredReadR_sq_le (ω : Torus4D N → ℝ) (hω : ∀ y, 0 < ω y) {Λ : ℝ}
    (hΛ : ∀ (y : Torus4D N) (μ : Fin 4), ω ((stepEquiv μ).symm y) ≤ Λ * ω y)
    (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∑ y : Torus4D N, ω y * ∑ μ : Fin 4, centredReadR x y μ ^ 2 ≤
      (43 / 144 + 25 / 144 * Λ) * ∑ y : Torus4D N, ω y * ∑ p : Cube 4 × Fin 4,
        x (blockSiteEquiv (y, p.1), p.2) ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k : Torus4D N → Fin 4 → ℝ, ∀ y μ, k y μ = centredReadR x y μ :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Torus4D N → Fin 4 → ℝ, ∀ y μ, Y y μ = ω y * k y μ :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ,
      ∀ e, W e = ω ((blockSiteEquiv (N := N)).symm e.1).1 := ⟨_, fun _ ↦ rfl⟩
  have hWpos : ∀ e, 0 < W e := fun e ↦ by
    rw [hW]
    exact hω _
  have hWb : ∀ (y : Torus4D N) (b : Cube 4) (ν : Fin 4), W (blockSiteEquiv (y, b), ν) = ω y :=
    fun y b ν ↦ by
      rw [hW]
      simp only [Equiv.symm_apply_apply]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∑ y : Torus4D N, ω y * ∑ μ : Fin 4, k y μ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ y : Torus4D N, ω y * ∑ p : Cube 4 × Fin 4,
      x (blockSiteEquiv (y, p.1), p.2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ y : Torus4D N, (ω y)⁻¹ * ∑ p : Cube 4 × Fin 4,
      centredAdjR Y (blockSiteEquiv (y, p.1), p.2) ^ 2 := ⟨_, rfl⟩
  have hgoal : ∑ y : Torus4D N, ω y * ∑ μ : Fin 4, centredReadR x y μ ^ 2 = q := by
    rw [hq]
    exact Finset.sum_congr rfl fun y _ ↦ by
      congr 1
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [hk]
  rw [hgoal, ← hS]
  -- the weighted sum as a pairing with the adjoint
  have hq1 : q = ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ * Y y μ := by
    rw [hq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [hY, hk]
      ring
  have hq2 : q = ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e * centredAdjR Y e := by
    rw [hq1, centred_duality x Y]
  -- the Cauchy-Schwarz inequality with the weight on the two sides
  have hcs := sq_sum_mul_mul_le (fun e : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ W e) x
    (fun e ↦ (W e)⁻¹ * centredAdjR Y e)
  have e1 : ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), W e * (x e * ((W e)⁻¹ * centredAdjR Y e)) =
      q := by
    rw [hq2]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hne := (hWpos e).ne'
    have h1 : W e * (x e * ((W e)⁻¹ * centredAdjR Y e)) =
        W e * (W e)⁻¹ * (x e * centredAdjR Y e) := by ring
    rw [h1, mul_inv_cancel₀ hne, one_mul]
  have e2 : ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), |W e| * x e ^ 2 = S := by
    rw [hS, sum_fine_links_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hWb, abs_of_pos (hω y)]
  have e3 : ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), |W e| * ((W e)⁻¹ * centredAdjR Y e) ^ 2 =
      R := by
    rw [hR, sum_fine_links_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hWb, abs_of_pos (hω y)]
    have hne := (hω y).ne'
    have h1 : ω y * ((ω y)⁻¹ * centredAdjR Y (blockSiteEquiv (y, p.1), p.2)) ^ 2 =
        ω y * (ω y)⁻¹ * ((ω y)⁻¹ * centredAdjR Y (blockSiteEquiv (y, p.1), p.2) ^ 2) := by
      ring
    rw [h1, mul_inv_cancel₀ hne, one_mul]
  rw [e1, e2, e3] at hcs
  -- the adjoint against the weighted sum
  have hy : ∀ y : Torus4D N, (ω y)⁻¹ * ∑ p : Cube 4 × Fin 4,
      centredAdjR Y (blockSiteEquiv (y, p.1), p.2) ^ 2 ≤
      ∑ μ : Fin 4, (43 / 144 * (ω y * k y μ ^ 2) + 25 / 144 * Λ *
        (ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2)) := by
    intro y
    have hy0 := hω y
    have h1 := mul_le_mul_of_nonneg_left (sum_block_centredAdjR_sq_le Y y)
      (inv_pos.mpr hy0).le
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [hY, hY]
    have hr : (ω y)⁻¹ * ω ((stepEquiv μ).symm y) ≤ Λ := by
      have h3 := mul_le_mul_of_nonneg_left (hΛ y μ) (inv_pos.mpr hy0).le
      have h4 : (ω y)⁻¹ * (Λ * ω y) = Λ := by
        rw [mul_comm Λ, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
      rw [h4] at h3
      exact h3
    have hnn : 0 ≤ ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2 :=
      mul_nonneg (hω _).le (sq_nonneg _)
    have e : (ω y)⁻¹ * (43 / 144 * (ω y * k y μ) ^ 2 +
        25 / 144 * (ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ) ^ 2) =
        43 / 144 * (ω y * k y μ ^ 2) * ((ω y)⁻¹ * ω y) +
          25 / 144 * ((ω y)⁻¹ * ω ((stepEquiv μ).symm y)) *
            (ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2) := by
      ring
    rw [e, inv_mul_cancel₀ hy0.ne', mul_one]
    have h2 := mul_le_mul_of_nonneg_right hr hnn
    nlinarith [h2]
  have hshift : ∀ μ : Fin 4, ∑ y : Torus4D N,
      ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2 =
      ∑ y : Torus4D N, ω y * k y μ ^ 2 :=
    fun μ ↦ Equiv.sum_comp (stepEquiv μ).symm (fun y ↦ ω y * k y μ ^ 2)
  have hqs : ∑ y : Torus4D N, ∑ μ : Fin 4, ω y * k y μ ^ 2 = q := by
    rw [hq]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hqs' : ∑ y : Torus4D N, ∑ μ : Fin 4,
      ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2 = q := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun μ _ ↦ hshift μ, Finset.sum_comm]
    exact hqs
  have hRb : R ≤ (43 / 144 + 25 / 144 * Λ) * q := by
    rw [hR]
    calc ∑ y : Torus4D N, (ω y)⁻¹ * ∑ p : Cube 4 × Fin 4,
          centredAdjR Y (blockSiteEquiv (y, p.1), p.2) ^ 2
        ≤ ∑ y : Torus4D N, ∑ μ : Fin 4, (43 / 144 * (ω y * k y μ ^ 2) + 25 / 144 * Λ *
            (ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2)) :=
          Finset.sum_le_sum fun y _ ↦ hy y
      _ = 43 / 144 * ∑ y : Torus4D N, ∑ μ : Fin 4, ω y * k y μ ^ 2 +
            25 / 144 * Λ * ∑ y : Torus4D N, ∑ μ : Fin 4,
              ω ((stepEquiv μ).symm y) * k ((stepEquiv μ).symm y) μ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (43 / 144 + 25 / 144 * Λ) * q := by
          rw [hqs, hqs']
          ring
  -- the conclusion
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hω y).le (Finset.sum_nonneg fun μ _ ↦ sq_nonneg _)
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hω y).le (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  have hΛ0 : 0 ≤ Λ := by
    have h := hΛ 0 0
    have h1 := hω (0 : Torus4D N)
    have h2 := hω ((stepEquiv (0 : Fin 4)).symm (0 : Torus4D N))
    by_contra hneg
    have h3 := mul_neg_of_neg_of_pos (not_le.mp hneg) h1
    linarith
  have hb0 : (0 : ℝ) ≤ 43 / 144 + 25 / 144 * Λ := by positivity
  have hmain : q ^ 2 ≤ S * ((43 / 144 + 25 / 144 * Λ) * q) :=
    hcs.trans (mul_le_mul_of_nonneg_left hRb hS0)
  by_contra hcon
  have hlt : (43 / 144 + 25 / 144 * Λ) * S < q := not_le.mp hcon
  have hqpos : 0 < q := lt_of_le_of_lt (mul_nonneg hb0 hS0) hlt
  have h2 := mul_lt_mul_of_pos_right hlt hqpos
  nlinarith

end

end Aperanton.WeightedContractionOfTheCentredReading4D
