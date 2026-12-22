/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondOrderCoefficientOfTheLogDeterminantOfASymmetricFamilyAndTheSignsOfItsThreeTraces4D
import Aperanton.ResistancesOfTheFinePlaquettesInTheStapledBlockStepAndTheTraceOfItsSchurForm4D

/-!
# The cosine of the plaquette angles in the determinant of the stapled block step

The second variation of the abelian plaquette action `∑ (1 - cos)` at a background of plaquette
angles `t f(π)` carries the square of each plaquette row with the weight `cos (t f(π))`. Here the
block Hessian of the stapled step, `nonTreeHessMat Nc a`, is taken with these weights on the
squares of its `96 |Nc|` fine plaquette rows, the rows of the stapled average as at the trivial
background.

* `reweighted_logDet_second_order_of_fintype`: the statement on weights on the squares of rows,
  for a symmetric coercive matrix on any finite index type.
* `plaquetteWeights_logDet_second_order`: for weights `1 + u(π, t)` on the squares of the
  plaquette rows, `u(π, t) = t² v(π) + o(t²)`, the logarithm of the determinant moves by
  `t² ∑ π, v(π) τ(π) + o(t²)`, `τ(π)` the resistance `plaqResistance` of the plaquette.
* `cos_mul_sub_one_isLittleO`: `cos (t f) - 1 = -(t² f² / 2) + o(t²)`.
* `plaquetteCosines_logDet_second_order`: with the weights `cos (t f(π))` the logarithm of the
  determinant falls by `(t² / 2) ∑ π, f(π)² τ(π)` to the second order.
-/

set_option autoImplicit false

namespace Aperanton.PlaquetteCosines

open Filter Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SymmetricFamilyDeterminant Aperanton.PlaquetteResistances

noncomputable section

/-- **Weights on the squares of rows, on any finite index type.** Let `H₀` be real symmetric and
    coercive on a finite index type, `c π` rows, and `u π t = t² v π + o(t²)` with `u π 0 = 0`.
    Then `log det (H₀ + ∑ π, u π t • (c π) (c π)ᵀ) - log det H₀ = t² ∑ π, v π τ π + o(t²)`,
    `τ π = (c π) ⬝ᵥ H₀⁻¹ (c π)`. -/
theorem reweighted_logDet_second_order_of_fintype {I ι : Type*} [Fintype I] [DecidableEq I]
    [Fintype ι] (H₀ : Matrix I I ℝ) (hsymm : H₀.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : I → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (c : ι → I → ℝ) (u : ι → ℝ → ℝ) (v : ι → ℝ) (hu0 : ∀ π, u π 0 = 0)
    (hu : ∀ π, (fun t : ℝ ↦ u π t - t ^ 2 * v π) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Real.log (H₀ + ∑ π, u π t • Matrix.vecMulVec (c π) (c π)).det -
        Real.log H₀.det -
        t ^ 2 * ∑ π, v π * dotProduct (c π) (H₀⁻¹.mulVec (c π))) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  obtain ⟨e, -⟩ : ∃ e : Fin (Fintype.card I) ≃ I, e = (Fintype.equivFin I).symm := ⟨_, rfl⟩
  have hsymm' : (H₀.submatrix e e).IsSymm := hsymm.submatrix e
  have hco' : ∀ x : Fin (Fintype.card I) → ℝ,
      c₀ * (∑ i, x i ^ 2) ≤ dotProduct x ((H₀.submatrix e e).mulVec x) := by
    intro x
    have h := hco (x ∘ e.symm)
    have hs : (∑ i : I, (x ∘ e.symm) i ^ 2) = ∑ j, x j ^ 2 :=
      Equiv.sum_comp e.symm (fun j ↦ x j ^ 2)
    rw [hs] at h
    rw [Matrix.submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
    exact h
  have hmat : ∀ t : ℝ, reweighted (H₀.submatrix e e) (fun π ↦ c π ∘ e) (fun π ↦ u π t) =
      (H₀ + ∑ π, u π t • Matrix.vecMulVec (c π) (c π)).submatrix e e := by
    intro t
    ext k l
    rw [reweighted_apply]
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Function.comp_apply]
  have hτ : ∀ π, dotProduct (c π ∘ e) ((H₀.submatrix e e)⁻¹.mulVec (c π ∘ e)) =
      dotProduct (c π) (H₀⁻¹.mulVec (c π)) := by
    intro π
    rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
    have hcc : (c π ∘ e) ∘ e.symm = c π := by
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hcc]
    exact comp_equiv_dotProduct_comp_equiv (c π) (H₀⁻¹.mulVec (c π)) e
  have h := reweighted_logDet_second_order (H₀.submatrix e e) hsymm' hc₀ hco'
    (fun π ↦ c π ∘ e) u v hu0 hu
  refine h.congr_left fun t ↦ ?_
  rw [hmat t, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]
  simp only [hτ]

/-- **Weights on the squares of the plaquette rows of the stapled block step.** For `a > 0` and
    weights `1 + u(π, t)` on the squares of the fine plaquette rows of the block Hessian, with
    `u(π, t) = t² v(π) + o(t²)` and `u(π, 0) = 0`, the logarithm of the determinant is that of
    the block Hessian plus `t² ∑ π, v(π) τ(π)` up to `o(t²)`, `τ(π) = plaqResistance Nc a π`. -/
theorem plaquetteWeights_logDet_second_order {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    (ha : 0 < a) (u : CellPlaq Nc → ℝ → ℝ) (v : CellPlaq Nc → ℝ) (hu0 : ∀ k, u k 0 = 0)
    (hu : ∀ k, (fun t : ℝ ↦ u k t - t ^ 2 * v k) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Real.log (nonTreeHessMat Nc a +
          ∑ k : CellPlaq Nc, u k t • Matrix.vecMulVec (plaqRow Nc k) (plaqRow Nc k)).det -
        Real.log (nonTreeHessMat Nc a).det -
        t ^ 2 * ∑ k : CellPlaq Nc, v k * plaqResistance Nc a k) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  have hsymm : (nonTreeHessMat Nc a).IsSymm := by
    have h : (nonTreeHessMat Nc a)ᴴ = nonTreeHessMat Nc a := nonTreeHessMat_isHermitian Nc a
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hco : ∀ x : Site4D Nc × CellNonTreeIdx → ℝ,
      nonTreeCoercivityConst a * (∑ i, x i ^ 2) ≤
        dotProduct x ((nonTreeHessMat Nc a).mulVec x) := by
    intro x
    have h := (nonTreeHessMat_spectral_bounds ha x).1
    have hq : quadFormMat (nonTreeHessMat Nc a) x =
        dotProduct x ((nonTreeHessMat Nc a).mulVec x) := by
      simp only [quadFormMat, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq] at h
    exact h
  exact reweighted_logDet_second_order_of_fintype (nonTreeHessMat Nc a) hsymm
    (nonTreeCoercivityConst_pos ha) hco (plaqRow Nc) u v hu0 hu

/-- `cos (t f) - 1 = -(t² f² / 2) + o(t²)` at `t = 0`. -/
theorem cos_mul_sub_one_isLittleO (f : ℝ) :
    (fun t : ℝ ↦ (Real.cos (t * f) - 1) - t ^ 2 * (-(f ^ 2) / 2)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hr : 0 < min (1 / (|f| + 1)) (c / (f ^ 4 + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht1 : |t| < 1 / (|f| + 1) := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t| < c / (f ^ 4 + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  have habs := abs_nonneg t
  have hfa := abs_nonneg f
  have h1 : |t| * (|f| + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < |f| + 1)).mp ht1
  have ht_le1 : |t| ≤ 1 := by nlinarith
  have hx : |t * f| ≤ 1 := by
    rw [abs_mul]
    nlinarith
  have hb := Real.cos_bound hx
  have heq : (Real.cos (t * f) - 1) - t ^ 2 * (-(f ^ 2) / 2) =
      Real.cos (t * f) - (1 - (t * f) ^ 2 / 2) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_pow]
  refine hb.trans ?_
  have hf4 : (0 : ℝ) ≤ f ^ 4 := by positivity
  have hf4abs : |f| ^ 4 = f ^ 4 := by rw [← abs_pow, abs_of_nonneg hf4]
  have hsq : |t| ^ 2 ≤ |t| := by nlinarith
  have h3 : |t| * (f ^ 4 + 1) < c := (lt_div_iff₀ (by positivity : (0 : ℝ) < f ^ 4 + 1)).mp ht2
  have h3' : |t| * f ^ 4 + |t| < c := by
    rw [← mul_add_one]
    exact h3
  have h4 : |t| ^ 2 * f ^ 4 ≤ |t| * f ^ 4 := mul_le_mul_of_nonneg_right hsq hf4
  have h5 : |t| ^ 2 * f ^ 4 * (5 / 96) ≤ c := by linarith
  calc |t * f| ^ 4 * (5 / 96) = |t| ^ 2 * (|t| ^ 2 * f ^ 4 * (5 / 96)) := by
        rw [abs_mul, mul_pow, hf4abs]
        ring
    _ ≤ |t| ^ 2 * c := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = c * |t| ^ 2 := by ring

/-- **The cosines of the plaquette angles.** For `a > 0` and plaquette angles `t f(π)`, put the
    weight `cos (t f(π))` on the square of each fine plaquette row of the block Hessian of the
    stapled step. Then the logarithm of the determinant is that of the block Hessian less
    `(t² / 2) ∑ π, f(π)² τ(π)` up to `o(t²)`, `τ(π) = plaqResistance Nc a π`. -/
theorem plaquetteCosines_logDet_second_order {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    (ha : 0 < a) (f : CellPlaq Nc → ℝ) :
    (fun t : ℝ ↦ Real.log (nonTreeHessMat Nc a +
          ∑ k : CellPlaq Nc,
            (Real.cos (t * f k) - 1) • Matrix.vecMulVec (plaqRow Nc k) (plaqRow Nc k)).det -
        Real.log (nonTreeHessMat Nc a).det -
        t ^ 2 * ∑ k : CellPlaq Nc, (-(f k ^ 2) / 2) * plaqResistance Nc a k) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) :=
  plaquetteWeights_logDet_second_order ha (fun k t ↦ Real.cos (t * f k) - 1)
    (fun k ↦ -(f k ^ 2) / 2) (fun k ↦ by simp) (fun k ↦ cos_mul_sub_one_isLittleO (f k))

end

end Aperanton.PlaquetteCosines
