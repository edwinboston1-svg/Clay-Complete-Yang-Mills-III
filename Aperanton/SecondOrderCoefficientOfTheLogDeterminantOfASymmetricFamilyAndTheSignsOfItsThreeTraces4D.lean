/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondOrderCoefficientOfTheDeterminantOfTheBlockHessianAlongACurveOfBackgrounds4D
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D

/-!
# The coefficient of `t²` of the logarithm of the determinant of a symmetric family

The coefficient of `t²` of `log det` along a curve of backgrounds was held for the block Hessian
`curvedQuadHessMat` under a Lipschitz hypothesis on the curve. Here the family is any family of
real symmetric matrices: the expansion of the entries to the second order is the only
hypothesis on it. The three traces of the coefficient have signs, and for a family that puts
weights on the squares of given rows the coefficient is a sum over the rows.

* `symmetricFamily_logDet_sub_two_traces_isLittleO`: for symmetric `H t` with `H 0` coercive and
  `H t = H 0 + t H₁ + t² H₂ + o(t²)` in every entry, `log det (H t) - log det (H 0)` differs from
  `Tr Y_t - (1 / 2) Tr Y_t²`, `Y_t = (H 0)⁻¹ (H t - H 0)`, by `o(t²)`.
* `symmetricFamily_logDet_second_order`: under the same hypotheses
  `log det (H t) - log det (H 0)` is
  `t Tr ((H 0)⁻¹ H₁) + t² (Tr ((H 0)⁻¹ H₂) - (1 / 2) Tr (((H 0)⁻¹ H₁)²))` up to `o(t²)`.
* `coercive_det_pos`, `inv_form_nonneg`: a symmetric coercive matrix has a positive determinant,
  and the form of its inverse is nonnegative.
* `trace_inv_mul_nonneg`: `0 ≤ Tr (H₀⁻¹ D)` for `D` of nonnegative form.
* `trace_inv_mul_sq_nonneg`: `0 ≤ Tr ((H₀⁻¹ H₁)²)` for symmetric `H₁`.
* `secondOrderCoefficient_three_traces`: with `H₂ = D - T`, `D` and `T` of nonnegative form, the
  coefficient of `t²` is `Tr (H₀⁻¹ D) - Tr (H₀⁻¹ T) - (1 / 2) Tr ((H₀⁻¹ H₁)²)`, each of the three
  traces is nonnegative, and the coefficient is at most `Tr (H₀⁻¹ D)`: the term of the first
  order and the part `T` lower the determinant, the part `D` raises it.
* `reweighted`: the matrix `H₀ + ∑ π, u π • (c π) (c π)ᵀ`; `reweighted_apply`, `reweighted_isSymm`.
* `reweighted_logDet_second_order`: with `u π t = t² v π + o(t²)` and `u π 0 = 0`,
  `log det (reweighted H₀ c (u · t)) - log det H₀ = t² ∑ π, v π τ π + o(t²)`,
  `τ π = (c π) ⬝ᵥ H₀⁻¹ (c π)`.
* `resistance_le_one`: if the form of `H₀` is at least the square of `b ⬝ᵥ x`, then
  `b ⬝ᵥ H₀⁻¹ b ≤ 1`.
* `trace_mul_vecMulVec`, `form_sum_vecMulVec`, `sum_resistance_eq`, `sum_resistance_le`: the sum
  of the `τ π` is `n - Tr (H₀⁻¹ (H₀ - ∑ π, (c π) (c π)ᵀ))`, and it is at most `n` when the form of
  `H₀` is at least the sum of the squares of the `c π ⬝ᵥ x`.
-/

set_option autoImplicit false

namespace Aperanton.SymmetricFamilyDeterminant

open Filter Topology Matrix Finset
open scoped BigOperators
open Aperanton.DeterminantSplit Aperanton.DeterminantSecondOrder
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D (posDef_trace_mul_negSemidef_le_zero)

noncomputable section

private lemma isLittleO_fun_sum_sfd {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ i ∈ s, f i =o[𝓝 (0 : ℝ)] g) :
    (fun t ↦ ∑ i ∈ s, f i t) =o[𝓝 (0 : ℝ)] g := by
  refine (Asymptotics.IsLittleO.sum h).congr_left fun t ↦ ?_
  rw [Finset.sum_apply]

private lemma eventually_entry_abs_le_sfd {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ)
    (hexp : ∀ k l, (fun t : ℝ ↦ (H t - H 0 - t • H₁ - t ^ 2 • H₂) k l) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k l : Fin n,
      |(H t - H 0) k l| ≤ (∑ i : Fin n, ∑ j : Fin n, (|H₁ i j| + |H₂ i j| + 1)) * |t| := by
  have h1 : ∀ k l : Fin n, ∀ᶠ t in 𝓝 (0 : ℝ),
      |(H t - H 0) k l| ≤ (|H₁ k l| + |H₂ k l| + 1) * |t| := by
    intro k l
    have hb := (Asymptotics.isLittleO_iff.mp (hexp k l)) (one_pos : (0 : ℝ) < 1)
    filter_upwards [hb, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow] at ht
    have hentry : (H t - H 0 - t • H₁ - t ^ 2 • H₂) k l =
        (H t - H 0) k l - t * H₁ k l - t ^ 2 * H₂ k l := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hentry] at ht
    have habs := abs_nonneg t
    have hsq : |t| ^ 2 ≤ |t| := by nlinarith
    have he : (H t - H 0) k l =
        ((H t - H 0) k l - t * H₁ k l - t ^ 2 * H₂ k l) + t * H₁ k l + t ^ 2 * H₂ k l := by
      ring
    have h4 : |(H t - H 0) k l| ≤
        |(H t - H 0) k l - t * H₁ k l - t ^ 2 * H₂ k l| + |t * H₁ k l| + |t ^ 2 * H₂ k l| := by
      conv_lhs => rw [he]
      exact abs_add_three _ _ _
    rw [abs_mul, abs_mul, abs_pow] at h4
    have h5 : |t| ^ 2 * |H₂ k l| ≤ |t| * |H₂ k l| :=
      mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    nlinarith [abs_nonneg (H₁ k l), abs_nonneg (H₂ k l)]
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k l : Fin n,
      |(H t - H 0) k l| ≤ (|H₁ k l| + |H₂ k l| + 1) * |t| :=
    Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun l ↦ h1 k l
  filter_upwards [h2] with t ht k l
  refine (ht k l).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
  have hterm : ∀ i j : Fin n, 0 ≤ |H₁ i j| + |H₂ i j| + 1 := fun i j ↦ by positivity
  calc |H₁ k l| + |H₂ k l| + 1 ≤ ∑ j : Fin n, (|H₁ k j| + |H₂ k j| + 1) :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |H₁ k j| + |H₂ k j| + 1)
          (fun j _ ↦ hterm k j) (Finset.mem_univ l)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (|H₁ i j| + |H₂ i j| + 1) :=
        Finset.single_le_sum (f := fun i : Fin n ↦ ∑ j : Fin n, (|H₁ i j| + |H₂ i j| + 1))
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j) (Finset.mem_univ k)

private lemma form_abs_le_of_entries_sfd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hM : ∀ k l, |M k l| ≤ b) (x : Fin n → ℝ) :
    |dotProduct x (M.mulVec x)| ≤ b * ((n : ℝ) * ∑ i, x i ^ 2) := by
  have h1 : dotProduct x (M.mulVec x) = ∑ k, ∑ l, x k * (M k l * x l) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h1]
  calc |∑ k, ∑ l, x k * (M k l * x l)| ≤ ∑ k, ∑ l, |x k * (M k l * x l)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k, ∑ l, b * (|x k| * |x l|) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_mul]
        calc |x k| * (|M k l| * |x l|) = |M k l| * (|x k| * |x l|) := by ring
          _ ≤ b * (|x k| * |x l|) :=
            mul_le_mul_of_nonneg_right (hM k l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = b * (∑ k, |x k|) ^ 2 := by
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ b * ((n : ℝ) * ∑ i, x i ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hb
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun i ↦ |x i|)
        simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
        exact h

/-- **The terms of order three and higher of a symmetric family.** Let `H t` be real symmetric
    matrices with `H 0` coercive and `H t = H 0 + t H₁ + t² H₂ + o(t²)` in every entry. Then
    `log det (H t) - log det (H 0)` differs from `Tr Y_t - (1 / 2) Tr Y_t²`,
    `Y_t = (H 0)⁻¹ (H t - H 0)`, by `o(t²)` at `t = 0`. -/
theorem symmetricFamily_logDet_sub_two_traces_isLittleO {n : ℕ}
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ) (hsymm : ∀ t, (H t).IsSymm)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x ((H 0).mulVec x))
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ)
    (hexp : ∀ k l, (fun t : ℝ ↦ (H t - H 0 - t • H₁ - t ^ 2 • H₂) k l) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Real.log (H t).det - Real.log (H 0).det -
        (((H 0)⁻¹ * (H t - H 0)).trace -
          (1 / 2 : ℝ) * (((H 0)⁻¹ * (H t - H 0)) ^ 2).trace)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ i : Fin n, ∑ j : Fin n, (|H₁ i j| + |H₂ i j| + 1) :=
    ⟨_, rfl⟩
  have hC_nn : 0 ≤ C := by
    rw [hC]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * (n : ℝ) / c₀ := ⟨_, rfl⟩
  have hK_nn : 0 ≤ K := by
    rw [hK]
    positivity
  have hKc : K * c₀ = C * (n : ℝ) := by
    rw [hK, div_mul_cancel₀ _ hc₀.ne']
  have hentries := eventually_entry_abs_le_sfd H H₁ H₂ hexp
  rw [← hC] at hentries
  have hr : 0 < min (1 / (2 * (K + 1))) (c / (2 * (n : ℝ) * K ^ 3 + 1)) := by positivity
  filter_upwards [hentries, Metric.ball_mem_nhds (0 : ℝ) hr] with t hent ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht1 : |t| < 1 / (2 * (K + 1)) := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t| < c / (2 * (n : ℝ) * K ^ 3 + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  have habs := abs_nonneg t
  have hη_half : K * |t| ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).mp ht1
    nlinarith
  have hη_nn : 0 ≤ K * |t| := mul_nonneg hK_nn habs
  have hdiff : ∀ x : Fin n → ℝ, |dotProduct x ((H t - H 0).mulVec x)| ≤
      (K * |t|) * dotProduct x ((H 0).mulVec x) := by
    intro x
    have h1 := form_abs_le_of_entries_sfd (H t - H 0) (mul_nonneg hC_nn habs) hent x
    have h3 : C * |t| * ((n : ℝ) * ∑ i, x i ^ 2) = (K * |t|) * (c₀ * ∑ i, x i ^ 2) := by
      rw [show (K * |t|) * (c₀ * ∑ i, x i ^ 2) = (K * c₀) * (|t| * ∑ i, x i ^ 2) by ring, hKc]
      ring
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hco x) hη_nn)
  have hsplit : ∀ x : Fin n → ℝ, dotProduct x ((H t).mulVec x) =
      dotProduct x ((H 0).mulVec x) + dotProduct x ((H t - H 0).mulVec x) := by
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hform_lo : ∀ x : Fin n → ℝ,
      (1 - K * |t|) * dotProduct x ((H 0).mulVec x) ≤ dotProduct x ((H t).mulVec x) := by
    intro x
    have h := abs_le.mp (hdiff x)
    rw [hsplit x]
    linarith [h.1]
  have hform_hi : ∀ x : Fin n → ℝ,
      dotProduct x ((H t).mulVec x) ≤ (1 + K * |t|) * dotProduct x ((H 0).mulVec x) := by
    intro x
    have h := abs_le.mp (hdiff x)
    rw [hsplit x]
    linarith [h.2]
  have hden : (1 / 2 : ℝ) ≤ 1 - K * |t| := by linarith
  have hH_co : ∀ x : Fin n → ℝ,
      (c₀ / 2) * (∑ i, x i ^ 2) ≤ dotProduct x ((H t).mulVec x) := by
    intro x
    have h1 := hform_lo x
    have h2 := hco x
    have hsum_nn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h3 : 0 ≤ dotProduct x ((H 0).mulVec x) := le_trans (by positivity) h2
    have h4 : (1 / 2 : ℝ) * dotProduct x ((H 0).mulVec x) ≤
        (1 - K * |t|) * dotProduct x ((H 0).mulVec x) := mul_le_mul_of_nonneg_right hden h3
    linarith
  obtain ⟨R, hR, hid, _⟩ := posDef_logDet_second_order (H 0) (H t) (hsymm 0) (hsymm t) hc₀
    (half_pos hc₀) hco hH_co (by linarith : K * |t| < 1) hform_lo hform_hi
  have hdiffeq : Real.log (H t).det - Real.log (H 0).det -
      (((H 0)⁻¹ * (H t - H 0)).trace -
        (1 / 2 : ℝ) * (((H 0)⁻¹ * (H t - H 0)) ^ 2).trace) = R := by
    rw [hid]
    ring
  rw [hdiffeq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  refine hR.trans ?_
  have hcube_nn : 0 ≤ (K * |t|) ^ 3 := by positivity
  have h1 : (K * |t|) ^ 3 / (1 - K * |t|) ≤ 2 * (K * |t|) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℝ) * (2 * (K * |t|) ^ 3) = (2 * (n : ℝ) * K ^ 3 * |t|) * |t| ^ 2 := by ring
  have h4 : 2 * (n : ℝ) * K ^ 3 * |t| ≤ c := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) * K ^ 3 + 1)).mp ht2
    nlinarith
  calc (n : ℝ) * ((K * |t|) ^ 3 / (1 - K * |t|))
      ≤ (n : ℝ) * (2 * (K * |t|) ^ 3) := mul_le_mul_of_nonneg_left h1 hn_nn
    _ = (2 * (n : ℝ) * K ^ 3 * |t|) * |t| ^ 2 := h2
    _ ≤ c * |t| ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)

/-- **The coefficient of `t²` of the logarithm of the determinant of a symmetric family.** Let
    `H t` be real symmetric matrices with `H 0` coercive and `H t = H 0 + t H₁ + t² H₂ + o(t²)`
    in every entry. Then `log det (H t) - log det (H 0)` is
    `t Tr ((H 0)⁻¹ H₁) + t² (Tr ((H 0)⁻¹ H₂) - (1 / 2) Tr (((H 0)⁻¹ H₁)²))` up to `o(t²)`. -/
theorem symmetricFamily_logDet_second_order {n : ℕ}
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ) (hsymm : ∀ t, (H t).IsSymm)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x ((H 0).mulVec x))
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ)
    (hexp : ∀ k l, (fun t : ℝ ↦ (H t - H 0 - t • H₁ - t ^ 2 • H₂) k l) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Real.log (H t).det - Real.log (H 0).det -
        (t * ((H 0)⁻¹ * H₁).trace +
          t ^ 2 * (((H 0)⁻¹ * H₂).trace -
            (1 / 2 : ℝ) * (((H 0)⁻¹ * H₁) ^ 2).trace))) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  have h1 := symmetricFamily_logDet_sub_two_traces_isLittleO H hsymm hc₀ hco H₁ H₂ hexp
  have h2 := two_traces_second_order H H₁ H₂ hexp
  refine (h1.add h2).congr_left fun t ↦ ?_
  ring

/-! ## The signs of the three traces -/

/-- A real symmetric coercive matrix has a positive determinant. -/
theorem coercive_det_pos {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ) (hsymm : H₀.IsSymm)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x)) :
    0 < H₀.det := by
  have h := posDef_logDet_sub_mercator_abs_le H₀ H₀ hsymm hsymm hc₀ hc₀ hco hco
    (η := 0) (by norm_num) (fun x ↦ by simp) (fun x ↦ by simp)
  exact h.1

/-- The form of the inverse of a real symmetric coercive matrix is nonnegative. -/
theorem inv_form_nonneg {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ) (hsymm : H₀.IsSymm)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (y : Fin n → ℝ) : 0 ≤ dotProduct y (H₀⁻¹.mulVec y) := by
  have hdet := (coercive_det_pos H₀ hsymm hc₀ hco).ne'.isUnit
  have hz : H₀.mulVec (H₀⁻¹.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 := hco (H₀⁻¹.mulVec y)
  rw [hz, dotProduct_comm (H₀⁻¹.mulVec y) y] at h1
  exact le_trans (mul_nonneg hc₀.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) h1

/-- For a real symmetric coercive `H₀` and `D` of nonnegative form, `0 ≤ Tr (H₀⁻¹ D)`. -/
theorem trace_inv_mul_nonneg {n : ℕ} (H₀ D : Matrix (Fin n) (Fin n) ℝ) (hsymm : H₀.IsSymm)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hD : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (D.mulVec x)) :
    0 ≤ (H₀⁻¹ * D).trace := by
  have h := posDef_trace_mul_negSemidef_le_zero H₀ (-D) hsymm hc₀ hco (fun v ↦ by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith [hD v])
  rw [Matrix.mul_neg, Matrix.trace_neg] at h
  linarith

/-- For a real symmetric coercive `H₀` and a real symmetric `H₁`, `0 ≤ Tr ((H₀⁻¹ H₁)²)`. -/
theorem trace_inv_mul_sq_nonneg {n : ℕ} (H₀ H₁ : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : H₀.IsSymm) (h₁symm : H₁.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x)) :
    0 ≤ ((H₀⁻¹ * H₁) ^ 2).trace := by
  have hform : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x ((H₁ * H₀⁻¹ * H₁).mulVec x) := by
    intro x
    have h := inv_form_nonneg H₀ hsymm hc₀ hco (H₁.mulVec x)
    have he : dotProduct x ((H₁ * H₀⁻¹ * H₁).mulVec x) =
        dotProduct (H₁.mulVec x) (H₀⁻¹.mulVec (H₁.mulVec x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, h₁symm.eq]
    rw [he]
    exact h
  have h := trace_inv_mul_nonneg H₀ (H₁ * H₀⁻¹ * H₁) hsymm hc₀ hco hform
  have he : (H₀⁻¹ * H₁) ^ 2 = H₀⁻¹ * (H₁ * H₀⁻¹ * H₁) := by
    rw [pow_two]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact h

/-- **The three traces of the coefficient of `t²` and their signs.** For a real symmetric
    coercive `H₀`, a real symmetric `H₁` and `H₂ = D - T` with `D` and `T` of nonnegative form:
    the three traces `Tr (H₀⁻¹ D)`, `Tr (H₀⁻¹ T)`, `Tr ((H₀⁻¹ H₁)²)` are nonnegative, the
    coefficient `Tr (H₀⁻¹ H₂) - (1 / 2) Tr ((H₀⁻¹ H₁)²)` is the first less the second less half
    the third, and it is at most the first. -/
theorem secondOrderCoefficient_three_traces {n : ℕ} (H₀ H₁ D T : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : H₀.IsSymm) (h₁symm : H₁.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hD : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (D.mulVec x))
    (hT : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (T.mulVec x)) :
    0 ≤ (H₀⁻¹ * D).trace ∧ 0 ≤ (H₀⁻¹ * T).trace ∧ 0 ≤ ((H₀⁻¹ * H₁) ^ 2).trace ∧
      (H₀⁻¹ * (D - T)).trace - (1 / 2 : ℝ) * ((H₀⁻¹ * H₁) ^ 2).trace =
        (H₀⁻¹ * D).trace - (H₀⁻¹ * T).trace - (1 / 2 : ℝ) * ((H₀⁻¹ * H₁) ^ 2).trace ∧
      (H₀⁻¹ * (D - T)).trace - (1 / 2 : ℝ) * ((H₀⁻¹ * H₁) ^ 2).trace ≤
        (H₀⁻¹ * D).trace := by
  have hd := trace_inv_mul_nonneg H₀ D hsymm hc₀ hco hD
  have ht := trace_inv_mul_nonneg H₀ T hsymm hc₀ hco hT
  have h1 := trace_inv_mul_sq_nonneg H₀ H₁ hsymm h₁symm hc₀ hco
  have he : (H₀⁻¹ * (D - T)).trace = (H₀⁻¹ * D).trace - (H₀⁻¹ * T).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  refine ⟨hd, ht, h1, by rw [he], ?_⟩
  rw [he]
  linarith

/-! ## Weights on the squares of given rows -/

/-- The matrix `H₀ + ∑ π, u π • (c π) (c π)ᵀ`: the weights `1 + u π` on the squares of the rows
    `c π` inside a matrix `H₀` that holds each square once. -/
def reweighted {ι : Type*} [Fintype ι] {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (c : ι → Fin n → ℝ) (u : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H₀ + ∑ π, u π • Matrix.vecMulVec (c π) (c π)

theorem reweighted_apply {ι : Type*} [Fintype ι] {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (c : ι → Fin n → ℝ) (u : ι → ℝ) (k l : Fin n) :
    reweighted H₀ c u k l = H₀ k l + ∑ π, u π * (c π k * c π l) := by
  simp only [reweighted, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

theorem reweighted_isSymm {ι : Type*} [Fintype ι] {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : H₀.IsSymm) (c : ι → Fin n → ℝ) (u : ι → ℝ) : (reweighted H₀ c u).IsSymm := by
  refine Matrix.IsSymm.ext fun k l ↦ ?_
  rw [reweighted_apply, reweighted_apply, hsymm.apply k l]
  congr 1
  exact Finset.sum_congr rfl fun π _ ↦ by ring

/-- `Tr (P (c cᵀ)) = c ⬝ᵥ P c`. -/
theorem trace_mul_vecMulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    (P * Matrix.vecMulVec c c).trace = dotProduct c (P.mulVec c) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The coefficient of `t²` for weights on the squares.** Let `H₀` be real symmetric and
    coercive, `c π` rows, and `u π t = t² v π + o(t²)` with `u π 0 = 0`. Then
    `log det (H₀ + ∑ π, u π t • (c π) (c π)ᵀ) - log det H₀ = t² ∑ π, v π τ π + o(t²)` with
    `τ π = (c π) ⬝ᵥ H₀⁻¹ (c π)`: there is no term of the first order, and the coefficient of `t²`
    is the sum of the `v π` weighted by the `τ π`. -/
theorem reweighted_logDet_second_order {ι : Type*} [Fintype ι] {n : ℕ}
    (H₀ : Matrix (Fin n) (Fin n) ℝ) (hsymm : H₀.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (c : ι → Fin n → ℝ) (u : ι → ℝ → ℝ) (v : ι → ℝ) (hu0 : ∀ π, u π 0 = 0)
    (hu : ∀ π, (fun t : ℝ ↦ u π t - t ^ 2 * v π) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Real.log (reweighted H₀ c (fun π ↦ u π t)).det - Real.log H₀.det -
        t ^ 2 * ∑ π, v π * dotProduct (c π) (H₀⁻¹.mulVec (c π))) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → Matrix (Fin n) (Fin n) ℝ,
      H = fun t ↦ reweighted H₀ c (fun π ↦ u π t) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : Matrix (Fin n) (Fin n) ℝ,
      H₂ = ∑ π, v π • Matrix.vecMulVec (c π) (c π) := ⟨_, rfl⟩
  have hH0 : H 0 = H₀ := by
    rw [hH]
    ext k l
    change reweighted H₀ c (fun π ↦ u π 0) k l = H₀ k l
    rw [reweighted_apply]
    simp only [hu0, zero_mul, Finset.sum_const_zero, add_zero]
  have hHt : ∀ t : ℝ, H t = reweighted H₀ c (fun π ↦ u π t) := fun t ↦ by rw [hH]
  have hHsymm : ∀ t, (H t).IsSymm := fun t ↦ by
    rw [hHt t]
    exact reweighted_isSymm H₀ hsymm c _
  have hco' : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x ((H 0).mulVec x) := by
    rw [hH0]
    exact hco
  have hexp : ∀ k l, (fun t : ℝ ↦ (H t - H 0 - t • (0 : Matrix (Fin n) (Fin n) ℝ) -
      t ^ 2 • H₂) k l) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    intro k l
    have hfun : (fun t : ℝ ↦ (H t - H 0 - t • (0 : Matrix (Fin n) (Fin n) ℝ) -
        t ^ 2 • H₂) k l) = fun t ↦ ∑ π, (c π k * c π l) * (u π t - t ^ 2 * v π) := by
      funext t
      have e2 : H₂ k l = ∑ π, v π * (c π k * c π l) := by
        rw [hH₂]
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have e3 : (H t - H 0 - t • (0 : Matrix (Fin n) (Fin n) ℝ) - t ^ 2 • H₂) k l =
          (H t) k l - (H 0) k l - t ^ 2 * H₂ k l := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          mul_zero, sub_zero]
      have e4 : (∑ π, (c π k * c π l) * (u π t - t ^ 2 * v π)) =
          (∑ π, u π t * (c π k * c π l)) - t ^ 2 * ∑ π, v π * (c π k * c π l) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun π _ ↦ by ring
      rw [e3, hHt t, reweighted_apply, hH0, e2, e4]
      ring
    rw [hfun]
    exact isLittleO_fun_sum_sfd Finset.univ fun π _ ↦ (hu π).const_mul_left (c π k * c π l)
  have h := symmetricFamily_logDet_second_order H hHsymm hc₀ hco' 0 H₂ hexp
  rw [hH0] at h
  refine h.congr_left fun t ↦ ?_
  have htr : (H₀⁻¹ * H₂).trace = ∑ π, v π * dotProduct (c π) (H₀⁻¹.mulVec (c π)) := by
    rw [hH₂, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec, smul_eq_mul]
  rw [hHt t, htr, Matrix.mul_zero, Matrix.trace_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    Matrix.trace_zero]
  ring

/-- If the form of a real symmetric coercive `H₀` is at least the square of `b ⬝ᵥ x`, then
    `b ⬝ᵥ H₀⁻¹ b ≤ 1`. -/
theorem resistance_le_one {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ) (hsymm : H₀.IsSymm)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (b : Fin n → ℝ)
    (hdom : ∀ x : Fin n → ℝ, (dotProduct b x) ^ 2 ≤ dotProduct x (H₀.mulVec x)) :
    dotProduct b (H₀⁻¹.mulVec b) ≤ 1 := by
  have hdet := (coercive_det_pos H₀ hsymm hc₀ hco).ne'.isUnit
  have hz : H₀.mulVec (H₀⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 := hdom (H₀⁻¹.mulVec b)
  rw [hz, dotProduct_comm (H₀⁻¹.mulVec b) b] at h1
  have h0 := inv_form_nonneg H₀ hsymm hc₀ hco b
  by_contra hgt
  rw [not_le] at hgt
  nlinarith

/-- The form of a sum of squares of rows: `x ⬝ᵥ (∑ π, (c π) (c π)ᵀ) x = ∑ π, (c π ⬝ᵥ x)²`. -/
theorem form_sum_vecMulVec {ι : Type*} [Fintype ι] {n : ℕ} (c : ι → Fin n → ℝ)
    (x : Fin n → ℝ) :
    dotProduct x ((∑ π, Matrix.vecMulVec (c π) (c π)).mulVec x) =
      ∑ π, (dotProduct (c π) x) ^ 2 := by
  have hE : dotProduct x ((∑ π, Matrix.vecMulVec (c π) (c π)).mulVec x) =
      ∑ k, ∑ l, ∑ π, x k * (c π k * c π l * x l) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Finset.mul_sum, Finset.sum_mul]
  have hS : ∀ π, (dotProduct (c π) x) ^ 2 = ∑ k, ∑ l, x k * (c π k * c π l * x l) := by
    intro π
    rw [pow_two]
    simp only [dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hE]
  simp only [hS]
  calc ∑ k, ∑ l, ∑ π, x k * (c π k * c π l * x l)
      = ∑ k, ∑ π, ∑ l, x k * (c π k * c π l * x l) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ π, ∑ k, ∑ l, x k * (c π k * c π l * x l) := Finset.sum_comm

/-- **The sum of the `τ π`.** For a real symmetric coercive `H₀` and rows `c π`,
    `∑ π, (c π) ⬝ᵥ H₀⁻¹ (c π) = n - Tr (H₀⁻¹ (H₀ - ∑ π, (c π) (c π)ᵀ))`. -/
theorem sum_resistance_eq {ι : Type*} [Fintype ι] {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : H₀.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (c : ι → Fin n → ℝ) :
    (∑ π, dotProduct (c π) (H₀⁻¹.mulVec (c π))) =
      (n : ℝ) - (H₀⁻¹ * (H₀ - ∑ π, Matrix.vecMulVec (c π) (c π))).trace := by
  have hdet := (coercive_det_pos H₀ hsymm hc₀ hco).ne'.isUnit
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.trace_one,
    Fintype.card_fin, Matrix.mul_sum, Matrix.trace_sum]
  simp only [trace_mul_vecMulVec]
  ring

/-- If the form of `H₀` is at least the sum of the squares of the `c π ⬝ᵥ x`, the sum of the
    `τ π` is at most `n`. -/
theorem sum_resistance_le {ι : Type*} [Fintype ι] {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : H₀.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ x : Fin n → ℝ, c₀ * (∑ i, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (c : ι → Fin n → ℝ)
    (hdom : ∀ x : Fin n → ℝ, (∑ π, (dotProduct (c π) x) ^ 2) ≤ dotProduct x (H₀.mulVec x)) :
    (∑ π, dotProduct (c π) (H₀⁻¹.mulVec (c π))) ≤ (n : ℝ) := by
  rw [sum_resistance_eq H₀ hsymm hc₀ hco c]
  have h := trace_inv_mul_nonneg H₀ (H₀ - ∑ π, Matrix.vecMulVec (c π) (c π)) hsymm hc₀ hco
    (fun x ↦ by
      rw [Matrix.sub_mulVec, dotProduct_sub, form_sum_vecMulVec]
      linarith [hdom x])
  linarith

end

end Aperanton.SymmetricFamilyDeterminant
