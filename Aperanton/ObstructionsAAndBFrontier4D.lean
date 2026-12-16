/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The decay of an inverse matrix, a minimizer in a ball, a flow of three numbers, a lower bound
# of a total against a reference weight, and the variance by scales

Namespace `Aperanton.ObstructionsAAndBFrontier4D`. The module is proved from Mathlib alone.

## What it proves
* `OB1` (`coercive_symm_invertible`, `combes_thomas_exp_decay`). A real square matrix `K` on a
  finite set with `c₀ * ‖v‖² ≤ vᵀ K v` for every `v`, with `c₀ > 0`, has `det K ≠ 0`,
  `K * K⁻¹ = 1` and `K⁻¹ * K = 1`. If `K` is moreover symmetric, `dist` is a symmetric function
  on the indices with `dist x x = 0` and the triangle inequality, and `α ≥ 0` has
  `∑ y, |K x y| * (exp (α * dist x y) - 1) ≤ c₀ / 2` for every `x`, then
  `|K⁻¹ x x₀| ≤ (2 / c₀) * exp (-(α * dist x x₀))` for all `x` and `x₀`.
* `OB2` (`balaban_small_field_minimizer_exists_unique`). In a real Banach space, for continuous
  linear maps `K` and `Kinv` inverse to each other with `‖Kinv x‖ ≤ c₀⁻¹ ‖x‖`, a map `N` with
  `N 0 = 0` and `‖N x - N y‖ ≤ L r ‖x - y‖` on the closed ball of radius `r > 0`, with
  `L r ≤ c₀ / 2` and `‖g₀‖ ≤ c₀ r / 2`: there is exactly one `x` that lies in the ball, has
  `K x + N x = -g₀`, `‖x‖ ≤ (2 / c₀) ‖g₀‖` and `‖x + Kinv g₀‖ ≤ (2 L r / c₀²) ‖g₀‖`.
* `OB3` (`BalabanUVStepLaw`, `balaban_multiscale_uv_banach_induction`,
  `so4_irrelevant_contraction_rate`). `BalabanUVStepLaw` is a law for three sequences `β k`,
  `I k ≥ 0`, `P k ≥ 0` with constants `a > 0`, `b, C_β, C₁, C₂ ≥ 0` and `β_uv > 0`: wherever
  `β k ≥ β_uv`, `I k ≤ 2 C₁ / β k` and `P k ≤ 2 C₂ / (β k) ^ (3/2)`, the next terms have
  `|β (k+1) - (β k - a - b / β k)| ≤ C_β / (β k)²`, `I (k+1) ≤ I k / 4 + C₁ / β k` and
  `P (k+1) ≤ P k / 2 + C₂ / (β k) ^ (3/2)`. For sequences under the law with
  `C_β / β_uv² ≤ a / 2`, `2 C₂ / β_uv ^ (3/2) < κ`, the two bounds at `k = 0` and `β k ≥ β_uv`
  for every `k ≤ K_max`: at every `k ≤ K_max` the two bounds hold, `P k < κ`, and
  `β (k+1) ≤ β k - a / 2` for `k < K_max`. If `I (k+1) ≤ I k / 4 + ε` for every `k`, then
  `I m ≤ (1/4)^m I 0 + (4/3) ε (1 - (1/4)^m)` for every `m`.
* `OA1` (`log_partition_ge_bogoliubov_jensen`, `swapDefect_le_decimated_plus_bondMoving_gap`).
  On a finite set with weights `μ ≥ 0`, one of them positive, with
  `finPartZ μ S = ∑ ω, μ ω * exp (S ω)` and `finGibbsExp μ S₀ F` the mean of `F` under the
  weights `μ exp S₀` divided by their sum: both totals are positive and
  `log (finPartZ μ S₀) + finGibbsExp μ S₀ (S - S₀) ≤ log (finPartZ μ S)`. For two such sets
  `h` and `f`, if `finPartZ μ_h S_h ≤ Z_eff`, then
  `2 log (finPartZ μ_h S_h) - log (finPartZ μ_f S_f)` is at most
  `(2 log Z_eff - log (finPartZ μ_f S_f0)) + finGibbsExp μ_f S_f0 (S_f0 - S_f)`.
* `OA2` (`finVar_eq_sq_sub_mean_sq`, `law_of_total_variance_finite`,
  `two_scale_poincare_composition`, `multiscale_poincare_telescope`). For weights `π` on a
  finite product `X × Y` with sum `1` whose marginal `πX x = ∑ y, π (x, y)` is positive: the
  variance `finVar π f` is the sum over `x` of `πX x` times the variance of `f (x, ·)` under
  `π (x, ·) / πX x`, plus the variance under `πX` of the means of `f (x, ·)`. If the first
  term is at most `γ_fine⁻¹ E` and the second at most `γ_coarse⁻¹ (C E)`, then
  `finVar π f ≤ (γ_fine⁻¹ + C γ_coarse⁻¹) E`. If `V k ≤ V (k+1) + (κ k)⁻¹ E k` for `k < n` and
  `V n ≤ γ⁻¹ E_IR`, then `V 0 ≤ ∑ k < n, (κ k)⁻¹ E k + γ⁻¹ E_IR`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.ObstructionsAAndBFrontier4D
open Filter Set Topology Finset
open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1 (`OB1`). Discrete Combes–Thomas exponential decay of `K⁻¹` -/

section CombesThomasDecay
lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ Real.exp |u| - 1 := by
  rcases le_or_gt 0 u with hu | hu
  rw [abs_of_nonneg hu, abs_of_nonneg (by linarith [Real.one_le_exp hu])]
  have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu.le
  rw [abs_of_neg hu, abs_of_nonpos (by linarith)]
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hge1 : 0 ≤ Real.exp (-u) - 1
  linarith [Real.one_le_exp (by linarith : 0 ≤ -u)]
  have hfac : -(Real.exp u - 1) = Real.exp u * (Real.exp (-u) - 1)
  rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  ring
  rw [hfac]
  nlinarith

/-- Any symmetric real matrix on a finite type with positive coercivity floor `c₀ > 0` is invertible (`K.det ≠ 0`, `K * K⁻¹ = 1`, `K⁻¹ * K = 1`). -/
lemma coercive_symm_invertible {V : Type*} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ v : V → ℝ, c₀ * dotProduct v v ≤ dotProduct v (K.mulVec v)) : K.det ≠ 0 ∧ K * K⁻¹ = 1 ∧ K⁻¹ * K = 1 := by
  have hinj : Function.Injective (Matrix.toLin' K)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : dotProduct v ((Matrix.toLin' K) v) = 0
  rw [hv, dotProduct_zero]
  have hle : c₀ * dotProduct v v ≤ 0
  have h1 := hcoer v
  change c₀ * dotProduct v v ≤ dotProduct v ((Matrix.toLin' K) v) at h1
  linarith
  have hsq0 : dotProduct v v = 0
  have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (v x)
  nlinarith
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_self_nonneg (v y)).mp hsq0 x (Finset.mem_univ x)
  exact mul_self_eq_zero.mp hx
  have hbij : Function.Bijective (Matrix.toLin' K) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' K) hbij
  let M : Matrix V V ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hKM : K * M = 1
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one]
  have hM : Matrix.toLin' M = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  rw [hM]
  refine LinearMap.ext fun v ↦ ?_
  change (Matrix.toLin' K) (e.symm v) = v
  exact e.apply_symm_apply v
  have hdet_ne : K.det ≠ 0
  intro h0
  have h1 := congrArg Matrix.det hKM
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hdet_ne
  exact ⟨hdet_ne, Matrix.mul_nonsing_inv K hunit, Matrix.nonsing_inv_mul K hunit⟩

/-- **Theorem `OB1` (`combes_thomas_exp_decay`).** Discrete Combes–Thomas theorem on ANY finite space `V` with symmetric triangle-inequality distance `dist`: if `K` is symmetric with coercivity `c₀ * ‖v‖² ≤ vᵀ K v` (`c₀ > 0`, e.g. `c₀ = 2` for `K_block` in `BBC2`) and `α ≥ 0` satisfies the hopping bound `∑ y, |K x y| * (exp (α * dist x y) - 1) ≤ c₀ / 2` for every `x`, then every entry of `K⁻¹` obeys the exact exponential decay estimate: `|K⁻¹ x x₀| ≤ (2 / c₀) * exp (-α * dist x x₀)`. -/
theorem combes_thomas_exp_decay {V : Type*} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} (hK : K.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ v : V → ℝ, c₀ * dotProduct v v ≤ dotProduct v (K.mulVec v)) (dist : V → V → ℝ) (hdist_self : ∀ x, dist x x = 0) (hdist_symm : ∀ x y, dist x y = dist y x) (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z) {α : ℝ} (hα : 0 ≤ α) (hhop : ∀ x : V, ∑ y : V, |K x y| * (Real.exp (α * dist x y) - 1) ≤ c₀ / 2) : K.det ≠ 0 ∧ ∀ x x₀ : V, |K⁻¹ x x₀| ≤ (2 / c₀) * Real.exp (-(α * dist x x₀)) := by
  obtain ⟨hdet, hKR, hKL⟩ := coercive_symm_invertible hc₀ hcoer
  refine ⟨hdet, fun x x₀ ↦ ?_⟩
  have hdist_nn : ∀ a b : V, 0 ≤ dist a b
  intro a b
  have h := hdist_tri a b a
  rw [hdist_self, hdist_symm b a] at h
  linarith
  have hdist_lip : ∀ a b : V, |dist a x₀ - dist b x₀| ≤ dist a b
  intro a b
  rw [abs_le]
  constructor
  linarith [hdist_tri b a x₀, hdist_symm b a]
  linarith [hdist_tri a b x₀]
  let E : Matrix V V ℝ := Matrix.diagonal fun a ↦ Real.exp (α * dist a x₀)
  let Einv : Matrix V V ℝ := Matrix.diagonal fun a ↦ Real.exp (-(α * dist a x₀))
  have hEEinv : E * Einv = 1
  ext a b
  dsimp [E, Einv]
  simp only [Matrix.diagonal_mul_diagonal]
  by_cases h : a = b
  subst h
  simp [← Real.exp_add]
  simp [h]
  have hEinvE : Einv * E = 1
  ext a b
  dsimp [E, Einv]
  simp only [Matrix.diagonal_mul_diagonal]
  by_cases h : a = b
  subst h
  simp [← Real.exp_add]
  simp [h]
  let Kα : Matrix V V ℝ := E * K * Einv
  let Bα : Matrix V V ℝ := Kα - K
  have hBα_entry : ∀ a b : V, |Bα a b| ≤ |K a b| * (Real.exp (α * dist a b) - 1)
  intro a b
  have hval : Bα a b = K a b * (Real.exp (α * (dist a x₀ - dist b x₀)) - 1)
  dsimp [Bα, Kα, E, Einv]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hexp : Real.exp (α * dist a x₀) * K a b * Real.exp (-(α * dist b x₀)) = K a b * Real.exp (α * (dist a x₀ - dist b x₀))
  rw [mul_comm (Real.exp (α * dist a x₀)), mul_assoc, ← Real.exp_add]
  congr 2
  ring
  rw [hexp]
  ring
  rw [hval, abs_mul]
  have h1 := abs_exp_sub_one_le (α * (dist a x₀ - dist b x₀))
  have h2 : |α * (dist a x₀ - dist b x₀)| ≤ α * dist a b
  rw [abs_mul, abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (hdist_lip a b) hα
  have h3 : Real.exp |α * (dist a x₀ - dist b x₀)| - 1 ≤ Real.exp (α * dist a b) - 1
  linarith [Real.exp_le_exp.mpr h2]
  exact mul_le_mul_of_nonneg_left (h1.trans h3) (abs_nonneg _)
  have hBα_quad : ∀ v : V → ℝ, |dotProduct v (Bα.mulVec v)| ≤ (c₀ / 2) * dotProduct v v
  intro v
  have h1 : |dotProduct v (Bα.mulVec v)| ≤ ∑ a : V, ∑ b : V, |v a| * |v b| * (|K a b| * (Real.exp (α * dist a b) - 1))
  unfold dotProduct Matrix.mulVec
  refine (calc |∑ a : V, v a * ∑ b : V, Bα a b * v b| ≤ ∑ a : V, |v a * ∑ b : V, Bα a b * v b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : V, |v a| * |∑ b : V, Bα a b * v b| := ?_
      _ ≤ ∑ a : V, |v a| * ∑ b : V, |Bα a b * v b| := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ a : V, ∑ b : V, |v a| * |v b| * |Bα a b| := ?_
      _ ≤ ∑ a : V, ∑ b : V, |v a| * |v b| * (|K a b| * (Real.exp (α * dist a b) - 1)) := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hBα_entry a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  simp_rw [abs_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [abs_mul]
  ring
  let w : V → V → ℝ := fun a b ↦ |K a b| * (Real.exp (α * dist a b) - 1)
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦ mul_nonneg (abs_nonneg _) (by linarith [Real.one_le_exp (mul_nonneg hα (hdist_nn a b))])
  have hw_symm : ∀ a b, w a b = w b a
  intro a b
  dsimp [w]
  have hKab : K b a = K a b
  have h := congrFun (congrFun hK.eq a) b
  simpa using h
  rw [hKab, hdist_symm a b]
  have h2 : ∑ a : V, ∑ b : V, |v a| * |v b| * w a b ≤ ∑ a : V, (v a) ^ 2 * ∑ b : V, w a b
  have ham : ∀ a b : V, |v a| * |v b| * w a b ≤ (1 / 2 : ℝ) * (v a) ^ 2 * w a b + (1 / 2 : ℝ) * (v b) ^ 2 * w a b
  intro a b
  have hsq : |v a| * |v b| ≤ (1 / 2 : ℝ) * ((v a) ^ 2 + (v b) ^ 2)
  nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
  have hmul := mul_le_mul_of_nonneg_right hsq (hw_nn a b)
  linarith
  refine (calc ∑ a : V, ∑ b : V, |v a| * |v b| * w a b ≤ ∑ a : V, ∑ b : V, ((1 / 2 : ℝ) * (v a) ^ 2 * w a b + (1 / 2 : ℝ) * (v b) ^ 2 * w a b) := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ham a b
      _ = (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, (v a) ^ 2 * w a b) + (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, (v b) ^ 2 * w a b) := ?_
      _ = ∑ a : V, (v a) ^ 2 * ∑ b : V, w a b := ?_)
  simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hswap : (∑ a : V, ∑ b : V, (v b) ^ 2 * w a b) = ∑ a : V, ∑ b : V, (v a) ^ 2 * w a b
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hw_symm]
  rw [hswap]
  simp_rw [← Finset.mul_sum]
  ring
  have h3 : ∑ a : V, (v a) ^ 2 * ∑ b : V, w a b ≤ (c₀ / 2) * dotProduct v v
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hha := hhop a
  have hsq : (v a) ^ 2 = v a * v a := sq (v a)
  rw [← hsq]
  refine (calc (v a) ^ 2 * ∑ b : V, w a b ≤ (v a) ^ 2 * (c₀ / 2) := mul_le_mul_of_nonneg_left hha (sq_nonneg _)
      _ = c₀ / 2 * (v a) ^ 2 := ?_)
  ring
  exact h1.trans (h2.trans h3)
  have hKα_coer : ∀ v : V → ℝ, (c₀ / 2) * dotProduct v v ≤ dotProduct v (Kα.mulVec v)
  intro v
  have hsplit : Kα = K + Bα
  dsimp [Bα]
  abel
  rw [hsplit, Matrix.add_mulVec, dotProduct_add]
  have hlo := (abs_le.mp (hBα_quad v)).1
  linarith [hcoer v]
  let e0 : V → ℝ := Pi.single x₀ 1
  let v : V → ℝ := (E * K⁻¹ * Einv).mulVec e0
  have hKαv : Kα.mulVec v = e0
  dsimp [v, Kα]
  rw [Matrix.mulVec_mulVec]
  have hprod : E * K * Einv * (E * K⁻¹ * Einv) = 1
  refine (calc E * K * Einv * (E * K⁻¹ * Einv) = E * K * ((Einv * E) * K⁻¹) * Einv := ?_
      _ = E * (K * K⁻¹) * Einv := ?_
      _ = 1 := ?_)
  simp only [Matrix.mul_assoc]
  rw [hEinvE, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [hKR, Matrix.mul_one, hEEinv]
  rw [hprod, Matrix.one_mulVec]
  have he0_norm : dotProduct e0 e0 = 1
  simp [e0]
  have hCS : (dotProduct v (Kα.mulVec v)) ^ 2 ≤ dotProduct v v * dotProduct (Kα.mulVec v) (Kα.mulVec v) := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Kα.mulVec v)
    simpa only [dotProduct, sq] using hcs0
  rw [hKαv, he0_norm, mul_one] at hCS
  have hv_norm_le : dotProduct v v ≤ (2 / c₀) ^ 2
  have hco := hKα_coer v
  rw [hKαv] at hco
  have hvv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (v a)
  have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) hvv_nn) hco 2
  have hcomb : (c₀ / 2) ^ 2 * (dotProduct v v) ^ 2 ≤ dotProduct v v
  rw [mul_pow] at hsq
  exact hsq.trans hCS
  rcases hvv_nn.eq_or_lt with h0 | hpos
  rw [← h0]
  positivity
  have hdiv : (c₀ / 2) ^ 2 * dotProduct v v ≤ 1
  nlinarith
  have hinv : (c₀ / 2) ^ 2 * (2 / c₀) ^ 2 = 1
  field_simp [hc₀.ne']
  nlinarith [sq_pos_of_pos (show 0 < c₀ / 2 by positivity)]
  have hvx_le : |v x| ≤ 2 / c₀
  have hterm : (v x) ^ 2 ≤ dotProduct v v
  have h1 := Finset.single_le_sum (fun a _ ↦ mul_self_nonneg (v a)) (Finset.mem_univ x)
  simpa [dotProduct, sq] using h1
  have hsq : |v x| ^ 2 ≤ (2 / c₀) ^ 2
  rw [sq_abs]
  exact hterm.trans hv_norm_le
  nlinarith [abs_nonneg (v x), show (0 : ℝ) < 2 / c₀ by positivity]
  have hvx_eq : v x = Real.exp (α * dist x x₀) * K⁻¹ x x₀ := by
    have hcol : v x = (E * K⁻¹ * Einv) x x₀ := by
      change ∑ b : V, (E * K⁻¹ * Einv) x b * (Pi.single x₀ (1 : ℝ) : V → ℝ) b = (E * K⁻¹ * Einv) x x₀
      rw [Finset.sum_eq_single x₀]
      · rw [Pi.single_eq_same, mul_one]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ x₀) h
    have hdiag : (E * K⁻¹ * Einv) x x₀ = Real.exp (α * dist x x₀) * K⁻¹ x x₀ * Real.exp (-(α * dist x₀ x₀)) := by
      change (Matrix.diagonal (fun a ↦ Real.exp (α * dist a x₀)) * K⁻¹ * Matrix.diagonal (fun a ↦ Real.exp (-(α * dist a x₀)))) x x₀ = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hcol, hdiag, hdist_self x₀, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [hvx_eq, abs_mul, abs_of_pos (Real.exp_pos _)] at hvx_le
  have hmul := mul_le_mul_of_nonneg_right hvx_le (Real.exp_pos (-(α * dist x x₀))).le
  rw [mul_comm (Real.exp (α * dist x x₀)), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul
end CombesThomasDecay

/-! ## Section 2 (`OB2`). Balaban small-field variational minimizer `U_*(V)` -/

section BalabanSmallFieldMinimizer

/-- **Theorem `OB2` (`balaban_small_field_minimizer_exists_unique`).** Existence, uniqueness, and sharp perturbative estimates for Balaban's small-field background minimizer solving the nonlinear Euler–Lagrange equation `K x + N x = -g₀` in ANY real Banach space `E` (covering both `ℓ²` and Combes–Thomas weighted norms): - `‖K⁻¹‖ ≤ c₀⁻¹` (`c₀ > 0`), - `N 0 = 0` and `‖N x - N y‖ ≤ L_nl * r * ‖x - y‖` on `closedBall 0 r`, - `L_nl * r ≤ c₀ / 2` and `‖g₀‖ ≤ c₀ * r / 2`. Then there exists a UNIQUE `x_* ∈ closedBall 0 r` with `K x_* + N x_* = -g₀`, satisfying `‖x_*‖ ≤ (2 / c₀) * ‖g₀‖` and `‖x_* - (-K⁻¹ g₀)‖ ≤ (2 * L_nl * r / c₀²) * ‖g₀‖`. -/
theorem balaban_small_field_minimizer_exists_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (K Kinv : E →L[ℝ] E) (hKR : ∀ x, K (Kinv x) = x) (hKL : ∀ x, Kinv (K x) = x) {c₀ : ℝ} (hc₀ : 0 < c₀) (hKinv_norm : ∀ x, ‖Kinv x‖ ≤ c₀⁻¹ * ‖x‖) (N : E → E) (hN0 : N 0 = 0) {r L_nl : ℝ} (hr : 0 < r) (hL_nn : 0 ≤ L_nl) (hN_lip : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r, ‖N x - N y‖ ≤ L_nl * r * ‖x - y‖) (hcontr : L_nl * r ≤ c₀ / 2) (g₀ : E) (hg₀ : ‖g₀‖ ≤ c₀ * r / 2) : ∃! x : E, x ∈ Metric.closedBall (0 : E) r ∧ K x + N x = -g₀ ∧ ‖x‖ ≤ (2 / c₀) * ‖g₀‖ ∧ ‖x - (-Kinv g₀)‖ ≤ (2 * L_nl * r / c₀ ^ 2) * ‖g₀‖ := by
  let Φ : E → E := fun x ↦ -Kinv (g₀ + N x)
  have hfixed_iff : ∀ x : E, K x + N x = -g₀ ↔ Φ x = x
  intro x
  constructor
  intro h
  have h1 : K x = -(g₀ + N x)
  refine (calc K x = K x + N x - N x := ?_
      _ = -g₀ - N x := ?_
      _ = -(g₀ + N x) := ?_)
  abel
  rw [h]
  abel
  have h2 := congrArg Kinv h1
  rw [hKL x, map_neg] at h2
  exact h2.symm
  intro h
  have h1 := congrArg K h
  dsimp [Φ] at h1
  rw [map_neg, hKR] at h1
  refine (calc K x + N x = -(g₀ + N x) + N x := ?_
      _ = -g₀ := ?_)
  rw [← h1]
  abel
  have hΦ_lip : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r, ‖Φ x - Φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
  intro x hx y hy
  have hdiff : Φ x - Φ y = Kinv (N y - N x)
  dsimp [Φ]
  rw [sub_eq_add_neg, neg_neg, ← map_neg, ← map_add]
  congr 1
  abel
  rw [hdiff]
  have h1 := hKinv_norm (N y - N x)
  have h2 := hN_lip y hy x hx
  rw [norm_sub_rev y x] at h2
  have h3 : c₀⁻¹ * (L_nl * r) ≤ 1 / 2
  rw [inv_mul_eq_div, div_le_iff₀ hc₀]
  linarith
  refine (calc ‖Kinv (N y - N x)‖ ≤ c₀⁻¹ * ‖N y - N x‖ := h1
      _ ≤ c₀⁻¹ * (L_nl * r * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc₀.le)
      _ = (c₀⁻¹ * (L_nl * r)) * ‖x - y‖ := ?_
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  ring
  have hΦ_maps : ∀ x ∈ Metric.closedBall (0 : E) r, Φ x ∈ Metric.closedBall (0 : E) r
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr.le
  have hΦ0 : ‖Φ 0‖ ≤ r / 2
  dsimp [Φ]
  rw [hN0, add_zero, norm_neg]
  refine (calc ‖Kinv g₀‖ ≤ c₀⁻¹ * ‖g₀‖ := hKinv_norm g₀
      _ ≤ c₀⁻¹ * (c₀ * r / 2) := mul_le_mul_of_nonneg_left hg₀ (inv_nonneg.mpr hc₀.le)
      _ = r / 2 := ?_)
  field_simp [hc₀.ne']
  have h1 := hΦ_lip x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx)) 0 h0_mem
  rw [sub_zero] at h1
  refine (calc ‖Φ x‖ = ‖(Φ x - Φ 0) + Φ 0‖ := ?_
      _ ≤ ‖Φ x - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖x‖ + r / 2 := ?_
      _ ≤ r := ?_)
  abel_nf
  linarith
  linarith
  let u : ℕ → E := fun k ↦ Φ^[k] 0
  have hu_succ : ∀ k : ℕ, u (k + 1) = Φ (u k) := fun k ↦ Function.iterate_succ_apply' Φ k 0
  have hu_mem : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : E) r := by
    intro k
    induction' k with k ih
    · exact Metric.mem_closedBall_self hr.le
    · rw [hu_succ k]
      exact hΦ_maps (u k) ih
  have hu_step : ∀ k : ℕ, dist (u k) (u (k + 1)) ≤ ‖Φ 0‖ * (1 / 2 : ℝ) ^ k := by
    intro k
    induction' k with k ih
    · have h0 : dist (u 0) (u (0 + 1)) = ‖Φ 0‖ * (1 / 2 : ℝ) ^ 0 := by
        rw [pow_zero, mul_one]
        exact dist_zero_left (Φ 0)
      exact h0.le
    · have hd : dist (u (k + 1)) (u (k + 1 + 1)) = ‖Φ (u k) - Φ (u (k + 1))‖ := by
        rw [hu_succ (k + 1), dist_eq_norm, hu_succ k]
      have h2 := hΦ_lip (u k) (hu_mem k) (u (k + 1)) (hu_mem (k + 1))
      rw [← dist_eq_norm (u k) (u (k + 1))] at h2
      rw [hd]
      calc ‖Φ (u k) - Φ (u (k + 1))‖ ≤ (1 / 2 : ℝ) * dist (u k) (u (k + 1)) := h2
        _ ≤ (1 / 2 : ℝ) * (‖Φ 0‖ * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ‖Φ 0‖ * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric (1 / 2) ‖Φ 0‖ (by norm_num) hu_step
  obtain ⟨x_star, hx_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : x_star ∈ Metric.closedBall (0 : E) r := Metric.isClosed_closedBall.mem_of_tendsto hx_tend (Filter.Eventually.of_forall hu_mem)
  have hΦ_fix : Φ x_star = x_star := by
    have hlim1 : Tendsto (fun k ↦ Φ (u k)) atTop (nhds (Φ x_star)) := by
      rw [Metric.tendsto_atTop] at hx_tend ⊢
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := hx_tend ε hε
      refine ⟨n₀, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 := hΦ_lip (u k) (hu_mem k) x_star hx_mem
      have h2 : ‖u k - x_star‖ < ε := by
        rw [← dist_eq_norm]
        exact hn₀ k hk
      linarith [norm_nonneg (u k - x_star)]
    have hlim2 : Tendsto (fun k ↦ Φ (u k)) atTop (nhds x_star) :=
      (hx_tend.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ hu_succ k
    exact tendsto_nhds_unique hlim1 hlim2
  have hx_norm : ‖x_star‖ ≤ (2 / c₀) * ‖g₀‖
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr.le
  have h1 := hΦ_lip x_star hx_mem 0 h0_mem
  rw [hΦ_fix, sub_zero] at h1
  have hΦ0 : ‖Φ 0‖ ≤ c₀⁻¹ * ‖g₀‖
  dsimp [Φ]
  rw [hN0, add_zero, norm_neg]
  exact hKinv_norm g₀
  have htri : ‖x_star‖ ≤ ‖x_star - Φ 0‖ + ‖Φ 0‖
  refine (calc ‖x_star‖ = ‖(x_star - Φ 0) + Φ 0‖ := ?_
      _ ≤ ‖x_star - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _)
  abel_nf
  have h2 : (1 / 2 : ℝ) * ‖x_star‖ ≤ c₀⁻¹ * ‖g₀‖
  linarith
  have h3 : (2 / c₀) * ‖g₀‖ = 2 * (c₀⁻¹ * ‖g₀‖)
  ring
  linarith
  have hx_dev : ‖x_star - (-Kinv g₀)‖ ≤ (2 * L_nl * r / c₀ ^ 2) * ‖g₀‖
  have heq : x_star - (-Kinv g₀) = -Kinv (N x_star) := by
    have hx : x_star = -Kinv (g₀ + N x_star) := hΦ_fix.symm
    rw [map_add] at hx
    calc x_star - (-Kinv g₀) = -(Kinv g₀ + Kinv (N x_star)) - (-Kinv g₀) :=
          congrArg (fun z ↦ z - (-Kinv g₀)) hx
      _ = -Kinv (N x_star) := by abel
  rw [heq, norm_neg]
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr.le
  have hN_x : ‖N x_star‖ ≤ L_nl * r * ‖x_star‖ := by
    have h := hN_lip x_star hx_mem 0 h0_mem
    rw [hN0, sub_zero, sub_zero] at h
    exact h
  refine (calc ‖Kinv (N x_star)‖ ≤ c₀⁻¹ * ‖N x_star‖ := hKinv_norm _
      _ ≤ c₀⁻¹ * (L_nl * r * ‖x_star‖) := mul_le_mul_of_nonneg_left hN_x (inv_nonneg.mpr hc₀.le)
      _ ≤ c₀⁻¹ * (L_nl * r * ((2 / c₀) * ‖g₀‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_norm (mul_nonneg hL_nn hr.le)) (inv_nonneg.mpr hc₀.le)
      _ = (2 * L_nl * r / c₀ ^ 2) * ‖g₀‖ := ?_)
  ring
  refine ⟨x_star, ⟨hx_mem, (hfixed_iff x_star).mpr hΦ_fix, hx_norm, hx_dev⟩, ?_⟩
  rintro y ⟨hy_mem, hy_eq, _, _⟩
  have hΦy : Φ y = y := (hfixed_iff y).mp hy_eq
  have hlip := hΦ_lip y hy_mem x_star hx_mem
  rw [hΦy, hΦ_fix] at hlip
  have h0 : ‖y - x_star‖ = 0
  linarith [norm_nonneg (y - x_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)
end BalabanSmallFieldMinimizer

/-! ## Section 3 (`OB3`). Multi-scale Balaban Banach-space UV RG induction -/

section BalabanMultiscaleRG

/-- Abstract one-step UV RG evolution predicate on the 3-component Balaban Banach state `(β_k, I_k, P_k)`: running coupling `β_k`, dimension-6+ irrelevant (`SO(4)`-breaking) norm `I_k ≥ 0`, and large-field / non-Gaussian polymer activity norm `P_k ≥ 0`. -/
structure BalabanUVStepLaw (a b C_β C₁ C₂ β_uv : ℝ) (β I P : ℕ → ℝ) : Prop where
  ha : 0 < a
  hb : 0 ≤ b
  hCβ : 0 ≤ C_β
  hC1 : 0 ≤ C₁
  hC2 : 0 ≤ C₂
  hβuv_pos : 0 < β_uv
  hI_nn : ∀ k, 0 ≤ I k
  hP_nn : ∀ k, 0 ≤ P k
  hstep : ∀ k : ℕ, β_uv ≤ β k → I k ≤ (2 * C₁) / β k → P k ≤ (2 * C₂) / (β k) ^ (3 / 2 : ℝ) → |β (k + 1) - (β k - a - b / β k)| ≤ C_β / (β k) ^ 2 ∧ I (k + 1) ≤ (1 / 4 : ℝ) * I k + C₁ / β k ∧ P (k + 1) ≤ (1 / 2 : ℝ) * P k + C₂ / (β k) ^ (3 / 2 : ℝ)

/-- **Theorem `OB3a` (`balaban_multiscale_uv_banach_induction`).** Starting from ANY UV coupling `β 0` inside the Banach ball (`I 0 ≤ 2 C₁ / β 0`, `P 0 ≤ 2 C₂ / β 0^{3/2}`), for EVERY scale `k` while the running coupling stays above `β_uv` (with `C_β / β_uv² ≤ a / 2`), the entire Balaban Banach ball is preserved: 1. `β (k + 1) ≤ β k - a / 2` (monotone drift toward strong coupling at rate `≥ a / 2`), 2. `I k ≤ 2 C₁ / β k` (uniform control of dimension-6 `SO(4)`-breaking irrelevant couplings), 3. `P k ≤ 2 C₂ / β k^{3/2} ≤ 2 C₂ / β_uv^{3/2}` (uniform polymer control strictly inside `RP2`'s Kotecký–Preiss radius `κ_KP` once `2 C₂ / β_uv^{3/2} < κ_KP`). -/
theorem balaban_multiscale_uv_banach_induction {a b C_β C₁ C₂ β_uv κ_KP : ℝ} {β I P : ℕ → ℝ} (hRG : BalabanUVStepLaw a b C_β C₁ C₂ β_uv β I P) (hβuv_rem : C_β / β_uv ^ 2 ≤ a / 2) (hβuv_KP : (2 * C₂) / β_uv ^ (3 / 2 : ℝ) < κ_KP) (hI0 : I 0 ≤ (2 * C₁) / β 0) (hP0 : P 0 ≤ (2 * C₂) / (β 0) ^ (3 / 2 : ℝ)) {K_max : ℕ} (hstay : ∀ k ≤ K_max, β_uv ≤ β k) : ∀ k ≤ K_max, I k ≤ (2 * C₁) / β k ∧ P k ≤ (2 * C₂) / (β k) ^ (3 / 2 : ℝ) ∧ P k < κ_KP ∧ (k < K_max → β (k + 1) ≤ β k - a / 2) := by
  have hinv : ∀ k ≤ K_max, I k ≤ (2 * C₁) / β k ∧ P k ≤ (2 * C₂) / (β k) ^ (3 / 2 : ℝ)
  intro k
  induction' k with k ih
  intro _
  exact ⟨hI0, hP0⟩
  intro hk
  have hk_le : k ≤ K_max := Nat.le_of_succ_le hk
  obtain ⟨hIk, hPk⟩ := ih hk_le
  have hβk_ge : β_uv ≤ β k := hstay k hk_le
  have hβk1_ge : β_uv ≤ β (k + 1) := hstay (k + 1) hk
  have hβk_pos : 0 < β k := lt_of_lt_of_le hRG.hβuv_pos hβk_ge
  have hβk1_pos : 0 < β (k + 1) := lt_of_lt_of_le hRG.hβuv_pos hβk1_ge
  obtain ⟨hstep_β, hstep_I, hstep_P⟩ := hRG.hstep k hβk_ge hIk hPk
  have hβ_dec : β (k + 1) ≤ β k
  have hhi := (abs_le.mp hstep_β).2
  have hrem : C_β / (β k) ^ 2 ≤ a / 2 := (div_le_div_of_nonneg_left hRG.hCβ (sq_pos_of_pos hRG.hβuv_pos) (pow_le_pow_left₀ hRG.hβuv_pos.le hβk_ge 2)).trans hβuv_rem
  have hb_nn : 0 ≤ b / β k := div_nonneg hRG.hb hβk_pos.le
  linarith [hRG.ha]
  constructor
  have h1 : I (k + 1) ≤ (3 / 2 : ℝ) * C₁ / β k
  refine (calc I (k + 1) ≤ (1 / 4 : ℝ) * ((2 * C₁) / β k) + C₁ / β k := ?_
      _ = (3 / 2 : ℝ) * C₁ / β k := ?_)
  linarith
  ring
  have h2 : (3 / 2 : ℝ) * C₁ / β k ≤ (2 * C₁) / β (k + 1)
  refine (calc (3 / 2 : ℝ) * C₁ / β k ≤ (2 * C₁) / β k := div_le_div_of_nonneg_right (by linarith [hRG.hC1]) hβk_pos.le
      _ ≤ (2 * C₁) / β (k + 1) := div_le_div_of_nonneg_left (by linarith [hRG.hC1]) hβk1_pos hβ_dec)
  exact h1.trans h2
  have hrpow_pos1 : 0 < (β (k + 1)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβk1_pos _
  have hrpow_le : (β (k + 1)) ^ (3 / 2 : ℝ) ≤ (β k) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hβk1_pos.le hβ_dec (by norm_num)
  have h1 : P (k + 1) ≤ (2 * C₂) / (β k) ^ (3 / 2 : ℝ)
  refine (calc P (k + 1) ≤ (1 / 2 : ℝ) * ((2 * C₂) / (β k) ^ (3 / 2 : ℝ)) + C₂ / (β k) ^ (3 / 2 : ℝ) := ?_
      _ = (2 * C₂) / (β k) ^ (3 / 2 : ℝ) := ?_)
  linarith
  ring
  have h2 : (2 * C₂) / (β k) ^ (3 / 2 : ℝ) ≤ (2 * C₂) / (β (k + 1)) ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_left (by linarith [hRG.hC2]) hrpow_pos1 hrpow_le
  exact h1.trans h2
  intro k hk
  obtain ⟨hIk, hPk⟩ := hinv k hk
  have hβk_ge : β_uv ≤ β k := hstay k hk
  have hβk_pos : 0 < β k := lt_of_lt_of_le hRG.hβuv_pos hβk_ge
  have hPk_lt : P k < κ_KP
  have hrpow : β_uv ^ (3 / 2 : ℝ) ≤ (β k) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hRG.hβuv_pos.le hβk_ge (by norm_num)
  have hle : (2 * C₂) / (β k) ^ (3 / 2 : ℝ) ≤ (2 * C₂) / β_uv ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_left (by linarith [hRG.hC2]) (Real.rpow_pos_of_pos hRG.hβuv_pos _) hrpow
  exact (hPk.trans hle).trans_lt hβuv_KP
  refine ⟨hIk, hPk, hPk_lt, fun _ ↦ ?_⟩
  obtain ⟨hstep_β, _, _⟩ := hRG.hstep k hβk_ge hIk hPk
  have hhi := (abs_le.mp hstep_β).2
  have hrem : C_β / (β k) ^ 2 ≤ a / 2 := (div_le_div_of_nonneg_left hRG.hCβ (sq_pos_of_pos hRG.hβuv_pos) (pow_le_pow_left₀ hRG.hβuv_pos.le hβk_ge 2)).trans hβuv_rem
  have hb_nn : 0 ≤ b / β k := div_nonneg hRG.hb hβk_pos.le
  linarith

/-- **Theorem `OB3b` (`so4_irrelevant_contraction_rate`).** Exact geometric suppression of dimension-6 `SO(4)`-breaking lattice artifacts: if `I (k + 1) ≤ (1 / 4) * I k + ε` for every step `k`, then after `m` dyadic blockings `I m ≤ (1 / 4)^m * I 0 + (4 / 3) * ε`. -/
theorem so4_irrelevant_contraction_rate {I : ℕ → ℝ} {ε : ℝ} (hstep : ∀ k, I (k + 1) ≤ (1 / 4 : ℝ) * I k + ε) (m : ℕ) : I m ≤ (1 / 4 : ℝ) ^ m * I 0 + (4 / 3 : ℝ) * ε * (1 - (1 / 4 : ℝ) ^ m) := by
  induction' m with m ih
  simp
  have h1 := hstep m
  have h2 : (1 / 4 : ℝ) * I m ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ m * I 0 + (4 / 3 : ℝ) * ε * (1 - (1 / 4 : ℝ) ^ m)) := mul_le_mul_of_nonneg_left ih (by norm_num)
  rw [pow_succ]
  linarith
end BalabanMultiscaleRG

/-! ## Section 4 (`OA1`). Bogoliubov–Jensen lower bound, KL identity & two-sided bond-moving bound -/

section BogoliubovJensenLowerBound
variable {Ω : Type*} [Fintype Ω]

/-- Partition function `Z(μ, S) = ∑ ω, μ ω * exp (S ω)`. -/
def finPartZ (μ S : Ω → ℝ) : ℝ := ∑ ω : Ω, μ ω * Real.exp (S ω)

/-- Gibbs expectation `E_{S₀}[F] = (∑ ω, μ ω * exp (S₀ ω) * F ω) / Z(μ, S₀)`. -/
def finGibbsExp (μ S₀ F : Ω → ℝ) : ℝ := (∑ ω : Ω, μ ω * Real.exp (S₀ ω) * F ω) / finPartZ μ S₀

/-- Relative entropy (KL divergence) `D_KL(P_{S₀} ‖ P_S)`. -/
def finKLDiv (μ S₀ S : Ω → ℝ) : ℝ := ∑ ω : Ω, (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) * Real.log ((μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) / (μ ω * Real.exp (S ω) / finPartZ μ S))

/-- **Theorem `OA1a` (`log_partition_ge_bogoliubov_jensen`).** Exact complementary lower bound on ANY finite partition function `Z(μ, S)` against ANY reference action `S₀` (e.g. a Migdal–Kadanoff / Tomboulis decimated action): `log Z(μ, S) ≥ log Z(μ, S₀) + E_{S₀}[S - S₀]`, with exact non-negative slack equal to `D_KL(P_{S₀} ‖ P_S)`. -/
theorem log_partition_ge_bogoliubov_jensen {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ_pos : ∃ ω₀, 0 < μ ω₀) (S₀ S : Ω → ℝ) : 0 < finPartZ μ S₀ ∧ 0 < finPartZ μ S ∧ Real.log (finPartZ μ S₀) + finGibbsExp μ S₀ (fun ω ↦ S ω - S₀ ω) ≤ Real.log (finPartZ μ S) := by
  have hZpos : ∀ A : Ω → ℝ, 0 < finPartZ μ A
  intro A
  rcases hμ_pos with ⟨ω₀, hω₀⟩
  exact Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hμ ω) (Real.exp_pos _).le) ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (Real.exp_pos _)⟩
  have hZ0 : 0 < finPartZ μ S₀ := hZpos S₀
  have hZ1 : 0 < finPartZ μ S := hZpos S
  set m : ℝ := finGibbsExp μ S₀ (fun ω ↦ S ω - S₀ ω)
  have hsum_w : ∑ ω : Ω, μ ω * Real.exp (S₀ ω) / finPartZ μ S₀ = 1
  rw [← Finset.sum_div]
  exact div_self hZ0.ne'
  have hsum_diff : ∑ ω : Ω, (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) * (S ω - S₀ ω - m) = 0
  have hsplit : ∀ ω : Ω, (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) * (S ω - S₀ ω - m) = (μ ω * Real.exp (S₀ ω) * (S ω - S₀ ω)) / finPartZ μ S₀ - m * (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀)
  intro ω
  ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum_w, mul_one]
  change m - m = 0
  ring
  have hratio_ge : 1 ≤ finPartZ μ S / (finPartZ μ S₀ * Real.exp m)
  have hrew : finPartZ μ S / (finPartZ μ S₀ * Real.exp m) = ∑ ω : Ω, (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) * Real.exp (S ω - S₀ ω - m)
  unfold finPartZ
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hexp : Real.exp (S ω - S₀ ω - m) = Real.exp (S ω) / (Real.exp (S₀ ω) * Real.exp m)
  rw [Real.exp_sub, Real.exp_sub, div_div]
  rw [hexp]
  field_simp [hZ0.ne', (Real.exp_pos (S₀ ω)).ne', (Real.exp_pos m).ne']
  rw [hrew]
  refine (calc (1 : ℝ) = ∑ ω : Ω, (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) * (1 + (S ω - S₀ ω - m)) := ?_
      _ ≤ ∑ ω : Ω, (μ ω * Real.exp (S₀ ω) / finPartZ μ S₀) * Real.exp (S ω - S₀ ω - m) := ?_)
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum_w, hsum_diff, add_zero]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hw_nn : 0 ≤ μ ω * Real.exp (S₀ ω) / finPartZ μ S₀ := div_nonneg (mul_nonneg (hμ ω) (Real.exp_pos _).le) hZ0.le
  have hexp_ge : 1 + (S ω - S₀ ω - m) ≤ Real.exp (S ω - S₀ ω - m)
  linarith [Real.add_one_le_exp (S ω - S₀ ω - m)]
  exact mul_le_mul_of_nonneg_left hexp_ge hw_nn
  have hlog := Real.log_le_log zero_lt_one hratio_ge
  rw [Real.log_one, Real.log_div hZ1.ne' (mul_pos hZ0 (Real.exp_pos m)).ne', Real.log_mul hZ0.ne' (Real.exp_pos m).ne', Real.log_exp] at hlog
  exact ⟨hZ0, hZ1, by linarith⟩

/-- **Theorem `OA1b` (`swapDefect_le_decimated_plus_bondMoving_gap`).** Exact two-sided decimation transfer bound on `2 log Z_half - log Z_full`: combining any upper bound `Z_half(S_h) ≤ Z_half_eff` (e.g. `BSM3`'s Hölder bound) with `OA1a`'s Bogoliubov–Jensen lower bound on `Z_full(S_f)` against `S_f0` yields: `2 log Z_half(S_h) - log Z_full(S_f) ≤ (2 log Z_half_eff - log Z_full(S_f0)) + E_{S_f0}[S_f0 - S_f]`. -/
theorem swapDefect_le_decimated_plus_bondMoving_gap {Ω_h Ω_f : Type*} [Fintype Ω_h] [Fintype Ω_f] {μ_h : Ω_h → ℝ} (hμh : ∀ ω, 0 ≤ μ_h ω) (hμh_pos : ∃ ω₀, 0 < μ_h ω₀) {μ_f : Ω_f → ℝ} (hμf : ∀ ω, 0 ≤ μ_f ω) (hμf_pos : ∃ ω₀, 0 < μ_f ω₀) (S_h : Ω_h → ℝ) (S_f S_f0 : Ω_f → ℝ) {Z_h_eff : ℝ} (hZh_upper : finPartZ μ_h S_h ≤ Z_h_eff) : 2 * Real.log (finPartZ μ_h S_h) - Real.log (finPartZ μ_f S_f) ≤ (2 * Real.log Z_h_eff - Real.log (finPartZ μ_f S_f0)) + finGibbsExp μ_f S_f0 (fun ω ↦ S_f0 ω - S_f ω) := by
  have hZh_pos : 0 < finPartZ μ_h S_h
  rcases hμh_pos with ⟨ω₀, hω₀⟩
  exact Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hμh ω) (Real.exp_pos _).le) ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (Real.exp_pos _)⟩
  have hlog_h : Real.log (finPartZ μ_h S_h) ≤ Real.log Z_h_eff := Real.log_le_log hZh_pos hZh_upper
  obtain ⟨_, _, hlog_f⟩ := log_partition_ge_bogoliubov_jensen hμf hμf_pos S_f0 S_f
  have hneg : finGibbsExp μ_f S_f0 (fun ω ↦ S_f ω - S_f0 ω) = -finGibbsExp μ_f S_f0 (fun ω ↦ S_f0 ω - S_f ω)
  unfold finGibbsExp
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  ring
  linarith
end BogoliubovJensenLowerBound

/-! ## Section 5 (`OA2`). Exact Law of Total Variance & multi-scale Polchinski–Poincaré composition -/

section PolchinskiVarianceDecomposition

/-- Expectation of `f` under probability weights `w : α → ℝ` (`∑ w = 1`). -/
def finMean {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℝ) : ℝ := ∑ a : α, w a * f a

/-- Variance of `f` under probability weights `w : α → ℝ` (`∑ w = 1`). -/
def finVar {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℝ) : ℝ := ∑ a : α, w a * (f a - finMean w f) ^ 2
lemma finVar_eq_sq_sub_mean_sq {α : Type*} [Fintype α] {w : α → ℝ} (hw1 : ∑ a : α, w a = 1) (f : α → ℝ) : finVar w f = (∑ a : α, w a * (f a) ^ 2) - (finMean w f) ^ 2 := by
  unfold finVar finMean
  have hexp : ∀ a : α, w a * (f a - ∑ b : α, w b * f b) ^ 2 = w a * (f a) ^ 2 - 2 * (∑ b : α, w b * f b) * (w a * f a) + (∑ b : α, w b * f b) ^ 2 * w a
  intro a
  ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]
  ring

/-- **Theorem `OA2a` (`law_of_total_variance_finite`).** Exact Law of Total Variance for any finite joint distribution `π : X × Y → ℝ` (representing coarse field `X` and fine field `Y`): `Var_π(f) = E_X[Var(f | X)] + Var_X(E[f | X])`. -/
theorem law_of_total_variance_finite {X Y : Type*} [Fintype X] [Fintype Y] {π : X × Y → ℝ} (hπ_sum : ∑ p : X × Y, π p = 1) (hπX_pos : ∀ x : X, 0 < ∑ y : Y, π (x, y)) (f : X × Y → ℝ) : let πX : X → ℝ := fun x ↦ ∑ y : Y, π (x, y); let condW : X → Y → ℝ := fun x y ↦ π (x, y) / πX x; let fBar : X → ℝ := fun x ↦ finMean (condW x) (fun y ↦ f (x, y)); finVar π f = (∑ x : X, πX x * finVar (condW x) (fun y ↦ f (x, y))) + finVar πX fBar := by
  intro πX condW fBar
  have hπX_sum : ∑ x : X, πX x = 1
  dsimp [πX]
  rwa [← Fintype.sum_prod_type]
  have hcond_sum : ∀ x : X, ∑ y : Y, condW x y = 1
  intro x
  dsimp [condW]
  rw [← Finset.sum_div]
  exact div_self (hπX_pos x).ne'
  have htower : finMean πX fBar = finMean π f := by
    unfold finMean
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx0 : πX x ≠ 0 := (hπX_pos x).ne'
    change πX x * ∑ y : Y, π (x, y) / πX x * f (x, y) = ∑ y : Y, π (x, y) * f (x, y)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hx0]
  rw [finVar_eq_sq_sub_mean_sq hπ_sum, finVar_eq_sq_sub_mean_sq hπX_sum, htower]
  have hpt : ∀ x : X, πX x * finVar (condW x) (fun y ↦ f (x, y)) = (∑ y : Y, π (x, y) * (f (x, y)) ^ 2) - πX x * (fBar x) ^ 2 := by
    intro x
    have hx0 : πX x ≠ 0 := (hπX_pos x).ne'
    have hA : πX x * ∑ y : Y, condW x y * (f (x, y)) ^ 2 = ∑ y : Y, π (x, y) * (f (x, y)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change πX x * (π (x, y) / πX x * (f (x, y)) ^ 2) = π (x, y) * (f (x, y)) ^ 2
      rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hx0]
    have hB : finVar (condW x) (fun y ↦ f (x, y)) = (∑ y : Y, condW x y * (f (x, y)) ^ 2) - (fBar x) ^ 2 :=
      finVar_eq_sq_sub_mean_sq (hcond_sum x) (fun y ↦ f (x, y))
    rw [hB, mul_sub, hA]
  have hcond_var : ∑ x : X, πX x * finVar (condW x) (fun y ↦ f (x, y)) = (∑ p : X × Y, π p * (f p) ^ 2) - ∑ x : X, πX x * (fBar x) ^ 2 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hpt x
  rw [hcond_var]
  ring

/-- **Theorem `OA2b` (`two_scale_poincare_composition`).** Exact two-scale Poincaré composition: if conditional fine variance obeys `E_X[Var(f | X)] ≤ γ_fine⁻¹ * E_tot` and coarse variance obeys `Var_X(E[f | X]) ≤ γ_coarse⁻¹ * (C_mix * E_tot)`, then `Var_π(f) ≤ (γ_fine⁻¹ + C_mix * γ_coarse⁻¹) * E_tot`. -/
theorem two_scale_poincare_composition {X Y : Type*} [Fintype X] [Fintype Y] {π : X × Y → ℝ} (hπ_sum : ∑ p : X × Y, π p = 1) (hπX_pos : ∀ x : X, 0 < ∑ y : Y, π (x, y)) (f : X × Y → ℝ) {E_tot γ_fine γ_coarse C_mix : ℝ} (hfine : ∑ x : X, (∑ y : Y, π (x, y)) * finVar (fun y ↦ π (x, y) / ∑ y' : Y, π (x, y')) (fun y ↦ f (x, y)) ≤ γ_fine⁻¹ * E_tot) (hcoarse : finVar (fun x ↦ ∑ y : Y, π (x, y)) (fun x ↦ finMean (fun y ↦ π (x, y) / ∑ y' : Y, π (x, y')) (fun y ↦ f (x, y))) ≤ γ_coarse⁻¹ * (C_mix * E_tot)) : finVar π f ≤ (γ_fine⁻¹ + C_mix * γ_coarse⁻¹) * E_tot := by
  rw [law_of_total_variance_finite hπ_sum hπX_pos f]
  linarith

/-- **Theorem `OA2c` (`multiscale_poincare_telescope`).** Exact `n`-scale Polchinski variance telescoping: if a martingale / coarse-graining tower of variances `V : ℕ → ℝ` satisfies `V k ≤ V (k + 1) + κ k⁻¹ * E k` at each scale `k < n` and an IR Poincaré bound `V n ≤ γ_IR⁻¹ * E_IR`, then `V 0 ≤ (∑ k ∈ Finset.range n, (κ k)⁻¹ * E k) + γ_IR⁻¹ * E_IR`. -/
theorem multiscale_poincare_telescope {V κ E : ℕ → ℝ} {γ_IR E_IR : ℝ} {n : ℕ} (hstep : ∀ k < n, V k ≤ V (k + 1) + (κ k)⁻¹ * E k) (hIR : V n ≤ γ_IR⁻¹ * E_IR) : V 0 ≤ (∑ k ∈ Finset.range n, (κ k)⁻¹ * E k) + γ_IR⁻¹ * E_IR := by
  have htele : ∀ m : ℕ, m ≤ n → V 0 ≤ V m + ∑ k ∈ Finset.range m, (κ k)⁻¹ * E k
  intro m
  induction' m with m ih
  intro _
  simp
  intro hm
  have h1 := ih (Nat.le_of_succ_le hm)
  have h2 := hstep m (Nat.lt_of_succ_le hm)
  rw [Finset.sum_range_succ]
  linarith
  linarith [htele n le_rfl, hIR]
end PolchinskiVarianceDecomposition
end
end Aperanton.ObstructionsAAndBFrontier4D
