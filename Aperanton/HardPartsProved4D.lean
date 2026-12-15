/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# Five groups of analytic statements used by the cold sequence and the tests of one torus

The explicit form of a sequence with summable two-loop steps; the
derivative of the plaquette term under a rotation of one link; the logarithm of a determinant
against two traces; discs free of zeros against the derivatives of the logarithm on the axis;
the share bound on a finite slice space.

Every statement of this module is proved from Mathlib alone. Namespace
`Aperanton.HardPartsProved4D`.

**1. The explicit form of a sequence with summable two-loop steps**
(`sum_inv_le_three_sqrt`, `sub_log_one_add_bounds`, `tendsto_of_summable_norm_sub`,
`summable_sqrt_div_sq`, `twoLoop_summable_to_explicit_schedule`).
`∑ j < k, 1 / (j + 1) ≤ 3 √(k + 1)`. For `x ≥ 0`, `0 ≤ x - log (1 + x) ≤ x ^ 2 / 2`. A real
sequence whose increments are absolutely summable converges. `√(k + 1) / (k + 1) ^ 2` is
summable. Let `c₁ > 0`, `y m ≥ c₁` for every `m`, and `err ≥ 0` summable with
`|y (m + 1) - (y m + c₁ log 2 + (51/121) c₁² log 2 / y m)| ≤ err m` for every `m`. Then there
are `m₀`, `β₀ ≥ 2 c₁` and `δ` with `δ k ≥ -c₁`, `δ k → 0` and
`y (m₀ + k) = β₀ + k (c₁ log 2) + (51/121) c₁ log (β₀ / c₁ + k log 2) + δ k` for every `k`.

**2. Two symmetric matrices with one quadratic form, and the derivative of the plaquette term**
(`symm_eq_of_quad_eq`, `frobInnerC`, `frobInnerC_symm`, `frobInnerC_comm_adjoint`,
`frobInnerRightLM`, `hasDerivAt_matrix_exp_zero`, `hasDerivAt_weitzenbock_at_identity`,
`hasDerivAt_total_spin_coupling_factor_two`). Two real symmetric matrices with the same quadratic
form are equal. `frobInnerC A B = Re tr (Aᴴ B)` is symmetric. For anti-Hermitian `A₁`, `A₄` and
any `F`: the function `s ↦ 2 ⟨A₁, A₄ - exp (s F) A₄ exp (-s F)⟩` has the derivative
`2 ⟨A₁ A₄ - A₄ A₁, F⟩` at `s = 0`; the paramagnetic term built from the six commutators of
`A₁, A₄, -A₁, -A₄` against `(exp (s F) - exp (-s F)) / 2` has the same derivative at `0`, and
the sum of the two has the derivative `4 ⟨A₁ A₄ - A₄ A₁, F⟩`.

**3. The logarithm of a determinant against two traces**
(`scalar_log_one_add_le_sub_sq`, `real_symm_spectral_decomp`,
`half_log_det_add_le_trace_sub_relative_sq_mathlib`, `block_propagator_weitzenbock_logDet_drop`).
For `κ ≥ 1` and `-1 < x ≤ κ - 1`: `log (1 + x) ≤ x - x ^ 2 / (2 κ)`. A real symmetric matrix is
`U diag(lam) Uᵀ` with `U` orthogonal. For real symmetric `K`, `P` with `K` and `K + P` positive
definite and `K + P ≤ κ K` as quadratic forms, `κ ≥ 1`: `det K > 0`, `det (K + P) > 0` and
`(1 / 2) (log det (K + P) - log det K) ≤ (1 / 2) tr (K⁻¹ P) - (1 / (4 κ)) tr ((K⁻¹ P) ^ 2)`.
With `P = H_weitz + H_para` and `tr (K⁻¹ H_weitz) = 0` the first trace is `tr (K⁻¹ H_para)`.

**4. A disc free of zeros against the derivatives of the logarithm on the axis**
(`exists_holo_log_on_ball`, `holo_log_real_diameter`, `iteratedDeriv_real_of_complex`,
`entire_ne_zero_iff_cumulantRadius`). An entire function with no zero in a ball has a holomorphic
logarithm on it, vanishing at the centre. On the real diameter of a ball centred on the axis
that logarithm is `log (fr x) - log (fr β₀)`, `fr` the positive real restriction. The iterated
complex derivatives of a function holomorphic on such a ball and real on its diameter are the
iterated real derivatives. For an entire `Z` that is real and positive on the axis, a centre
`β₀` and `R > 0`: `Z` has no zero in the ball of radius `R` about `β₀` exactly when, for every
`0 < r < R`, there is `M ≥ 0` with
`|iteratedDeriv n (log ∘ Z) β₀| ≤ n! M r ^ (-n)` at every `n ≥ 1`.

**5. The share bound on a finite slice space**
(`abs_sub_le_two_eta_div_one_sub`, `two_eta_div_one_sub_sq_le`, `cold_of_replica_coalescence`).
For `a, b ≥ 0` and `0 ≤ η < 1`: `|a - b| ≤ η (a + b)` gives `|a - b| ≤ (2 η / (1 - η)) a`; for
`η ≤ 1 / 27`, `(2 η / (1 - η)) ^ 2 ≤ 1 / 162`. On a finite set `X` with weights `μ ≥ 0` and a
symmetric kernel `w ≥ 0`, with `H = ∑ μ x μ z (w x z) ^ 2 > 0`,
`k x y = ∑ μ z w x z w y z` and `F = ∑ μ x μ y (k x y) ^ 2`: if `w u v > 0` and
`|w x z · w u v - w x v · w u z| ≤ η (w x z · w u v + w x v · w u z)` at all `x`, `z` with
`0 ≤ η ≤ 1 / 27`, then `∑ μ x μ z (w x z · w u v - w x v · w u z) ^ 2 ≤ H (w u v) ^ 2 / 162`,
there are `f`, `g` with `∑ μ f ^ 2 = ∑ μ g ^ 2 = 1` and
`(161 / 162) H ≤ (∑ μ x μ z w x z f x g z) ^ 2`, and `0 < F`,
`2 log H - log F ≤ 323 / 25921 < 1 / 80`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.HardPartsProved4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Section 1 (`HP1`). Two-loop summable recurrence to explicit logarithmic schedule -/

section TwoLoopScheduleBridge

/-- Elementary square-root upper bound on the harmonic sum: `∑_{j=0}^{k-1} 1 / (j + 1) ≤ 3 √(k + 1)` for every `k : ℕ`. -/
theorem sum_inv_le_three_sqrt (k : ℕ) : ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ≤ 3 * Real.sqrt ((k : ℝ) + 1) := by
  induction' k with k ih
  simp
  rw [Finset.sum_range_succ]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1
  positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2
  positivity
  have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1
  have hs2 : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr hk2
  have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)
  linarith
  have hstep : 1 / ((k : ℝ) + 1) ≤ 3 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1))
  have hdiff : (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) = 1
  refine (calc (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) = (Real.sqrt ((k : ℝ) + 2)) ^ 2 - (Real.sqrt ((k : ℝ) + 1)) ^ 2 := ?_
      _ = ((k : ℝ) + 2) - ((k : ℝ) + 1) := ?_
      _ = 1 := ?_)
  ring
  rw [Real.sq_sqrt hk2.le, Real.sq_sqrt hk1.le]
  ring
  have hb1 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1
  rw [Real.sqrt_le_iff]
  refine ⟨hk1.le, ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hb2 : Real.sqrt ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod : 1 ≤ 3 * ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1))
  have h3 : Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1) ≤ 3 * ((k : ℝ) + 1)
  linarith
  have hpos_diff : 0 ≤ Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)
  have : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  linarith
  have hmul := mul_le_mul_of_nonneg_right h3 hpos_diff
  have hre : (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) = 1
  linarith [hdiff]
  linarith
  rw [div_le_iff₀ hk1]
  linarith
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2
  push_cast
  ring
  rw [hcast]
  linarith

/-- Elementary logarithmic error bound: for all `x ≥ 0`, `0 ≤ x - log (1 + x) ≤ x² / 2`. -/
theorem sub_log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  constructor
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith
  let f : ℝ → ℝ := fun t ↦ t - Real.log (1 + t) - t ^ 2 / 2
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (-(t ^ 2) / (1 + t)) t
  intro t ht
  have ht1 : (0 : ℝ) < 1 + t
  linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t
  exact ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1.ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t
  simpa using (hasDerivAt_pow 2 t)
  simpa using hsq.div_const 2
  have h3 := ((hasDerivAt_id t).sub h1).sub h2
  refine h3.congr_deriv ?_
  field_simp [ht1.ne']
  ring
  have hanti : AntitoneOn f (Set.Icc 0 x)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt) (fun t ht ↦ (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := (interior_subset ht).1
  rw [(hderiv t ht0).deriv]
  have ht1 : (0 : ℝ) < 1 + t
  linarith
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) ht1.le
  have hle := hanti (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have hf0 : f 0 = 0
  simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Any real sequence whose increments are absolutely summable converges to a finite limit. -/
theorem tendsto_of_summable_norm_sub {u : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |u (k + 1) - u k|)) : ∃ L : ℝ, Tendsto u atTop (nhds L) := by
  have hsd : Summable (fun k : ℕ ↦ u (k + 1) - u k)
  refine Summable.of_norm_bounded (g := fun k ↦ |u (k + 1) - u k|) hsum fun k ↦ ?_
  rw [Real.norm_eq_abs]
  refine ⟨u 0 + ∑' k : ℕ, (u (k + 1) - u k), ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (u (k + 1) - u k)) atTop (nhds (∑' k : ℕ, (u (k + 1) - u k))) := hsd.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun n : ℕ ↦ u 0 + ∑ k ∈ Finset.range n, (u (k + 1) - u k)) atTop (nhds (u 0 + ∑' k : ℕ, (u (k + 1) - u k))) := tendsto_const_nhds.add ht
  refine ht2.congr fun n ↦ ?_
  rw [Finset.sum_range_sub]
  ring

/-- Summability of `√(k + 1) / (k + 1)² = (k + 1)^{-3/2}`. -/
theorem summable_sqrt_div_sq : Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hshift : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
  have h1 := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) 1).mpr hp
  simpa [Nat.cast_add, Nat.cast_one] using h1
  refine hshift.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1
  positivity
  rw [Real.sqrt_eq_rpow]
  have h32 : ((k : ℝ) + 1) ^ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) = ((k : ℝ) + 1) ^ 2
  rw [← Real.rpow_add hk]
  norm_num
  have hpos32 : (0 : ℝ) < ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk _
  rw [eq_div_iff (sq_pos_of_pos hk).ne', inv_mul_eq_iff_eq_mul₀ hpos32.ne']
  linarith

/-- **`HP1` (`twoLoop_summable_to_explicit_schedule`).** Let `c₁ > 0`, let `y` be a real sequence with `c₁ ≤ y m` for every `m`, and let `err ≥ 0` be summable with `|y (m + 1) - (y m + c₁ log 2 + (51/121) c₁² log 2 / y m)| ≤ err m` for every `m`. Then there are an index `m₀`, a real `β₀ ≥ 2 c₁` and a sequence `δ` with `δ k ≥ -c₁` for every `k` and `δ k → 0` such that `y (m₀ + k) = β₀ + k (c₁ log 2) + (51/121) c₁ log (β₀ / c₁ + k log 2) + δ k` for every `k`. -/
theorem twoLoop_summable_to_explicit_schedule {c₁ : ℝ} (hc₁ : 0 < c₁) {y err : ℕ → ℝ} (herr_nn : ∀ m, 0 ≤ err m) (herr_sum : Summable err) (hy_ge : ∀ m, c₁ ≤ y m) (hstep : ∀ m, |y (m + 1) - (y m + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y m)| ≤ err m) : ∃ (m₀ : ℕ) (β₀ : ℝ) (δ : ℕ → ℝ), 2 * c₁ ≤ β₀ ∧ (∀ k, -c₁ ≤ δ k) ∧ Tendsto δ atTop (nhds 0) ∧ ∀ k : ℕ, y (m₀ + k) = β₀ + (k : ℝ) * (c₁ * Real.log 2) + (51 / 121 : ℝ) * c₁ * Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) + δ k := by
  set a : ℝ := c₁ * Real.log 2
  set b : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < a := mul_pos hc₁ hlog2
  have hb : 0 < b
  positivity
  have hba : b / a = (51 / 121 : ℝ) * c₁
  dsimp [a, b]
  field_simp [hc₁.ne', hlog2.ne']
  have herr_zero : Tendsto err atTop (nhds 0) := herr_sum.tendsto_atTop_zero
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (herr_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 2)))
  let z : ℕ → ℝ := fun k ↦ y (m₁ + k)
  let e : ℕ → ℝ := fun k ↦ err (m₁ + k)
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ herr_nn (m₁ + k)
  have he_sum : Summable e
  refine ((summable_nat_add_iff m₁).mpr herr_sum).congr fun k ↦ ?_
  change err (k + m₁) = err (m₁ + k)
  rw [Nat.add_comm]
  have hz_ge_c1 : ∀ k, c₁ ≤ z k := fun k ↦ hy_ge (m₁ + k)
  have hz_pos : ∀ k, 0 < z k := fun k ↦ lt_of_lt_of_le hc₁ (hz_ge_c1 k)
  have hz_step : ∀ k, |z (k + 1) - (z k + a + b / z k)| ≤ e k
  intro k
  simpa [z, e, Nat.add_assoc, a, b] using hstep (m₁ + k)
  have hz_lin_lo : ∀ k : ℕ, z 0 + (k : ℝ) * (a / 2) ≤ z k
  intro k
  induction' k with k ih
  simp
  have h1 := (abs_le.mp (hz_step k)).1
  have h2 : e k < a / 2 := hm₁ (m₁ + k) (Nat.le_add_right m₁ k)
  have h3 : 0 < b / z k := div_pos hb (hz_pos k)
  push_cast
  linarith
  set c_lo : ℝ := min c₁ (a / 2)
  have hc_lo : 0 < c_lo := lt_min hc₁ (by positivity)
  have hz_clo : ∀ k : ℕ, c_lo * ((k : ℝ) + 1) ≤ z k
  intro k
  have h1 : c_lo ≤ c₁ := min_le_left _ _
  have h2 : c_lo ≤ a / 2 := min_le_right _ _
  have h3 : c_lo ≤ z 0 := h1.trans (hz_ge_c1 0)
  have h4 : (k : ℝ) * c_lo ≤ (k : ℝ) * (a / 2) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  linarith [hz_lin_lo k]
  set Se : ℝ := ∑' j : ℕ, e j
  have hSe_nn : 0 ≤ Se := tsum_nonneg he_nn
  have hsum_e_le : ∀ k : ℕ, ∑ j ∈ Finset.range k, e j ≤ Se := fun k ↦ he_sum.sum_le_tsum (Finset.range k) (fun j _ ↦ he_nn j)
  set C_boot : ℝ := 3 * (b / c_lo) + Se
  have hC_boot_nn : 0 ≤ C_boot
  positivity
  have hz_boot : ∀ k : ℕ, |z k - (z 0 + (k : ℝ) * a)| ≤ C_boot * Real.sqrt ((k : ℝ) + 1)
  intro k
  have htele : z k - (z 0 + (k : ℝ) * a) = ∑ j ∈ Finset.range k, (z (j + 1) - z j - a)
  have h1 : ∑ j ∈ Finset.range k, (z (j + 1) - z j) = z k - z 0 := Finset.sum_range_sub z k
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h1]
  ring
  rw [htele]
  have htri : |∑ j ∈ Finset.range k, (z (j + 1) - z j - a)| ≤ ∑ j ∈ Finset.range k, |z (j + 1) - z j - a| := Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ j : ℕ, |z (j + 1) - z j - a| ≤ (b / c_lo) * (1 / ((j : ℝ) + 1)) + e j
  intro j
  have h1 := hz_step j
  have hsplit : z (j + 1) - z j - a = (z (j + 1) - (z j + a + b / z j)) + b / z j
  ring
  rw [hsplit]
  have h2 := abs_add_le (z (j + 1) - (z j + a + b / z j)) (b / z j)
  have hbz : |b / z j| = b / z j := abs_of_pos (div_pos hb (hz_pos j))
  have hinv : b / z j ≤ (b / c_lo) * (1 / ((j : ℝ) + 1))
  have hpos : (0 : ℝ) < c_lo * ((j : ℝ) + 1)
  positivity
  have hd := div_le_div_of_nonneg_left hb.le hpos (hz_clo j)
  have heq : b / (c_lo * ((j : ℝ) + 1)) = (b / c_lo) * (1 / ((j : ℝ) + 1))
  field_simp [hc_lo.ne', (by positivity : (j : ℝ) + 1 ≠ 0)]
  rwa [heq] at hd
  linarith
  have hsum_le : ∑ j ∈ Finset.range k, |z (j + 1) - z j - a| ≤ (b / c_lo) * (∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)) + ∑ j ∈ Finset.range k, e j
  refine (calc ∑ j ∈ Finset.range k, |z (j + 1) - z j - a| ≤ ∑ j ∈ Finset.range k, ((b / c_lo) * (1 / ((j : ℝ) + 1)) + e j) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (b / c_lo) * (∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)) + ∑ j ∈ Finset.range k, e j := ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1)
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]
  have hharm := sum_inv_le_three_sqrt k
  have hmul := mul_le_mul_of_nonneg_left hharm (div_nonneg hb.le hc_lo.le)
  have hSe1 : Se ≤ Se * Real.sqrt ((k : ℝ) + 1)
  nlinarith
  have hfin : (b / c_lo) * (3 * Real.sqrt ((k : ℝ) + 1)) + Se * Real.sqrt ((k : ℝ) + 1) = C_boot * Real.sqrt ((k : ℝ) + 1)
  dsimp [C_boot]
  ring
  linarith [htri, hsum_le, hmul, hsum_e_le k, hSe1, hfin]
  let u : ℕ → ℝ := fun k ↦ z k - (k : ℝ) * a - (b / a) * Real.log (z 0 / c₁ + (k : ℝ) * Real.log 2)
  have hlin_pos : ∀ k : ℕ, 0 < z 0 + (k : ℝ) * a
  intro k
  have := hz_pos 0
  have := Nat.cast_nonneg (α := ℝ) k
  positivity
  have hlin_clo : ∀ k : ℕ, c_lo * ((k : ℝ) + 1) ≤ z 0 + (k : ℝ) * a
  intro k
  have h1 : c_lo ≤ z 0 := (min_le_left _ _).trans (hz_ge_c1 0)
  have h2 : c_lo ≤ a := (min_le_right _ _).trans (by linarith)
  have h3 : (k : ℝ) * c_lo ≤ (k : ℝ) * a := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  linarith
  have hu_step_bound : ∀ k : ℕ, |u (k + 1) - u k| ≤ e k + (b * C_boot / c_lo ^ 2) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) + (b * a / (2 * c_lo ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2)
  intro k
  have harg1 : 0 < z 0 / c₁ + (k : ℝ) * Real.log 2
  have : z 0 / c₁ + (k : ℝ) * Real.log 2 = (z 0 + (k : ℝ) * a) / c₁
  dsimp [a]
  field_simp [hc₁.ne']
  rw [this]
  exact div_pos (hlin_pos k) hc₁
  have harg2 : z 0 / c₁ + ((k + 1 : ℕ) : ℝ) * Real.log 2 = (z 0 / c₁ + (k : ℝ) * Real.log 2) * (1 + a / (z 0 + (k : ℝ) * a))
  have hne : z 0 + (k : ℝ) * a ≠ 0 := (hlin_pos k).ne'
  have ha_def : a = c₁ * Real.log 2 := rfl
  have h1 : z 0 / c₁ + (k : ℝ) * Real.log 2 = (z 0 + (k : ℝ) * a) / c₁
  rw [ha_def, eq_div_iff hc₁.ne', add_mul, div_mul_cancel₀ _ hc₁.ne']
  ring
  have h2 : z 0 / c₁ + ((k + 1 : ℕ) : ℝ) * Real.log 2 = (z 0 + (k : ℝ) * a + a) / c₁
  rw [ha_def, eq_div_iff hc₁.ne', add_mul, div_mul_cancel₀ _ hc₁.ne']
  push_cast
  ring
  have h3 : 1 + a / (z 0 + (k : ℝ) * a) = (z 0 + (k : ℝ) * a + a) / (z 0 + (k : ℝ) * a)
  rw [eq_div_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne]
  rw [h1, h2, h3, eq_comm, div_mul_div_comm, mul_comm (z 0 + (k : ℝ) * a) (z 0 + (k : ℝ) * a + a), mul_div_mul_right _ _ hne]
  have hlog_diff : Real.log (z 0 / c₁ + ((k + 1 : ℕ) : ℝ) * Real.log 2) - Real.log (z 0 / c₁ + (k : ℝ) * Real.log 2) = Real.log (1 + a / (z 0 + (k : ℝ) * a))
  have hone : (1 + a / (z 0 + (k : ℝ) * a)) ≠ 0
  have hq := div_pos ha (hlin_pos k)
  linarith
  rw [harg2, Real.log_mul harg1.ne' hone]
  ring
  have hdu : u (k + 1) - u k = (z (k + 1) - (z k + a + b / z k)) + (b / z k - b / (z 0 + (k : ℝ) * a)) + (b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a)))
  dsimp [u]
  have hcast : ((k + 1 : ℕ) : ℝ) * a = (k : ℝ) * a + a
  push_cast
  ring
  have hba_mul : (b / a) * (a / (z 0 + (k : ℝ) * a)) = b / (z 0 + (k : ℝ) * a)
  field_simp [ha.ne', (hlin_pos k).ne']
  have hmulog : (b / a) * Real.log (z 0 / c₁ + ((k + 1 : ℕ) : ℝ) * Real.log 2) - (b / a) * Real.log (z 0 / c₁ + (k : ℝ) * Real.log 2) = (b / a) * Real.log (1 + a / (z 0 + (k : ℝ) * a))
  rw [← mul_sub, hlog_diff]
  linarith [hmulog, hcast, hba_mul]
  rw [hdu]
  have ht1 := abs_add_le ((z (k + 1) - (z k + a + b / z k)) + (b / z k - b / (z 0 + (k : ℝ) * a))) ((b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a))))
  have ht2 := abs_add_le (z (k + 1) - (z k + a + b / z k)) (b / z k - b / (z 0 + (k : ℝ) * a))
  have htermA : |b / z k - b / (z 0 + (k : ℝ) * a)| ≤ (b * C_boot / c_lo ^ 2) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2)
  have hsub : b / z k - b / (z 0 + (k : ℝ) * a) = -(b * (z k - (z 0 + (k : ℝ) * a))) / (z k * (z 0 + (k : ℝ) * a))
  field_simp [(hz_pos k).ne', (hlin_pos k).ne']
  ring
  rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos hb, abs_of_pos (mul_pos (hz_pos k) (hlin_pos k))]
  have hden_pos : (0 : ℝ) < (c_lo * ((k : ℝ) + 1)) * (c_lo * ((k : ℝ) + 1))
  positivity
  have hden_le : (c_lo * ((k : ℝ) + 1)) * (c_lo * ((k : ℝ) + 1)) ≤ z k * (z 0 + (k : ℝ) * a) := mul_le_mul (hz_clo k) (hlin_clo k) (by positivity) (hz_pos k).le
  have hnum_le : b * |z k - (z 0 + (k : ℝ) * a)| ≤ b * (C_boot * Real.sqrt ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hz_boot k) hb.le
  refine (calc b * |z k - (z 0 + (k : ℝ) * a)| / (z k * (z 0 + (k : ℝ) * a)) ≤ b * (C_boot * Real.sqrt ((k : ℝ) + 1)) / (z k * (z 0 + (k : ℝ) * a)) := div_le_div_of_nonneg_right hnum_le (mul_pos (hz_pos k) (hlin_pos k)).le
      _ ≤ b * (C_boot * Real.sqrt ((k : ℝ) + 1)) / ((c_lo * ((k : ℝ) + 1)) * (c_lo * ((k : ℝ) + 1))) := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ = (b * C_boot / c_lo ^ 2) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := ?_)
  field_simp [hc_lo.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  have htermB : |(b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a)))| ≤ (b * a / (2 * c_lo ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2)
  have hx_nn : 0 ≤ a / (z 0 + (k : ℝ) * a) := div_nonneg ha.le (hlin_pos k).le
  obtain ⟨hl0, hlu⟩ := sub_log_one_add_bounds hx_nn
  rw [abs_mul, abs_of_pos (div_pos hb ha), abs_of_nonneg hl0]
  have hsq_le : (a / (z 0 + (k : ℝ) * a)) ^ 2 ≤ (a / (c_lo * ((k : ℝ) + 1))) ^ 2
  refine pow_le_pow_left₀ hx_nn ?_ 2
  exact div_le_div_of_nonneg_left ha.le (by positivity) (hlin_clo k)
  refine (calc (b / a) * (a / (z 0 + (k : ℝ) * a) - Real.log (1 + a / (z 0 + (k : ℝ) * a))) ≤ (b / a) * ((a / (z 0 + (k : ℝ) * a)) ^ 2 / 2) := mul_le_mul_of_nonneg_left hlu (div_nonneg hb.le ha.le)
      _ ≤ (b / a) * ((a / (c_lo * ((k : ℝ) + 1))) ^ 2 / 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_le (by norm_num)) (div_nonneg hb.le ha.le)
      _ = (b * a / (2 * c_lo ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2) := ?_)
  field_simp [ha.ne', hc_lo.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  linarith [ht1, ht2, hz_step k, htermA, htermB]
  have hp2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2
  have hu_summable : Summable (fun k : ℕ ↦ |u (k + 1) - u k|)
  refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) hu_step_bound ?_
  exact (he_sum.add (summable_sqrt_div_sq.mul_left _)).add (hp2.mul_left _)
  obtain ⟨L_lim, hL_lim⟩ := tendsto_of_summable_norm_sub hu_summable
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((2 * c₁ - L_lim) / a)
  set β₁ : ℝ := L_lim + (k₁ : ℝ) * a
  have hβ₁ : 2 * c₁ ≤ β₁
  have h := (div_lt_iff₀ ha).mp hk₁
  dsimp [β₁]
  linarith
  let δ₁ : ℕ → ℝ := fun k ↦ (u (k₁ + k) - L_lim) + (b / a) * Real.log ((z 0 / c₁ + ((k₁ + k : ℕ) : ℝ) * Real.log 2) / (β₁ / c₁ + (k : ℝ) * Real.log 2))
  have hδ₁_tendsto : Tendsto δ₁ atTop (nhds 0)
  have h1 : Tendsto (fun k : ℕ ↦ u (k₁ + k) - L_lim) atTop (nhds 0)
  have hshift : Tendsto (fun k : ℕ ↦ k₁ + k) atTop atTop := (tendsto_add_atTop_nat k₁).congr fun k ↦ Nat.add_comm k k₁
  have hu' : Tendsto (fun k : ℕ ↦ u (k₁ + k)) atTop (nhds L_lim) := hL_lim.comp hshift
  have h := hu'.sub (tendsto_const_nhds (x := L_lim))
  rw [sub_self] at h
  exact h
  have hrat : Tendsto (fun k : ℕ ↦ (z 0 / c₁ + ((k₁ + k : ℕ) : ℝ) * Real.log 2) / (β₁ / c₁ + (k : ℝ) * Real.log 2)) atTop (nhds 1)
  have hrewrite : ∀ᶠ k : ℕ in atTop, (z 0 / c₁ + ((k₁ + k : ℕ) : ℝ) * Real.log 2) / (β₁ / c₁ + (k : ℝ) * Real.log 2) = ((z 0 / c₁ + (k₁ : ℝ) * Real.log 2) / (k : ℝ) + Real.log 2) / ((β₁ / c₁) / (k : ℝ) + Real.log 2)
  refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  push_cast
  field_simp [hkpos.ne']
  ring
  have hnum : Tendsto (fun k : ℕ ↦ (z 0 / c₁ + (k₁ : ℝ) * Real.log 2) / (k : ℝ) + Real.log 2) atTop (nhds (Real.log 2))
  have hq : Tendsto (fun k : ℕ ↦ (z 0 / c₁ + (k₁ : ℝ) * Real.log 2) / (k : ℝ)) atTop (nhds 0) := (tendsto_const_nhds (x := z 0 / c₁ + (k₁ : ℝ) * Real.log 2)).div_atTop tendsto_natCast_atTop_atTop
  have hs := hq.add (tendsto_const_nhds (x := Real.log 2))
  rw [zero_add] at hs
  exact hs
  have hden : Tendsto (fun k : ℕ ↦ (β₁ / c₁) / (k : ℝ) + Real.log 2) atTop (nhds (Real.log 2))
  have hq : Tendsto (fun k : ℕ ↦ (β₁ / c₁) / (k : ℝ)) atTop (nhds 0) := (tendsto_const_nhds (x := β₁ / c₁)).div_atTop tendsto_natCast_atTop_atTop
  have hs := hq.add (tendsto_const_nhds (x := Real.log 2))
  rw [zero_add] at hs
  exact hs
  have hdiv : Tendsto (fun k : ℕ ↦ ((z 0 / c₁ + (k₁ : ℝ) * Real.log 2) / (k : ℝ) + Real.log 2) / ((β₁ / c₁) / (k : ℝ) + Real.log 2)) atTop (nhds (Real.log 2 / Real.log 2)) := hnum.div hden hlog2.ne'
  rw [div_self hlog2.ne'] at hdiv
  exact hdiv.congr' (hrewrite.mono fun _ h ↦ h.symm)
  have hlog_zero : Tendsto (fun k : ℕ ↦ (b / a) * Real.log ((z 0 / c₁ + ((k₁ + k : ℕ) : ℝ) * Real.log 2) / (β₁ / c₁ + (k : ℝ) * Real.log 2))) atTop (nhds 0)
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  rw [Real.log_one] at h2
  simpa using tendsto_const_nhds.mul h2
  simpa [δ₁] using h1.add hlog_zero
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (hδ₁_tendsto.eventually (lt_mem_nhds (by linarith : -c₁ < 0)))
  set β₀ : ℝ := β₁ + (k₂ : ℝ) * a
  have hβ₀ : 2 * c₁ ≤ β₀
  have : 0 ≤ (k₂ : ℝ) * a := mul_nonneg (Nat.cast_nonneg k₂) ha.le
  linarith
  let δ : ℕ → ℝ := fun k ↦ δ₁ (k₂ + k) + (b / a) * Real.log ((β₁ / c₁ + ((k₂ + k : ℕ) : ℝ) * Real.log 2) / (β₀ / c₁ + (k : ℝ) * Real.log 2))
  have hβ₀_eq : ∀ k : ℕ, β₁ / c₁ + ((k₂ + k : ℕ) : ℝ) * Real.log 2 = β₀ / c₁ + (k : ℝ) * Real.log 2
  intro k
  push_cast
  dsimp [β₀, a]
  field_simp [hc₁.ne']
  ring
  have hδ_simp : ∀ k : ℕ, δ k = δ₁ (k₂ + k)
  intro k
  have hpos : 0 < β₀ / c₁ + (k : ℝ) * Real.log 2
  have : 0 < β₀ / c₁ := div_pos (by linarith) hc₁
  have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
  linarith
  dsimp [δ]
  rw [hβ₀_eq k, div_self hpos.ne', Real.log_one, mul_zero, add_zero]
  refine ⟨m₁ + (k₁ + k₂), β₀, δ, hβ₀, ?_, ?_, ?_⟩
  intro k
  rw [hδ_simp k]
  exact (hk₂ (k₂ + k) (Nat.le_add_right k₂ k)).le
  have hshift : Tendsto (fun k : ℕ ↦ k₂ + k) atTop atTop := (tendsto_add_atTop_nat k₂).congr fun k ↦ Nat.add_comm k k₂
  have ht : Tendsto (fun k : ℕ ↦ δ₁ (k₂ + k)) atTop (nhds 0) := hδ₁_tendsto.comp hshift
  exact ht.congr fun k ↦ (hδ_simp k).symm
  intro k
  rw [hδ_simp k]
  have hidx : m₁ + (k₁ + k₂) + k = m₁ + (k₁ + (k₂ + k))
  omega
  rw [hidx]
  change z (k₁ + (k₂ + k)) = β₀ + (k : ℝ) * a + (51 / 121 : ℝ) * c₁ * Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) + δ₁ (k₂ + k)
  have hp1 : 0 < z 0 / c₁ + ((k₁ + (k₂ + k) : ℕ) : ℝ) * Real.log 2
  have : 0 < z 0 / c₁ := div_pos (hz_pos 0) hc₁
  have : 0 ≤ ((k₁ + (k₂ + k) : ℕ) : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hlog2.le
  linarith
  have hp2 : 0 < β₁ / c₁ + ((k₂ + k : ℕ) : ℝ) * Real.log 2
  rw [hβ₀_eq k]
  have : 0 < β₀ / c₁ := div_pos (by linarith) hc₁
  have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
  linarith
  dsimp [δ₁, u]
  rw [Real.log_div hp1.ne' hp2.ne', hβ₀_eq k, hba]
  have hcast : ((k₁ + (k₂ + k) : ℕ) : ℝ) * a = (k₁ : ℝ) * a + (k₂ : ℝ) * a + (k : ℝ) * a
  push_cast
  ring
  dsimp [β₀, β₁]
  linarith [hcast]

end TwoLoopScheduleBridge

/-! ## Section 2 (`HP2`). Matrix polarization & exact `g_spin = 2` curvature derivative -/

section MatrixPolarizationAndSpinTwo

/-- **Matrix Polarization (`symm_eq_of_quad_eq`).** Two real symmetric matrices with identical quadratic forms are identically equal. -/
theorem symm_eq_of_quad_eq {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hquad : ∀ v : I → ℝ, dotProduct v (A.mulVec v) = dotProduct v (B.mulVec v)) : A = B := by
  have hbilin : ∀ u v : I → ℝ, dotProduct u (A.mulVec v) = dotProduct u (B.mulVec v)
  intro u v
  have hsym : ∀ M : Matrix I I ℝ, M.IsSymm → dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v)
  intro M hM
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  have hexp : ∀ M : Matrix I I ℝ, M.IsSymm → dotProduct (u + v) (M.mulVec (u + v)) = dotProduct u (M.mulVec u) + dotProduct v (M.mulVec v) + 2 * dotProduct u (M.mulVec v)
  intro M hM
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym M hM]
  ring
  have h1 := hquad (u + v)
  have h2 := hquad u
  have h3 := hquad v
  rw [hexp A hA, hexp B hB] at h1
  linarith
  ext i j
  have h := hbilin (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single, dotProduct_single] using h

/-- Real Frobenius inner product `Re Tr (Aᴴ B)` on `d × d` complex matrices. -/
def frobInnerC {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ := (Aᴴ * B).trace.re
lemma frobInnerC_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A B = frobInnerC B A := by
  unfold frobInnerC
  have h : (Aᴴ * B)ᴴ = Bᴴ * A
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine (calc (Aᴴ * B).trace.re = ((Aᴴ * B)ᴴ).trace.re := ?_
      _ = (Bᴴ * A).trace.re := ?_)
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [h]
lemma frobInnerC_comm_adjoint {d : ℕ} {A₁ A₄ F : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁ᴴ = -A₁) (hA₄ : A₄ᴴ = -A₄) : frobInnerC A₁ (-(F * A₄ - A₄ * F)) = frobInnerC (A₁ * A₄ - A₄ * A₁) F := by
  unfold frobInnerC
  have hL : A₁ᴴ * -(F * A₄ - A₄ * F) = A₁ * F * A₄ - A₁ * A₄ * F
  rw [hA₁, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have hR : (A₁ * A₄ - A₄ * A₁)ᴴ * F = A₄ * A₁ * F - A₁ * A₄ * F
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA₁, hA₄, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hL, hR, Matrix.trace_sub, Matrix.trace_sub]
  have hcyc : (A₁ * F * A₄).trace = (A₄ * A₁ * F).trace
  rw [Matrix.trace_mul_comm (A₁ * F) A₄, Matrix.mul_assoc]
  rw [hcyc]

/-- Linear map `Z ↦ frobInnerC A Z` as an `ℝ`-linear map. -/
def frobInnerRightLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ := { toFun := fun Z ↦ frobInnerC A Z, map_add' := fun X Y ↦ by (unfold frobInnerC; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]), map_smul' := fun r X ↦ by (unfold frobInnerC; rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]) }

section SpinTwoDeriv
open scoped Matrix.Norms.Frobenius

/-- Derivative at `s = 0` of `s ↦ NormedSpace.exp (s • F)` is `F`. -/
lemma hasDerivAt_matrix_exp_zero {d : ℕ} (F : Matrix (Fin d) (Fin d) ℂ) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F)) F 0 := by
  have h := hasDerivAt_exp_smul_const F (0 : ℝ)
  have he : NormedSpace.exp ((0 : ℝ) • F) * F = F
  rw [zero_smul, NormedSpace.exp_zero, one_mul]
  exact h.congr_deriv he

/-- **Hard Part 2a (`hasDerivAt_weitzenbock_at_identity`).** Along `U_p(s) = exp(s F)` (`Fᴴ = -F`), the derivative at `s = 0` of the Weitzenböck term `2 ⟨A₁, (1 - Ad_{exp(s F)}) A₄⟩` equals `+2 ⟨[A₁, A₄], F⟩`. -/
theorem hasDerivAt_weitzenbock_at_identity {d : ℕ} {A₁ A₄ F : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁ᴴ = -A₁) (hA₄ : A₄ᴴ = -A₄) : HasDerivAt (fun s : ℝ ↦ 2 * frobInnerC A₁ (A₄ - NormedSpace.exp (s • F) * A₄ * NormedSpace.exp (-(s • F)))) (2 * frobInnerC (A₁ * A₄ - A₄ * A₁) F) 0 := by
  have hpos : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F)) F 0 := hasDerivAt_matrix_exp_zero F
  have hneg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • F))) (-F) 0
  have h := hasDerivAt_matrix_exp_zero (-F)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change NormedSpace.exp (-(s • F)) = NormedSpace.exp (s • -F)
  rw [smul_neg]
  have hprod : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F) * A₄ * NormedSpace.exp (-(s • F))) (F * A₄ - A₄ * F) 0
  have h1 := (hpos.mul_const A₄).mul hneg
  have he : F * A₄ * NormedSpace.exp (-((0 : ℝ) • F)) + NormedSpace.exp ((0 : ℝ) • F) * A₄ * -F = F * A₄ - A₄ * F
  rw [zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, sub_eq_add_neg]
  exact h1.congr_deriv he
  have hsub : HasDerivAt (fun s : ℝ ↦ A₄ - NormedSpace.exp (s • F) * A₄ * NormedSpace.exp (-(s • F))) (-(F * A₄ - A₄ * F)) 0
  exact ((hasDerivAt_const (0 : ℝ) A₄).sub hprod).congr_deriv (zero_sub _)
  let L := LinearMap.toContinuousLinearMap (frobInnerRightLM A₁)
  have hinner : HasDerivAt (fun s : ℝ ↦ frobInnerC A₁ (A₄ - NormedSpace.exp (s • F) * A₄ * NormedSpace.exp (-(s • F)))) (frobInnerC A₁ (-(F * A₄ - A₄ * F))) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hsub
  rw [frobInnerC_comm_adjoint hA₁ hA₄] at hinner
  exact hinner.const_mul 2

/-- **Hard Part 2b (`hasDerivAt_total_spin_coupling_factor_two`).** Combining the Weitzenböck term with Section 5.2's paramagnetic channel on slowly varying fields (`Y₁ = A₁, Y₂ = A₄, Y₃ = -A₁, Y₄ = -A₄`, where `M_p = 2[A₁, A₄]` and `S_p(s) = (1/2)(exp(s F) - exp(-s F))`) yields the exact factor `g_spin = 2`: `d/ds (W(s) + q_para(s))|_{s=0} = +4 ⟨[A₁, A₄], F⟩ = 2 * d/ds q_para(s)|_{s=0}`. -/
theorem hasDerivAt_total_spin_coupling_factor_two {d : ℕ} {A₁ A₄ F : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁ᴴ = -A₁) (hA₄ : A₄ᴴ = -A₄) : let W : ℝ → ℝ := fun s ↦ 2 * frobInnerC A₁ (A₄ - NormedSpace.exp (s • F) * A₄ * NormedSpace.exp (-(s • F))); let Mp : Matrix (Fin d) (Fin d) ℂ := (A₁ * A₄ - A₄ * A₁) + (A₁ * (-A₁) - (-A₁) * A₁) + (A₁ * (-A₄) - (-A₄) * A₁) + (A₄ * (-A₁) - (-A₁) * A₄) + (A₄ * (-A₄) - (-A₄) * A₄) + ((-A₁) * (-A₄) - (-A₄) * (-A₁)); let qPara : ℝ → ℝ := fun s ↦ frobInnerC Mp (((1 / 2 : ℝ) : ℂ) • (NormedSpace.exp (s • F) - NormedSpace.exp (-(s • F)))); HasDerivAt qPara (2 * frobInnerC (A₁ * A₄ - A₄ * A₁) F) 0 ∧ HasDerivAt (fun s ↦ W s + qPara s) (4 * frobInnerC (A₁ * A₄ - A₄ * A₁) F) 0 := by
  intro W Mp qPara
  have hMp : Mp = (2 : ℝ) • (A₁ * A₄ - A₄ * A₁)
  dsimp [Mp]
  rw [two_smul]
  noncomm_ring
  have hpos : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F)) F 0 := hasDerivAt_matrix_exp_zero F
  have hneg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • F))) (-F) 0
  have h := hasDerivAt_matrix_exp_zero (-F)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change NormedSpace.exp (-(s • F)) = NormedSpace.exp (s • -F)
  rw [smul_neg]
  have hSp : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) : ℂ) • (NormedSpace.exp (s • F) - NormedSpace.exp (-(s • F)))) F 0
  have h1 := (hpos.sub hneg).const_smul ((1 / 2 : ℝ) : ℂ)
  have he : ((1 / 2 : ℝ) : ℂ) • (F - -F) = F
  rw [sub_neg_eq_add, ← two_smul ℂ F, smul_smul]
  norm_num
  exact h1.congr_deriv he
  let L := LinearMap.toContinuousLinearMap (frobInnerRightLM Mp)
  have hq : HasDerivAt qPara (frobInnerC Mp F) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hSp
  have hMp_val : frobInnerC Mp F = 2 * frobInnerC (A₁ * A₄ - A₄ * A₁) F
  rw [hMp, frobInnerC_symm, frobInnerC_symm (A₁ * A₄ - A₄ * A₁) F]
  unfold frobInnerC
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hMp_val] at hq
  refine ⟨hq, ?_⟩
  have hW := hasDerivAt_weitzenbock_at_identity (F := F) hA₁ hA₄
  have hsum := hW.add hq
  refine hsum.congr_deriv ?_
  ring
end SpinTwoDeriv
end MatrixPolarizationAndSpinTwo

/-! ## Section 3 (`HP3`). Pure-Mathlib relative-Loewner log-det bound -/

section RelativeLoewnerPureMathlib

/-- **Hard Part 3a (`scalar_log_one_add_le_sub_sq`).** Bulletproof proof of `log (1 + x) ≤ x - x² / (2 κ)` on `(-1, κ - 1]` for `κ ≥ 1`, using the factored derivative `t * (t + 1 - κ) / (κ * (1 + t))`. -/
theorem scalar_log_one_add_le_sub_sq {κ x : ℝ} (hκ : 1 ≤ κ) (hx_lo : -1 < x) (hx_hi : x ≤ κ - 1) : Real.log (1 + x) ≤ x - x ^ 2 / (2 * κ) := by
  have hκ0 : 0 < κ
  linarith
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / (2 * κ)
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt f (t * (t + 1 - κ) / (κ * (1 + t))) t
  intro t ht
  have ht1 : 0 < 1 + t
  linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t
  exact ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1.ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * κ)) (t / κ) t
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t
  simpa using (hasDerivAt_pow 2 t)
  refine (hsq.div_const (2 * κ)).congr_deriv ?_
  field_simp [hκ0.ne']
  refine ((h1.sub (hasDerivAt_id t)).add h2).congr_deriv ?_
  field_simp [ht1.ne', hκ0.ne']
  ring
  have hf0 : f 0 = 0
  simp [f]
  have hfx : f x ≤ 0
  rcases le_or_gt 0 x with hx0 | hx0
  have hanti : AntitoneOn f (Set.Icc 0 x)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt) (fun t ht ↦ (hderiv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
  have ht' : t ∈ Set.Icc 0 x := interior_subset ht
  rw [(hderiv t (by linarith [ht'.1])).deriv]
  have ht1 : 0 < 1 + t
  linarith [ht'.1]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_iff.mpr (Or.inl ⟨ht'.1, by linarith [ht'.2]⟩)) (mul_pos hκ0 ht1).le
  linarith [hanti (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0]
  have hmono : MonotoneOn f (Set.Icc x 0)
  refine monotoneOn_of_deriv_nonneg (convex_Icc x 0) (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt) (fun t ht ↦ (hderiv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
  have ht' : t ∈ Set.Icc x 0 := interior_subset ht
  rw [(hderiv t (by linarith [ht'.1])).deriv]
  have ht1 : 0 < 1 + t
  linarith [ht'.1]
  exact div_nonneg (mul_nonneg_iff.mpr (Or.inr ⟨ht'.2, by linarith [ht'.2]⟩)) (mul_pos hκ0 ht1).le
  linarith [hmono (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0.le]
  dsimp [f] at hfx
  linarith

/-- Pure-Mathlib spectral decomposition of a real symmetric matrix `M : Matrix I I ℝ`. -/
lemma real_symm_spectral_decomp {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} (hM : M.IsSymm) : ∃ (U : Matrix I I ℝ) (lam : I → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal lam * Uᵀ := by
  have hH : M.IsHermitian := hM
  let U : Matrix I I ℝ := (hH.eigenvectorUnitary : Matrix I I ℝ)
  have hUtU : Uᵀ * U = 1
  have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1
  have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ
  have h := hH.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  exact ⟨U, hH.eigenvalues, hUtU, hUUt, hspec⟩

/-- The quadratic form of `U diag(lam) Uᵀ` at `U u`, `U` orthogonal, is `∑ lam i (u i) ^ 2`. -/
private lemma quadForm_orth_mulVec_hp {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    dotProduct (U.mulVec u) ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := by
            rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The quadratic form of `S H S` at `w`, `S` symmetric, is the quadratic form of `H` at `S w`. -/
private lemma quadForm_conj_hp {I : Type*} [Fintype I] (S H : Matrix I I ℝ)
    (hS : Sᵀ = S) (w : I → ℝ) :
    dotProduct w ((S * H * S).mulVec w) = dotProduct (S.mulVec w) (H.mulVec (S.mulVec w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS]

/-- **Hard Part 3b (`half_log_det_add_le_trace_sub_relative_sq_mathlib`).** Pure-Mathlib proof of the relative-Loewner log-det inequality preserving `K⁻¹`: `(1/2)(log det(K + P) - log det K) ≤ (1/2) Tr(K⁻¹ P) - (1/(4κ)) Tr((K⁻¹ P)²)`. -/
theorem half_log_det_add_le_trace_sub_relative_sq_mathlib {I : Type*} [Fintype I] [DecidableEq I] {K P : Matrix I I ℝ} (hK : K.IsSymm) (hP : P.IsSymm) (hK_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (K.mulVec v)) (hKP_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v ((K + P).mulVec v)) {κ : ℝ} (hκ : 1 ≤ κ) (hKP_le : ∀ v : I → ℝ, dotProduct v ((K + P).mulVec v) ≤ κ * dotProduct v (K.mulVec v)) : 0 < K.det ∧ 0 < (K + P).det ∧ (1 / 2 : ℝ) * (Real.log (K + P).det - Real.log K.det) ≤ (1 / 2 : ℝ) * Matrix.trace (K⁻¹ * P) - (1 / (4 * κ)) * Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) := by
  obtain ⟨U, lam, hUtU, hUUt, hK_diag⟩ := real_symm_spectral_decomp hK
  have hsingle_ne : ∀ (W : Matrix I I ℝ), Wᵀ * W = 1 → ∀ i : I,
      W.mulVec (Pi.single i (1 : ℝ)) ≠ 0 := by
    intro W hW i h0
    have h1 : (Wᵀ * W).mulVec (Pi.single i (1 : ℝ)) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [hW, Matrix.one_mulVec] at h1
    have hi := congrFun h1 i
    simp at hi
  have hsingle_sum : ∀ (ν : I → ℝ) (i : I),
      ∑ j : I, ν j * (Pi.single i (1 : ℝ) : I → ℝ) j ^ 2 = ν i := by
    intro ν i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hlam_pos : ∀ i : I, 0 < lam i := by
    intro i
    have hq : dotProduct (U.mulVec (Pi.single i 1)) (K.mulVec (U.mulVec (Pi.single i 1))) =
        lam i := by
      rw [hK_diag, quadForm_orth_mulVec_hp hUtU lam (Pi.single i 1), hsingle_sum lam i]
    rw [← hq]
    exact hK_pos _ (hsingle_ne U hUtU i)
  have hUdet2 : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUtU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hK_inv : K⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hK_diag]
    calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ lam i * (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun i : I ↦ lam i * (lam i)⁻¹) = fun _ ↦ (1 : ℝ) := by
              funext i
              exact mul_inv_cancel₀ (ne_of_gt (hlam_pos i))
            rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hKdet_eq : K.det = ∏ i : I, lam i := by
    rw [hK_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc U.det * (∏ i : I, lam i) * U.det = (U.det * U.det) * (∏ i : I, lam i) := by ring
      _ = ∏ i : I, lam i := by rw [hUdet2, one_mul]
  have hKdet_pos : 0 < K.det := hKdet_eq ▸ Finset.prod_pos fun i _ ↦ hlam_pos i
  set S : Matrix I I ℝ := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ with hS_def
  have hS_symm : Sᵀ = S := by
    rw [hS_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * S = K⁻¹ := by
    rw [hS_def, hK_inv]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
            · rfl
  have hSKS : S * K * S = 1 := by
    rw [hS_def, hK_diag]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal lam * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · have hs : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
              have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
                Real.mul_self_sqrt (hlam_pos i).le
              field_simp [hs]
              linarith
            · rfl
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hSdet2 : S.det * S.det = K.det⁻¹ := by
    have h1 : (S * K * S).det = 1 := by rw [hSKS, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hne : K.det ≠ 0 := ne_of_gt hKdet_pos
    field_simp [hne]
    linarith
  set M : Matrix I I ℝ := S * (K + P) * S with hM_def
  have hKP_symm : (K + P)ᵀ = K + P := by
    rw [Matrix.transpose_add, hK.eq, hP.eq]
  have hM_symm : M.IsSymm := by
    change (S * (K + P) * S)ᵀ = S * (K + P) * S
    rw [Matrix.transpose_mul, hS_symm, Matrix.transpose_mul, hS_symm, hKP_symm]
    exact (Matrix.mul_assoc S (K + P) S).symm
  obtain ⟨V, μ, hVtV, hVVt, hM_diag⟩ := real_symm_spectral_decomp hM_symm
  have hVdet2 : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hVtV
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hμ_bd : ∀ i : I, 0 < μ i ∧ μ i ≤ κ := by
    intro i
    have hw_ne : V.mulVec (Pi.single i (1 : ℝ)) ≠ 0 := hsingle_ne V hVtV i
    have hwM : dotProduct (V.mulVec (Pi.single i 1)) (M.mulVec (V.mulVec (Pi.single i 1))) =
        μ i := by
      rw [hM_diag, quadForm_orth_mulVec_hp hVtV μ (Pi.single i 1), hsingle_sum μ i]
    have hμ_eq : μ i = dotProduct (S.mulVec (V.mulVec (Pi.single i 1)))
        ((K + P).mulVec (S.mulVec (V.mulVec (Pi.single i 1)))) := by
      rw [← hwM]
      exact quadForm_conj_hp S (K + P) hS_symm _
    have hwK : dotProduct (S.mulVec (V.mulVec (Pi.single i 1)))
        (K.mulVec (S.mulVec (V.mulVec (Pi.single i 1)))) =
        dotProduct (V.mulVec (Pi.single i 1)) (V.mulVec (Pi.single i (1 : ℝ))) := by
      have h1 := quadForm_conj_hp S K hS_symm (V.mulVec (Pi.single i (1 : ℝ)))
      rw [hSKS, Matrix.one_mulVec] at h1
      exact h1.symm
    have hz_ne : S.mulVec (V.mulVec (Pi.single i (1 : ℝ))) ≠ 0 := by
      intro hz0
      have h1 : (S * K * S).mulVec (V.mulVec (Pi.single i (1 : ℝ))) = 0 := by
        rw [← Matrix.mulVec_mulVec, hz0, Matrix.mulVec_zero]
      rw [hSKS, Matrix.one_mulVec] at h1
      exact hw_ne h1
    have hww : dotProduct (V.mulVec (Pi.single i 1)) (V.mulVec (Pi.single i (1 : ℝ))) = 1 := by
      have h1 := quadForm_orth_mulVec_hp hVtV (fun _ : I ↦ (1 : ℝ)) (Pi.single i 1)
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt, Matrix.one_mulVec] at h1
      rw [h1]
      exact hsingle_sum (fun _ : I ↦ (1 : ℝ)) i
    refine ⟨?_, ?_⟩
    · rw [hμ_eq]
      exact hKP_pos _ hz_ne
    · rw [hμ_eq]
      have h1 := hKP_le (S.mulVec (V.mulVec (Pi.single i (1 : ℝ))))
      rw [hwK, hww, mul_one] at h1
      exact h1
  set Kc : Matrix I I ℝ := S * P * S with hKc_def
  have hKc_eq : Kc = M - 1 := by
    rw [hKc_def, hM_def, Matrix.mul_add, Matrix.add_mul, hSKS, add_sub_cancel_left]
  have hKc_diag : Kc = V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ := by
    rw [hKc_eq, hM_diag]
    have h1 : (1 : Matrix I I ℝ) = V * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
    conv_lhs => arg 2; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have htr_K1 : Matrix.trace Kc = ∑ i : I, (μ i - 1) := by
    rw [hKc_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hKc_sq : Kc * Kc = V * Matrix.diagonal (fun i ↦ (μ i - 1) * (μ i - 1)) * Vᵀ := by
    rw [hKc_diag]
    calc V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ *
          (V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ)
        = V * (Matrix.diagonal (fun i ↦ μ i - 1) * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ μ i - 1)) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ (μ i - 1) * (μ i - 1)) * Vᵀ := by
            rw [hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have htr_K2 : Matrix.trace (Kc * Kc) = ∑ i : I, (μ i - 1) * (μ i - 1) := by
    rw [hKc_sq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htr_Y1 : Matrix.trace (K⁻¹ * P) = ∑ i : I, (μ i - 1) := by
    rw [← htr_K1, hKc_def, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S, Matrix.mul_assoc]
  have htr_Y2 : Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) = ∑ i : I, (μ i - 1) * (μ i - 1) := by
    rw [← htr_K2, hKc_def]
    calc Matrix.trace (K⁻¹ * P * (K⁻¹ * P))
        = Matrix.trace (S * (S * P * S * S * P)) := by
            rw [← hSS]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * P * S * S * P) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * P * S * (S * P * S)) := by simp only [Matrix.mul_assoc]
  have hMdet_eq : M.det = ∏ i : I, μ i := by
    rw [hM_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc V.det * (∏ i : I, μ i) * V.det = (V.det * V.det) * (∏ i : I, μ i) := by ring
      _ = ∏ i : I, μ i := by rw [hVdet2, one_mul]
  have hMdet_ratio : M.det = (K + P).det / K.det := by
    rw [hM_def, Matrix.det_mul, Matrix.det_mul, div_eq_mul_inv]
    calc S.det * (K + P).det * S.det = (K + P).det * (S.det * S.det) := by ring
      _ = (K + P).det * K.det⁻¹ := by rw [hSdet2]
  have hprod_pos : 0 < ∏ i : I, μ i := Finset.prod_pos fun i _ ↦ (hμ_bd i).1
  have hKPdet_pos : 0 < (K + P).det := by
    have h1 : 0 < (K + P).det / K.det := by
      rw [← hMdet_ratio, hMdet_eq]
      exact hprod_pos
    have h2 := mul_pos h1 hKdet_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hKdet_pos)] at h2
  have hlog_eq : Real.log (K + P).det - Real.log K.det = ∑ i : I, Real.log (μ i) := by
    rw [← Real.log_div (ne_of_gt hKPdet_pos) (ne_of_gt hKdet_pos), ← hMdet_ratio, hMdet_eq,
      Real.log_prod fun i _ ↦ ne_of_gt (hμ_bd i).1]
  have hsum_le : ∑ i : I, Real.log (μ i) ≤
      ∑ i : I, ((μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * κ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := scalar_log_one_add_le_sub_sq hκ (x := μ i - 1) (by linarith [(hμ_bd i).1])
      (by linarith [(hμ_bd i).2])
    have h2 : (1 : ℝ) + (μ i - 1) = μ i := by ring
    rw [h2] at h1
    calc Real.log (μ i) ≤ (μ i - 1) - (μ i - 1) ^ 2 / (2 * κ) := h1
      _ = (μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * κ) := by ring
  have hrhs : ∑ i : I, ((μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * κ)) =
      (∑ i : I, (μ i - 1)) - 2 * ((1 / (4 * κ)) * ∑ i : I, (μ i - 1) * (μ i - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨hKdet_pos, hKPdet_pos, ?_⟩
  rw [hlog_eq, htr_Y1, htr_Y2]
  linarith [hsum_le, hrhs]

/-- **Hard Part 3c (`block_propagator_weitzenbock_logDet_drop`).** Combining `HP3b` with Lorentz block-diagonality (`Tr(K⁻¹ H_Weitz) = 0`): adding the total spin matrix `H_Weitz + H_para` to a coercive Lorentz-diagonal propagator `K` eliminates the first-order Weitzenböck trace identically and retains the full squared spin drop. -/
theorem block_propagator_weitzenbock_logDet_drop {I : Type*} [Fintype I] [DecidableEq I] {K H_weitz H_para : Matrix I I ℝ} (hK : K.IsSymm) (hW : H_weitz.IsSymm) (hP : H_para.IsSymm) (hK_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (K.mulVec v)) (hsum_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v ((K + (H_weitz + H_para)).mulVec v)) {κ : ℝ} (hκ : 1 ≤ κ) (hsum_le : ∀ v : I → ℝ, dotProduct v ((K + (H_weitz + H_para)).mulVec v) ≤ κ * dotProduct v (K.mulVec v)) (htrW : Matrix.trace (K⁻¹ * H_weitz) = 0) : (1 / 2 : ℝ) * (Real.log (K + (H_weitz + H_para)).det - Real.log K.det) ≤ (1 / 2 : ℝ) * Matrix.trace (K⁻¹ * H_para) - (1 / (4 * κ)) * Matrix.trace ((K⁻¹ * (H_weitz + H_para)) * (K⁻¹ * (H_weitz + H_para))) := by
  have hWP : (H_weitz + H_para).IsSymm := hW.add hP
  have h := (half_log_det_add_le_trace_sub_relative_sq_mathlib hK hWP hK_pos hsum_pos hκ hsum_le).2.2
  have htr : Matrix.trace (K⁻¹ * (H_weitz + H_para)) = Matrix.trace (K⁻¹ * H_para) := by
    rw [Matrix.mul_add, Matrix.trace_add, htrW, zero_add]
  rw [htr] at h
  exact h
end RelativeLoewnerPureMathlib

/-! ## Section 4 (`HP4`). Bulletproof complex cumulant-radius equivalence -/

section CumulantRadiusBulletproof

/-- Holomorphic logarithm of an entire function on an open ball where it has no zero. -/
theorem exists_holo_log_on_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {ρ : ℝ} (hne : ∀ z ∈ Metric.ball c ρ, f z ≠ 0) : ∃ g : ℂ → ℂ, g c = 0 ∧ (∀ z ∈ Metric.ball c ρ, HasDerivAt g (deriv f z / f z) z) ∧ ∀ z ∈ Metric.ball c ρ, f z = f c * Complex.exp (g z) := by
  have hq : DifferentiableOn ℂ (fun z : ℂ ↦ deriv f z / f z) (Metric.ball c ρ) := fun z hz ↦ ((hf.deriv z).div (hf z) (hne z hz)).differentiableWithinAt
  obtain ⟨g, hgc, hg⟩ := hq.isExactOn_ball.with_val_at c 0
  refine ⟨g, hgc, hg, fun z hz ↦ ?_⟩
  have hc : c ∈ Metric.ball c ρ := Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hz))
  have hu : ∀ w ∈ Metric.ball c ρ, HasDerivAt (fun w : ℂ ↦ f w * Complex.exp (-(g w))) 0 w
  intro w hw
  have h1 : HasDerivAt f (deriv f w) w := (hf w).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(g w))) (Complex.exp (-(g w)) * (-(deriv f w / f w))) w := ((hg w hw).neg).cexp
  have hinv : f w * (f w)⁻¹ = 1 := mul_inv_cancel₀ (hne w hw)
  have h4 : deriv f w * Complex.exp (-(g w)) + f w * (Complex.exp (-(g w)) * (-(deriv f w / f w))) = 0
  refine (calc deriv f w * Complex.exp (-(g w)) + f w * (Complex.exp (-(g w)) * (-(deriv f w / f w))) = deriv f w * Complex.exp (-(g w)) - deriv f w * Complex.exp (-(g w)) * (f w * (f w)⁻¹) := ?_
      _ = 0 := ?_)
  rw [div_eq_mul_inv]
  ring
  rw [hinv]
  ring
  exact (h1.mul h2).congr_deriv h4
  have hconst : f z * Complex.exp (-(g z)) = f c * Complex.exp (-(g c)) := IsOpen.is_const_of_deriv_eq_zero (f := fun w : ℂ ↦ f w * Complex.exp (-(g w))) Metric.isOpen_ball (convex_ball c ρ).isPreconnected (fun w hw ↦ (hu w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hu w hw).deriv) hz hc
  rw [hgc, neg_zero, Complex.exp_zero, mul_one] at hconst
  refine (calc f z = f z * Complex.exp (-(g z)) * Complex.exp (g z) := ?_
      _ = f c * Complex.exp (g z) := ?_)
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hconst]

/-- On the real diameter of a zero-free ball about `β₀`, `g` equals `log fr(x) - log fr(β₀)`. -/
theorem holo_log_real_diameter {f : ℂ → ℂ} (hf : Differentiable ℂ f) {fr : ℝ → ℝ} (hfr : ∀ x : ℝ, f (x : ℂ) = ((fr x : ℝ) : ℂ)) (hpos : ∀ x : ℝ, 0 < fr x) {β₀ ρ : ℝ} {g : ℂ → ℂ} (hg0 : g (β₀ : ℂ) = 0) (hg : ∀ z ∈ Metric.ball (β₀ : ℂ) ρ, HasDerivAt g (deriv f z / f z) z) (hexp : ∀ z ∈ Metric.ball (β₀ : ℂ) ρ, f z = f (β₀ : ℂ) * Complex.exp (g z)) {x : ℝ} (hx : |x - β₀| < ρ) : g (x : ℂ) = ((Real.log (fr x) - Real.log (fr β₀) : ℝ) : ℂ) := by
  have hball : ∀ y : ℝ, |y - β₀| < ρ → (y : ℂ) ∈ Metric.ball (β₀ : ℂ) ρ
  intro y hy
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hy
  have hDim : ∀ y : ℝ, (deriv f (y : ℂ)).im = 0
  intro y
  have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.I * f w) (-Complex.I * deriv f (y : ℂ)) (y : ℂ) := ((hf (y : ℂ)).hasDerivAt).const_mul (-Complex.I)
  have h2 : HasDerivAt (fun t : ℝ ↦ (-Complex.I * f (t : ℂ)).re) ((-Complex.I * deriv f (y : ℂ)).re) y := h1.real_of_complex
  have h3 : (fun t : ℝ ↦ (-Complex.I * f (t : ℂ)).re) = fun _ ↦ (0 : ℝ)
  funext t
  rw [hfr t]
  simp
  rw [h3] at h2
  simpa using h2.unique (hasDerivAt_const y (0 : ℝ))
  have hι : ∀ y : ℝ, |y - β₀| < ρ → HasDerivAt (fun t : ℝ ↦ (-Complex.I * g (t : ℂ)).re) 0 y
  intro y hy
  have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.I * g w) (-Complex.I * (deriv f (y : ℂ) / f (y : ℂ))) (y : ℂ) := (hg (y : ℂ) (hball y hy)).const_mul (-Complex.I)
  have h2 : HasDerivAt (fun t : ℝ ↦ (-Complex.I * g (t : ℂ)).re) ((-Complex.I * (deriv f (y : ℂ) / f (y : ℂ))).re) y := h1.real_of_complex
  have hD : deriv f (y : ℂ) = (((deriv f (y : ℂ)).re : ℝ) : ℂ)
  apply Complex.ext <;> simp [hDim y]
  have h3 : (-Complex.I * (deriv f (y : ℂ) / f (y : ℂ))).re = 0
  rw [hfr y, hD, ← Complex.ofReal_div]
  simp
  exact h2.congr_deriv h3
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hx
  have hmem : ∀ y : ℝ, y ∈ Set.Ioo (β₀ - ρ) (β₀ + ρ) → |y - β₀| < ρ
  intro y hy
  rw [abs_lt]
  constructor <;> linarith [hy.1, hy.2]
  have hxmem : x ∈ Set.Ioo (β₀ - ρ) (β₀ + ρ)
  rw [abs_lt] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hβmem : β₀ ∈ Set.Ioo (β₀ - ρ) (β₀ + ρ) := ⟨by linarith, by linarith⟩
  have hconst : (-Complex.I * g (x : ℂ)).re = (-Complex.I * g (β₀ : ℂ)).re := IsOpen.is_const_of_deriv_eq_zero (f := fun t : ℝ ↦ (-Complex.I * g (t : ℂ)).re) isOpen_Ioo isPreconnected_Ioo (fun y hy ↦ (hι y (hmem y hy)).differentiableAt.differentiableWithinAt) (fun y hy ↦ (hι y (hmem y hy)).deriv) hxmem hβmem
  have him : (g (x : ℂ)).im = 0
  rw [hg0] at hconst
  simpa using hconst
  have hgx : g (x : ℂ) = (((g (x : ℂ)).re : ℝ) : ℂ)
  apply Complex.ext <;> simp [him]
  have h5 := hexp (x : ℂ) (hball x hx)
  rw [hfr x, hfr β₀, hgx, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h5
  have h6 : fr x = fr β₀ * Real.exp ((g (x : ℂ)).re) := Complex.ofReal_injective h5
  have h7 : Real.log (fr x) = Real.log (fr β₀) + (g (x : ℂ)).re
  rw [h6, Real.log_mul (hpos β₀).ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hgx, show (g (x : ℂ)).re = Real.log (fr x) - Real.log (fr β₀) by linarith]

/-- Iterated complex derivatives on the real diameter match real iterated derivatives. -/
theorem iteratedDeriv_real_of_complex {g : ℂ → ℂ} {gr : ℝ → ℝ} {β₀ R : ℝ} (hg : DifferentiableOn ℂ g (Metric.ball (β₀ : ℂ) R)) (hgr : ∀ b : ℝ, |b - β₀| < R → g (b : ℂ) = ((gr b : ℝ) : ℂ)) (n : ℕ) : ∀ b : ℝ, |b - β₀| < R → iteratedDeriv n g (b : ℂ) = ((iteratedDeriv n gr b : ℝ) : ℂ) := by
  induction' n with n ih
  intro b hb
  simp [hgr b hb]
  intro b hb
  have hball : ∀ y : ℝ, |y - β₀| < R → (y : ℂ) ∈ Metric.ball (β₀ : ℂ) R
  intro y hy
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hy
  have hana : AnalyticOnNhd ℂ g (Metric.ball (β₀ : ℂ) R) := hg.analyticOnNhd Metric.isOpen_ball
  have hd_g : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g (b : ℂ)) (b : ℂ)
  rw [iteratedDeriv_succ]
  have han : AnalyticAt ℂ (iteratedDeriv n g) (b : ℂ)
  rw [iteratedDeriv_eq_iterate]
  exact hana.iterated_deriv n (b : ℂ) (hball b hb)
  exact han.differentiableAt.hasDerivAt
  have hcongr : (iteratedDeriv n gr) =ᶠ[𝓝 b] fun t : ℝ ↦ (iteratedDeriv n g (t : ℂ)).re
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b (ε := R - |b - β₀|) (by linarith)) fun t ht ↦ ?_
  have ht' : |t - β₀| < R
  rw [Metric.mem_ball, Real.dist_eq] at ht
  linarith [abs_sub_le t b β₀]
  change iteratedDeriv n gr t = (iteratedDeriv n g (t : ℂ)).re
  rw [ih t ht', Complex.ofReal_re]
  have hd_gr : HasDerivAt (iteratedDeriv n gr) ((iteratedDeriv (n + 1) g (b : ℂ)).re) b := hd_g.real_of_complex.congr_of_eventuallyEq hcongr
  have hre_eq : iteratedDeriv (n + 1) gr b = (iteratedDeriv (n + 1) g (b : ℂ)).re
  rw [iteratedDeriv_succ]
  exact hd_gr.deriv
  have him_zero : (iteratedDeriv (n + 1) g (b : ℂ)).im = 0
  have hcongr_im : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 b] fun t : ℝ ↦ (-Complex.I * iteratedDeriv n g (t : ℂ)).re
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b (ε := R - |b - β₀|) (by linarith)) fun t ht ↦ ?_
  have ht' : |t - β₀| < R
  rw [Metric.mem_ball, Real.dist_eq] at ht
  linarith [abs_sub_le t b β₀]
  change (0 : ℝ) = (-Complex.I * iteratedDeriv n g (t : ℂ)).re
  rw [ih t ht']
  simp
  have h0 := ((hd_g.const_mul (-Complex.I)).real_of_complex.congr_of_eventuallyEq hcongr_im).unique (hasDerivAt_const b (0 : ℝ))
  simpa using h0
  apply Complex.ext <;> simp [hre_eq, him_zero]

/-- **Hard Part 4 (`entire_ne_zero_iff_cumulantRadius`).** Bulletproof equivalence for ANY entire function `Z : ℂ → ℂ` equal to a strictly positive real function `Zr` on `ℝ`: `Z` has no zero in `Metric.ball (β₀ : ℂ) R` if and only if for every `0 < r < R` there exists `M ≥ 0` such that `|iteratedDeriv n (fun b ↦ Real.log (Zr b)) β₀| ≤ n! * M * r⁻¹ ^ n` for all `n ≥ 1`. Bypasses `formalMultilinearSeries ℝ` completely via local holomorphic log + `Complex.hasSum_taylorSeries_on_ball` + identity theorem. -/
theorem entire_ne_zero_iff_cumulantRadius {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z) {Zr : ℝ → ℝ} (hZr : ∀ b : ℝ, Z (b : ℂ) = ((Zr b : ℝ) : ℂ)) (hpos : ∀ b : ℝ, 0 < Zr b) {β₀ R : ℝ} (hR : 0 < R) : (∀ z ∈ Metric.ball (β₀ : ℂ) R, Z z ≠ 0) ↔ (∀ r : ℝ, 0 < r → r < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → |iteratedDeriv n (fun b : ℝ ↦ Real.log (Zr b)) β₀| ≤ (n.factorial : ℝ) * M * (r⁻¹) ^ n) := by
  constructor
  intro hne r hr hrR
  obtain ⟨g, hg0, hgd, hgexp⟩ := exists_holo_log_on_ball hZ hne
  have hgdiff : DifferentiableOn ℂ g (Metric.ball (β₀ : ℂ) R) := fun w hw ↦ (hgd w hw).differentiableAt.differentiableWithinAt
  have hgreal : ∀ b : ℝ, |b - β₀| < R → g (b : ℂ) = ((Real.log (Zr b) - Real.log (Zr β₀) : ℝ) : ℂ) := fun b hb ↦ holo_log_real_diameter hZ hZr hpos hg0 hgd hgexp hb
  let r' : ℝ := (r + R) / 2
  have hr_lt_r' : r < r'
  dsimp [r']
  linarith
  have hr'_lt_R : r' < R
  dsimp [r']
  linarith
  have hcont : ContinuousOn g (Metric.closedBall (β₀ : ℂ) r') := (hgdiff.mono (Metric.closedBall_subset_ball hr'_lt_R)).continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (β₀ : ℂ) r').exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 0, le_max_right _ _, fun n hn ↦ ?_⟩
  have hdiff_r : DiffContOnCl ℂ g (Metric.ball (β₀ : ℂ) r) := hgdiff.diffContOnCl_ball (Metric.closedBall_subset_ball hrR)
  have hsphere : ∀ z ∈ Metric.sphere (β₀ : ℂ) r, ‖g z‖ ≤ max M₀ 0 := fun z hz ↦ (hM₀ z (Metric.closedBall_subset_closedBall hr_lt_r'.le (Metric.sphere_subset_closedBall hz))).trans (le_max_left _ _)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff_r hsphere
  have hder := iteratedDeriv_real_of_complex hgdiff hgreal n β₀ (by simpa using hR)
  have hshift_der : iteratedDeriv n (fun b : ℝ ↦ Real.log (Zr b) - Real.log (Zr β₀)) β₀ = iteratedDeriv n (fun b : ℝ ↦ Real.log (Zr b)) β₀
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  funext x
  exact deriv_sub_const (Real.log (Zr β₀))
  rw [hshift_der] at hder
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hder]
  refine hcauchy.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, inv_pow]
  intro hcum z hz
  have hdist : ‖z - (β₀ : ℂ)‖ < R
  rw [← dist_eq_norm]
  exact Metric.mem_ball.mp hz
  let r : ℝ := (‖z - (β₀ : ℂ)‖ + R) / 2
  have hr_pos : 0 < r
  have := norm_nonneg (z - (β₀ : ℂ))
  dsimp [r]
  linarith
  have hr_lt_R : r < R
  dsimp [r]
  linarith
  have hz_r : z ∈ Metric.ball (β₀ : ℂ) r
  rw [Metric.mem_ball, dist_eq_norm]
  dsimp [r]
  linarith
  obtain ⟨M, hM0, hM⟩ := hcum r hr_pos hr_lt_R
  let κ : ℕ → ℝ := fun n ↦ iteratedDeriv n (fun b : ℝ ↦ Real.log (Zr b)) β₀
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((κ n / (n.factorial : ℝ) : ℝ) : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal r ≤ p.radius
  refine FormalMultilinearSeries.le_radius_of_bound p (max M 1) fun n ↦ ?_
  change ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * ((Real.toNNReal r : NNReal) : ℝ) ^ n ≤ max M 1
  rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal r hr_pos.le]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  simp [c]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcn : ‖c n‖ = |κ n| / (n.factorial : ℝ)
  simp only [c, hn.ne', ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hfac]
  rw [hcn]
  have h1 : |κ n| / (n.factorial : ℝ) ≤ M * (r⁻¹) ^ n
  rw [div_le_iff₀ hfac]
  have := hM n hn
  linarith [show (n.factorial : ℝ) * (M * (r⁻¹) ^ n) = (n.factorial : ℝ) * M * (r⁻¹) ^ n by ring]
  refine (calc |κ n| / (n.factorial : ℝ) * r ^ n ≤ (max M 1 * (r⁻¹) ^ n) * r ^ n := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg (inv_nonneg.mpr hr_pos.le) n))) (pow_nonneg hr_pos.le n)
      _ = max M 1 * ((r⁻¹ * r) ^ n) := ?_
      _ = max M 1 := ?_)
  rw [mul_assoc, ← mul_pow]
  rw [inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
  let g : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * (w - (β₀ : ℂ)) ^ n
  have hg_fps : HasFPowerSeriesOnBall g p (β₀ : ℂ) (ENNReal.ofReal r)
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr_pos, fun {y} hy ↦ ?_⟩
  have hs1 := FormalMultilinearSeries.hasSum p (Metric.eball_subset_eball hrad hy)
  have hsum_eq : g ((β₀ : ℂ) + y) = FormalMultilinearSeries.sum p y
  change (∑' n : ℕ, c n * ((β₀ : ℂ) + y - (β₀ : ℂ)) ^ n) = ∑' n : ℕ, (FormalMultilinearSeries.ofScalars ℂ c n) fun _ ↦ y
  refine tsum_congr fun n ↦ ?_
  rw [add_sub_cancel_left, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [hsum_eq]
  exact hs1
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball (β₀ : ℂ) r)
  refine hg_fps.analyticOnNhd.mono fun w hw ↦ ?_
  rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos]
  exact Metric.mem_ball.mp hw
  have hZ0_ne : Z (β₀ : ℂ) ≠ 0
  rw [hZr β₀]
  exact Complex.ofReal_ne_zero.mpr (hpos β₀).ne'
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ne⟩ := Metric.eventually_nhds_iff.mp (hZ.continuous.continuousAt.eventually_ne hZ0_ne)
  let δ : ℝ := min δ₁ r
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hr_pos
  have hne_δ : ∀ w ∈ Metric.ball (β₀ : ℂ) δ, Z w ≠ 0 := fun w hw ↦ hδ₁_ne (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
  obtain ⟨hloc, hhloc0, hhlocd, hhlocexp⟩ := exists_holo_log_on_ball hZ hne_δ
  have hhloc_diff : DifferentiableOn ℂ hloc (Metric.ball (β₀ : ℂ) δ) := fun w hw ↦ (hhlocd w hw).differentiableAt.differentiableWithinAt
  have hhloc_real : ∀ b : ℝ, |b - β₀| < δ → hloc (b : ℂ) = ((Real.log (Zr b) - Real.log (Zr β₀) : ℝ) : ℂ) := fun b hb ↦ holo_log_real_diameter hZ hZr hpos hhloc0 hhlocd hhlocexp hb
  have hagree_ball : ∀ w ∈ Metric.ball (β₀ : ℂ) δ, Z w = Z (β₀ : ℂ) * Complex.exp (g w)
  intro w hw
  have htay := Complex.hasSum_taylorSeries_on_ball hhloc_diff hw
  have hterm_eq : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • (w - (β₀ : ℂ)) ^ n • iteratedDeriv n hloc (β₀ : ℂ) = c n * (w - (β₀ : ℂ)) ^ n
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  simp [c, hhloc0]
  have hder := iteratedDeriv_real_of_complex hhloc_diff hhloc_real n β₀ (by simpa using hδ_pos)
  have hshift_der : iteratedDeriv n (fun b : ℝ ↦ Real.log (Zr b) - Real.log (Zr β₀)) β₀ = κ n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change iteratedDeriv (k + 1) (fun b : ℝ ↦ Real.log (Zr b) - Real.log (Zr β₀)) β₀ = iteratedDeriv (k + 1) (fun b : ℝ ↦ Real.log (Zr b)) β₀
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  funext x
  exact deriv_sub_const (Real.log (Zr β₀))
  rw [hshift_der] at hder
  simp only [c, hn.ne', ↓reduceIte, hder, smul_eq_mul]
  push_cast
  ring
  have hgw : g w = hloc w
  have htay' : HasSum (fun n : ℕ ↦ c n * (w - (β₀ : ℂ)) ^ n) (hloc w) := htay.congr_fun fun n ↦ (hterm_eq n).symm
  exact htay'.tsum_eq
  rw [hgw]
  exact hhlocexp w hw
  let rhs : ℂ → ℂ := fun w ↦ Z (β₀ : ℂ) * Complex.exp (g w)
  have hlhs_ana : AnalyticOnNhd ℂ Z (Metric.ball (β₀ : ℂ) r) := fun w _ ↦ hZ.analyticAt w
  have hrhs_ana : AnalyticOnNhd ℂ rhs (Metric.ball (β₀ : ℂ) r) := fun w hw ↦ analyticAt_const.mul (hg_ana w hw).cexp
  have hev : Z =ᶠ[𝓝 (β₀ : ℂ)] rhs := Filter.eventually_of_mem (Metric.ball_mem_nhds (β₀ : ℂ) hδ_pos) hagree_ball
  have heq_r : Set.EqOn Z rhs (Metric.ball (β₀ : ℂ) r) := hlhs_ana.eqOn_of_preconnected_of_eventuallyEq hrhs_ana (convex_ball (β₀ : ℂ) r).isPreconnected (Metric.mem_ball_self hr_pos) hev
  rw [heq_r hz_r]
  exact mul_ne_zero hZ0_ne (Complex.exp_ne_zero _)
end CumulantRadiusBulletproof

/-! ## Section 5 (`HP5`). Sharp replica-coalescence coupling to `referenceTest` and coldness -/

section ReplicaCoalescenceToColdness

/-- **Sharp Pointwise Coalescence Elimination (`abs_sub_le_two_eta_div_one_sub`).** For `a, b ≥ 0` and `0 ≤ η < 1`, `|a - b| ≤ η (a + b)` eliminates `b` completely: `|a - b| ≤ (2 η / (1 - η)) * a`. -/
theorem abs_sub_le_two_eta_div_one_sub {a b η : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hη0 : 0 ≤ η) (hη1 : η < 1) (h : |a - b| ≤ η * (a + b)) : |a - b| ≤ (2 * η / (1 - η)) * a := by
  have h1 : 0 < 1 - η := by linarith
  have hb' : b ≤ a + |a - b| := by linarith [neg_abs_le (a - b)]
  have h2 : |a - b| ≤ η * (2 * a + |a - b|) := by
    nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hb')]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  nlinarith [h2]

/-- For `0 ≤ η ≤ 1 / 27`, `(2 η / (1 - η))² ≤ 1 / 169 ≤ 1 / 162`. -/
theorem two_eta_div_one_sub_sq_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 27) : (2 * η / (1 - η)) ^ 2 ≤ 1 / 162 := by
  have h1 : 0 < 1 - η
  linarith
  have hfrac : 2 * η / (1 - η) ≤ 1 / 13
  rw [div_le_div_iff₀ h1 (by norm_num : (0 : ℝ) < 13)]
  linarith
  have hsq : (2 * η / (1 - η)) ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (by linarith) h1.le) hfrac 2
  linarith [show (1 / 13 : ℝ) ^ 2 ≤ 1 / 162 by norm_num]

/-- **Hard Part 5 (`cold_of_replica_coalescence`).** Complete self-contained chain on any finite slice space `X` with normalized measure `μ` (`∑ x, μ x = 1`, `μ x ≥ 0`) and symmetric non-negative transfer kernel `w : X → X → ℝ`: a replica-coalescence non-meeting bound `η ≤ 1 / 27` against any reference pair `(u, v)` with `w u v > 0` proves: 1. `referenceTest`: `∑ x, ∑ z, μ x * μ z * (w x z * w u v - w x v * w u z)² ≤ H * (w u v)² / 162`; 2. `factorTest`: `∃ f g` of unit `L²` norm with `C² ≥ (161 / 162) * H`; 3. `coldness`: `2 * Real.log H - Real.log F ≤ 323 / 25921 < 1 / 80`, where `H = ∑ x, ∑ z, μ x * μ z * (w x z)²` and `F = ∑ x, ∑ y, μ x * μ y * (k x y)²` with `k x y = ∑ z, μ z * w x z * w y z`. -/
theorem cold_of_replica_coalescence {X : Type*} [Fintype X] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) {w : X → X → ℝ} (hw : ∀ x z, 0 ≤ w x z) (_hwsym : ∀ x z, w x z = w z x) (u v : X) (huv : 0 < w u v) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 27) (hcoal : ∀ x z : X, |w x z * w u v - w x v * w u z| ≤ η * (w x z * w u v + w x v * w u z)) (hH_pos : 0 < ∑ x : X, ∑ z : X, μ x * μ z * (w x z) ^ 2) : let H : ℝ := ∑ x : X, ∑ z : X, μ x * μ z * (w x z) ^ 2; let k : X → X → ℝ := fun x y ↦ ∑ z : X, μ z * w x z * w y z; let F : ℝ := ∑ x : X, ∑ y : X, μ x * μ y * (k x y) ^ 2; (∑ x : X, ∑ z : X, μ x * μ z * (w x z * w u v - w x v * w u z) ^ 2 ≤ H * (w u v) ^ 2 / 162) ∧ (∃ f g : X → ℝ, (∑ x : X, μ x * (f x) ^ 2 = 1) ∧ (∑ z : X, μ z * (g z) ^ 2 = 1) ∧ (161 / 162 : ℝ) * H ≤ (∑ x : X, ∑ z : X, μ x * μ z * w x z * f x * g z) ^ 2) ∧ (0 < F ∧ 2 * Real.log H - Real.log F ≤ 323 / 25921 ∧ 2 * Real.log H - Real.log F < 1 / 80) := by
  intro H k F
  have href : ∑ x : X, ∑ z : X, μ x * μ z * (w x z * w u v - w x v * w u z) ^ 2 ≤ H * (w u v) ^ 2 / 162
  have hη1 : η < 1
  linarith
  have hsq_c := two_eta_div_one_sub_sq_le hη0 hη
  have hpt : ∀ x z : X, μ x * μ z * (w x z * w u v - w x v * w u z) ^ 2 ≤ (1 / 162 : ℝ) * (w u v) ^ 2 * (μ x * μ z * (w x z) ^ 2)
  intro x z
  have h1 := abs_sub_le_two_eta_div_one_sub (mul_nonneg (hw x z) huv.le) (mul_nonneg (hw x v) (hw u z)) hη0 hη1 (hcoal x z)
  have h2 : (w x z * w u v - w x v * w u z) ^ 2 ≤ (2 * η / (1 - η)) ^ 2 * (w x z * w u v) ^ 2
  have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs, mul_pow] at hs
  have h3 : (w x z * w u v - w x v * w u z) ^ 2 ≤ (1 / 162 : ℝ) * (w u v) ^ 2 * (w x z) ^ 2
  refine (calc (w x z * w u v - w x v * w u z) ^ 2 ≤ (2 * η / (1 - η)) ^ 2 * (w x z * w u v) ^ 2 := h2
      _ ≤ (1 / 162 : ℝ) * (w x z * w u v) ^ 2 := mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)
      _ = (1 / 162 : ℝ) * (w u v) ^ 2 * (w x z) ^ 2 := ?_)
  ring
  have hμ2 : 0 ≤ μ x * μ z := mul_nonneg (hμ x) (hμ z)
  nlinarith
  refine (calc ∑ x : X, ∑ z : X, μ x * μ z * (w x z * w u v - w x v * w u z) ^ 2 ≤ ∑ x : X, ∑ z : X, (1 / 162 : ℝ) * (w u v) ^ 2 * (μ x * μ z * (w x z) ^ 2) := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ hpt x z
      _ = (1 / 162 : ℝ) * (w u v) ^ 2 * H := ?_
      _ = H * (w u v) ^ 2 / 162 := ?_)
  dsimp [H]
  simp_rw [← Finset.mul_sum]
  ring
  set Nf : ℝ := ∑ x : X, μ x * (w x v) ^ 2
  set Ng : ℝ := ∑ z : X, μ z * (w u z) ^ 2
  have hNf_nn : 0 ≤ Nf := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (sq_nonneg _)
  have hNg_nn : 0 ≤ Ng := Finset.sum_nonneg fun z _ ↦ mul_nonneg (hμ z) (sq_nonneg _)
  have hB_err : ∑ x : X, ∑ z : X, μ x * μ z * (w x z - w x v * w u z / w u v) ^ 2 ≤ H / 162
  have hdiv : ∀ x z : X, μ x * μ z * (w x z - w x v * w u z / w u v) ^ 2 = (μ x * μ z * (w x z * w u v - w x v * w u z) ^ 2) / (w u v) ^ 2
  intro x z
  field_simp [huv.ne']
  simp_rw [hdiv, ← Finset.sum_div]
  rw [div_le_iff₀ (sq_pos_of_pos huv)]
  linarith [href]
  have hNfNg_pos : 0 < Nf * Ng
  by_contra hle
  have h0 : Nf * Ng = 0 := le_antisymm (not_lt.mp hle) (mul_nonneg hNf_nn hNg_nn)
  have hzero : ∀ x z : X, μ x * μ z * (w x v * w u z) ^ 2 = 0
  intro x z
  have hsum0 : ∑ x' : X, ∑ z' : X, μ x' * μ z' * (w x' v * w u z') ^ 2 = 0
  have hfac : ∑ x' : X, ∑ z' : X, μ x' * μ z' * (w x' v * w u z') ^ 2 = Nf * Ng
  dsimp [Nf, Ng]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  ring
  rw [hfac, h0]
  have hterm_nn : ∀ x' z' : X, 0 ≤ μ x' * μ z' * (w x' v * w u z') ^ 2 := fun x' z' ↦ mul_nonneg (mul_nonneg (hμ x') (hμ z')) (sq_nonneg _)
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ Finset.sum_nonneg fun z' _ ↦ hterm_nn x' z')).mp hsum0 x (Finset.mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ ↦ hterm_nn x z')).mp hrow0 z (Finset.mem_univ z)
  have hHeq : ∑ x : X, ∑ z : X, μ x * μ z * (w x z - w x v * w u z / w u v) ^ 2 = H
  dsimp [H]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hxz := hzero x z
  rcases mul_eq_zero.mp hxz with hμ0 | hw0
  rw [hμ0, zero_mul, zero_mul]
  have hw1 : w x v * w u z = 0 := sq_eq_zero_iff.mp hw0
  rw [hw1, zero_div, sub_zero]
  rw [hHeq] at hB_err
  linarith [hH_pos]
  have hNf_pos : 0 < Nf
  rcases hNf_nn.eq_or_lt with h0 | hp
  rw [← h0, zero_mul] at hNfNg_pos
  exact absurd hNfNg_pos (lt_irrefl _)
  exact hp
  have hNg_pos : 0 < Ng
  rcases hNg_nn.eq_or_lt with h0 | hp
  rw [← h0, mul_zero] at hNfNg_pos
  exact absurd hNfNg_pos (lt_irrefl _)
  exact hp
  let f : X → ℝ := fun x ↦ w x v / Real.sqrt Nf
  let g : X → ℝ := fun z ↦ w u z / Real.sqrt Ng
  have hf_norm : ∑ x : X, μ x * (f x) ^ 2 = 1
  dsimp [f]
  have h1 : ∀ x : X, μ x * (w x v / Real.sqrt Nf) ^ 2 = (μ x * (w x v) ^ 2) / Nf
  intro x
  rw [div_pow, Real.sq_sqrt hNf_pos.le]
  ring
  simp_rw [h1, ← Finset.sum_div]
  exact div_self hNf_pos.ne'
  have hg_norm : ∑ z : X, μ z * (g z) ^ 2 = 1
  dsimp [g]
  have h1 : ∀ z : X, μ z * (w u z / Real.sqrt Ng) ^ 2 = (μ z * (w u z) ^ 2) / Ng
  intro z
  rw [div_pow, Real.sq_sqrt hNg_pos.le]
  ring
  simp_rw [h1, ← Finset.sum_div]
  exact div_self hNg_pos.ne'
  let a : ℝ := Real.sqrt Nf * Real.sqrt Ng / w u v
  let C : ℝ := ∑ x : X, ∑ z : X, μ x * μ z * w x z * f x * g z
  have hprod_eq : ∀ x z : X, a * f x * g z = w x v * w u z / w u v
  intro x z
  dsimp [a, f, g]
  have hs1 : Real.sqrt Nf ≠ 0 := (Real.sqrt_pos.mpr hNf_pos).ne'
  have hs2 : Real.sqrt Ng ≠ 0 := (Real.sqrt_pos.mpr hNg_pos).ne'
  field_simp [hs1, hs2, huv.ne']
  have hexp_err : ∑ x : X, ∑ z : X, μ x * μ z * (w x z - a * f x * g z) ^ 2 = H - 2 * a * C + a ^ 2
  have hpt : ∀ x z : X, μ x * μ z * (w x z - a * f x * g z) ^ 2 = μ x * μ z * (w x z) ^ 2 - 2 * a * (μ x * μ z * w x z * f x * g z) + a ^ 2 * ((μ x * (f x) ^ 2) * (μ z * (g z) ^ 2))
  intro x z
  ring
  have hfg : ∑ x : X, ∑ z : X, (μ x * (f x) ^ 2) * (μ z * (g z) ^ 2) = 1
  have hrow : ∀ x : X, ∑ z : X, (μ x * (f x) ^ 2) * (μ z * (g z) ^ 2) = μ x * (f x) ^ 2
  intro x
  rw [← Finset.mul_sum, hg_norm, mul_one]
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x]
  exact hf_norm
  refine (calc ∑ x : X, ∑ z : X, μ x * μ z * (w x z - a * f x * g z) ^ 2 = ∑ x : X, ∑ z : X, (μ x * μ z * (w x z) ^ 2 - 2 * a * (μ x * μ z * w x z * f x * g z) + a ^ 2 * ((μ x * (f x) ^ 2) * (μ z * (g z) ^ 2))) := Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ hpt x z
      _ = H - 2 * a * C + a ^ 2 * (∑ x : X, ∑ z : X, (μ x * (f x) ^ 2) * (μ z * (g z) ^ 2)) := ?_
      _ = H - 2 * a * C + a ^ 2 := ?_)
  simp only [H, C, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hfg, mul_one]
  have hfactor : (161 / 162 : ℝ) * H ≤ C ^ 2
  have h1 : ∑ x : X, ∑ z : X, μ x * μ z * (w x z - a * f x * g z) ^ 2 ≤ H / 162
  simpa [hprod_eq] using hB_err
  rw [hexp_err] at h1
  nlinarith [sq_nonneg (a - C)]
  let b : X → ℝ := fun z ↦ ∑ x : X, μ x * w x z * f x
  have hC_eq_b : C = ∑ z : X, μ z * b z * g z
  dsimp [C, b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring
  have hCS1 : C ^ 2 ≤ ∑ z : X, μ z * (b z) ^ 2
  rw [hC_eq_b]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun z ↦ Real.sqrt (μ z) * b z) (fun z ↦ Real.sqrt (μ z) * g z)
  have hL : ∑ z : X, (Real.sqrt (μ z) * b z) * (Real.sqrt (μ z) * g z) = ∑ z : X, μ z * b z * g z
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine (calc Real.sqrt (μ z) * b z * (Real.sqrt (μ z) * g z) = (Real.sqrt (μ z) * Real.sqrt (μ z)) * b z * g z := ?_
      _ = μ z * b z * g z := ?_)
  ring
  rw [Real.mul_self_sqrt (hμ z)]
  have hR1 : ∑ z : X, (Real.sqrt (μ z) * b z) ^ 2 = ∑ z : X, μ z * (b z) ^ 2
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (hμ z)]
  have hR2 : ∑ z : X, (Real.sqrt (μ z) * g z) ^ 2 = 1
  rw [← hg_norm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (hμ z)]
  rw [hL, hR1, hR2, mul_one] at h
  exact h
  have hb_eq_k : ∑ z : X, μ z * (b z) ^ 2 = ∑ x : X, ∑ y : X, μ x * μ y * k x y * f x * f y
  have h1 : ∀ z : X, μ z * (b z) ^ 2 = ∑ x : X, ∑ y : X, μ x * μ y * (μ z * w x z * w y z) * f x * f y
  intro z
  dsimp [b]
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp [k]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have hCS2 : (∑ x : X, ∑ y : X, μ x * μ y * k x y * f x * f y) ^ 2 ≤ F
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X × X)) (fun p ↦ Real.sqrt (μ p.1 * μ p.2) * k p.1 p.2) (fun p ↦ Real.sqrt (μ p.1 * μ p.2) * (f p.1 * f p.2))
  have hL : ∑ p : X × X, (Real.sqrt (μ p.1 * μ p.2) * k p.1 p.2) * (Real.sqrt (μ p.1 * μ p.2) * (f p.1 * f p.2)) = ∑ x : X, ∑ y : X, μ x * μ y * k x y * f x * f y
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  refine (calc Real.sqrt (μ x * μ y) * k x y * (Real.sqrt (μ x * μ y) * (f x * f y)) = (Real.sqrt (μ x * μ y) * Real.sqrt (μ x * μ y)) * k x y * f x * f y := ?_
      _ = μ x * μ y * k x y * f x * f y := ?_)
  ring
  rw [Real.mul_self_sqrt (mul_nonneg (hμ x) (hμ y))]
  have hR1 : ∑ p : X × X, (Real.sqrt (μ p.1 * μ p.2) * k p.1 p.2) ^ 2 = F
  dsimp [F]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ x) (hμ y))]
  have hR2 : ∑ p : X × X, (Real.sqrt (μ p.1 * μ p.2) * (f p.1 * f p.2)) ^ 2 = 1
  rw [Fintype.sum_prod_type]
  have h2 : ∑ x : X, ∑ y : X, (Real.sqrt (μ x * μ y) * (f x * f y)) ^ 2 = ∑ x : X, (μ x * (f x) ^ 2) * (∑ y : X, μ y * (f y) ^ 2)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ x) (hμ y))]
  ring
  rw [h2]
  simp_rw [hf_norm, mul_one]
  exact hf_norm
  rw [hL, hR1, hR2, mul_one] at h
  exact h
  have hC4_le_F : C ^ 4 ≤ F
  have h1 : (C ^ 2) ^ 2 ≤ (∑ z : X, μ z * (b z) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg C) hCS1 2
  rw [hb_eq_k] at h1
  have hpow : C ^ 4 = (C ^ 2) ^ 2
  ring
  rw [hpow]
  exact h1.trans hCS2
  have hF_ge : ((161 / 162 : ℝ) * H) ^ 2 ≤ F
  have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161 / 162) hH_pos.le) hfactor 2
  have hpow : (C ^ 2) ^ 2 = C ^ 4 := by ring
  rw [hpow] at h1
  exact h1.trans hC4_le_F
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF_ge
  have hdefect : 2 * Real.log H - Real.log F ≤ 323 / 25921
  have hlog_eq : 2 * Real.log H - Real.log F = Real.log (H ^ 2 / F)
  rw [Real.log_div (sq_pos_of_pos hH_pos).ne' hF_pos.ne', Real.log_pow]
  ring
  have hlog_le : Real.log (H ^ 2 / F) ≤ H ^ 2 / F - 1 := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hH_pos) hF_pos)
  have hrat : H ^ 2 / F ≤ (162 / 161 : ℝ) ^ 2
  rw [div_le_iff₀ hF_pos]
  have h1 : (161 / 162 : ℝ) ^ 2 * H ^ 2 ≤ F
  simpa [mul_pow] using hF_ge
  nlinarith
  rw [hlog_eq]
  linarith [hlog_le, hrat, show (162 / 161 : ℝ) ^ 2 - 1 = 323 / 25921 by norm_num]
  exact ⟨href, ⟨f, g, hf_norm, hg_norm, hfactor⟩, hF_pos, hdefect, by linarith⟩
end ReplicaCoalescenceToColdness
end
end Aperanton.HardPartsProved4D
