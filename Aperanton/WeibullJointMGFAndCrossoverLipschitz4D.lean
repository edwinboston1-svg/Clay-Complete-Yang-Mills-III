/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Joint Sum-of-Weibulls Multi-Channel MGF Cure (`[W1-3]/[W1-4]`), Higher-Power Linear-MGF
Refutation, Stein-BEL / `DCHB` UV Stiffness Drop, and `M₀`-Independent Lipschitz Crossover Descent
(`WJMC1`–`WJMC4`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 124 (`WJMC1`–`WJMC4`):

1. **Wall I (`WJMC1`–`WJMC2`, curing `[W1-3]+[W1-4]` in `CLLC2` & `Clay §9 MGFW2`):**
   - `WJMC1` (`pow_le_self_pow_mul_exp`, `prod_pow_le_prod_self_pow_mul_exp_sum`,
     `joint_weibull_mgf_product_moment_le`): proves without single-site Hölder (`|X_i(0)|^k`,
     which diverges as `(k L)! >> (k!)^2` for `L ≥ 2`) that under a joint sum-of-Weibulls
     majorant `|X i ω| ≤ c i * (R⁻¹)^(4 * L i) * (Y i ω)^(L i)` with
     `∫_G exp(∑ i, Y i ω) dμ ≤ M_mgf ^ k`, the `k`-point product satisfies
     `∫_G (∏ i, |X i|) dμ ≤ ∏ i, (c i * M_mgf * (L i)^(L i)) * (R⁻¹)^(4 * L i)` and hence
     `≤ (...) * (k!)^2` for all composite dimensions `4 * L i ≥ 4`.
   - `WJMC2` (`higherPower_linearMGF_exponent_unbounded`): zero-open-hypothesis `[W1-3]`
     refutation of single-site linear MGF for higher-dimension channels `2 ≤ L`
     (`fullChanDim4D ≥ 8`): for every `lam > 0`, `c₀ > 0`, and `M : ℝ`, there exists `1 ≤ R`
     such that `M < lam * (c₀ * R) ^ (2 * L) - (c₀ * R) ^ 2 / 2`.
2. **Wall II (`WJMC3`–`WJMC4`, conditional Stein-BEL / `DCHB` UV drop & Lipschitz crossing):**
   - `WJMC3` (`stein_bel_cauchySchwarz_stiffness_upper`,
     `dchb_uv_stiffness_drop_of_gd2_quadDeficit_and_chebBound`): non-perturbative nested
     Cauchy–Schwarz stiffness drop and `GD2` + `DCHB` analytic UV descent below `β / 4`.
   - `WJMC4` (`uniform_step_drop_of_uv_and_lipschitzGrid`,
     `unboundedCold_crossing_of_uvStep_and_lipschitzGrid`): combining an analytic UV step
     `β_next β ≤ β - δ_uv` on `[β_UV, ∞)` with an `M₀`-independent `L_fib`-Lipschitz step
     verified on a finite `η_grid`-net of `[β_gkpd, β_UV]` drives every `β_bare : ℝ` strictly
     below `β_gkpd` in finitely many RG steps.

## Candor (`Law 51`, `Reading Log §§62.66–62.72`)
`W = 0` on elementary exponential inequalities, Bochner indicator monotonicity, Cauchy–Schwarz,
and discrete Lipschitz net induction. `WJMC3`–`WJMC4` are conditional abstract bounds taking the
UV stiffness drop (`h1L`, `hcurv`), finite-net step drops (`hpts_drop`), and Lipschitz constant
(`hlip`) as explicit hypotheses. `(UNB)` is not proved. `52.8(2)` and `52.8(3)` (`52.5`) are not
proved. `CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional continuum Yang–Mills mass gap is
not proved. Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*`.
-/

set_option autoImplicit false

namespace Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

open Filter Set Topology MeasureTheory Finset

noncomputable section

/-! ## Section 1 (`WJMC1`): Joint Sum-of-Weibulls Product Bound (`(k!)^0 ≤ (k!)^2`) -/

/-- Elementary zero-series bound `u ^ L ≤ (L : ℝ) ^ L * Real.exp u` for all `0 ≤ u` and `L : ℕ`,
    proved from `1 + u / L ≤ exp(u / L)`. -/
theorem pow_le_self_pow_mul_exp {u : ℝ} (hu : 0 ≤ u) (L : ℕ) :
    u ^ L ≤ (L : ℝ) ^ L * Real.exp u := by
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · simp only [pow_zero, one_mul, Real.one_le_exp hu]
  · have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hdiv_nn : 0 ≤ u / (L : ℝ) := div_nonneg hu hL_real.le
    have hstep : u / (L : ℝ) ≤ Real.exp (u / (L : ℝ)) := by
      have h1 := Real.add_one_le_exp (u / (L : ℝ))
      linarith
    have hpow : (u / (L : ℝ)) ^ L ≤ (Real.exp (u / (L : ℝ))) ^ L :=
      pow_le_pow_left₀ hdiv_nn hstep L
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ u hL_real.ne'] at hpow
    have hLL_pos : (0 : ℝ) < (L : ℝ) ^ L := pow_pos hL_real L
    exact (div_le_iff₀ hLL_pos).mp hpow |>.trans_eq (mul_comm _ _)

/-- Pointwise multi-site Weibull product majorization: multiplying `Y_i ^ L_i ≤ L_i ^ L_i * exp Y_i`
    across `i : Fin k` avoids single-site Hölder (`(k * L_i)!`) completely and produces pure
    exponential-in-`k` prefactor `∏ i, (L i : ℝ) ^ (L i)` times `Real.exp (∑ i, Y i)`. -/
theorem prod_pow_le_prod_self_pow_mul_exp_sum
    {k : ℕ} (L : Fin k → ℕ) (Y : Fin k → ℝ) (hY : ∀ i : Fin k, 0 ≤ Y i) :
    (∏ i : Fin k, (Y i) ^ (L i)) ≤
      (∏ i : Fin k, (L i : ℝ) ^ (L i)) * Real.exp (∑ i : Fin k, Y i) := by
  calc (∏ i : Fin k, (Y i) ^ (L i))
      ≤ ∏ i : Fin k, ((L i : ℝ) ^ (L i) * Real.exp (Y i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hY i) (L i))
          (fun i _ ↦ pow_le_self_pow_mul_exp (hY i) (L i))
    _ = (∏ i : Fin k, (L i : ℝ) ^ (L i)) * (∏ i : Fin k, Real.exp (Y i)) :=
        Finset.prod_mul_distrib
    _ = (∏ i : Fin k, (L i : ℝ) ^ (L i)) * Real.exp (∑ i : Fin k, Y i) := by
        rw [Real.exp_sum]

/-- **`WJMC1` (`joint_weibull_mgf_product_moment_le`):**
    Sound multi-channel replacement for single-site linear MGF in `CLLC2` / `MGFW2`:
    given channel observables `X : Fin k → Ω → ℝ` of dimensions `4 * L i` majorized on a
    measurable event `G` by `|X i ω| ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (Y i ω) ^ (L i)` where
    the joint Weibull sum satisfies `∫_G exp(∑ i, Y i ω) dμ ≤ M_mgf ^ k`, proves both the
    `(k!)^0` sharp product bound and the `(k!)^2` Carleman-compatible bound. -/
theorem joint_weibull_mgf_product_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (hG : MeasurableSet G)
    {k R : ℕ} (L : Fin k → ℕ)
    (c : Fin k → ℝ) (hc : ∀ i : Fin k, 0 ≤ c i)
    {M_mgf : ℝ} (hM : 0 ≤ M_mgf)
    (X Y : Fin k → Ω → ℝ)
    (hX_meas : ∀ i : Fin k, Measurable (X i))
    (hY_nn : ∀ (i : Fin k) (ω : Ω), ω ∈ G → 0 ≤ Y i ω)
    (hmaj : ∀ (i : Fin k) (ω : Ω), ω ∈ G →
      |X i ω| ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (Y i ω) ^ (L i))
    (hexp_int : Integrable
      (fun ω ↦ G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω) μ)
    (hexp_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω ∂μ ≤ M_mgf ^ k) :
    let K_prod : ℝ := ∏ i : Fin k, (c i * M_mgf * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)
    (∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤ K_prod) ∧
    (∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤
      K_prod * (Nat.factorial k : ℝ) ^ 2) := by
  intro K_prod
  set C_pre : ℝ := ∏ i : Fin k, (c i * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)
  have hC_nn : 0 ≤ C_pre := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hc i) (pow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  have hpt : ∀ ω : Ω,
      G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ≤
        C_pre * G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      have h1 : (∏ i : Fin k, |X i ω|) ≤
          ∏ i : Fin k, (c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (Y i ω) ^ (L i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hmaj i ω hω)
      have h2 : (∏ i : Fin k, (c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (Y i ω) ^ (L i))) =
          (∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i)) * (∏ i : Fin k, (Y i ω) ^ (L i)) :=
        Finset.prod_mul_distrib
      have h3 := prod_pow_le_prod_self_pow_mul_exp_sum L (fun i ↦ Y i ω) (fun i ↦ hY_nn i ω hω)
      have hcr_nn : 0 ≤ ∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i) :=
        Finset.prod_nonneg fun i _ ↦ mul_nonneg (hc i) (by positivity)
      have h4 : (∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i)) * (∏ i : Fin k, (Y i ω) ^ (L i)) ≤
          (∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i)) *
            ((∏ i : Fin k, (L i : ℝ) ^ (L i)) * Real.exp (∑ i : Fin k, Y i ω)) :=
        mul_le_mul_of_nonneg_left h3 hcr_nn
      have hC_eq : (∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i)) *
          (∏ i : Fin k, (L i : ℝ) ^ (L i)) = C_pre := by
        dsimp only [C_pre]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring
      calc (∏ i : Fin k, |X i ω|)
          ≤ (∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i)) * (∏ i : Fin k, (Y i ω) ^ (L i)) := by
            rwa [h2] at h1
        _ ≤ (∏ i : Fin k, c i * ((R : ℝ)⁻¹) ^ (4 * L i)) *
              ((∏ i : Fin k, (L i : ℝ) ^ (L i)) * Real.exp (∑ i : Fin k, Y i ω)) := h4
        _ = C_pre * Real.exp (∑ i : Fin k, Y i ω) := by rw [← mul_assoc, hC_eq]
    · simp only [Set.indicator_of_notMem hω, mul_zero, le_rfl]
  have hmeas_lhs : Measurable (fun ω ↦ G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦ (hX_meas i).abs).indicator hG
  have hnn_lhs : ∀ ω : Ω, 0 ≤ G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω := fun ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact Finset.prod_nonneg fun i _ ↦ abs_nonneg _
    · simp only [Set.indicator_of_notMem hω, le_rfl]
  have hint_lhs : Integrable (fun ω ↦ G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω) μ := by
    refine (hexp_int.const_mul C_pre).mono' hmeas_lhs.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn_lhs ω)]
    exact hpt ω
  have hint_le : ∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤
      C_pre * ∫ ω, G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω ∂μ := by
    have hm := integral_mono hint_lhs (hexp_int.const_mul C_pre) hpt
    rwa [integral_const_mul] at hm
  have hK_eq : C_pre * M_mgf ^ k = K_prod := by
    dsimp only [C_pre, K_prod]
    have hMk : M_mgf ^ k = ∏ _i : Fin k, M_mgf := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hMk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  have hmain : ∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤ K_prod := by
    calc ∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ
        ≤ C_pre * ∫ ω, G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω ∂μ := hint_le
      _ ≤ C_pre * M_mgf ^ k := mul_le_mul_of_nonneg_left hexp_le hC_nn
      _ = K_prod := hK_eq
  have hK_nn : 0 ≤ K_prod := by rw [← hK_eq]; exact mul_nonneg hC_nn (pow_nonneg hM k)
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos k))
  refine ⟨hmain, hmain.trans ?_⟩
  exact (mul_one K_prod).symm.trans_le (mul_le_mul_of_nonneg_left hfac_ge1 hK_nn)

/-! ## Section 2 (`WJMC2`): Formal Refutation of Single-Site Linear MGF for `L ≥ 2` (`d_α ≥ 8`) -/

/-- Pointwise super-Gaussian exponent divergence `[W1-3]` for `2 ≤ L`: for any `λ > 0`, `c₀ > 0`,
    and `M : ℝ`, on the smooth harmonic good-event window `x = c₀ * R` (`1 ≤ R`), the exponent
    `λ * x ^ (2 * L) - x ^ 2 / 2` exceeds `M` at sufficiently large `R : ℕ`, refuting boundedness
    of `CLLC2`'s linear MGF `exp(λ R^{4L} |X_L|)` for all `L ≥ 2` (`fullChanDim4D α ≥ 8`). -/
theorem higherPower_linearMGF_exponent_unbounded
    {L : ℕ} (hL : 2 ≤ L) {lam c₀ : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀) (M : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧
      M < lam * (c₀ * (R : ℝ)) ^ (2 * L) - (c₀ * (R : ℝ)) ^ 2 / 2 := by
  set m : ℕ := 2 * L - 2
  have hm_ge1 : 1 ≤ m := by omega
  have h2L : 2 * L = 2 + m := by omega
  set B : ℝ := max 1 (max (1 / lam + 1) (|M| + 2))
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (B / c₀)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_pos_real : (0 : ℝ) < (R : ℝ) := lt_trans (div_pos hB_pos hc₀) hR_gt
  have hR_ge1 : 1 ≤ R := by
    have h0 : 0 < R := Nat.cast_pos.mp hR_pos_real
    omega
  refine ⟨R, hR_ge1, ?_⟩
  set x : ℝ := c₀ * (R : ℝ)
  have hx_gt_B : B < x := by
    dsimp only [x]
    have h := mul_lt_mul_of_pos_left hR_gt hc₀
    rwa [mul_div_cancel₀ B hc₀.ne'] at h
  have hx_ge1 : 1 ≤ x := (le_max_left 1 _).trans hx_gt_B.le
  have hx_gt_inv : 1 / lam + 1 < x :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right 1 _)) hx_gt_B
  have hx_gt_M : |M| + 2 < x :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right 1 _)) hx_gt_B
  have hxm_ge_x : x ≤ x ^ m := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ m := pow_le_pow_right₀ hx_ge1 hm_ge1
  have hlam_xm : 1 ≤ lam * x ^ m := by
    have h1 : 1 / lam < x ^ m := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hlam
    rw [mul_one_div_cancel hlam.ne'] at h2
    linarith
  have hsplit : x ^ (2 * L) = x ^ 2 * x ^ m := by
    rw [h2L, pow_add]
  rw [hsplit]
  have hmain : (1 / 2 : ℝ) * x ^ 2 ≤ lam * (x ^ 2 * x ^ m) - x ^ 2 / 2 := by
    have hprod : 1 * x ^ 2 ≤ (lam * x ^ m) * x ^ 2 :=
      mul_le_mul_of_nonneg_right hlam_xm (sq_nonneg x)
    linarith
  have hx_gt2 : 2 < x := by linarith [abs_nonneg M]
  have hx_lt_half_sq : x < (1 / 2 : ℝ) * x ^ 2 := by nlinarith
  have hM_le_abs : M ≤ |M| := le_abs_self M
  linarith

/-! ## Section 3 (`WJMC3`): Non-Perturbative Stein-BEL Cauchy–Schwarz & `DCHB` UV Stiffness Drop -/

/-- **`WJMC3a` (`stein_bel_cauchySchwarz_stiffness_upper`):**
    Exact non-perturbative BEL + Cauchy–Schwarz stiffness upper bound (`PHSB1` / `Suite 94`):
    whenever `κ ≤ E_U - Var_J`, `0 < E_Q`, and `E_num ^ 2 ≤ Var_J * E_Q`, the non-perturbative
    stiffness satisfies `κ ≤ E_U - E_num ^ 2 / E_Q`. -/
theorem stein_bel_cauchySchwarz_stiffness_upper
    {κ E_U Var_J E_num E_Q : ℝ}
    (hbel : κ ≤ E_U - Var_J) (hQ_pos : 0 < E_Q) (hcs : E_num ^ 2 ≤ Var_J * E_Q) :
    κ ≤ E_U - E_num ^ 2 / E_Q := by
  have hdiv : E_num ^ 2 / E_Q ≤ Var_J := (div_le_iff₀ hQ_pos).mpr hcs
  linarith

/-- **`WJMC3b` (`dchb_uv_stiffness_drop_of_gd2_quadDeficit_and_chebBound`):**
    Zero-MC analytic UV stiffness contraction combining `UNB §104 DCHB` (`0 ⪯ L_U ⪯ 22 I`
    Chebyshev `1`-loop bound `U_1L ≤ β / 4 - c_af * log L + C_1L`) with `UNB §95 GD2` curved
    remainder `|E_uHS - U_1L| ≤ C_curv / √β`: proves `κ_actual ≤ β / 4 - ((c_af / 4) * log L + 1)`
    for all `β ≥ (2 * C_curv / ((c_af / 2) * log L)) ^ 2`. -/
theorem dchb_uv_stiffness_drop_of_gd2_quadDeficit_and_chebBound
    {β L c_af C_1L C_curv κ_actual U_1L E_uHS : ℝ}
    (hβ_pos : 0 < β) (hL_ge2 : (2 : ℝ) ≤ L) (hc_af : 0 < c_af) (hC_curv : 0 ≤ C_curv)
    (hbel : κ_actual ≤ E_uHS)
    (h1L : U_1L ≤ β / 4 - c_af * Real.log L + C_1L)
    (hcurv : |E_uHS - U_1L| ≤ C_curv / Real.sqrt β)
    (hL_large : C_1L + 1 ≤ (c_af / 2) * Real.log L)
    (hβ_uv : (2 * C_curv / ((c_af / 2) * Real.log L)) ^ 2 ≤ β) :
    κ_actual ≤ β / 4 - ((c_af / 4) * Real.log L + 1) := by
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set D : ℝ := (c_af / 2) * Real.log L
  have hD_pos : 0 < D := mul_pos (half_pos hc_af) hlog_pos
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrt_ge : 2 * C_curv / D ≤ Real.sqrt β := by
    have hnn : 0 ≤ 2 * C_curv / D :=
      div_nonneg (mul_nonneg (by norm_num) hC_curv) hD_pos.le
    have hsq := Real.sqrt_le_sqrt hβ_uv
    rwa [Real.sqrt_sq hnn] at hsq
  have hrem_le : C_curv / Real.sqrt β ≤ D / 2 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hD2 : (0 : ℝ) ≤ D / 2 := (half_pos hD_pos).le
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hD2
    have hcancel : (D / 2) * (2 * C_curv / D) = C_curv := by
      field_simp [hD_pos.ne']
    linarith
  have he_le : E_uHS ≤ U_1L + D / 2 := by
    have h1 : E_uHS - U_1L ≤ |E_uHS - U_1L| := le_abs_self _
    linarith [h1, hcurv, hrem_le]
  have hD_eq : c_af * Real.log L - D / 2 - D = (c_af / 4) * Real.log L := by
    dsimp only [D]; ring
  linarith [hbel, h1L, he_le, hL_large, hD_eq]

/-! ## Section 4 (`WJMC4`): `M₀`-Independent Conditional-Fibre Lipschitz Crossover Descent -/

/-- Uniform one-step coupling drop across `[β_gkpd, ∞)` from an analytic UV bound on `[β_UV, ∞)`
    paired with an `L_fib`-Lipschitz net on the compact crossover interval `[β_gkpd, β_UV]`. -/
theorem uniform_step_drop_of_uv_and_lipschitzGrid
    {β_gkpd β_UV δ_uv δ_win L_fib η_grid : ℝ} {n : ℕ} (pts : Fin n → ℝ)
    (β_next : ℝ → ℝ)
    (hδ_uv : 0 < δ_uv) (hδ_win : 0 < δ_win) (hL_nn : 0 ≤ L_fib)
    (huv_drop : ∀ ⦃β : ℝ⦄, β_UV ≤ β → β_next β ≤ β - δ_uv)
    (hlip : ∀ ⦃b₁ b₂ : ℝ⦄, b₁ ∈ Set.Icc β_gkpd β_UV → b₂ ∈ Set.Icc β_gkpd β_UV →
      |β_next b₁ - β_next b₂| ≤ L_fib * |b₁ - b₂|)
    (hcov : ∀ β ∈ Set.Icc β_gkpd β_UV, ∃ i : Fin n, |β - pts i| ≤ η_grid)
    (hpts_mem : ∀ i : Fin n, pts i ∈ Set.Icc β_gkpd β_UV)
    (hpts_drop : ∀ i : Fin n, β_next (pts i) ≤ pts i - δ_win)
    (hgrid_fine : (1 + L_fib) * η_grid ≤ δ_win / 2) :
    let δ_step := min δ_uv (δ_win / 2)
    0 < δ_step ∧ ∀ ⦃β : ℝ⦄, β_gkpd ≤ β → β_next β ≤ β - δ_step := by
  intro δ_step
  have hδ_pos : 0 < δ_step := lt_min hδ_uv (half_pos hδ_win)
  refine ⟨hδ_pos, fun {β} hβ_ge ↦ ?_⟩
  rcases le_or_gt β_UV β with h_uv | h_lt
  · have h1 := huv_drop h_uv
    have h2 : δ_step ≤ δ_uv := min_le_left _ _
    linarith
  · have hmem : β ∈ Set.Icc β_gkpd β_UV := ⟨hβ_ge, h_lt.le⟩
    obtain ⟨i, hi_dist⟩ := hcov β hmem
    have hdiff := hlip hmem (hpts_mem i)
    have h1 : β_next β - β_next (pts i) ≤ |β_next β - β_next (pts i)| := le_abs_self _
    have h2 : L_fib * |β - pts i| ≤ L_fib * η_grid :=
      mul_le_mul_of_nonneg_left hi_dist hL_nn
    have h3 : pts i - β ≤ |β - pts i| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h4 : pts i ≤ β + η_grid := by linarith
    have h5 := hpts_drop i
    have h6 : δ_step ≤ δ_win / 2 := min_le_right _ _
    linarith

private lemma iterate_drop_or_crossed
    {β_gkpd δ_step : ℝ} {β_next : ℝ → ℝ}
    (hstep : ∀ ⦃β : ℝ⦄, β_gkpd ≤ β → β_next β ≤ β - δ_step)
    (β₀ : ℝ) :
    ∀ m : ℕ, (∃ k ≤ m, (β_next^[k] β₀) < β_gkpd) ∨
      (β_next^[m] β₀) ≤ β₀ - (m : ℝ) * δ_step := by
  intro m
  induction m with
  | zero =>
      right
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero, le_rfl]
  | succ m ih =>
      rcases ih with ⟨k, hk_le, hk_lt⟩ | hm_le
      · exact Or.inl ⟨k, Nat.le_succ_of_le hk_le, hk_lt⟩
      · rcases lt_or_ge (β_next^[m] β₀) β_gkpd with hlt | hge
        · exact Or.inl ⟨m, Nat.le_succ m, hlt⟩
        · right
          rw [Function.iterate_succ_apply']
          have h1 := hstep hge
          push_cast
          linarith

/-- **`WJMC4` (`unboundedCold_crossing_of_uvStep_and_lipschitzGrid`):**
    `CFGK1` finite-step crossing theorem into the Graded Kotecký–Preiss Dobrushin Cold Base
    (`UNB §103 GKPD3`): under the hypotheses of `uniform_step_drop_of_uv_and_lipschitzGrid`,
    every bare coupling `β_bare : ℝ` reaches `(β_next^[k] β_bare) < β_gkpd` in finitely many RG
    steps `k`, with zero `M₀^4` volume dependence. -/
theorem unboundedCold_crossing_of_uvStep_and_lipschitzGrid
    {β_gkpd β_UV δ_uv δ_win L_fib η_grid : ℝ} {n : ℕ} (pts : Fin n → ℝ)
    (β_next : ℝ → ℝ)
    (hδ_uv : 0 < δ_uv) (hδ_win : 0 < δ_win) (hL_nn : 0 ≤ L_fib)
    (huv_drop : ∀ ⦃β : ℝ⦄, β_UV ≤ β → β_next β ≤ β - δ_uv)
    (hlip : ∀ ⦃b₁ b₂ : ℝ⦄, b₁ ∈ Set.Icc β_gkpd β_UV → b₂ ∈ Set.Icc β_gkpd β_UV →
      |β_next b₁ - β_next b₂| ≤ L_fib * |b₁ - b₂|)
    (hcov : ∀ β ∈ Set.Icc β_gkpd β_UV, ∃ i : Fin n, |β - pts i| ≤ η_grid)
    (hpts_mem : ∀ i : Fin n, pts i ∈ Set.Icc β_gkpd β_UV)
    (hpts_drop : ∀ i : Fin n, β_next (pts i) ≤ pts i - δ_win)
    (hgrid_fine : (1 + L_fib) * η_grid ≤ δ_win / 2)
    (β_bare : ℝ) :
    ∃ k : ℕ, (β_next^[k] β_bare) < β_gkpd := by
  rcases lt_or_ge β_bare β_gkpd with hlt | hge
  · exact ⟨0, hlt⟩
  · obtain ⟨hδ_pos, hstep⟩ := uniform_step_drop_of_uv_and_lipschitzGrid pts β_next
      hδ_uv hδ_win hL_nn huv_drop hlip hcov hpts_mem hpts_drop hgrid_fine
    set δ_step := min δ_uv (δ_win / 2)
    obtain ⟨m, hm_gt⟩ := exists_nat_gt ((β_bare - β_gkpd) / δ_step)
    rcases iterate_drop_or_crossed hstep β_bare m with ⟨k, _, hk_lt⟩ | hm_le
    · exact ⟨k, hk_lt⟩
    · refine ⟨m, ?_⟩
      have hmul := mul_lt_mul_of_pos_right hm_gt hδ_pos
      rw [div_mul_cancel₀ (β_bare - β_gkpd) hδ_pos.ne'] at hmul
      linarith

end

end Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
