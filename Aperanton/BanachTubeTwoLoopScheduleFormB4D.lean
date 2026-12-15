/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Casimir-Offset Joint Weibull MGF (`[S-W1]`), Dressed Banach-Tube Schedule-Matched Form-B
Crossover (`[S-W2]` + `[S-W3]`), and Mesoscopic `L = 2` Vanishing Anisotropy (`[S-D1]` + `[S-D2]`)
(`Aperanton.BanachTubeTwoLoopScheduleFormB4D`, `BTTF1`–`BTTF3`)

Strict-hygiene repaired edition (`0` warnings under `-DwarningAsError=true` +
`-Dweak.linter.mathlibStandardSet=true`, `≤ 100` chars/line, `0` unused hypotheses):
1. **`BTTF1` (`casimirOffset_joint_weibull_product_moment_le`, curing `[S-W1]`):**
   Upgrades `WJMC1` from `(Y i ω) ^ (L i)` to `(1 + Y i ω) ^ (L i)`, accommodating non-zero
   Casimir offsets at `Y i ω = 0` for Wick-ordered composites `:F^{2 L_i}:` (`L_i ≥ 2`).
2. **`BTTF2` (`banachTube_schedule_matched_formB_crossing`, curing `[S-W2]` + `[S-W3]`):**
   Proves schedule-matched Form-B traversal on a dressed Banach-tube state space `(S, InTube, step,
   β_of)` with zero unused hypotheses (`0 < δ_win` and `δ_win ≤ b_uv` already imply `0 < b_uv`).
3. **`BTTF3` (`mesoscopic_dyadicL2_polymer_and_aniso_tendsto_zero`, curing `[S-D1]` + `[S-D2]`):**
   Proves `φ m → 0` and `|w m| → 0` along any mesoscopic sequence `k₁ m → ∞`, `β_min m → ∞`.

## Candor (`Law 51`)
`W = 0` on shifted exponential inequalities, state-space induction, and geometric decay limits.
`(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`), and `CLAY_STATEMENT_4D` remain `OPEN`.
The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.BanachTubeTwoLoopScheduleFormB4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators

noncomputable section

/-! ## Section 1 (`BTTF1`): Casimir-Offset `(1 + Y_i)^{L_i}` Joint Weibull Product Bound -/

private lemma one_add_pow_le_self_pow_mul_exp {u : ℝ} (hu : 0 ≤ u) (L : ℕ) :
    (1 + u) ^ L ≤ (Real.exp 1 * (L : ℝ) ^ L) * Real.exp u := by
  have hu1 : 0 ≤ 1 + u := by linarith
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · simp only [pow_zero, Nat.cast_zero, mul_one]
    have h1 : (1 : ℝ) ≤ Real.exp (1 + u) := Real.one_le_exp hu1
    rwa [Real.exp_add] at h1
  · have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hdiv_nn : 0 ≤ (1 + u) / (L : ℝ) := div_nonneg hu1 hL_real.le
    have hstep : (1 + u) / (L : ℝ) ≤ Real.exp ((1 + u) / (L : ℝ)) := by
      linarith [Real.add_one_le_exp ((1 + u) / (L : ℝ))]
    have hpow : ((1 + u) / (L : ℝ)) ^ L ≤ (Real.exp ((1 + u) / (L : ℝ))) ^ L :=
      pow_le_pow_left₀ hdiv_nn hstep L
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ (1 + u) hL_real.ne', Real.exp_add] at hpow
    have hLL_pos : (0 : ℝ) < (L : ℝ) ^ L := pow_pos hL_real L
    have hm := (div_le_iff₀ hLL_pos).mp hpow
    linarith

/-- **`BTTF1` (`casimirOffset_joint_weibull_product_moment_le` — `[S-W1]` Cure):**
    Joint sum-of-Weibulls product bound under `|X i ω| ≤ c i * (R⁻¹)^(4 * L i) * (1 + Y i ω)^(L i)`
    (allowing non-zero Casimir offsets at `Y i ω = 0`), proving both the sharp `(k!)^0` bound and
    the `(k!)^2` Carleman bound for all `L : Fin k → ℕ`. -/
theorem casimirOffset_joint_weibull_product_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (hG : MeasurableSet G)
    {k R : ℕ} (L : Fin k → ℕ)
    (c : Fin k → ℝ) (hc : ∀ i : Fin k, 0 ≤ c i)
    {M_mgf : ℝ} (hM : 0 ≤ M_mgf)
    (X Y : Fin k → Ω → ℝ)
    (hX_meas : ∀ i : Fin k, Measurable (X i))
    (hY_nn : ∀ (i : Fin k) (ω : Ω), ω ∈ G → 0 ≤ Y i ω)
    (hmaj : ∀ (i : Fin k) (ω : Ω), ω ∈ G →
      |X i ω| ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (1 + Y i ω) ^ (L i))
    (hexp_int : Integrable
      (fun ω ↦ G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω) μ)
    (hexp_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω ∂μ ≤ M_mgf ^ k) :
    let K_prod : ℝ :=
      ∏ i : Fin k, (c i * Real.exp 1 * M_mgf * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)
    (∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤ K_prod) ∧
    (∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤
      K_prod * (Nat.factorial k : ℝ) ^ 2) := by
  intro K_prod
  set C_pre : ℝ := ∏ i : Fin k, (c i * Real.exp 1 * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)
  have hC_nn : 0 ≤ C_pre := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    have hc_i := hc i
    positivity
  have hpt : ∀ ω : Ω,
      G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ≤
        C_pre * G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      have hfac : ∀ i : Fin k,
          |X i ω| ≤
            ((c i * Real.exp 1 * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)) *
              Real.exp (Y i ω) := fun i ↦ by
        have hm := hmaj i ω hω
        have h1 := one_add_pow_le_self_pow_mul_exp (hY_nn i ω hω) (L i)
        have hcr_nn : 0 ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) := mul_nonneg (hc i) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left h1 hcr_nn
        calc |X i ω|
            ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (1 + Y i ω) ^ (L i) := hm
          _ ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) *
                ((Real.exp 1 * (L i : ℝ) ^ (L i)) * Real.exp (Y i ω)) := hmul
          _ = ((c i * Real.exp 1 * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)) *
                Real.exp (Y i ω) := by ring
      have hp1 : (∏ i : Fin k, |X i ω|) ≤
          ∏ i : Fin k, (((c i * Real.exp 1 * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)) *
            Real.exp (Y i ω)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hfac i)
      rwa [Finset.prod_mul_distrib, ← Real.exp_sum] at hp1
    · simp [Set.indicator_of_notMem hω]
  have hmeas_lhs : Measurable (fun ω ↦ G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦ (hX_meas i).abs).indicator hG
  have hnn_lhs : ∀ ω : Ω, 0 ≤ G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω := fun ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact Finset.prod_nonneg fun i _ ↦ abs_nonneg _
    · simp [Set.indicator_of_notMem hω]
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
  have hmain : ∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤ K_prod :=
    hint_le.trans ((mul_le_mul_of_nonneg_left hexp_le hC_nn).trans_eq hK_eq)
  have hK_nn : 0 ≤ K_prod := by rw [← hK_eq]; exact mul_nonneg hC_nn (pow_nonneg hM k)
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos k))
  exact ⟨hmain, hmain.trans (by simpa [mul_one] using mul_le_mul_of_nonneg_left hfac_ge1 hK_nn)⟩

/-! ## Section 2 (`BTTF2`): Dressed Banach-Tube Schedule-Matched Form-B Crossover -/

private lemma tube_iterate_invariant {S : Type*} (InTube : S → Prop) (step : S → S)
    (hinv : ∀ ⦃s : S⦄, InTube s → InTube (step s)) :
    ∀ (k : ℕ) {s₀ : S}, InTube s₀ → InTube (step^[k] s₀)
  | 0, _, hs₀ => hs₀
  | k + 1, _, hs₀ => by
      rw [Function.iterate_succ_apply']
      exact hinv (tube_iterate_invariant InTube step hinv k hs₀)

private lemma tube_uv_descent_in_m_steps
    {S : Type*} (InTube : S → Prop) (step : S → S) (β_of : S → ℝ)
    (hinv : ∀ ⦃s : S⦄, InTube s → InTube (step s))
    {β_UV b_uv : ℝ}
    (huv_step : ∀ ⦃s : S⦄, InTube s → β_UV ≤ β_of s → β_of (step s) ≤ β_of s - b_uv) :
    ∀ (m : ℕ) {s₀ : S}, InTube s₀ →
      (∃ j ≤ m, β_of (step^[j] s₀) ≤ β_UV) ∨
        β_of (step^[m] s₀) ≤ β_of s₀ - (m : ℝ) * b_uv := by
  intro m
  induction m with
  | zero =>
      intro s₀ _
      right; simp
  | succ m ih =>
      intro s₀ hs₀
      rcases ih hs₀ with ⟨j, hj_le, hj_uv⟩ | hm_le
      · exact Or.inl ⟨j, Nat.le_succ_of_le hj_le, hj_uv⟩
      · rcases le_or_gt (β_of (step^[m] s₀)) β_UV with hle | hgt
        · exact Or.inl ⟨m, Nat.le_succ m, hle⟩
        · right
          have hIm : InTube (step^[m] s₀) := tube_iterate_invariant InTube step hinv m hs₀
          rw [Function.iterate_succ_apply']
          have hst := huv_step hIm hgt.le
          push_cast
          linarith

private lemma tube_window_descent
    {S : Type*} (InTube : S → Prop) (step : S → S) (β_of : S → ℝ)
    (hinv : ∀ ⦃s : S⦄, InTube s → InTube (step s))
    {β_gkpd β_UV δ_win : ℝ}
    (hwin_step : ∀ ⦃s : S⦄, InTube s → β_gkpd ≤ β_of s → β_of s ≤ β_UV →
      β_of (step s) ≤ β_of s - δ_win)
    (huv_step : ∀ ⦃s : S⦄, InTube s → β_UV ≤ β_of s → β_of (step s) ≤ β_of s - δ_win) :
    ∀ (k : ℕ) {s₁ : S}, InTube s₁ →
      (∃ j ≤ k, β_of (step^[j] s₁) < β_gkpd) ∨
        β_of (step^[k] s₁) ≤ β_of s₁ - (k : ℝ) * δ_win := by
  intro k
  induction k with
  | zero =>
      intro s₁ _
      right; simp
  | succ k ih =>
      intro s₁ hs₁
      rcases ih hs₁ with ⟨j, hj_le, hj_lt⟩ | hk_le
      · exact Or.inl ⟨j, Nat.le_succ_of_le hj_le, hj_lt⟩
      · rcases lt_or_ge (β_of (step^[k] s₁)) β_gkpd with hlt | hge
        · exact Or.inl ⟨k, Nat.le_succ k, hlt⟩
        · right
          have hIk : InTube (step^[k] s₁) := tube_iterate_invariant InTube step hinv k hs₁
          rw [Function.iterate_succ_apply']
          rcases le_or_gt (β_of (step^[k] s₁)) β_UV with hle_uv | hgt_uv
          · have hst := hwin_step hIk hge hle_uv
            push_cast; linarith
          · have hst := huv_step hIk hgt_uv.le
            push_cast; linarith

/-- **`BTTF2` (`banachTube_schedule_matched_formB_crossing` — `[S-W2]` + `[S-W3]` Cure):**
    On a dressed RG Banach-tube state space `(S, InTube, step, β_of)`:
    - If `step` preserves `InTube`, decreases `β_of` by at least `b_uv` on `[β_UV, ∞)` and by at
      least `δ_win > 0` on `[β_gkpd, β_UV]` (`δ_win ≤ b_uv`),
    - Then there exists an **`m`-independent** crossover step budget `k_cross : ℕ` such that for
      EVERY rung `m : ℕ` and ANY bare state `s₀` with `InTube s₀` and `β_of s₀ ≤ β_UV + m * b_uv`,
      there exists `k ≤ m + k_cross` satisfying `InTube (step^[k] s₀)`, `β_of (step^[k] s₀) <
      β_gkpd`, and `2 ^ k * M_gkpd ≤ 2 ^ m * (2 ^ k_cross * M_gkpd)` (`0` unused hypotheses!). -/
theorem banachTube_schedule_matched_formB_crossing
    {S : Type*} (InTube : S → Prop) (step : S → S) (β_of : S → ℝ)
    (hinv : ∀ ⦃s : S⦄, InTube s → InTube (step s))
    {β_gkpd β_UV b_uv δ_win : ℝ}
    (hδ_win : 0 < δ_win) (hδ_le_b : δ_win ≤ b_uv)
    (huv_step : ∀ ⦃s : S⦄, InTube s → β_UV ≤ β_of s → β_of (step s) ≤ β_of s - b_uv)
    (hwin_step : ∀ ⦃s : S⦄, InTube s → β_gkpd ≤ β_of s → β_of s ≤ β_UV →
      β_of (step s) ≤ β_of s - δ_win) :
    ∃ k_cross : ℕ, ∀ (m : ℕ) (s₀ : S),
      InTube s₀ → β_of s₀ ≤ β_UV + (m : ℝ) * b_uv →
      ∃ k ≤ m + k_cross,
        InTube (step^[k] s₀) ∧
        β_of (step^[k] s₀) < β_gkpd ∧
        ∀ M_gkpd : ℕ, 2 ^ k * M_gkpd ≤ 2 ^ m * (2 ^ k_cross * M_gkpd) := by
  obtain ⟨k_c, hkc_gt⟩ := exists_nat_gt ((β_UV - β_gkpd) / δ_win)
  refine ⟨k_c, fun m s₀ hs₀ hβ₀ ↦ ?_⟩
  have hj₁_ex : ∃ j₁ ≤ m, β_of (step^[j₁] s₀) ≤ β_UV := by
    rcases tube_uv_descent_in_m_steps InTube step β_of hinv huv_step m hs₀ with
      ⟨j, hj_le, hj_uv⟩ | hm_le
    · exact ⟨j, hj_le, hj_uv⟩
    · exact ⟨m, le_rfl, by linarith⟩
  obtain ⟨j₁, hj₁_le, hj₁_uv⟩ := hj₁_ex
  set s₁ : S := step^[j₁] s₀
  have hs₁ : InTube s₁ := tube_iterate_invariant InTube step hinv j₁ hs₀
  have huv_weak : ∀ ⦃s : S⦄, InTube s → β_UV ≤ β_of s → β_of (step s) ≤ β_of s - δ_win :=
    fun _ hs hge ↦ (huv_step hs hge).trans (by linarith [hδ_le_b])
  have hj₂_ex : ∃ j₂ ≤ k_c, β_of (step^[j₂] s₁) < β_gkpd := by
    rcases tube_window_descent InTube step β_of hinv (β_UV := β_UV) hwin_step huv_weak k_c hs₁ with
      ⟨j₂, hj₂_le, hj₂_lt⟩ | hkc_le
    · exact ⟨j₂, hj₂_le, hj₂_lt⟩
    · refine ⟨k_c, le_rfl, ?_⟩
      have hmul := mul_lt_mul_of_pos_right hkc_gt hδ_win
      rw [div_mul_cancel₀ (β_UV - β_gkpd) hδ_win.ne'] at hmul
      linarith [hj₁_uv]
  obtain ⟨j₂, hj₂_le, hj₂_lt⟩ := hj₂_ex
  refine ⟨j₁ + j₂, Nat.add_le_add hj₁_le hj₂_le, ?_, ?_, fun M_gkpd ↦ ?_⟩
  · rw [add_comm, Function.iterate_add_apply]
    exact tube_iterate_invariant InTube step hinv j₂ hs₁
  · rw [add_comm, Function.iterate_add_apply]
    exact hj₂_lt
  · have hk_le : j₁ + j₂ ≤ m + k_c := Nat.add_le_add hj₁_le hj₂_le
    have hpow : 2 ^ (j₁ + j₂) ≤ 2 ^ (m + k_c) := Nat.pow_le_pow_right (by omega) hk_le
    have hmul_eq : 2 ^ (m + k_c) * M_gkpd = 2 ^ m * (2 ^ k_c * M_gkpd) := by
      rw [pow_add, mul_assoc]
    rw [← hmul_eq]
    exact Nat.mul_le_mul_right M_gkpd hpow

/-! ## Section 3 (`BTTF3`): Mesoscopic `L = 2` Vanishing Polymer & Weyl Anisotropy (`[S-D1/2]`) -/

/-- **`BTTF3` (`mesoscopic_dyadicL2_polymer_and_aniso_tendsto_zero` — `[S-D1]` + `[S-D2]` Cure):**
    Along any mesoscopic UV stopping rung `k₁ : ℕ → ℕ` (`k₁ m → ∞` and minimum coupling
    `β_min m → ∞`, e.g. `k₁ m = m / 2`), if for each `m`:
    - `0 ≤ φ m`, `φ m ≤ C₀ * (1 / 2) ^ (k₁ m) + 2 * C_kp * exp(-(c_inst * β_min m))` (`0 < c_inst`),
    - `|w m| ≤ C_w0 * (β_min m)⁻¹ + C_6 * (1 / 2) ^ (k₁ m)`,
    then BOTH `Tendsto φ atTop (𝓝 0)` AND `Tendsto (fun m ↦ |w m|) atTop (𝓝 0)`. -/
theorem mesoscopic_dyadicL2_polymer_and_aniso_tendsto_zero
    (k₁ : ℕ → ℕ) (β_min φ w : ℕ → ℝ)
    {C₀ C_kp c_inst C_w0 C_6 : ℝ}
    (hc_inst : 0 < c_inst)
    (hk₁_top : Tendsto k₁ atTop atTop)
    (hβ_top : Tendsto β_min atTop atTop)
    (hφ_nn : ∀ m : ℕ, 0 ≤ φ m)
    (hφ_le : ∀ m : ℕ,
      φ m ≤ C₀ * (1 / 2 : ℝ) ^ (k₁ m) + 2 * C_kp * Real.exp (-(c_inst * β_min m)))
    (hw_le : ∀ m : ℕ,
      |w m| ≤ C_w0 * (β_min m)⁻¹ + C_6 * (1 / 2 : ℝ) ^ (k₁ m)) :
    Tendsto φ atTop (𝓝 0) ∧ Tendsto (fun m ↦ |w m|) atTop (𝓝 0) := by
  have hhalf_zero : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hk_half : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (k₁ m)) atTop (𝓝 0) :=
    hhalf_zero.comp hk₁_top
  have hexp_zero : Tendsto (fun m : ℕ ↦ Real.exp (-(c_inst * β_min m))) atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun m : ℕ ↦ c_inst * β_min m) atTop atTop :=
      Tendsto.const_mul_atTop hc_inst hβ_top
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul_top)
  have hinv_zero : Tendsto (fun m : ℕ ↦ (β_min m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hβ_top
  have hφ_upper : Tendsto
      (fun m : ℕ ↦ C₀ * (1 / 2 : ℝ) ^ (k₁ m) + 2 * C_kp * Real.exp (-(c_inst * β_min m)))
      atTop (𝓝 0) := by
    simpa using (hk_half.const_mul C₀).add (hexp_zero.const_mul (2 * C_kp))
  have hw_upper : Tendsto
      (fun m : ℕ ↦ C_w0 * (β_min m)⁻¹ + C_6 * (1 / 2 : ℝ) ^ (k₁ m)) atTop (𝓝 0) := by
    simpa using (hinv_zero.const_mul C_w0).add (hk_half.const_mul C_6)
  exact ⟨squeeze_zero hφ_nn hφ_le hφ_upper,
    squeeze_zero (fun m ↦ abs_nonneg (w m)) hw_le hw_upper⟩

end

end Aperanton.BanachTubeTwoLoopScheduleFormB4D
