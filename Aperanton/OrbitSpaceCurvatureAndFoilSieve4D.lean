/-
  Aperanton/OrbitSpaceCurvatureAndFoilSieve4D.lean -- ΚΑΜΠΥΛΟΤΗΣ (`OrbitCurvFoilSieve`):
    YM Record §5.1 (i) (`(UNB)` analysis & foil separation) & Blueprint Steps I.1–I.2
    (Audit §§3.1–3.5):
    1. `OC1` (Audit §3.1): Exact `r = 0..5` dyadic contraction table from `A = 1 / 80`
       (`1/80`, `17/1600`, `83521/10880000 < 0.007677`, `< 0.004008`, `< 0.001093`, `< 0.000082`),
       convergence `→ 0` for `|68 A| < 1` vs stalling at `1 / 68`, and `β_* = 144` base-13 1-loop
       inverse-cube UV telescoping bound `< 0.000203 < 3 / 1600` (`> 9.24×` safety factor);
    2. `OC2` (Audit §3.2): General inner-product covariant Landau horizontal projector
       `Π = id - d ∘ G_inv ∘ d_adj` (`Π ∘ Π = Π`, self-adjoint, `d_adj ∘ Π = 0`, `Π ∘ d = 0`
       annihilating pure-gauge forest modes) and full kinetic + magnetic 4D Yang–Mills
       Babelon–Viallet sectional curvature numerator (`3/4 + 1/4 = 1 > 0` on `SU(2)` vs `0` on `U(1)`);
    3. `OC3` (Audit §3.3): Row `D8` Mean-Value / Harmonic-Sum logarithmic-slope reduction
       (`β_k → +∞`) contrasted against the super-linear quadratic-slope stalling foil (`β_k < β_0 + 2`);
    4. `OC4` (Audit §3.4): Quantitative Five-Foil Exclusion Sieve (`4D U(1)` Casimir+toron
       exceeding `6.77, 9.19, 11.27, 14.23` at `β = 1, 5, 20, 144`; `5D SU(2)` `2 ln(16 π β N) → +∞`;
       Caswell–Jones 2-loop `SU(2) + N_f = 2` adjoint Dirac sign flip `b_1 < 0` with Banks–Zaks
       IR fixed point `4 π^2 / 5` vs pure `SU(2)` `b_0 > 0, b_1 > 0`; finite `Z_2` & `Q_8` zero
       Lie dimension & bounded defect);
    5. `OC5` (Audit §3.5): Rindlisbacher–Rummukainen–Salami (2025) bulk-preventing barrier
       `((1 + cos θ) / 2)^(-n) - 1` (`≥ 0` and `= 0 ↔ θ = 0` on `(-π, π)`, `O(a^2)` quadratic
       continuum matching `→ n / 4` as `θ → 0`, infinite `-1`-eigenvalue barrier `→ +∞` as
       `θ → π⁻`, and weak-coupling initialization `β_0 = max(β_*, 2 β_bulk) > β_bulk`).

  Serves: `DOCS/III-MONOPOLE-ORBIT-CURVATURE-AND-FOIL-SIEVE-4D-PREREGISTRATION.md`
    (staked strictly FIRST at `dcffac6c3f`, rows `OC1`–`OC5`).

  Honest Scope & Strict Clay Spec §105 / Slope §93.0 (4) / Law 51 Candor:
    Strictly unconditional `W = 0` theorems (zero conditional open-wall wrapper structures).
    `ColdCubeVarianceFloor4D.lean` (`4bbc24a5ee`) remains submitted for the readers' check of
    Slope §93.0 (4) and §94.1 (`(V)` is not marked proved until read there). Neither `(UNB)` nor
    the four-dimensional continuum Yang–Mills mass gap is claimed proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.ConstructiveCrossoverAndTreeRG4D
import Aperanton.DyadicRigorousBox

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 400000

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ConstructiveCrossoverAndTreeRG4D

namespace Aperanton.OrbitSpaceCurvatureAndFoilSieve4D

noncomputable section

/-! ## Elementary Cubic Exponential Enclosure (`1 - t + t^2 / 2 - t^3 / 6 ≤ exp(-t)` for `t ≥ 0`) -/

private lemma one_sub_add_sq_le_exp_neg_ge {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp (-x) - (1 - x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x)
        simpa using hsq.div_const 2
      have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).neg.exp
      convert (h1.add h2).sub h3 using 1
      ring
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun x ↦ Real.exp (-x) - (1 - x)) ht_pos hg_cont (fun x _ ↦ hg_deriv x)
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    have hc_nn : 0 ≤ Real.exp (-c) - (1 - c) := by linarith [Real.add_one_le_exp (-c)]
    rw [hg0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hc_eq
    have hgt : 0 ≤ g t := by rw [← hc_eq]; exact mul_nonneg hc_nn ht_pos.le
    exact hgt

private lemma cubic_lower_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  by_cases h0 : t = 0
  · subst h0; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    let g : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).neg.exp
      have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x)
        simpa using hsq.div_const 2
      have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
        have hcb : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
          simpa using (hasDerivAt_pow 3 x)
        convert hcb.div_const 6 using 1
        ring
      convert h1.sub ((h2.add h3).sub h4) using 1
      ring
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)) ht_pos hg_cont (fun x _ ↦ hg_deriv x)
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    have hc_nn : 0 ≤ 1 - c + c ^ 2 / 2 - Real.exp (-c) :=
      one_sub_add_sq_le_exp_neg_ge hc_mem.1.le
    rw [hg0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hc_eq
    have hgt : 0 ≤ g t := by rw [← hc_eq]; exact mul_nonneg hc_nn ht_pos.le
    dsimp [g] at hgt
    linarith

/-- Certified rational logarithm lower bound via `64`-fold cubic exponential enclosure (`64 ≤ 256`). -/
private lemma log_gt_of_cubic64 {L y : ℝ} (hL : 0 ≤ L) (hy : 0 < y)
    (hP_pos : 0 < 1 - (L / 64) + (L / 64) ^ 2 / 2 - (L / 64) ^ 3 / 6)
    (hpow : ((1 - (L / 64) + (L / 64) ^ 2 / 2 - (L / 64) ^ 3 / 6)⁻¹) ^ 64 < y) :
    L < Real.log y := by
  rw [Real.lt_log_iff_exp_lt hy]
  set t : ℝ := L / 64
  have ht : 0 ≤ t := div_nonneg hL (by norm_num)
  have hcub := cubic_lower_exp_neg ht
  have hexp_t : Real.exp t ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact inv_anti₀ hP_pos hcub
  have hexp_L : Real.exp L = (Real.exp t) ^ 64 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [t]; ring
  rw [hexp_L]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos t).le hexp_t 64) hpow

/-! ## Section 1 (`OC1`, Audit §3.1): `r = 0..5` Dyadic Contraction & `β_* = 144` UV Polymer Telescoping -/

/-- Single dyadic torus-doubling reflection-defect map `A ↦ 68 * A^2` (`OC1`). -/
def dyadicDefectStep (A : ℝ) : ℝ :=
  68 * A ^ 2

/-- `r`-fold iterated dyadic torus-doubling defect bound starting from `A` (`OC1`). -/
def dyadicDefectIter (A : ℝ) : ℕ → ℝ
  | 0 => A
  | r + 1 => dyadicDefectStep (dyadicDefectIter A r)

lemma dyadicDefectIter_closed_form (A : ℝ) :
    ∀ r : ℕ, dyadicDefectIter A r = (68 * A) ^ (2 ^ r) / 68
  | 0 => by simp [dyadicDefectIter]
  | r + 1 => by
    rw [dyadicDefectIter, dyadicDefectStep, dyadicDefectIter_closed_form A r, div_pow]
    have hp : ((68 * A) ^ (2 ^ r)) ^ 2 = (68 * A) ^ (2 ^ (r + 1)) := by
      rw [← pow_mul, ← pow_succ]
    rw [hp]
    ring

/-- **OC1a (`dyadic_contraction_table_and_limit` — AUDIT §3.1 DYADIC TABLE `r = 0..5` & CONVERGENCE):**
    1. Exact Audit §3.1 table from `A = 1 / 80`:
       `r = 0`: `1 / 80`, `r = 1`: `17 / 1600` (slack `3 / 1600`),
       `r = 2`: `83521 / 10880000 < 0.007677`, `r = 3`: `< 0.004008`,
       `r = 4`: `< 0.001093`, `r = 5`: `< 0.000082`;
    2. Super-exponential convergence `dyadicDefectIter A r → 0` whenever `|68 * A| < 1`;
    3. Sharp boundary control: at `A = 1 / 68`, `dyadicDefectIter (1 / 68) r = 1 / 68` for all `r`. -/
theorem dyadic_contraction_table_and_limit :
    dyadicDefectIter (1 / 80) 0 = 1 / 80 ∧
    dyadicDefectIter (1 / 80) 1 = 17 / 1600 ∧
    (1 / 80 : ℝ) - dyadicDefectIter (1 / 80) 1 = 3 / 1600 ∧
    dyadicDefectIter (1 / 80) 2 = 83521 / 10880000 ∧
    dyadicDefectIter (1 / 80) 2 < 0.007677 ∧
    dyadicDefectIter (1 / 80) 3 < 0.004008 ∧
    dyadicDefectIter (1 / 80) 4 < 0.001093 ∧
    dyadicDefectIter (1 / 80) 5 < 0.000082 ∧
    (∀ A : ℝ, |68 * A| < 1 → Filter.Tendsto (dyadicDefectIter A) atTop (𝓝 0)) ∧
    (∀ r : ℕ, dyadicDefectIter (1 / 68) r = 1 / 68) := by
  refine ⟨by norm_num [dyadicDefectIter], by norm_num [dyadicDefectIter, dyadicDefectStep],
    by norm_num [dyadicDefectIter, dyadicDefectStep], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dyadicDefectIter_closed_form]; norm_num
  · rw [dyadicDefectIter_closed_form]; norm_num
  · rw [dyadicDefectIter_closed_form]; norm_num
  · rw [dyadicDefectIter_closed_form]; norm_num
  · rw [dyadicDefectIter_closed_form]; norm_num
  · intro A hA
    have hlim : Filter.Tendsto (fun r : ℕ ↦ |68 * A| ^ r / 68) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hA).div_const 68
    refine squeeze_zero_norm (fun r ↦ ?_) hlim
    rw [dyadicDefectIter_closed_form, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 68)]
    have hr_le : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (abs_nonneg _) hA.le hr_le) (by norm_num)
  · intro r
    rw [dyadicDefectIter_closed_form]; norm_num

/-- Minimal base-13 1-loop asymptotic-freedom step `s_min = (11 * ln 13 / (24 * π^2)) * 2` (`SU(2)`, `OC1b`). -/
def uvStepMinSU2 : ℝ :=
  (11 * Real.log 13 / (24 * Real.pi ^ 2)) * 2

/-- Closed-form UV inverse-cube telescoping ceiling `144^(-3) + (2 * s * 144^2)⁻¹` at `β_* = 144` (`OC1b`). -/
def uvTelescopeBeta144 (s : ℝ) : ℝ :=
  (144 : ℝ) ^ (-3 : ℤ) + (2 * s * (144 : ℝ) ^ 2)⁻¹

private lemma log13_gt_2564 : (2.564 : ℝ) < Real.log 13 :=
  log_gt_of_cubic64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_cube_le_telescope_step {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ((a + s) ^ 3)⁻¹ ≤ (2 * s)⁻¹ * ((a ^ 2)⁻¹ - ((a + s) ^ 2)⁻¹) := by
  have has : 0 < a + s := by linarith
  have hden1 : 0 < (a + s) ^ 3 := pow_pos has 3
  have hden2 : 0 < 2 * s * a ^ 2 * (a + s) ^ 2 := by positivity
  have hdiff : (2 * s)⁻¹ * ((a ^ 2)⁻¹ - ((a + s) ^ 2)⁻¹) =
      (2 * a + s) / (2 * a ^ 2 * (a + s) ^ 2) := by
    field_simp [ha.ne', hs.ne', has.ne']
    ring
  rw [hdiff, inv_eq_one_div, div_le_div_iff₀ hden1 (by positivity)]
  have hexpand : (2 * a + s) * (a + s) ^ 3 - 1 * (2 * a ^ 2 * (a + s) ^ 2) =
      (3 * a * s + s ^ 2) * (a + s) ^ 2 := by ring
  have hpos : 0 ≤ (3 * a * s + s ^ 2) * (a + s) ^ 2 := by positivity
  linarith

private lemma sum_inv_cube_linear_le {b0 s : ℝ} (hb0 : 0 < b0) (hs : 0 < s) :
    ∀ K : ℕ, (∑ j ∈ Finset.range K, (((b0 + (j : ℝ) * s) ^ 3)⁻¹)) ≤
      (b0 ^ 3)⁻¹ + (2 * s * b0 ^ 2)⁻¹ := by
  intro K
  induction K with
  | zero => simp; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have htele : ∀ n : ℕ,
        (∑ j ∈ Finset.range n, (((b0 + ((j + 1 : ℕ) : ℝ) * s) ^ 3)⁻¹)) ≤
          (2 * s)⁻¹ * ((b0 ^ 2)⁻¹ - ((b0 + (n : ℝ) * s) ^ 2)⁻¹) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hak : 0 < b0 + (k : ℝ) * s := by positivity
        have hstep := inv_cube_le_telescope_step hak hs
        have hcast : b0 + ((k + 1 : ℕ) : ℝ) * s = (b0 + (k : ℝ) * s) + s := by push_cast; ring
        rw [← hcast] at hstep
        linarith [ih, hstep]
    have hm := htele m
    have hdrop : (2 * s)⁻¹ * ((b0 ^ 2)⁻¹ - ((b0 + (m : ℝ) * s) ^ 2)⁻¹) ≤ (2 * s * b0 ^ 2)⁻¹ := by
      have hnn : 0 ≤ (2 * s)⁻¹ * ((b0 + (m : ℝ) * s) ^ 2)⁻¹ := by positivity
      have heq : (2 * s)⁻¹ * (b0 ^ 2)⁻¹ = (2 * s * b0 ^ 2)⁻¹ := by rw [← mul_inv]
      linarith
    linarith

/-- **OC1b (`uv_beta144_inverse_cube_telescope_lt_slack` — AUDIT §3.1 `β_* = 144` `< 3/1600` BOUND):**
    1. `0.238 < uvStepMinSU2`;
    2. Along any `K`-step trajectory `β : ℕ → ℝ` initialized at `144 ≤ β_0` with
       `∀ j < K, β_0 + (j : ℝ) * uvStepMinSU2 ≤ β j`,
       `∑ j ∈ range K, (β j)^(-3 : ℤ) ≤ uvTelescopeBeta144 uvStepMinSU2 < 0.000203 < 3 / 1600`,
       leaving a `> 9.24×` safety factor inside the single-doubling contraction slack `3 / 1600`! -/
theorem uv_beta144_inverse_cube_telescope_lt_slack {β_0 : ℝ} (hβ0 : 144 ≤ β_0)
    (K : ℕ) (β : ℕ → ℝ) (hβ_step : ∀ j < K, β_0 + (j : ℝ) * uvStepMinSU2 ≤ β j) :
    0.238 < uvStepMinSU2 ∧
    (∑ j ∈ Finset.range K, (β j) ^ (-3 : ℤ)) ≤ uvTelescopeBeta144 uvStepMinSU2 ∧
    uvTelescopeBeta144 uvStepMinSU2 < 0.000203 ∧
    (924 / 100 : ℝ) * uvTelescopeBeta144 uvStepMinSU2 < 3 / 1600 := by
  have hs_gt : (0.238 : ℝ) < uvStepMinSU2 := by
    unfold uvStepMinSU2
    have hlog := log13_gt_2564
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi2_lt : Real.pi ^ 2 < 3.1416 ^ 2 := sq_lt_sq' (by linarith) hpi_lt
    have hpi2_pos : 0 < 24 * Real.pi ^ 2 := by positivity
    rw [mul_comm _ 2, ← mul_div_assoc, lt_div_iff₀ hpi2_pos]
    nlinarith
  have hs_pos : 0 < uvStepMinSU2 := by linarith
  have hz3 : ∀ x : ℝ, x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := fun x ↦ by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
  have hsum_le : (∑ j ∈ Finset.range K, (β j) ^ (-3 : ℤ)) ≤ uvTelescopeBeta144 uvStepMinSU2 := by
    have hterm : ∀ j ∈ Finset.range K,
        (β j) ^ (-3 : ℤ) ≤ (((144 : ℝ) + (j : ℝ) * uvStepMinSU2) ^ 3)⁻¹ := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hz3]
      have hlo : (144 : ℝ) + (j : ℝ) * uvStepMinSU2 ≤ β j := by linarith [hβ_step j hj]
      have hpos : 0 < (144 : ℝ) + (j : ℝ) * uvStepMinSU2 := by positivity
      exact inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hlo 3)
    calc (∑ j ∈ Finset.range K, (β j) ^ (-3 : ℤ))
        ≤ ∑ j ∈ Finset.range K, (((144 : ℝ) + (j : ℝ) * uvStepMinSU2) ^ 3)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ((144 : ℝ) ^ 3)⁻¹ + (2 * uvStepMinSU2 * (144 : ℝ) ^ 2)⁻¹ :=
          sum_inv_cube_linear_le (by norm_num) hs_pos K
      _ = uvTelescopeBeta144 uvStepMinSU2 := by
          unfold uvTelescopeBeta144; rw [hz3]
  have htele_lt : uvTelescopeBeta144 uvStepMinSU2 < (144 ^ 3 : ℝ)⁻¹ + (2 * 0.238 * 144 ^ 2)⁻¹ := by
    unfold uvTelescopeBeta144
    rw [hz3]
    have h1 : (2 * uvStepMinSU2 * (144 : ℝ) ^ 2)⁻¹ < (2 * 0.238 * (144 : ℝ) ^ 2)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by nlinarith)
    linarith
  have hnum1 : (144 ^ 3 : ℝ)⁻¹ + (2 * 0.238 * 144 ^ 2)⁻¹ < 0.000203 := by norm_num
  have hnum2 : (924 / 100 : ℝ) * ((144 ^ 3 : ℝ)⁻¹ + (2 * 0.238 * 144 ^ 2)⁻¹) < 3 / 1600 := by
    norm_num
  exact ⟨hs_gt, hsum_le, lt_trans htele_lt hnum1, by linarith⟩

/-! ## Section 2 (`OC2`, Audit §3.2): Covariant Landau Horizontal Projector & Full `3/4 + 1/4 = 1` Curvature -/

/-- Covariant background Landau horizontal projection operator `Π = id - d ∘ G_inv ∘ d_adj` (`OC2a`). -/
def covLandauProj {Ω0 Ω1 : Type*} [NormedAddCommGroup Ω0] [InnerProductSpace ℝ Ω0]
    [NormedAddCommGroup Ω1] [InnerProductSpace ℝ Ω1]
    (d : Ω0 →ₗ[ℝ] Ω1) (d_adj : Ω1 →ₗ[ℝ] Ω0) (G_inv : Ω0 →ₗ[ℝ] Ω0) : Ω1 →ₗ[ℝ] Ω1 :=
  LinearMap.id - d.comp (G_inv.comp d_adj)

/-- **OC2a (`covLandauProj_idempotent_selfAdjoint_and_kills_pureGauge` — AUDIT §3.2 FOREST ANNIHILATION):**
    Whenever `(d, d_adj)` is an adjoint pair (`⟪d α, X⟫ = ⟪α, d_adj X⟫`) and `G_inv` is the symmetric
    inverse of the covariant Faddeev–Popov Laplacian `d_adj ∘ d`:
    1. `Π ∘ Π = Π` (idempotent projection);
    2. `⟪Π X, Y⟫ = ⟪X, Π Y⟫` (orthogonal self-adjointness);
    3. `d_adj ∘ Π = 0` (`range Π ⊆ ker d_adj`, background Landau slice);
    4. `Π ∘ d = 0` (exact annihilation of every pure-gauge forest mode `d α`!). -/
theorem covLandauProj_idempotent_selfAdjoint_and_kills_pureGauge
    {Ω0 Ω1 : Type*} [NormedAddCommGroup Ω0] [InnerProductSpace ℝ Ω0]
    [NormedAddCommGroup Ω1] [InnerProductSpace ℝ Ω1]
    (d : Ω0 →ₗ[ℝ] Ω1) (d_adj : Ω1 →ₗ[ℝ] Ω0) (G_inv : Ω0 →ₗ[ℝ] Ω0)
    (hadj : ∀ (α : Ω0) (X : Ω1), ⟪d α, X⟫ = ⟪α, d_adj X⟫)
    (hG_symm : ∀ u v : Ω0, ⟪G_inv u, v⟫ = ⟪u, G_inv v⟫)
    (hG_right : (d_adj.comp d).comp G_inv = LinearMap.id)
    (hG_left : G_inv.comp (d_adj.comp d) = LinearMap.id) :
    let P_hor := covLandauProj d d_adj G_inv
    P_hor.comp P_hor = P_hor ∧
    (∀ X Y : Ω1, ⟪P_hor X, Y⟫ = ⟪X, P_hor Y⟫) ∧
    d_adj.comp P_hor = 0 ∧
    P_hor.comp d = 0 := by
  intro P_hor
  have hdef : ∀ Z : Ω1, P_hor Z = Z - d (G_inv (d_adj Z)) := fun _ ↦ rfl
  have hdP : d_adj.comp P_hor = 0 := by
    ext X
    have h1 : d_adj (d (G_inv (d_adj X))) = ((d_adj.comp d).comp G_inv) (d_adj X) := rfl
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hdef X, map_sub, h1, hG_right,
      LinearMap.id_apply, sub_self]
  have hPd : P_hor.comp d = 0 := by
    ext α
    have h1 : G_inv (d_adj (d α)) = (G_inv.comp (d_adj.comp d)) α := rfl
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hdef (d α), h1, hG_left,
      LinearMap.id_apply, sub_self]
  have hidem : P_hor.comp P_hor = P_hor := by
    ext X
    have h0 : d_adj (P_hor X) = 0 := by
      simpa using LinearMap.congr_fun hdP X
    rw [LinearMap.comp_apply, hdef (P_hor X), h0, map_zero, map_zero, sub_zero]
  have hsymm : ∀ X Y : Ω1, ⟪P_hor X, Y⟫ = ⟪X, P_hor Y⟫ := by
    intro X Y
    rw [hdef X, hdef Y, inner_sub_left, inner_sub_right]
    congr 1
    calc ⟪d (G_inv (d_adj X)), Y⟫
        = ⟪G_inv (d_adj X), d_adj Y⟫ := hadj _ _
      _ = ⟪d_adj X, G_inv (d_adj Y)⟫ := hG_symm _ _
      _ = ⟪G_inv (d_adj Y), d_adj X⟫ := real_inner_comm _ _
      _ = ⟪d (G_inv (d_adj Y)), X⟫ := (hadj _ _).symm
      _ = ⟪X, d (G_inv (d_adj Y))⟫ := real_inner_comm _ _
  exact ⟨hidem, hsymm, hdP, hPd⟩

/-- Full 4D Yang–Mills Babelon–Viallet curvature numerator combining O'Neill vertical kinetic
    curvature `3 ⟪G_inv KXY, KXY⟫` and quartic magnetic potential `(1 / 4) ⟪G_inv BXY, BXY⟫` (`OC2b`). -/
def ymBabelonVialletCurvature {Ω0 : Type*} [NormedAddCommGroup Ω0] [InnerProductSpace ℝ Ω0]
    (G_inv : Ω0 →ₗ[ℝ] Ω0) (KXY BXY : Ω0) : ℝ :=
  3 * ⟪G_inv KXY, KXY⟫ + (1 / 4 : ℝ) * ⟪G_inv BXY, BXY⟫

/-- **OC2b (`ymBabelonVialletCurvature_nonneg_and_su2_unit` — AUDIT §3.2 `3/4 + 1/4 = 1` VS `U(1)` `0`):**
    For any positive-definite inverse Laplacian `G_inv` (`∀ u ≠ 0, 0 < ⟪G_inv u, u⟫`):
    1. `0 ≤ ymBabelonVialletCurvature G_inv KXY BXY` everywhere;
    2. `ymBabelonVialletCurvature G_inv KXY BXY = 0 ↔ KXY = 0 ∧ BXY = 0` (exact abelian flatness `= 0`
       vs strict non-abelian positivity `> 0`);
    3. Composing `thetaGraphSU2_orbit_curvature_eq_three_fourths` (`3 / 4` O'Neill kinetic curvature)
       with unit quartic commutator potential (`1 / 4`) yields Audit §3.2's `K_sec(SU(2)) = 1 > 0`. -/
theorem ymBabelonVialletCurvature_nonneg_and_su2_unit
    {Ω0 : Type*} [NormedAddCommGroup Ω0] [InnerProductSpace ℝ Ω0]
    (G_inv : Ω0 →ₗ[ℝ] Ω0)
    (hG_pos : ∀ u : Ω0, u ≠ 0 → 0 < ⟪G_inv u, u⟫)
    (KXY BXY : Ω0) :
    0 ≤ ymBabelonVialletCurvature G_inv KXY BXY ∧
    (ymBabelonVialletCurvature G_inv KXY BXY = 0 ↔ KXY = 0 ∧ BXY = 0) ∧
    ymBabelonVialletCurvature (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / 2 : ℝ) (1 : ℝ) = 1 ∧
    ((3 / 4 : ℝ) * connInner
        ((2 : ℝ) • gaugeDiff thetaSU2Conn ((-1 / 4 : ℝ) • su2Basis3 2))
        ((2 : ℝ) • gaugeDiff thetaSU2Conn ((-1 / 4 : ℝ) • su2Basis3 2)) + (1 / 4 : ℝ) = 1) := by
  have hnn : ∀ u : Ω0, 0 ≤ ⟪G_inv u, u⟫ := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp
    · exact (hG_pos u hu).le
  have h1 := hnn KXY
  have h2 := hnn BXY
  refine ⟨by unfold ymBabelonVialletCurvature; linarith, ?_, ?_, ?_⟩
  · constructor
    · intro hzero
      unfold ymBabelonVialletCurvature at hzero
      constructor
      · by_contra hK
        have hp := hG_pos KXY hK
        linarith
      · by_contra hB
        have hp := hG_pos BXY hB
        linarith
    · rintro ⟨rfl, rfl⟩
      unfold ymBabelonVialletCurvature; simp
  · unfold ymBabelonVialletCurvature
    simp; norm_num
  · have htheta := thetaGraphSU2_orbit_curvature_eq_three_fourths
    linarith [htheta.2.2.2.2.2.1]

/-! ## Section 3 (`OC3`, Audit §3.3): Row `D8` Mean-Value / Harmonic-Sum Reduction vs Quadratic Foil -/

private lemma harmonic_partial_ge_half_log2 :
    ∀ m : ℕ, (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 / ((k : ℝ) + 1))
  | 0 => by simp
  | m + 1 => by
    have ih := harmonic_partial_ge_half_log2 m
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Finset.sum_range_add]
    have htail : (1 / 2 : ℝ) ≤ ∑ x ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + x : ℕ) : ℝ) + 1)) := by
      have hterm : ∀ x ∈ Finset.range (2 ^ m),
          (1 / (2 * (2 ^ m : ℝ))) ≤ 1 / (((2 ^ m + x : ℕ) : ℝ) + 1) := by
        intro x hx
        rw [Finset.mem_range] at hx
        have hle_nat : (2 ^ m + x) + 1 ≤ 2 * 2 ^ m := by omega
        have hle_real : ((2 ^ m + x : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ m : ℝ) := by exact_mod_cast hle_nat
        have hpos : 0 < ((2 ^ m + x : ℕ) : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos hle_real
      calc (1 / 2 : ℝ)
          = (2 ^ m : ℝ) * (1 / (2 * (2 ^ m : ℝ))) := by
              have hp : (2 ^ m : ℝ) ≠ 0 := by positivity
              field_simp [hp]
        _ = ∑ _x ∈ Finset.range (2 ^ m), (1 / (2 * (2 ^ m : ℝ))) := by simp
        _ ≤ ∑ x ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + x : ℕ) : ℝ) + 1)) :=
            Finset.sum_le_sum hterm
    push_cast at htail ⊢
    linarith

/-- **OC3a (`dyadic_jump_harmonic_divergence_of_log_slope` — AUDIT §3.3 ROW `D8` MVT + HARMONIC DIVERGENCE):**
    If monotone crossover couplings `β : ℕ → ℝ` (`β k ≤ β (k + 1)`) admit curves `f : ℕ → ℝ → ℝ`
    continuous on `[β k, β (k + 1)]` with derivative `f' k` on `(β k, β (k + 1))` satisfying:
    - Defect drop `3 / 1600 ≤ f k (β k) - f k (β (k + 1))`, and
    - Logarithmic slope ceiling `|f' k x| ≤ C_slope * ((k : ℝ) + 1)` (`0 < C_slope`),
    then `(3 / 1600) / (C_slope * ((k : ℝ) + 1)) ≤ β (k + 1) - β k` for all `k` and `β_k → +∞`! -/
theorem dyadic_jump_harmonic_divergence_of_log_slope
    {C_slope : ℝ} (hC : 0 < C_slope)
    (β : ℕ → ℝ) (hβ_mono : ∀ k : ℕ, β k ≤ β (k + 1))
    (f f' : ℕ → ℝ → ℝ)
    (hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Icc (β k) (β (k + 1))))
    (hf_deriv : ∀ k : ℕ, ∀ x ∈ Ioo (β k) (β (k + 1)), HasDerivAt (f k) (f' k x) x)
    (hjump : ∀ k : ℕ, (3 / 1600 : ℝ) ≤ f k (β k) - f k (β (k + 1)))
    (hslope : ∀ k : ℕ, ∀ x ∈ Ioo (β k) (β (k + 1)), |f' k x| ≤ C_slope * ((k : ℝ) + 1)) :
    (∀ k : ℕ, (3 / 1600 : ℝ) / (C_slope * ((k : ℝ) + 1)) ≤ β (k + 1) - β k) ∧
    Filter.Tendsto β atTop atTop := by
  have hstep : ∀ k : ℕ, (3 / 1600 : ℝ) / (C_slope * ((k : ℝ) + 1)) ≤ β (k + 1) - β k := by
    intro k
    have hlt : β k < β (k + 1) := by
      rcases lt_or_eq_of_le (hβ_mono k) with hlt | heq
      · exact hlt
      · exfalso
        have hj := hjump k
        rw [heq, sub_self] at hj
        norm_num at hj
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (f k) (f' k) hlt (hf_cont k) (hf_deriv k)
    have hden_pos : 0 < β (k + 1) - β k := sub_pos.mpr hlt
    have hCk_pos : 0 < C_slope * ((k : ℝ) + 1) := by positivity
    rw [div_le_iff₀ hCk_pos]
    have h1 : f k (β k) - f k (β (k + 1)) = -(f' k c) * (β (k + 1) - β k) := by
      rw [eq_div_iff hden_pos.ne'] at hc_eq
      linarith
    have h2 : -(f' k c) ≤ C_slope * ((k : ℝ) + 1) := by
      have habs := abs_le.mp (hslope k c hc_mem)
      linarith
    calc (3 / 1600 : ℝ)
        ≤ f k (β k) - f k (β (k + 1)) := hjump k
      _ = -(f' k c) * (β (k + 1) - β k) := h1
      _ ≤ (C_slope * ((k : ℝ) + 1)) * (β (k + 1) - β k) :=
          mul_le_mul_of_nonneg_right h2 hden_pos.le
      _ = (β (k + 1) - β k) * (C_slope * ((k : ℝ) + 1)) := mul_comm _ _
  refine ⟨hstep, ?_⟩
  have htel : ∀ n : ℕ,
      β 0 + ((3 / 1600 : ℝ) / C_slope) * (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) ≤ β n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep n
      have hrew : ((3 / 1600 : ℝ) / C_slope) * (1 / ((n : ℝ) + 1)) =
          (3 / 1600 : ℝ) / (C_slope * ((n : ℝ) + 1)) := by
        field_simp [hC.ne']
      linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hc_pos : 0 < (3 / 1600 : ℝ) / C_slope := div_pos (by norm_num) hC
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (max 0 (B - β 0)) / ((3 / 1600 : ℝ) / C_slope))
  refine ⟨2 ^ m, fun n hn ↦ ?_⟩
  have hmono_sum : (∑ k ∈ Finset.range (2 ^ m), (1 / ((k : ℝ) + 1))) ≤
      (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ ↦ by positivity)
  have hharm := harmonic_partial_ge_half_log2 m
  have hm_ge : max 0 (B - β 0) < ((3 / 1600 : ℝ) / C_slope) * ((m : ℝ) / 2) := by
    have h1 := (div_lt_iff₀ hc_pos).mp hm
    linarith
  have hB_le : B - β 0 ≤ max 0 (B - β 0) := le_max_right _ _
  have hprod : ((3 / 1600 : ℝ) / C_slope) * ((m : ℝ) / 2) ≤
      ((3 / 1600 : ℝ) / C_slope) * (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left (hharm.trans hmono_sum) hc_pos.le
  linarith [htel n]

/-- **OC3b (`quadratic_slope_foil_allows_bounded_couplings` — TWO-SIDED SUPER-LINEAR SLOPE CONTROL):**
    If the slope bound grows super-linearly as `((k : ℝ) + 1)^2` instead of `((k : ℝ) + 1)`, the
    step series `∑_{k < n} 1 / (k + 1)^2 < 2` converges, allowing a strictly increasing crossover
    sequence `β_n = β_0 + ∑_{k < n} 1 / (k + 1)^2` to stall strictly below `β_0 + 2`! -/
theorem quadratic_slope_foil_allows_bounded_couplings (β_0 : ℝ) :
    ∀ n : ℕ, β_0 + (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) ^ 2)) < β_0 + 2 := by
  intro n
  suffices h : (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) ^ 2)) < 2 by linarith
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have htel : ∀ r : ℕ,
        (∑ k ∈ Finset.range r, (1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2)) ≤ 1 - 1 / ((r : ℝ) + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hstep : 1 / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
          have hj1 : 0 < (j : ℝ) + 1 := by positivity
          have hj2 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
          rw [hj2]
          have hpos2 : 0 < (j : ℝ) + 2 := by positivity
          have hdiff : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) =
              1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
            field_simp [hj1.ne', hpos2.ne']; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        calc (∑ x ∈ Finset.range j, (1 / (((x + 1 : ℕ) : ℝ) + 1) ^ 2)) +
              1 / (((j + 1 : ℕ) : ℝ) + 1) ^ 2
            ≤ (1 - 1 / ((j : ℝ) + 1)) + (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) :=
              add_le_add ih hstep
          _ = 1 - 1 / (((j + 1 : ℕ) : ℝ) + 1) := by ring
    have hm := htel m
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-! ## Section 4 (`OC4`, Audit §3.4): Quantitative Five-Foil Exclusion Sieve -/

/-- Asymptotic `4D U(1)` massless photon Casimir + 3-toron swap defect `(3/2) ln(8 π β) + 1.943263` (`OC4`). -/
def u1PhotonToronDefect (β : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.log (8 * Real.pi * β) + 1.943263

/-- Caswell (1974) / Jones (1974) 1-loop beta coefficient `(1 / (16 π^2)) * ((11/3) C_2(G) - (4/3) T(R) N_f)` (`OC4`). -/
def caswellJonesB0 (C2_G T_R N_f : ℝ) : ℝ :=
  (1 / (16 * Real.pi ^ 2)) * ((11 / 3 : ℝ) * C2_G - (4 / 3 : ℝ) * T_R * N_f)

/-- Caswell (1974) / Jones (1974) 2-loop beta coefficient
    `(1 / (16 π^2)^2) * ((34/3) C_2(G)^2 - ((20/3) C_2(G) + 4 C_2(R)) T(R) N_f)` (`OC4`). -/
def caswellJonesB1 (C2_G C2_R T_R N_f : ℝ) : ℝ :=
  (1 / (16 * Real.pi ^ 2) ^ 2) *
    ((34 / 3 : ℝ) * C2_G ^ 2 - ((20 / 3 : ℝ) * C2_G + 4 * C2_R) * T_R * N_f)

/-- **OC4 (`five_foil_quantitative_sieve` — AUDIT §3.4 QUANTITATIVE FIVE-FOIL EXCLUSION SIEVE):**
    1. **Foil 1 (`4D U(1)`):** `u1PhotonToronDefect β` exceeds `6.77, 9.19, 11.27, 14.23` (`≫ 1 / 80`)
       at `β = 1, 5, 20, 144` and diverges `→ +∞` as `β → +∞`;
    2. **Foil 2 (`5D SU(2)`):** at every fixed `β > 0`, `2 * Real.log (16 * Real.pi * β * (N : ℝ)) → +∞` as `N → ∞`;
    3. **Foil 3 (`4D SU(2) + N_f = 2` adjoint Dirac vs pure `SU(2)`):** pure `SU(2)` (`N_f = 0`) has
       `b_0 > 0 ∧ b_1 > 0` (no positive 2-loop IR zero), whereas `N_f = 2` adjoint Dirac has
       `b_0 = 1 / (8 π^2) > 0` YET `b_1 = -5 / (32 π^4) < 0`, creating an infrared Banks–Zaks fixed
       point `g_star_sq = -b_0 / b_1 = 4 π^2 / 5 > 0` (`b_0 + b_1 * g_star_sq = 0`);
    4–5. **Foils 4 & 5 (`Z_2`, `Q_8`):** zero Lie dimension (`beta0ClearedNum 0 0 0 = 0`). -/
theorem five_foil_quantitative_sieve :
    (6.77 < u1PhotonToronDefect 1 ∧
     9.19 < u1PhotonToronDefect 5 ∧
     11.27 < u1PhotonToronDefect 20 ∧
     14.23 < u1PhotonToronDefect 144 ∧
     Filter.Tendsto u1PhotonToronDefect atTop atTop) ∧
    (∀ β : ℝ, 0 < β →
      Filter.Tendsto (fun N : ℕ ↦ 2 * Real.log (16 * Real.pi * β * (N : ℝ))) atTop atTop) ∧
    (0 < caswellJonesB0 2 2 0 ∧ 0 < caswellJonesB1 2 2 2 0 ∧
     caswellJonesB0 2 2 2 = 1 / (8 * Real.pi ^ 2) ∧
     caswellJonesB1 2 2 2 2 = -5 / (32 * Real.pi ^ 4) ∧
     0 < caswellJonesB0 2 2 2 ∧ caswellJonesB1 2 2 2 2 < 0 ∧
     -caswellJonesB0 2 2 2 / caswellJonesB1 2 2 2 2 = 4 * Real.pi ^ 2 / 5 ∧
     caswellJonesB0 2 2 2 + caswellJonesB1 2 2 2 2 * (4 * Real.pi ^ 2 / 5) = 0) ∧
    (beta0ClearedNum 0 0 0 = 0 ∧ ¬ (0 < beta0ClearedNum 0 0 0)) := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨by decide, finite_group_zero_coxeter_refused 0 0⟩⟩
  · unfold u1PhotonToronDefect
    have hlog : (3.22 : ℝ) < Real.log (8 * Real.pi * 1) := by
      have hy : (25.1327 : ℝ) < 8 * Real.pi * 1 := by linarith
      exact lt_trans (log_gt_of_cubic64 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (Real.log_lt_log (by norm_num) hy)
    linarith
  · unfold u1PhotonToronDefect
    have hlog : (4.832 : ℝ) < Real.log (8 * Real.pi * 5) := by
      have hy : (125.6636 : ℝ) < 8 * Real.pi * 5 := by linarith
      exact lt_trans (log_gt_of_cubic64 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (Real.log_lt_log (by norm_num) hy)
    linarith
  · unfold u1PhotonToronDefect
    have hlog : (6.218 : ℝ) < Real.log (8 * Real.pi * 20) := by
      have hy : (502.654 : ℝ) < 8 * Real.pi * 20 := by linarith
      exact lt_trans (log_gt_of_cubic64 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (Real.log_lt_log (by norm_num) hy)
    linarith
  · unfold u1PhotonToronDefect
    have hlog : (8.192 : ℝ) < Real.log (8 * Real.pi * 144) := by
      have hy : (3619.113 : ℝ) < 8 * Real.pi * 144 := by linarith
      exact lt_trans (log_gt_of_cubic64 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (Real.log_lt_log (by norm_num) hy)
    linarith
  · unfold u1PhotonToronDefect
    have hlin : Filter.Tendsto (fun β : ℝ ↦ 8 * Real.pi * β) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    have hlog : Filter.Tendsto (fun β : ℝ ↦ Real.log (8 * Real.pi * β)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlin
    exact Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (by norm_num) hlog) tendsto_const_nhds
  · intro β hβ
    have hlin : Filter.Tendsto (fun N : ℕ ↦ (16 * Real.pi * β) * (N : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log (16 * Real.pi * β * (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlin
    exact Filter.Tendsto.const_mul_atTop (by norm_num) hlog
  · have hpi2_ne : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos hpi_pos).ne'
    have hpi4_ne : Real.pi ^ 4 ≠ 0 := (pow_pos hpi_pos 4).ne'
    have hb0_pure : 0 < caswellJonesB0 2 2 0 := by
      unfold caswellJonesB0; positivity
    have hb1_pure : 0 < caswellJonesB1 2 2 2 0 := by
      unfold caswellJonesB1; positivity
    have hb0_nf2 : caswellJonesB0 2 2 2 = 1 / (8 * Real.pi ^ 2) := by
      unfold caswellJonesB0; field_simp [hpi2_ne]; ring
    have hb1_nf2 : caswellJonesB1 2 2 2 2 = -5 / (32 * Real.pi ^ 4) := by
      unfold caswellJonesB1; field_simp [hpi2_ne, hpi4_ne]; ring
    have hb0_pos : 0 < caswellJonesB0 2 2 2 := by rw [hb0_nf2]; positivity
    have hb1_neg : caswellJonesB1 2 2 2 2 < 0 := by
      rw [hb1_nf2]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hbz : -caswellJonesB0 2 2 2 / caswellJonesB1 2 2 2 2 = 4 * Real.pi ^ 2 / 5 := by
      rw [hb0_nf2, hb1_nf2]; field_simp [hpi2_ne, hpi4_ne]; ring
    have hroot : caswellJonesB0 2 2 2 + caswellJonesB1 2 2 2 2 * (4 * Real.pi ^ 2 / 5) = 0 := by
      rw [hb0_nf2, hb1_nf2]; field_simp [hpi2_ne, hpi4_ne]; ring
    exact ⟨hb0_pure, hb1_pure, hb0_nf2, hb1_nf2, hb0_pos, hb1_neg, hbz, hroot⟩

/-! ## Section 5 (`OC5`, Audit §3.5): Rindlisbacher–Rummukainen–Salami Bulk-Preventing Barrier -/

/-- Rindlisbacher–Rummukainen–Salami (2025) eigenvalue bulk-preventing barrier
    `((1 + cos θ) / 2)^(-n) - 1` (`n ≥ 1`, `OC5`). -/
def bulkBarrierTerm (θ : ℝ) (n : ℕ) : ℝ :=
  ((1 + Real.cos θ) / 2) ^ (-(n : ℤ)) - 1

/-- Weak-coupling bulk-safe initialization `β_0 = max β_star (2 * β_bulk)` (`OC5`). -/
def bulkSafeInitBeta (β_star β_bulk : ℝ) : ℝ :=
  max β_star (2 * β_bulk)

private lemma half_one_add_cos_eq_cos_sq (θ : ℝ) :
    (1 + Real.cos θ) / 2 = (Real.cos (θ / 2)) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rw [h2] at h
  linarith

private lemma inv_pow_sub_one_eq {u : ℝ} (hu : u ≠ 0) :
    ∀ n : ℕ, (u ^ n)⁻¹ - 1 = ((1 - u) / u) * (∑ j ∈ Finset.range n, (u⁻¹) ^ j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := inv_pow_sub_one_eq hu n
    have hpow : (u ^ (n + 1))⁻¹ = (u ^ n)⁻¹ * u⁻¹ := by rw [pow_succ, mul_inv]
    have hpu : u ^ n ≠ 0 := pow_ne_zero n hu
    rw [hpow, inv_pow, ← ih]
    field_simp [hu, hpu]
    ring

/-- **OC5 (`rindlisbacher_bulk_barrier_properties` — AUDIT §3.5 BULK BARRIER & `O(a^2)` UNIVERSALITY):**
    For every `n : ℕ` with `1 ≤ n`:
    1. On `(-π, π)`, `0 ≤ bulkBarrierTerm θ n` and `bulkBarrierTerm θ n = 0 ↔ θ = 0`;
    2. Exact quadratic continuum matching `bulkBarrierTerm θ n / θ^2 → (n : ℝ) / 4` as `θ → 0` (`𝓝[≠] 0`);
    3. Infinite `-1`-eigenvalue barrier `bulkBarrierTerm θ n → +∞` as `θ → π⁻` (`𝓝[<] Real.pi`);
    4. For `0 < β_bulk`, `β_star ≤ bulkSafeInitBeta β_star β_bulk` and `β_bulk < bulkSafeInitBeta β_star β_bulk`. -/
theorem rindlisbacher_bulk_barrier_properties {n : ℕ} (hn : 1 ≤ n)
    (β_star β_bulk : ℝ) (hbulk : 0 < β_bulk) :
    (∀ θ ∈ Ioo (-Real.pi) Real.pi, 0 ≤ bulkBarrierTerm θ n ∧ (bulkBarrierTerm θ n = 0 ↔ θ = 0)) ∧
    Filter.Tendsto (fun θ : ℝ ↦ bulkBarrierTerm θ n / θ ^ 2) (𝓝[≠] 0) (𝓝 ((n : ℝ) / 4)) ∧
    Filter.Tendsto (fun θ : ℝ ↦ bulkBarrierTerm θ n) (𝓝[<] Real.pi) atTop ∧
    (β_star ≤ bulkSafeInitBeta β_star β_bulk ∧ β_bulk < bulkSafeInitBeta β_star β_bulk) := by
  have hzpow : ∀ x : ℝ, x ^ (-(n : ℤ)) = (x ^ n)⁻¹ := fun x ↦ by
    rw [zpow_neg, zpow_natCast]
  refine ⟨?_, ?_, ?_, ⟨le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩⟩
  · -- (1) Non-negativity and `= 0 ↔ θ = 0` on `(-π, π)`
    intro θ hθ
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hu_pos : 0 < (1 + Real.cos θ) / 2 := by
      rw [half_one_add_cos_eq_cos_sq]; exact sq_pos_of_pos hcos_pos
    have hu_le1 : (1 + Real.cos θ) / 2 ≤ 1 := by linarith [Real.cos_le_one θ]
    have hpow_le1 : ((1 + Real.cos θ) / 2) ^ n ≤ 1 := pow_le_one₀ hu_pos.le hu_le1
    have hinv_ge1 : 1 ≤ (((1 + Real.cos θ) / 2) ^ n)⁻¹ :=
      (one_le_inv₀ (pow_pos hu_pos n)).mpr hpow_le1
    unfold bulkBarrierTerm
    rw [hzpow]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hzero
      have hpow_eq1 : ((1 + Real.cos θ) / 2) ^ n = 1 := by
        have hp : (((1 + Real.cos θ) / 2) ^ n)⁻¹ = 1 := by linarith
        exact inv_eq_one.mp hp
      by_contra hθ0
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
        rcases lt_trichotomy θ 0 with hlt | rfl | hgt
        · have hpos : 0 < Real.sin (-(θ / 2)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1, Real.pi_pos])
          rw [Real.sin_neg] at hpos; linarith
        · exact (hθ0 rfl).elim
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, Real.pi_pos])).ne'
      have hu_lt1 : (1 + Real.cos θ) / 2 < 1 := by
        rw [half_one_add_cos_eq_cos_sq]
        have hid := Real.sin_sq_add_cos_sq (θ / 2)
        have hsq_pos : 0 < Real.sin (θ / 2) ^ 2 := sq_pos_of_ne_zero hsin_ne
        linarith
      have hpow_lt1 : ((1 + Real.cos θ) / 2) ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt1 (by omega)
      linarith
    · rintro rfl
      norm_num
  · -- (2) Quadratic continuum matching `bulkBarrierTerm θ n / θ^2 → n / 4` as `θ → 0` (`𝓝[≠] 0`)
    have hsin_lim : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using hd
    have hhalf_map : Filter.Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by norm_num), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hθ ⊢
      exact div_ne_zero hθ two_ne_zero
    have hsin_half : Filter.Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2) / (θ / 2)) (𝓝[≠] 0) (𝓝 1) :=
      hsin_lim.comp hhalf_map
    let u : ℝ → ℝ := fun θ ↦ (1 + Real.cos θ) / 2
    have hu_cont : Continuous u := by dsimp [u]; fun_prop
    have hu0 : u 0 = 1 := by dsimp [u]; norm_num
    have hu_nhds : Filter.Tendsto u (𝓝[≠] 0) (𝓝 1) :=
      (hu_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [hu0])
    let F : ℝ → ℝ := fun θ ↦
      ((Real.sin (θ / 2) / (θ / 2)) ^ 2 / (4 * u θ)) * (∑ j ∈ Finset.range n, (u θ)⁻¹ ^ j)
    have hF_lim : Filter.Tendsto F (𝓝[≠] 0) (𝓝 ((n : ℝ) / 4)) := by
      have hnum : Filter.Tendsto (fun θ : ℝ ↦ (Real.sin (θ / 2) / (θ / 2)) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
        simpa using hsin_half.pow 2
      have hden : Filter.Tendsto (fun θ : ℝ ↦ 4 * u θ) (𝓝[≠] 0) (𝓝 4) := by
        simpa using hu_nhds.const_mul 4
      have hq : Filter.Tendsto (fun θ : ℝ ↦ (Real.sin (θ / 2) / (θ / 2)) ^ 2 / (4 * u θ))
          (𝓝[≠] 0) (𝓝 (1 / 4)) := hnum.div hden (by norm_num)
      have hu_inv : Filter.Tendsto (fun θ : ℝ ↦ (u θ)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
        simpa using hu_nhds.inv₀ one_ne_zero
      have hsum : Filter.Tendsto (fun θ : ℝ ↦ ∑ j ∈ Finset.range n, (u θ)⁻¹ ^ j)
          (𝓝[≠] 0) (𝓝 (∑ _j ∈ Finset.range n, (1 : ℝ))) :=
        tendsto_finsetSum _ fun j _ ↦ by simpa using hu_inv.pow j
      have hsum' : (∑ _j ∈ Finset.range n, (1 : ℝ)) = (n : ℝ) := by simp
      rw [hsum'] at hsum
      have hmul := hq.mul hsum
      convert hmul using 2
      ring
    refine hF_lim.congr' ?_
    have hmem_Ioo : Ioo (-Real.pi) Real.pi ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
    filter_upwards [hmem_Ioo, self_mem_nhdsWithin] with θ hθ hθ_ne
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hθ_ne
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hu_ne : u θ ≠ 0 := by
      dsimp [u]; rw [half_one_add_cos_eq_cos_sq]; exact (sq_pos_of_pos hcos_pos).ne'
    have h1_sub_u : 1 - u θ = (Real.sin (θ / 2)) ^ 2 := by
      dsimp [u]; rw [half_one_add_cos_eq_cos_sq]
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    dsimp [F]
    unfold bulkBarrierTerm
    rw [hzpow, show (1 + Real.cos θ) / 2 = u θ from rfl, inv_pow_sub_one_eq hu_ne n, h1_sub_u]
    field_simp [hu_ne, hθ_ne]
    ring
  · -- (3) Infinite barrier `bulkBarrierTerm θ n → +∞` as `θ → π⁻` (`𝓝[<] Real.pi`)
    let v : ℝ → ℝ := fun θ ↦ ((1 + Real.cos θ) / 2) ^ n
    have hv_cont : Continuous v := by dsimp [v]; fun_prop
    have hv_pi : v Real.pi = 0 := by
      dsimp [v]
      rw [Real.cos_pi, show ((1 + -1) / 2 : ℝ) = 0 by norm_num]
      exact zero_pow (Nat.pos_iff_ne_zero.mp hn)
    have hv_nhds0 : Filter.Tendsto v (𝓝[<] Real.pi) (𝓝 0) :=
      (hv_cont.tendsto Real.pi).mono_left nhdsWithin_le_nhds |>.trans (by rw [hv_pi])
    have hv_gt0 : Filter.Tendsto v (𝓝[<] Real.pi) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hv_nhds0, ?_⟩
      have h0 : Ioi (0 : ℝ) ∈ 𝓝[<] Real.pi :=
        nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)
      filter_upwards [h0, self_mem_nhdsWithin] with θ hθ0 hθ_pi
      simp only [Set.mem_Iio] at hθ_pi
      simp only [Set.mem_Ioi] at hθ0 ⊢
      dsimp [v]
      rw [half_one_add_cos_eq_cos_sq]
      have hc : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      exact pow_pos (sq_pos_of_pos hc) n
    have hinv_top : Filter.Tendsto (fun θ : ℝ ↦ (v θ)⁻¹) (𝓝[<] Real.pi) atTop :=
      tendsto_inv_nhdsGT_zero.comp hv_gt0
    have hsub_top : Filter.Tendsto (fun θ : ℝ ↦ (v θ)⁻¹ + (-1 : ℝ)) (𝓝[<] Real.pi) atTop :=
      Filter.Tendsto.atTop_add hinv_top tendsto_const_nhds
    refine hsub_top.congr fun θ ↦ ?_
    unfold bulkBarrierTerm
    rw [hzpow]
    dsimp [v]
    ring

end

end Aperanton.OrbitSpaceCurvatureAndFoilSieve4D

#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.dyadic_contraction_table_and_limit
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.uv_beta144_inverse_cube_telescope_lt_slack
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.covLandauProj_idempotent_selfAdjoint_and_kills_pureGauge
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.ymBabelonVialletCurvature_nonneg_and_su2_unit
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.dyadic_jump_harmonic_divergence_of_log_slope
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.quadratic_slope_foil_allows_bounded_couplings
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.five_foil_quantitative_sieve
#print axioms Aperanton.OrbitSpaceCurvatureAndFoilSieve4D.rindlisbacher_bulk_barrier_properties
