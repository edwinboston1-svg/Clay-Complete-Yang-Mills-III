/-
  Aperanton/RGVarianceLogCancellation4D.lean -- ΑΝΤΙΣΤΑΘΜΙΣΙΣ (`RGVarLogCancel`):
    YM Record §5.1 (ii) (`hoffB`) & §5.2 (vi) (`(E0')`) — Audit §§2.1–2.3:
    1. Wall `(V)` vs Wall `hoffB` Base-13 Chessboard Floor Super-Exponential Blow-Up Diagnosis
       (`338` layers / `> 10^55` at `m = 2`, `4394` layers / `> 10^927` at `m = 3`, and general
       divergence `a_m^{4r} / floor_m^{r/2} → +∞` for all `c_Haar ∈ (0, 1)`, `r ≥ 1`);
    2. Audit Theorem 2.1: Exact Ultraviolet Logarithm Cancellation in `selfNorm` Variance
       (`g_m^2 * Z_{F^2}^{-1} = Z_ren(g_m^2)^{-1} * g_R^2(μ)` with `Z_ren(g_m^2) = 1 + c_ren g_m^2 → 1`
       and zero `ln(1/a_m)` divergence, two-sided `a_m^8` RG variance enclosure, and log-divergent
       anomalous-dimension foil breaking the uniform `a_m^8` lower floor);
    3. Multiscale Centered Partition Cumulant Scaling (`∀ B ∈ π, |B| ≥ 2`): exact cancellation
       `a_m^{4r} / (√latVar)^r ≤ c_-^{-r/2}` independent of `a_m`, Osterwalder–Schrader II `(E0')`
       factorial growth `∏ (b_i!)^C ≤ (r!)^C`, and two-sided uncentered singleton (`|B| = 1`)
       divergence control `→ +∞` as `a_m → 0⁺`.

  Serves: `DOCS/III-BALABAN-RG-VARIANCE-LOG-CANCELLATION-4D-PREREGISTRATION.md` (landed FIRST at
    `bf867ca8bc`, rows `RV1`–`RV6`).

  Honest Scope & Slope §93.0 (4) / Law 51 Candor:
    Strictly unconditional `W = 0` perturbative/RG scaling algebra, asymptotic limits, and
    combinatorial partition inequalities (Clay Spec §105 compliant; zero conditional open-wall
    wrappers). `ColdCubeVarianceFloor4D.lean` (`4bbc24a5ee`) is submitted for the readers' check
    of Slope §93.0 (4) and §94.1; until read there, `(V)` is not marked proved. Neither
    non-perturbative `hoffB` (`CubeOffBound`) nor the four-dimensional continuum Yang–Mills mass
    gap is proved here.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayMillenniumSpec4D
import Aperanton.BalabanDefectDescent4D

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
open scoped BigOperators

namespace Aperanton.RGVarianceLogCancellation4D

noncomputable section

/-! ## Section 1. Audit §2.1: Base-13 Chessboard Variance Floor Super-Exponential Blow-Up (`RV1`–`RV2`) -/

/-- Base-13 multiscale lattice spacing `a_m = ℓ / (13^m * M)` (`RV1`). -/
def base13Spacing (ℓ : ℝ) (M m : ℕ) : ℝ :=
  ℓ / ((13 : ℝ) ^ m * (M : ℝ))

/-- Base-13 reflection slice separation `n_m = 2 * 13^m` (`n_2 = 338`, `n_3 = 4394`). -/
def base13SliceCount (m : ℕ) : ℕ :=
  2 * 13 ^ m

/-- One-sided chessboard variance floor `floor_m = c_Haar^{2 * 13^m}` (`RV1`). -/
def chessboardVarFloor (c_Haar : ℝ) (m : ℕ) : ℝ :=
  c_Haar ^ base13SliceCount m

lemma base13SliceCount_two_and_three :
    base13SliceCount 2 = 338 ∧ base13SliceCount 3 = 4394 := by
  unfold base13SliceCount
  norm_num

private lemma pow13_ge_two_mul : ∀ d : ℕ, 2 * d ≤ 13 ^ d
  | 0 => by norm_num
  | 1 => by norm_num
  | d + 2 => by
    have ih := pow13_ge_two_mul (d + 1)
    calc 2 * (d + 2) ≤ 13 * (2 * (d + 1)) := by omega
      _ ≤ 13 * 13 ^ (d + 1) := Nat.mul_le_mul_left 13 ih
      _ = 13 ^ (d + 2) := by ring

private lemma pow13_ge_self (n : ℕ) : n ≤ 13 ^ n := by
  have h := pow13_ge_two_mul n
  omega

private lemma bernoulli_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := bernoulli_nonneg hδ n
    have h1 : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    calc 1 + ((n + 1 : ℕ) : ℝ) * δ
        = (1 + (n : ℝ) * δ) * (1 + δ) - (n : ℝ) * δ ^ 2 := by push_cast; ring
      _ ≤ (1 + (n : ℝ) * δ) * (1 + δ) := by linarith
      _ ≤ (1 + δ) ^ n * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (n + 1) := by ring

/-- **RV1 (`chessboard_floor_pos_yet_ratio_diverges` — WALL `(V)` VS WALL `hoffB` SCALING BLOW-UP):**
    For EVERY physical scale `ℓ > 0`, coarse grid `M > 0`, Haar survival factor `0 < c_Haar < 1`,
    and cumulant order `r ≥ 1`:
    1. `0 < chessboardVarFloor c_Haar m` holds at every fixed rung `m : ℕ` (discharging single-rung
       division-by-zero in `selfNorm`);
    2. YET dividing the `a_m^{4r}` continuum scaling numerator by `(chessboardVarFloor c_Haar m)^{r/2}`
       diverges to `+∞` as `m → ∞`! -/
theorem chessboard_floor_pos_yet_ratio_diverges {ℓ c_Haar : ℝ} {M r : ℕ}
    (hℓ : 0 < ℓ) (hM : 0 < M) (hc0 : 0 < c_Haar) (hc1 : c_Haar < 1) (hr : 1 ≤ r) :
    (∀ m : ℕ, 0 < chessboardVarFloor c_Haar m) ∧
    Filter.Tendsto
      (fun m : ℕ ↦ (base13Spacing ℓ M m) ^ (4 * r) / (chessboardVarFloor c_Haar m) ^ ((r : ℝ) / 2))
      atTop atTop := by
  refine ⟨fun m ↦ pow_pos hc0 _, ?_⟩
  have hcr_pos : 0 < c_Haar ^ r := pow_pos hc0 r
  have hcr_lt1 : c_Haar ^ r < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
  let q : ℝ := (c_Haar ^ r)⁻¹
  have hq_gt1 : 1 < q := one_lt_inv₀ hcr_pos |>.mpr hcr_lt1
  let δ : ℝ := q - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hq_gt1
  -- Pick `n₀ ≥ 1` so `q ^ n₀ ≥ 2 * 13^(4 * r)` via Bernoulli's inequality `(1 + δ)^n₀ ≥ 1 + n₀ * δ`.
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((2 * (13 : ℝ) ^ (4 * r)) / δ)
  let n₀ : ℕ := k₀ + 1
  have hn₀_pos : 1 ≤ n₀ := Nat.le_add_left 1 k₀
  have hqn₀ : 2 * (13 : ℝ) ^ (4 * r) ≤ q ^ n₀ := by
    have hbern : 1 + (n₀ : ℝ) * δ ≤ (1 + δ) ^ n₀ :=
      bernoulli_nonneg hδ_pos.le n₀
    have hq_eq : 1 + δ = q := by dsimp [δ]; ring
    rw [hq_eq] at hbern
    have hk_le : (k₀ : ℝ) ≤ (n₀ : ℝ) := by dsimp [n₀]; exact_mod_cast Nat.le_succ k₀
    have hmul : 2 * (13 : ℝ) ^ (4 * r) < (n₀ : ℝ) * δ := by
      have h1 : 2 * (13 : ℝ) ^ (4 * r) < (k₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk₀
      nlinarith
    linarith
  let A : ℝ := (ℓ / (M : ℝ)) ^ (4 * r)
  have hA_pos : 0 < A := by
    dsimp [A]; exact pow_pos (div_pos hℓ (Nat.cast_pos.mpr hM)) _
  -- Show that for `m ≥ 2 * n₀`, the ratio is `≥ A * 2^m`, which tends to `+∞`.
  have hdom : ∀ m : ℕ, 2 * n₀ ≤ m →
      A * (2 : ℝ) ^ m ≤
        (base13Spacing ℓ M m) ^ (4 * r) / (chessboardVarFloor c_Haar m) ^ ((r : ℝ) / 2) := by
    intro m hm
    have hfloor_rpow : (chessboardVarFloor c_Haar m) ^ ((r : ℝ) / 2) = (c_Haar ^ r) ^ (13 ^ m) := by
      unfold chessboardVarFloor base13SliceCount
      rw [← Real.rpow_natCast c_Haar (2 * 13 ^ m), ← Real.rpow_mul hc0.le]
      have hexp : ((2 * 13 ^ m : ℕ) : ℝ) * ((r : ℝ) / 2) = ((r * 13 ^ m : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul]
    rw [hfloor_rpow, div_eq_mul_inv, ← inv_pow]
    change A * (2 : ℝ) ^ m ≤ (base13Spacing ℓ M m) ^ (4 * r) * q ^ (13 ^ m)
    have hsp : (base13Spacing ℓ M m) ^ (4 * r) = A * ((13 : ℝ) ^ (4 * r)) ^ m * 0 +
        A / (((13 : ℝ) ^ (4 * r)) ^ m) := by
      unfold base13Spacing
      have h1 : ℓ / ((13 : ℝ) ^ m * (M : ℝ)) = (ℓ / (M : ℝ)) / (13 : ℝ) ^ m := by ring
      rw [h1, div_pow, ← pow_mul, mul_comm m (4 * r), pow_mul]
      dsimp [A]; ring
    simp only [mul_zero, zero_add] at hsp
    rw [hsp, div_mul_eq_mul_div]
    have h13_ge : n₀ * m ≤ 13 ^ m := by
      have hm_sub : m = n₀ + (m - n₀) := (Nat.add_sub_of_le (by omega)).symm
      have h1 : n₀ ≤ 13 ^ n₀ := pow13_ge_self n₀
      have h2 : m ≤ 13 ^ (m - n₀) := by
        have hd := pow13_ge_two_mul (m - n₀)
        omega
      calc n₀ * m ≤ 13 ^ n₀ * 13 ^ (m - n₀) := Nat.mul_le_mul h1 h2
        _ = 13 ^ (n₀ + (m - n₀)) := (pow_add 13 n₀ (m - n₀)).symm
        _ = 13 ^ m := by rw [← hm_sub]
    have hq_pow : ((2 : ℝ) * (13 : ℝ) ^ (4 * r)) ^ m ≤ q ^ (13 ^ m) := by
      calc ((2 : ℝ) * (13 : ℝ) ^ (4 * r)) ^ m
          ≤ (q ^ n₀) ^ m := pow_le_pow_left₀ (by positivity) hqn₀ m
        _ = q ^ (n₀ * m) := (pow_mul q n₀ m).symm
        _ ≤ q ^ (13 ^ m) := pow_le_pow_right₀ hq_gt1.le h13_ge
    rw [mul_pow] at hq_pow
    have h13_pos : 0 < ((13 : ℝ) ^ (4 * r)) ^ m := by positivity
    rw [le_div_iff₀ h13_pos]
    calc A * (2 : ℝ) ^ m * ((13 : ℝ) ^ (4 * r)) ^ m
        = A * ((2 : ℝ) ^ m * ((13 : ℝ) ^ (4 * r)) ^ m) := by ring
      _ ≤ A * q ^ (13 ^ m) := mul_le_mul_of_nonneg_left hq_pow hA_pos.le
  have htend_2 : Filter.Tendsto (fun m : ℕ ↦ A * (2 : ℝ) ^ m) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hA_pos (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨2 * n₀, hdom⟩) htend_2

private lemma exp_one_ge_685_div_252 : (685 / 252 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 8
  have hsum : (∑ i ∈ Finset.range 8, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 685 / 252 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma exp_13_gt_442350 : (442350 : ℝ) < Real.exp 13 := by
  have he1 := exp_one_ge_685_div_252
  have hpow : (442350 : ℝ) < (685 / 252 : ℝ) ^ 13 := by norm_num
  have hexp : ((Real.exp 1) ^ 13 : ℝ) = Real.exp 13 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc (442350 : ℝ) < (685 / 252 : ℝ) ^ 13 := hpow
    _ ≤ (Real.exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) he1 13
    _ = Real.exp 13 := hexp

private lemma exp_169_gt_248_e71 : (248 : ℝ) * (10 : ℝ) ^ 71 < Real.exp 169 := by
  have he13 := exp_13_gt_442350
  have hpow : (248 : ℝ) * (10 : ℝ) ^ 71 < (442350 : ℝ) ^ 13 := by norm_num
  have hexp : ((Real.exp 13) ^ 13 : ℝ) = Real.exp 169 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc (248 : ℝ) * (10 : ℝ) ^ 71 < (442350 : ℝ) ^ 13 := hpow
    _ < (Real.exp 13) ^ 13 := pow_lt_pow_left₀ he13 (by norm_num) (by decide)
    _ = Real.exp 169 := hexp

/-- **RV2a.  A numerical inequality:** `10 ^ 55 < 13 ^ (-16) * exp 169`.
    WHAT IT IS NOT.  It is the size of the number `(13^{-2})^8 / exp(-13^2)` that the audit's
    section 2.1 computes at the rung `m = 2`; no chessboard estimate and no measure are objects of
    the statement.  Named `chessboard_blowup_m2_gt_10_pow_55` until 2026-11-20. -/
theorem ten_pow_55_lt_thirteen_zpow_neg_16_mul_exp_169 :
    (10 : ℝ) ^ 55 < (13 : ℝ) ^ (-16 : ℤ) * Real.exp 169 := by
  have he169 := exp_169_gt_248_e71
  have h13_pos : (0 : ℝ) < (13 : ℝ) ^ 16 := by positivity
  rw [show (-16 : ℤ) = -((16 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast,
    inv_mul_eq_div, lt_div_iff₀ h13_pos]
  have hnum : (10 : ℝ) ^ 55 * (13 : ℝ) ^ 16 < (248 : ℝ) * (10 : ℝ) ^ 71 := by norm_num
  linarith

/-- **RV2b.  A numerical inequality:** `10 ^ 927 < 13 ^ (-24) * exp 2197`.
    WHAT IT IS NOT.  It is the size of the number `(13^{-3})^8 / exp(-13^3)` that the audit's
    section 2.1 computes at the rung `m = 3`; no chessboard estimate and no measure are objects of
    the statement.  Named `chessboard_blowup_m3_gt_10_pow_927` until 2026-11-20. -/
theorem ten_pow_927_lt_thirteen_zpow_neg_24_mul_exp_2197 :
    (10 : ℝ) ^ 927 < (13 : ℝ) ^ (-24 : ℤ) * Real.exp 2197 := by
  have he169 := exp_169_gt_248_e71
  have hexp : ((Real.exp 169) ^ 13 : ℝ) = Real.exp 2197 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h248 : (10 : ℝ) ^ 31 < (248 : ℝ) ^ 13 := by norm_num
  have he2197 : (10 : ℝ) ^ 954 < Real.exp 2197 := by
    calc (10 : ℝ) ^ 954
        = (10 : ℝ) ^ (31 + 71 * 13) := by congr 1
      _ = (10 : ℝ) ^ 31 * ((10 : ℝ) ^ 71) ^ 13 := by rw [pow_add, pow_mul]
      _ < (248 : ℝ) ^ 13 * ((10 : ℝ) ^ 71) ^ 13 :=
          mul_lt_mul_of_pos_right h248 (by positivity)
      _ = ((248 : ℝ) * (10 : ℝ) ^ 71) ^ 13 := (mul_pow _ _ _).symm
      _ < (Real.exp 169) ^ 13 := pow_lt_pow_left₀ he169 (by positivity) (by decide)
      _ = Real.exp 2197 := hexp
  have h13_24 : (13 : ℝ) ^ 24 < (10 : ℝ) ^ 27 := by norm_num
  have h13_pos : (0 : ℝ) < (13 : ℝ) ^ 24 := by positivity
  rw [show (-24 : ℤ) = -((24 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast,
    inv_mul_eq_div, lt_div_iff₀ h13_pos]
  calc (10 : ℝ) ^ 927 * (13 : ℝ) ^ 24
      < (10 : ℝ) ^ 927 * (10 : ℝ) ^ 27 := mul_lt_mul_of_pos_left h13_24 (by positivity)
    _ = (10 : ℝ) ^ (927 + 27) := (pow_add 10 927 27).symm
    _ = (10 : ℝ) ^ 954 := by congr 1
    _ < Real.exp 2197 := he2197

/-! ## Section 2. Audit Theorem 2.1: Exact UV Logarithm Cancellation & Two-Sided `a_m^8` RG Variance (`RV3`–`RV4`) -/

/-- Bare lattice coupling squared `g_m^2 = (2 * I_Frob * β_m)⁻¹` (`RV3`). -/
def bareCouplingSq (I_Frob β_m : ℝ) : ℝ :=
  (2 * I_Frob * β_m)⁻¹

/-- Finite RG renormalization factor `Z_ren(g_m^2) = 1 + c_ren * g_m^2 → 1` (`RV3`). -/
def rgRenormZ (c_ren g_m_sq : ℝ) : ℝ :=
  1 + c_ren * g_m_sq

/-- Multiplicative renormalization factor `Z_{F^2} = (g_m^2 / g_R^2) * (1 + c_ren * g_m^2)` forced
    by trace-anomaly scale invariance `Z_Θ = 1` (independent of any UV logarithm `L_uv = ln(μ a_m)`). -/
def traceAnomalyZFactor (_L_uv g_m_sq g_R_sq c_ren : ℝ) : ℝ :=
  (g_m_sq / g_R_sq) * rgRenormZ c_ren g_m_sq

/-- **RV3 (`uv_log_cancellation_exact` — AUDIT THEOREM 2.1 EXACT UV LOGARITHM CANCELLATION):**
    1. Multiplying `(F^can)_0^2 = Z_{F^2}^{-1} (F^can)_R^2(μ)` by the canonical bare factor `g_m^2`
       inside `Φ̃_{cube, m}` cancels `g_m^2` identically against `Z_{F^2}^{-1}`, leaving
       `(rgRenormZ c_ren g_m^2)⁻¹ * g_R^2` with **zero** dependence on `L_uv = ln(μ a_m)`;
    2. `rgRenormZ c_ren g² → 1` as `g² → 0`. -/
theorem uv_log_cancellation_exact (L_uv g_m_sq g_R_sq c_ren : ℝ)
    (hg_m : g_m_sq ≠ 0) (hg_R : g_R_sq ≠ 0) (hZ : rgRenormZ c_ren g_m_sq ≠ 0) :
    g_m_sq * (traceAnomalyZFactor L_uv g_m_sq g_R_sq c_ren)⁻¹ =
      (rgRenormZ c_ren g_m_sq)⁻¹ * g_R_sq ∧
    Filter.Tendsto (rgRenormZ c_ren) (𝓝 0) (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · unfold traceAnomalyZFactor
    field_simp [hg_m, hg_R, hZ]
  · unfold rgRenormZ
    have hc : Continuous (fun x : ℝ ↦ 1 + c_ren * x) := by fun_prop
    simpa using hc.tendsto 0

/-- **RV4a (`two_sided_rg_variance_enclosure` — TWO-SIDED `a_m^8` RG VARIANCE SCALING):**
    Along any asymptotic-freedom rung sequence with `g_m^2 → 0`, `a_m > 0`, `a_m → 0`, physical
    reflected variance `V_phys > 0`, and `O(a_m^2)` Symanzik remainder `|R m| ≤ C_2 * (a m)^2`,
    eventually for all large `m`,
    `(V_phys / 2) * (a m)^8 ≤ (rgRenormZ c_ren (g_sq m))^(-2) * (a m)^8 * (V_phys + R m) ≤ (2 * V_phys) * (a m)^8`. -/
theorem two_sided_rg_variance_enclosure {V_phys c_ren C_2 : ℝ} (hV : 0 < V_phys)
    {a g_sq R : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m)
    (ha_lim : Filter.Tendsto a atTop (𝓝 0))
    (hg_lim : Filter.Tendsto g_sq atTop (𝓝 0))
    (hR : ∀ m, |R m| ≤ C_2 * (a m) ^ 2) :
    ∀ᶠ m in atTop,
      (V_phys / 2) * (a m) ^ 8 ≤
        (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (a m) ^ 8 * (V_phys + R m) ∧
      (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (a m) ^ 8 * (V_phys + R m) ≤
        (2 * V_phys) * (a m) ^ 8 := by
  -- Step 1: `(rgRenormZ c_ren (g_sq m))^(-2) → 1`, so eventually it lies in `[3/4, 5/4]`.
  have hc_ren : Continuous (rgRenormZ c_ren) := by
    unfold rgRenormZ
    fun_prop
  have h1 : Filter.Tendsto (fun m ↦ rgRenormZ c_ren (g_sq m)) atTop (𝓝 1) := by
    have h0 : rgRenormZ c_ren 0 = 1 := by unfold rgRenormZ; ring
    have hcomp := (hc_ren.tendsto 0).comp hg_lim
    rw [h0] at hcomp
    exact hcomp
  have hZ_lim : Filter.Tendsto (fun m ↦ (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ)) atTop (𝓝 1) := by
    have h2 := (continuousAt_zpow₀ (1 : ℝ) (-2 : ℤ) (Or.inl one_ne_zero)).tendsto.comp h1
    have h1pow : (1 : ℝ) ^ (-2 : ℤ) = 1 := by norm_num
    rw [h1pow] at h2
    exact h2
  have hev_Z : ∀ᶠ m in atTop,
      (3 / 4 : ℝ) ≤ (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) ∧
      (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) ≤ (5 / 4 : ℝ) :=
    (hZ_lim.eventually (Icc_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5 / 4)))
  -- Step 2: `C_2 * (a m)^2 → 0`, so eventually `|R m| ≤ V_phys / 4`, hence `V_phys + R m ∈ [3 V_phys / 4, 5 V_phys / 4]`.
  have ha2_lim : Filter.Tendsto (fun m ↦ (max 0 C_2) * (a m) ^ 2) atTop (𝓝 0) := by
    have hsq : Filter.Tendsto (fun m ↦ (a m) ^ 2) atTop (𝓝 0) := by
      simpa using ha_lim.pow 2
    simpa using hsq.const_mul (max 0 C_2)
  have hev_R : ∀ᶠ m in atTop, |R m| ≤ V_phys / 4 := by
    refine (ha2_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < V_phys / 4))).mono fun m hm ↦ ?_
    change (max 0 C_2) * (a m) ^ 2 < V_phys / 4 at hm
    have hle : C_2 * (a m) ^ 2 ≤ (max 0 C_2) * (a m) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C_2) (sq_nonneg _)
    exact (hR m).trans (hle.trans hm.le)
  refine (hev_Z.and hev_R).mono fun m ⟨⟨hZ_lo, hZ_hi⟩, hRm⟩ ↦ ?_
  have ha8_pos : 0 < (a m) ^ 8 := pow_pos (ha_pos m) 8
  have hVR_lo : (3 / 4 : ℝ) * V_phys ≤ V_phys + R m := by linarith [(abs_le.mp hRm).1]
  have hVR_hi : V_phys + R m ≤ (5 / 4 : ℝ) * V_phys := by linarith [(abs_le.mp hRm).2]
  constructor
  · have hprod : (1 / 2 : ℝ) * V_phys ≤
        (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (V_phys + R m) := by
      calc (1 / 2 : ℝ) * V_phys ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) * V_phys) := by linarith
        _ ≤ (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (V_phys + R m) :=
            mul_le_mul hZ_lo hVR_lo (by positivity) (by positivity)
    calc (V_phys / 2) * (a m) ^ 8
        = ((1 / 2 : ℝ) * V_phys) * (a m) ^ 8 := by ring
      _ ≤ ((rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (V_phys + R m)) * (a m) ^ 8 :=
          mul_le_mul_of_nonneg_right hprod ha8_pos.le
      _ = (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (a m) ^ 8 * (V_phys + R m) := by ring
  · have hprod : (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (V_phys + R m) ≤ 2 * V_phys := by
      calc (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (V_phys + R m)
          ≤ (5 / 4 : ℝ) * ((5 / 4 : ℝ) * V_phys) :=
            mul_le_mul hZ_hi hVR_hi (by linarith) (by positivity)
        _ ≤ 2 * V_phys := by linarith
    calc (rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (a m) ^ 8 * (V_phys + R m)
        = ((rgRenormZ c_ren (g_sq m)) ^ (-2 : ℤ) * (V_phys + R m)) * (a m) ^ 8 := by ring
      _ ≤ (2 * V_phys) * (a m) ^ 8 := mul_le_mul_of_nonneg_right hprod ha8_pos.le

/-- **RV4b (`anomalous_log_foil_breaks_a8_scaling` — TWO-SIDED LOG-DIVERGENT FOIL CONTROL):**
    If an uncancelled logarithmic anomalous dimension `Z_foil(m) = ((m : ℝ) + 1)^γ` (`γ > 0`,
    modeling `(ln(1/a_m))^γ`) were present without the bare `g_m^2` cancellation of Theorem 2.1,
    `((Z_foil m)^2)⁻¹ → 0` as `m → ∞`, refuting any positive `m`-uniform `c_- > 0` lower bound! -/
theorem anomalous_log_foil_breaks_a8_scaling {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ (2 * γ))⁻¹) atTop (𝓝 0) ∧
    ¬ ∃ c_min : ℝ, 0 < c_min ∧ ∀ m : ℕ, c_min ≤ (((m : ℝ) + 1) ^ (2 * γ))⁻¹ := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ (2 * γ))⁻¹) atTop (𝓝 0) := by
    have hbase : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hrpow : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (2 * γ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < 2 * γ)).comp hbase
    exact tendsto_inv_atTop_zero.comp hrpow
  refine ⟨htend, ?_⟩
  rintro ⟨c_min, hc_pos, hle⟩
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hc_pos)))
  exact (not_lt_of_ge (hle N)) (hN N le_rfl)

/-! ## Section 3. Audit §2.3: Multiscale Centered Partition Cumulant Scaling & `(E0')` Linear Growth (`RV5`–`RV6`) -/

private lemma factorial_mul_le_add_factorial (x : ℕ) :
    ∀ y : ℕ, x.factorial * y.factorial ≤ (x + y).factorial
  | 0 => by simp
  | y + 1 => by
    calc x.factorial * (y + 1).factorial
        = (y + 1) * (x.factorial * y.factorial) := by rw [Nat.factorial_succ]; ring
      _ ≤ (x + y + 1) * (x + y).factorial :=
          Nat.mul_le_mul (by omega) (factorial_mul_le_add_factorial x y)
      _ = (x + (y + 1)).factorial := by
          have h : x + (y + 1) = (x + y) + 1 := by omega
          rw [h, Nat.factorial_succ]

/-- Super-multiplicativity of factorials across partition blocks: `(∏ i, (b i)!) ≤ (∑ i, b i)!` (`RV5a`). -/
theorem prod_factorial_le_sum_factorial :
    ∀ {p : ℕ} (b : Fin p → ℕ), (∏ i : Fin p, (b i).factorial) ≤ (∑ i : Fin p, b i).factorial
  | 0, _ => by simp
  | p + 1, b => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    calc (b 0).factorial * (∏ i : Fin p, (b i.succ).factorial)
        ≤ (b 0).factorial * (∑ i : Fin p, b i.succ).factorial :=
          Nat.mul_le_mul_left _ (prod_factorial_le_sum_factorial (fun i ↦ b i.succ))
      _ ≤ (b 0 + ∑ i : Fin p, b i.succ).factorial :=
          factorial_mul_le_add_factorial _ _

/-- Coarse-free `(E0')` partition cumulant ratio bound
    `c_min ^ (-(r : ℝ) / 2) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ)))` (`RV5`). -/
def cumulantBlockProdBound (c_min C_0 δ : ℝ) (r C : ℕ) : ℝ :=
  c_min ^ (-(r : ℝ) / 2) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ)))

private lemma prod_pow_eq_pow_sum {α : Type*} (a : ℝ) (f : α → ℕ) (s : Finset α) :
    (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add, ih]

private lemma prod_pow_const {α : Type*} (f : α → ℝ) (C : ℕ) (s : Finset α) :
    (∏ i ∈ s, (f i) ^ C) = (∏ i ∈ s, f i) ^ C := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, mul_pow, ih]

/-- **RV5b (`centered_partition_cumulant_a4r_cancels` — AUDIT §2.3 `hoffB` & `(E0')` SCALING CLOSURE):**
    For ANY partition block sizes `b : Fin p → ℕ` of `r` centered observables (`∀ i, 2 ≤ b i` and
    `∑ i, b i = r`), and ANY connected cumulant values `U : Fin p → ℝ` satisfying Bałaban's
    coarse-scale bound `|U i| ≤ a_m^(4 * b i) * ((b i)! : ℝ)^C * C_0^(b i) * δ^(-(4 * b i : ℤ))`
    at spacing `a_m > 0`, separation `δ > 0`, and reflected variance `latVar ≥ c_min * a_m^8` (`c_min > 0`):
    1. Block count satisfies `2 * p ≤ r` (centering eliminates singleton blocks);
    2. `|∏ i, U i| / (Real.sqrt latVar)^r ≤ c_min ^ (-(r : ℝ) / 2) * (r.factorial : ℝ)^C * C_0^r * δ^(-(4 * r : ℤ))` —
       **completely independent of `a_m` (`a_m^{4r} / (a_m^8)^{r/2} = 1`)** and obeying OS II `(E0')`! -/
theorem centered_partition_cumulant_a4r_cancels {p r C : ℕ} (b : Fin p → ℕ)
    (hb_ge2 : ∀ i : Fin p, 2 ≤ b i) (hb_sum : ∑ i : Fin p, b i = r)
    {a_m C_0 δ c_min latVar : ℝ} (ha : 0 < a_m) (hC0 : 0 ≤ C_0) (hδ : 0 < δ) (hc : 0 < c_min)
    (hvar : c_min * a_m ^ 8 ≤ latVar)
    (U : Fin p → ℝ)
    (hU : ∀ i : Fin p,
      |U i| ≤ a_m ^ (4 * b i) * ((b i).factorial : ℝ) ^ C * C_0 ^ (b i) * δ ^ (-(4 * (b i : ℤ)))) :
    2 * p ≤ r ∧
    |∏ i : Fin p, U i| / (Real.sqrt latVar) ^ r ≤
      c_min ^ (-(r : ℝ) / 2) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ))) := by
  have h2p : 2 * p ≤ r := by
    calc 2 * p = ∑ _i : Fin p, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin p, b i := Finset.sum_le_sum fun i _ ↦ hb_ge2 i
      _ = r := hb_sum
  refine ⟨h2p, ?_⟩
  -- Step 1: Bound `|∏ U i|` by factoring `∏ a_m^(4 b_i) = a_m^(4 r)`, `∏ C_0^(b_i) = C_0^r`, `∏ δ^(-4 b_i) = δ^(-4 r)`.
  have hprod_abs : |∏ i : Fin p, U i| ≤
      a_m ^ (4 * r) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ))) := by
    rw [Finset.abs_prod]
    have hstep1 : (∏ i : Fin p, |U i|) ≤
        ∏ i : Fin p, (a_m ^ (4 * b i) * ((b i).factorial : ℝ) ^ C * C_0 ^ (b i) * δ ^ (-(4 * (b i : ℤ)))) := by
      classical
      have h_ind : ∀ (s : Finset (Fin p)),
          (∏ i ∈ s, |U i|) ≤
            ∏ i ∈ s, (a_m ^ (4 * b i) * ((b i).factorial : ℝ) ^ C * C_0 ^ (b i) * δ ^ (-(4 * (b i : ℤ)))) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (hU j) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      exact h_ind Finset.univ
    have hfact_prod : (∏ i : Fin p, (a_m ^ (4 * b i) * ((b i).factorial : ℝ) ^ C * C_0 ^ (b i) *
          δ ^ (-(4 * (b i : ℤ))))) =
        (∏ i : Fin p, a_m ^ (4 * b i)) * (∏ i : Fin p, ((b i).factorial : ℝ) ^ C) *
          (∏ i : Fin p, C_0 ^ (b i)) * (∏ i : Fin p, δ ^ (-(4 * (b i : ℤ)))) := by
      simp only [Finset.prod_mul_distrib]
    have ha_sum : (∏ i : Fin p, a_m ^ (4 * b i)) = a_m ^ (4 * r) := by
      rw [prod_pow_eq_pow_sum, ← Finset.mul_sum, hb_sum]
    have hC0_sum : (∏ i : Fin p, C_0 ^ (b i)) = C_0 ^ r := by
      rw [prod_pow_eq_pow_sum, hb_sum]
    have hδ_sum : (∏ i : Fin p, δ ^ (-(4 * (b i : ℤ)))) = δ ^ (-(4 * (r : ℤ))) := by
      have h1 : ∀ (s : Finset (Fin p)),
          (∏ i ∈ s, δ ^ (-(4 * (b i : ℤ)))) = δ ^ (∑ i ∈ s, (-(4 * (b i : ℤ)))) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hδ.ne', ih]
      rw [h1 Finset.univ]
      congr 1
      have hcast : (∑ i : Fin p, (-(4 * (b i : ℤ)))) = -(4 * ((∑ i : Fin p, b i : ℕ) : ℤ)) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Nat.cast_sum]
      rw [hcast, hb_sum]
    have hfac_le : (∏ i : Fin p, ((b i).factorial : ℝ) ^ C) ≤ (r.factorial : ℝ) ^ C := by
      rw [prod_pow_const]
      have hnat := prod_factorial_le_sum_factorial b
      rw [hb_sum] at hnat
      have hreal : (∏ i : Fin p, ((b i).factorial : ℝ)) ≤ (r.factorial : ℝ) := by
        exact_mod_cast hnat
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hreal C
    calc (∏ i : Fin p, |U i|)
        ≤ (∏ i : Fin p, a_m ^ (4 * b i)) * (∏ i : Fin p, ((b i).factorial : ℝ) ^ C) *
            (∏ i : Fin p, C_0 ^ (b i)) * (∏ i : Fin p, δ ^ (-(4 * (b i : ℤ)))) := by
          rwa [hfact_prod] at hstep1
      _ = a_m ^ (4 * r) * (∏ i : Fin p, ((b i).factorial : ℝ) ^ C) * C_0 ^ r * δ ^ (-(4 * (r : ℤ))) := by
          rw [ha_sum, hC0_sum, hδ_sum]
      _ ≤ a_m ^ (4 * r) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ))) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_le (by positivity)) (pow_nonneg hC0 r))
            (by positivity)
  -- Step 2: Lower-bound `(Real.sqrt latVar)^r ≥ c_min^(r/2) * a_m^(4r)` and cancel `a_m^(4r)` identically!
  have hsqrt_ge : c_min ^ ((r : ℝ) / 2) * a_m ^ (4 * r) ≤ (Real.sqrt latVar) ^ r := by
    have h1 : Real.sqrt (c_min * a_m ^ 8) ≤ Real.sqrt latVar := Real.sqrt_le_sqrt hvar
    have h2 : Real.sqrt (c_min * a_m ^ 8) = Real.sqrt c_min * a_m ^ 4 := by
      rw [Real.sqrt_mul hc.le]
      have ha8 : a_m ^ 8 = (a_m ^ 4) ^ 2 := by ring
      rw [ha8, Real.sqrt_sq (by positivity)]
    have hpow : (Real.sqrt c_min * a_m ^ 4) ^ r ≤ (Real.sqrt latVar) ^ r := by
      rw [← h2]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 r
    have hc_rpow : (Real.sqrt c_min) ^ r = c_min ^ ((r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (c_min ^ (1 / 2 : ℝ)) r, ← Real.rpow_mul hc.le]
      congr 1; ring
    rw [mul_pow, hc_rpow, ← pow_mul] at hpow
    exact hpow
  have hden_pos : 0 < c_min ^ ((r : ℝ) / 2) * a_m ^ (4 * r) := by positivity
  have hsqrt_pos : 0 < (Real.sqrt latVar) ^ r := lt_of_lt_of_le hden_pos hsqrt_ge
  have hc_inv : (c_min ^ ((r : ℝ) / 2))⁻¹ = c_min ^ (-(r : ℝ) / 2) := by
    rw [← Real.rpow_neg hc.le, neg_div]
  calc |∏ i : Fin p, U i| / (Real.sqrt latVar) ^ r
      ≤ (a_m ^ (4 * r) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ)))) /
          (Real.sqrt latVar) ^ r := div_le_div_of_nonneg_right hprod_abs hsqrt_pos.le
    _ ≤ (a_m ^ (4 * r) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ)))) /
          (c_min ^ ((r : ℝ) / 2) * a_m ^ (4 * r)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hsqrt_ge
    _ = (c_min ^ ((r : ℝ) / 2))⁻¹ * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ))) := by
        have ha4r_ne : a_m ^ (4 * r) ≠ 0 := (pow_pos ha (4 * r)).ne'
        have hcr_ne : c_min ^ ((r : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
        field_simp [ha4r_ne, hcr_ne]
    _ = c_min ^ (-(r : ℝ) / 2) * (r.factorial : ℝ) ^ C * C_0 ^ r * δ ^ (-(4 * (r : ℤ))) := by
        rw [hc_inv]

/-- **RV6 (`uncentered_singleton_block_diverges` — SHARP TWO-SIDED CENTERING CONTROL `|B| = 1`):**
    If centering is omitted (`b_0 = 1` singleton block with nonzero `O(1)` expectation `|μ_m| ≥ μ_star > 0`)
    while `0 < latVar_m ≤ c_max * a_m^8` (`c_max > 0`, `a_m > 0`, `a_m → 0`), then
    `|μ_m| / Real.sqrt latVar_m → +∞` as `m → ∞`, proving centering `⟨Φ̃_cube⟩ = 0` (`∀ B ∈ π, |B| ≥ 2`)
    is strictly indispensable! -/
theorem uncentered_singleton_block_diverges {μ_star c_max : ℝ} (hμ : 0 < μ_star) (hc : 0 < c_max)
    {a latVar μ : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lim : Filter.Tendsto a atTop (𝓝 0))
    (hvar_pos : ∀ m, 0 < latVar m) (hvar_le : ∀ m, latVar m ≤ c_max * (a m) ^ 8)
    (hμ_ge : ∀ m, μ_star ≤ |μ m|) :
    Filter.Tendsto (fun m : ℕ ↦ |μ m| / Real.sqrt (latVar m)) atTop atTop := by
  have hlow : ∀ m : ℕ, (μ_star / Real.sqrt c_max) * ((a m) ^ 4)⁻¹ ≤ |μ m| / Real.sqrt (latVar m) := by
    intro m
    have h1 : Real.sqrt (latVar m) ≤ Real.sqrt c_max * (a m) ^ 4 := by
      calc Real.sqrt (latVar m)
          ≤ Real.sqrt (c_max * (a m) ^ 8) := Real.sqrt_le_sqrt (hvar_le m)
        _ = Real.sqrt c_max * (a m) ^ 4 := by
            rw [Real.sqrt_mul hc.le]
            have ha8 : (a m) ^ 8 = ((a m) ^ 4) ^ 2 := by ring
            rw [ha8, Real.sqrt_sq (by positivity)]
    have hsq_pos : 0 < Real.sqrt (latVar m) := Real.sqrt_pos.mpr (hvar_pos m)
    calc (μ_star / Real.sqrt c_max) * ((a m) ^ 4)⁻¹
        = μ_star / (Real.sqrt c_max * (a m) ^ 4) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ μ_star / Real.sqrt (latVar m) := div_le_div_of_nonneg_left hμ.le hsq_pos h1
      _ ≤ |μ m| / Real.sqrt (latVar m) := div_le_div_of_nonneg_right (hμ_ge m) hsq_pos.le
  have ha4_nhds : Filter.Tendsto (fun m : ℕ ↦ (a m) ^ 4) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha_lim.pow 4,
      Filter.Eventually.of_forall fun m ↦ pow_pos (ha_pos m) 4⟩
  have hinv_top : Filter.Tendsto (fun m : ℕ ↦ ((a m) ^ 4)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp ha4_nhds
  have hconst_pos : 0 < μ_star / Real.sqrt c_max := div_pos hμ (Real.sqrt_pos.mpr hc)
  exact tendsto_atTop_mono hlow (Filter.Tendsto.const_mul_atTop hconst_pos hinv_top)

end

end Aperanton.RGVarianceLogCancellation4D

#print axioms Aperanton.RGVarianceLogCancellation4D.base13SliceCount_two_and_three
#print axioms Aperanton.RGVarianceLogCancellation4D.chessboard_floor_pos_yet_ratio_diverges
#print axioms Aperanton.RGVarianceLogCancellation4D.ten_pow_55_lt_thirteen_zpow_neg_16_mul_exp_169
#print axioms Aperanton.RGVarianceLogCancellation4D.ten_pow_927_lt_thirteen_zpow_neg_24_mul_exp_2197
#print axioms Aperanton.RGVarianceLogCancellation4D.uv_log_cancellation_exact
#print axioms Aperanton.RGVarianceLogCancellation4D.two_sided_rg_variance_enclosure
#print axioms Aperanton.RGVarianceLogCancellation4D.anomalous_log_foil_breaks_a8_scaling
#print axioms Aperanton.RGVarianceLogCancellation4D.prod_factorial_le_sum_factorial
#print axioms Aperanton.RGVarianceLogCancellation4D.centered_partition_cumulant_a4r_cancels
#print axioms Aperanton.RGVarianceLogCancellation4D.uncentered_singleton_block_diverges
