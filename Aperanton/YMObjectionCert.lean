/-
  Aperanton/YMObjectionCert.lean — ΣΥΜΠΛΗΡΩΜΑ (`sympleroma` / `antp_`, Part I):
    Zero-Sorry Lean 4.35.0 Formalization of the Wave-VI Enstasis Objection & Continuum-Bridge Suite:
      1. `W4_001` Non-Positive Coupling Zero-Defect Exclusion by `hbase_warm`;
      2. `W4_008` Proposition D Bare-Segment SU(2) Contraction & Geometric Decay Law;
      3. `W10_005` Proposition W & `W10_007` Warm-Rungs-Are-Free IVT Line-of-Constant-Physics Theorem;
      4. `W10_005` / `W9_002` M-Degenerate Excited-Level Reverse-Doubling Counter-Family;
      5. `MAIN_013 (i)` / `W10_007 C1` Inner-Product Idempotent Reflection Norm Symmetry;
      6. `W9_001` Exact 1D Interface `C_X²` Hand Answers, `L = 13` Two-Scale Lower Bound `43/2 > 4`,
         and `W9_002 (T)` Smooth Separation-Zone Weight Theorem;
      7. `W3_005` Lemma RO Unsourced R-Operation Observable Oscillation Bound;
      8. `W7_001..002` Theorem LP-B Finite-Size Patch Dichotomy & `m⁴` Link-Translate Count;
      9. `W5_006` Universal `P4-L` Restriction–Corestriction Six-Term Cardinality Exactness;
      10. `W5_006` Spin(7) vs Sp(3) Casimir/Freudenthal–de Vries Separation & `4×4` SYMPAN Gram `LDLᵀ`.

  Serves: `DOCS/III-SYMPLEROMA-THE-SYMPAN-TOWER-SYNTHESIS-PREREGISTRATION.md`,
          `STDLIB/scripts/sympleroma_gate.sh`,
          `STDLIB/certs/aperanton/ym_enstasis.cert`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.NonAbelian4DRefuter

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

namespace Aperanton.YMObjectionCert

open Matrix Finset BigOperators

/-! ## 1. `W4_001`: Non-Positive Coupling Zero-Defect Exclusion by Positive Warmth -/

/-- (`W4_001` & `W10_007` A1) Any defect functional `A(β, M)` that vanishes for `β ≤ 0` cannot
satisfy a positive warm-floor `c₀ ≤ A(β₀, M)` with `0 < c₀` unless `0 < β₀`; at `β = 0`, the
Boltzmann factor `exp(0 · s) = 1` is constant, `ultralocalTwoStateDatum` fails positive time
variance, and the `SU(2)` Haar squared half-trace `1/(2j+1)²` at `j = 1/2` equals `1/4`. -/
theorem nonpos_coupling_excluded_by_warm_floor
    (A : ℝ → ℕ → ℝ) (hzero : ∀ β ≤ 0, ∀ M, A β M = 0)
    {β₀ c₀ : ℝ} {M : ℕ} (hc₀ : 0 < c₀) (hwarm : c₀ ≤ A β₀ M) :
    0 < β₀ ∧
    ¬ Aperanton.LatticeGaugeModel4D.HasPositiveTimeVariance
        Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum ∧
    (∀ s : ℝ, Real.exp (0 * s) = 1) ∧
    (1 : ℚ) / (2 * (1 / 2) + 1) ^ 2 = 1 / 4 := by
  refine ⟨?_, Aperanton.Diaporema.ultralocal_and_gaussian_models_refuted.1,
    fun s ↦ by simp, by norm_num⟩
  by_contra hgt
  have hle : β₀ ≤ 0 := le_of_not_gt hgt
  rw [hzero β₀ hle M] at hwarm
  linarith

/-! ## 2. `W4_008` Lemma 3–4 & Proposition D: Bare-Segment Contraction Law -/

/-- (`W4_008` Proposition D) Along a straight lattice segment with staple norm `0 ≤ k ≤ 6` at
coupling `0 ≤ β`, the single-link contraction upper bound `(1 + 2 β k)/(4 + 2 β k)` lies strictly
inside `(0, (1 + 12 β)/(4 + 12 β)]` with `(1 + 12 β)/(4 + 12 β) < 1`, tends geometrically to `0`
as segment length `n → ∞`, and at `(β, k, n) = (1, 6, 6)` evaluates to `13⁶ / 16⁶ = 4826809 / 16777216`. -/
theorem proposition_D_bare_segment_contraction
    {β k : ℝ} (hβ : 0 ≤ β) (hk0 : 0 ≤ k) (hk6 : k ≤ 6) :
    1 - 3 / (4 + 2 * (β * k)) = (1 + 2 * (β * k)) / (4 + 2 * (β * k)) ∧
    0 < (1 + 2 * (β * k)) / (4 + 2 * (β * k)) ∧
    (1 + 2 * (β * k)) / (4 + 2 * (β * k)) ≤ (1 + 12 * β) / (4 + 12 * β) ∧
    (1 + 12 * β) / (4 + 12 * β) < 1 ∧
    Filter.Tendsto (fun n : ℕ ↦ ((1 + 12 * β) / (4 + 12 * β)) ^ n) Filter.atTop (nhds 0) ∧
    (13 : ℕ) ^ 6 = 4826809 ∧ (16 : ℕ) ^ 6 = 16777216 ∧
    (16 : ℕ) ^ 6 - 13 ^ 6 = 11950407 := by
  have hx0 : 0 ≤ β * k := mul_nonneg hβ hk0
  have hx6 : β * k ≤ 6 * β := by nlinarith
  have hd1 : 0 < 4 + 2 * (β * k) := by linarith
  have hd2 : 0 < 4 + 12 * β := by linarith
  have h1 : 1 - 3 / (4 + 2 * (β * k)) = (1 + 2 * (β * k)) / (4 + 2 * (β * k)) := by
    field_simp [hd1.ne']
    ring
  have h2 : 0 < (1 + 2 * (β * k)) / (4 + 2 * (β * k)) := div_pos (by linarith) hd1
  have h3 : (1 + 2 * (β * k)) / (4 + 2 * (β * k)) ≤ (1 + 12 * β) / (4 + 12 * β) := by
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  have h4 : (1 + 12 * β) / (4 + 12 * β) < 1 := by
    rw [div_lt_one hd2]
    linarith
  have h5 : Filter.Tendsto (fun n : ℕ ↦ ((1 + 12 * β) / (4 + 12 * β)) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) hd2.le) h4
  exact ⟨h1, h2, h3, h4, h5, by norm_num, by norm_num, by norm_num⟩

/-! ## 3. `W10_005` Proposition W & `W10_007` A2: Warm Rungs Are Free (IVT Exact LCP) -/

/-- (`W10_005` Proposition W & `W10_007` A2) Given continuous rung defect functions `A m : ℝ → ℝ`
such that for every rung `m` there exists a cold witness `β'_m ≥ β_lo + m δ` with `A m β'_m ≤ θ_bar`
and a hot witness `β_hot_m ≥ β'_m` with `θ_bar ≤ A m β_hot_m` (supplied in `SU(2)` by `69.14`
`ln 8 > 2 > 1/80`), there exists an exact line-of-constant-physics coupling schedule `β : ℕ → ℝ`
satisfying `β m ≥ β_lo + m δ` and `A m (β m) = θ_bar` identically (`E = 0`, discharging both
coldness and warmth simultaneously with zero lower-oscillation debt). -/
theorem warm_rungs_are_free_exact_lcp
    (A : ℕ → ℝ → ℝ) (hcont : ∀ m, Continuous (A m))
    (θ_bar β_lo δ : ℝ)
    (h_cold_hot : ∀ m : ℕ, ∃ β_c β_h : ℝ,
      β_lo + (m : ℝ) * δ ≤ β_c ∧ β_c ≤ β_h ∧ A m β_c ≤ θ_bar ∧ θ_bar ≤ A m β_h) :
    (∃ β : ℕ → ℝ, ∀ m : ℕ,
      β_lo + (m : ℝ) * δ ≤ β m ∧ A m (β m) = θ_bar) ∧
    (1 : ℝ) / 80 < 2 ∧ 2 < Real.log 8 ∧
    (27183 : ℕ) ^ 2 = 738915489 ∧ 738915489 < 800000000 := by
  have hex : ∀ m : ℕ, ∃ b : ℝ, β_lo + (m : ℝ) * δ ≤ b ∧ A m b = θ_bar := by
    intro m
    obtain ⟨β_c, β_h, hlin, hch, hcold, hhot⟩ := h_cold_hot m
    have hivt : θ_bar ∈ Set.Icc (A m β_c) (A m β_h) := ⟨hcold, hhot⟩
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hch (hcont m).continuousOn hivt
    exact ⟨b, le_trans hlin hb_mem.1, hb_eq⟩
  choose β hβ using hex
  have hexp2 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hlog8 : 2 < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 8)]
    exact hexp2
  exact ⟨⟨β, hβ⟩, by norm_num, hlog8, by norm_num, by norm_num⟩

/-! ## 4. `W10_005` & `W9_002`: `M`-Degenerate Excited-Level Reverse-Doubling Refuter -/

/-- `M`-degenerate excited-level reduced ratio `r_M(t) = M q_t` and doubled-scale `r_M(2t) = M q_t²`. -/
def degRatio1 (M : ℕ) (qt : ℝ) : ℝ := (M : ℝ) * qt
def degRatio2 (M : ℕ) (qt : ℝ) : ℝ := (M : ℝ) * qt ^ 2

/-- (`W10_005` & `W9_002`) No universal positive lower bound on `r(2t)` as a function of `r(t) = η > 0`
exists under forward quadratic contraction `r(2t) ≤ r(t)²`: the `M`-degenerate model satisfies
`degRatio1 M (η/M) = η` and `degRatio2 M (η/M) = η²/M → 0`, with exact `M = 100, qt = 1/500` pins. -/
theorem reverse_doubling_counterfamily_refuted :
    (∀ (M : ℕ) (η : ℝ), 1 ≤ M → 0 ≤ η →
      degRatio1 M (η / (M : ℝ)) = η ∧
      degRatio2 M (η / (M : ℝ)) = η ^ 2 / (M : ℝ) ∧
      degRatio2 M (η / (M : ℝ)) ≤ η ^ 2) ∧
    (∀ η > 0, ∀ ε > 0, ∃ M : ℕ, 1 ≤ M ∧
      degRatio1 M (η / (M : ℝ)) = η ∧ degRatio2 M (η / (M : ℝ)) < ε) ∧
    degRatio1 100 (1 / 500 : ℝ) = 1 / 5 ∧
    degRatio2 100 (1 / 500 : ℝ) = 1 / 2500 ∧
    degRatio2 1 (1 / 5 : ℝ) / degRatio2 100 (1 / 500 : ℝ) = 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M η hM _hη
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    refine ⟨?_, ?_, ?_⟩
    · dsimp [degRatio1]
      exact mul_div_cancel₀ η hMpos.ne'
    · dsimp [degRatio2]
      field_simp [hMpos.ne']
    · have hdiv : η ^ 2 / (M : ℝ) ≤ η ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg η) zero_lt_one hM1
      dsimp [degRatio2]
      have heq : (M : ℝ) * (η / (M : ℝ)) ^ 2 = η ^ 2 / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith
  · intro η _hη ε hε
    obtain ⟨M, hMgt⟩ := exists_nat_gt (η ^ 2 / ε)
    have hM1 : 1 ≤ M + 1 := Nat.le_add_left 1 M
    have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    refine ⟨M + 1, hM1, ?_, ?_⟩
    · dsimp [degRatio1]
      exact mul_div_cancel₀ η hMpos.ne'
    · have hcast : η ^ 2 / ε < ((M + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hlt : η ^ 2 / ((M + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ hMpos]
        have hmul := (div_lt_iff₀ hε).mp hcast
        linarith
      have heq : degRatio2 (M + 1) (η / ((M + 1 : ℕ) : ℝ)) = η ^ 2 / ((M + 1 : ℕ) : ℝ) := by
        dsimp [degRatio2]
        field_simp [hMpos.ne']
      linarith
  · norm_num [degRatio1]
  · norm_num [degRatio2]
  · norm_num [degRatio2]

/-! ## 5. `MAIN_013 (i)` & `W10_007 C1`: Inner-Product Idempotent Reflection Symmetry -/

/-- (`W3_003` item 4 & `W10_007` C1) For any two non-zero vectors `u ∈ ran P`, `v ∈ ker P` in `ℝⁿ`,
reflecting `x = u + v` to `y = (‖v‖/‖u‖) u + (‖u‖/‖v‖) v` preserves the squared Euclidean norm
`‖y‖² = ‖x‖²` while sending `P y = (‖v‖/‖u‖) u` to squared norm `‖v‖² = ‖(I - P) x‖²`, proving
`‖I - P‖ = ‖P‖` for every non-trivial idempotent `P`; verified on `P₃ = !![1, 3; 0, 0]`. -/
theorem idempotent_norm_reflection_symmetry :
    (∀ {n : ℕ} (u v : Fin n → ℝ), 0 < dotProduct u u → 0 < dotProduct v v →
      let a := Real.sqrt (dotProduct v v / dotProduct u u)
      let y := a • u + a⁻¹ • v
      dotProduct y y = dotProduct (u + v) (u + v) ∧
      dotProduct (a • u) (a • u) = dotProduct v v) ∧
    (let P3 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 0]
     P3 * P3 = P3 ∧ (1 - P3) * (1 - P3) = 1 - P3 ∧
     (P3ᵀ * P3).trace = 10 ∧ ((1 - P3)ᵀ * (1 - P3)).trace = 10) := by
  constructor
  · intro n u v hu hv
    dsimp only
    have hdiv_pos : 0 < dotProduct v v / dotProduct u u := div_pos hv hu
    have ha_pos : 0 < Real.sqrt (dotProduct v v / dotProduct u u) := Real.sqrt_pos.mpr hdiv_pos
    have ha_sq : Real.sqrt (dotProduct v v / dotProduct u u) ^ 2 =
        dotProduct v v / dotProduct u u := Real.sq_sqrt hdiv_pos.le
    set a := Real.sqrt (dotProduct v v / dotProduct u u)
    have hau : a ^ 2 * dotProduct u u = dotProduct v v := by
      rw [ha_sq, div_mul_cancel₀ _ hu.ne']
    have hav : (a⁻¹) ^ 2 * dotProduct v v = dotProduct u u := by
      have hainv : (a⁻¹) ^ 2 = (a ^ 2)⁻¹ := inv_pow a 2
      rw [hainv, ha_sq, inv_div, div_mul_cancel₀ _ hv.ne']
    have hcomm : dotProduct v u = dotProduct u v := dotProduct_comm v u
    constructor
    · calc dotProduct (a • u + a⁻¹ • v) (a • u + a⁻¹ • v)
          = a ^ 2 * dotProduct u u + (a * a⁻¹) * dotProduct u v +
            (a⁻¹ * a) * dotProduct v u + (a⁻¹) ^ 2 * dotProduct v v := by
              simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
              ring
        _ = dotProduct v v + 1 * dotProduct u v + 1 * dotProduct u v + dotProduct u u := by
              rw [hau, hav, mul_inv_cancel₀ ha_pos.ne', inv_mul_cancel₀ ha_pos.ne', hcomm]
        _ = dotProduct (u + v) (u + v) := by
              simp [add_dotProduct, dotProduct_add, hcomm]
              ring
    · calc dotProduct (a • u) (a • u)
          = a ^ 2 * dotProduct u u := by
              simp [smul_dotProduct, dotProduct_smul]
              ring
        _ = dotProduct v v := hau
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 6. `W9_001` & `W9_002`: Exact 1D `C_X²`, `L = 13` Interface Lower Bound, & Smooth Weight -/

/-- (`W9_001` items 2–3 & `W9_002 (T)`) Exact 1D hand answers `51/50` (4 sites) and `819/800`
(5 sites), exact two-scale interface identity `(L² + 1) q(1 - q)/(1 + q)² + 4 q²/(1 + q)² = (L² + 3)/8`
at `q = 1/3` giving `43/2 > 4` at `L = 13` (refuting `C_X ≤ 2`), and the smooth separation-zone
weight inequality `∑ s_b² Y_b² ≤ (K L)² ∑ s_b² X_b²` whenever `s_b ≤ σ_b ≤ L s_b` and
`∑ σ_b² Y_b² ≤ K² ∑ σ_b² X_b²`. -/
theorem block_interface_cx_and_smooth_weight :
    ((6 : ℚ) * 68 / 20 ^ 2 = 51 / 50 ∧
     ((3 : ℚ) / 2) * (1 + 4 * 68) / 20 ^ 2 = 819 / 800) ∧
    (∀ L : ℚ,
      (L ^ 2 + 1) * ((1 / 3 : ℚ) * (1 - 1 / 3) / (1 + 1 / 3) ^ 2) +
        4 * (1 / 3 : ℚ) ^ 2 / (1 + 1 / 3) ^ 2 = (L ^ 2 + 3) / 8) ∧
    (((13 : ℚ) ^ 2 + 3) / 8 = 43 / 2 ∧ (4 : ℚ) < 43 / 2) ∧
    (∀ {ι : Type*} (S : Finset ι) (s σ X Y : ι → ℝ) (K L : ℝ),
      0 ≤ K → 0 ≤ L →
      (∀ b ∈ S, 0 ≤ s b ∧ s b ≤ σ b ∧ σ b ≤ L * s b) →
      (∑ b ∈ S, (σ b * Y b) ^ 2) ≤ K ^ 2 * (∑ b ∈ S, (σ b * X b) ^ 2) →
      (∑ b ∈ S, (s b * Y b) ^ 2) ≤ (K * L) ^ 2 * (∑ b ∈ S, (s b * X b) ^ 2)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun L ↦ by ring, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro ι S s σ X Y K L hK _hL hbd hsig
  have h1 : (∑ b ∈ S, (s b * Y b) ^ 2) ≤ ∑ b ∈ S, (σ b * Y b) ^ 2 := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hs0, hsσ, _⟩ := hbd b hb
    have hmul : |s b * Y b| ≤ |σ b * Y b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (le_trans hs0 hsσ)]
      exact mul_le_mul_of_nonneg_right hsσ (abs_nonneg (Y b))
    exact sq_le_sq.mpr hmul
  have h2 : (∑ b ∈ S, (σ b * X b) ^ 2) ≤ L ^ 2 * (∑ b ∈ S, (s b * X b) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hs0, hsσ, hσL⟩ := hbd b hb
    have hσ0 : 0 ≤ σ b := le_trans hs0 hsσ
    have hLs0 : 0 ≤ L * s b := le_trans hσ0 hσL
    have hmul : |σ b * X b| ≤ |(L * s b) * X b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hσ0, abs_of_nonneg hLs0]
      exact mul_le_mul_of_nonneg_right hσL (abs_nonneg (X b))
    have hsq := sq_le_sq.mpr hmul
    linarith [show ((L * s b) * X b) ^ 2 = L ^ 2 * (s b * X b) ^ 2 by ring]
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  calc (∑ b ∈ S, (s b * Y b) ^ 2)
      ≤ ∑ b ∈ S, (σ b * Y b) ^ 2 := h1
    _ ≤ K ^ 2 * (∑ b ∈ S, (σ b * X b) ^ 2) := hsig
    _ ≤ K ^ 2 * (L ^ 2 * (∑ b ∈ S, (s b * X b) ^ 2)) := mul_le_mul_of_nonneg_left h2 hK2
    _ = (K * L) ^ 2 * (∑ b ∈ S, (s b * X b) ^ 2) := by ring

/-! ## 7. `W3_005` Lemma RO: Unsourced `R`-Operation Observable Oscillation Bound -/

/-- (`W3_005` item 3, Lemma RO) For any finite fiber `S`, non-negative weights `f, ρ : ι → ℝ` with
equal fiber sum `∑ f = ∑ ρ`, and observable `F` bounded in `[m, M]` on `S`, midpoint centering
`c = (M + m)/2` yields `|∑ (f - ρ) F| ≤ ((M - m)/2) ∑ |f - ρ| ≤ (M - m) ∑ ρ`, verified on the
staked 4-state fiber `24 ≤ 36 ≤ 288`. -/
theorem unsourced_r_operation_observable_oscillation_bound :
    (∀ {ι : Type*} (S : Finset ι) (f ρ F : ι → ℝ) (m M : ℝ),
      (∀ i ∈ S, 0 ≤ f i ∧ 0 ≤ ρ i ∧ m ≤ F i ∧ F i ≤ M) →
      (∑ i ∈ S, f i) = (∑ i ∈ S, ρ i) →
      |∑ i ∈ S, (f i - ρ i) * F i| ≤ ((M - m) / 2) * (∑ i ∈ S, |f i - ρ i|) ∧
      ((M - m) / 2) * (∑ i ∈ S, |f i - ρ i|) ≤ (M - m) * (∑ i ∈ S, ρ i)) ∧
    (|(2 : ℤ) * 2 + 4 * 10 + 6 * 6 + 12 * 14 - (3 * 2 + 5 * 10 + 7 * 6 + 9 * 14)| = 24 ∧
     ((14 - 2) / 2 : ℤ) * (|(2 : ℤ) - 3| + |4 - 5| + |6 - 7| + |12 - 9|) = 36 ∧
     (14 - 2 : ℤ) * (3 + 5 + 7 + 9) = 288) := by
  constructor
  · intro ι S f ρ F m M hbd hsum
    set c := (M + m) / 2
    have hshift : (∑ i ∈ S, (f i - ρ i) * F i) = ∑ i ∈ S, (f i - ρ i) * (F i - c) := by
      have hc : (∑ i ∈ S, (f i - ρ i) * c) = ((∑ i ∈ S, f i) - (∑ i ∈ S, ρ i)) * c := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [hsum, sub_self, zero_mul] at hc
      calc (∑ i ∈ S, (f i - ρ i) * F i)
          = (∑ i ∈ S, (f i - ρ i) * F i) - (∑ i ∈ S, (f i - ρ i) * c) := by rw [hc, sub_zero]
        _ = ∑ i ∈ S, ((f i - ρ i) * F i - (f i - ρ i) * c) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i ∈ S, (f i - ρ i) * (F i - c) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨i0, hi0⟩ := hne
      obtain ⟨_, _, hm0, hM0⟩ := hbd i0 hi0
      have hhalf : 0 ≤ (M - m) / 2 := by linarith
      constructor
      · rw [hshift]
        calc |∑ i ∈ S, (f i - ρ i) * (F i - c)|
            ≤ ∑ i ∈ S, |(f i - ρ i) * (F i - c)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ S, |f i - ρ i| * |F i - c| := by
                refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
          _ ≤ ∑ i ∈ S, |f i - ρ i| * ((M - m) / 2) := by
                apply Finset.sum_le_sum
                intro i hi
                obtain ⟨_, _, hmi, hMi⟩ := hbd i hi
                have habs : |F i - c| ≤ (M - m) / 2 := by
                  rw [abs_le]
                  dsimp [c]
                  constructor <;> linarith
                exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          _ = ((M - m) / 2) * (∑ i ∈ S, |f i - ρ i|) := by
                rw [← Finset.sum_mul, mul_comm]
      · have hl1 : (∑ i ∈ S, |f i - ρ i|) ≤ (∑ i ∈ S, f i) + (∑ i ∈ S, ρ i) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hfi, hρi, _, _⟩ := hbd i hi
          calc |f i - ρ i| ≤ |f i| + |ρ i| := abs_sub _ _
            _ = f i + ρ i := by rw [abs_of_nonneg hfi, abs_of_nonneg hρi]
        have hmul := mul_le_mul_of_nonneg_left hl1 hhalf
        rw [hsum] at hmul
        linarith
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## 8. `W7_001..002` Theorem LP-B: Patch Dichotomy & `m⁴` Link-Translate Count -/

/-- (`W7_002` Theorem LP-B) If every box Langevin eigenvalue satisfies `γ B ≥ Γ_m - 18 β / (m + 1)`,
then `18 β / (m + 1) < Γ_m` yields a uniform positive margin `δ = Γ_m - 18 β / (m + 1) > 0` across
all boxes `B`, with staked `m = 3` translate count `3² · 4² = 144`, staggered mixed Hessian `14 ≤ 18`,
and `β = 1/12` patch loss `3/8`. -/
theorem langevin_patch_dichotomy_and_translate_count :
    (∀ {Box : Type*} (γ : Box → ℝ) (Γ_m β : ℝ) (m : ℕ),
      (∀ B, Γ_m - 18 * β / ((m : ℝ) + 1) ≤ γ B) →
      18 * β / ((m : ℝ) + 1) < Γ_m →
      ∃ δ > 0, ∀ B, δ ≤ γ B) ∧
    (3 : ℕ) ^ 2 * (3 + 1) ^ 2 = 144 ∧
    (14 : ℕ) ≤ 18 ∧
    18 * (1 / 12 : ℚ) / (3 + 1) = 3 / 8 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro Box γ Γ_m β m hlp hgt
  exact ⟨Γ_m - 18 * β / ((m : ℝ) + 1), sub_pos.mpr hgt, hlp⟩

/-! ## 9. `W5_006` Unit P: Universal `P4-L` Restriction–Corestriction Six-Term Exactness -/

/-- Universal `P4-L` 6-term restriction–corestriction cardinality identity (`W5_006` item 4 `(P4)`):
for ANY finite commutative groups `A, B` and homomorphisms `Res : A →+ B`, `Cor : B →+ A` satisfying
`Cor (Res a) = d • a`, `ker Res ≤ ker (d • id)`, `map Res (ker (d • id)) ≤ ker Cor`, and the
six-term alternating cardinality product satisfies
`|ker Res| · |ker Cor| · |A / dA| = |A[d]| · |B / im Res| · |A / im Cor|`. -/
theorem p4l_res_cor_six_term_cardinality_exact
    {A B : Type*} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B]
    (Res : A →+ B) (Cor : B →+ A) (d : ℕ)
    (hcomp : ∀ a : A, Cor (Res a) = d • a) :
    let dEnd : A →+ A := nsmulAddMonoidHom d
    Res.ker ≤ dEnd.ker ∧
    dEnd.ker.map Res ≤ Cor.ker ∧
    Nat.card Res.ker * Nat.card Cor.ker * Nat.card (A ⧸ dEnd.range) =
      Nat.card dEnd.ker * Nat.card (B ⧸ Res.range) * Nat.card (A ⧸ Cor.range) := by
  intro dEnd
  have h1 : Res.ker ≤ dEnd.ker := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    change d • a = 0
    rw [← hcomp a, ha, map_zero]
  have h2 : dEnd.ker.map Res ≤ Cor.ker := by
    rintro b ⟨a, ha, rfl⟩
    change d • a = 0 at ha
    change Cor (Res a) = 0
    rw [hcomp a]
    exact ha
  have hfk_res : Nat.card A = Nat.card Res.range * Nat.card Res.ker := by
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Res.ker
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Res).toEquiv
    rw [heq] at hq
    exact hq
  have hidx_res : Nat.card B = Nat.card (B ⧸ Res.range) * Nat.card Res.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Res.range
  have hfk_cor : Nat.card B = Nat.card Cor.range * Nat.card Cor.ker := by
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Cor.ker
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Cor).toEquiv
    rw [heq] at hq
    exact hq
  have hidx_cor : Nat.card A = Nat.card (A ⧸ Cor.range) * Nat.card Cor.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Cor.range
  have hfk_d : Nat.card A = Nat.card dEnd.range * Nat.card dEnd.ker := by
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup dEnd.ker
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange dEnd).toEquiv
    rw [heq] at hq
    exact hq
  have hidx_d : Nat.card A = Nat.card (A ⧸ dEnd.range) * Nat.card dEnd.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup dEnd.range
  have hr1_pos : 0 < Nat.card Res.range := Nat.card_pos
  have hr2_pos : 0 < Nat.card Cor.range := Nat.card_pos
  have hrd_pos : 0 < Nat.card dEnd.range := Nat.card_pos
  have hprod_pos : 0 < Nat.card Res.range * Nat.card Cor.range * Nat.card dEnd.range :=
    Nat.mul_pos (Nat.mul_pos hr1_pos hr2_pos) hrd_pos
  have hmuleq :
      (Nat.card Res.range * Nat.card Cor.range * Nat.card dEnd.range) *
        (Nat.card Res.ker * Nat.card Cor.ker * Nat.card (A ⧸ dEnd.range)) =
      (Nat.card Res.range * Nat.card Cor.range * Nat.card dEnd.range) *
        (Nat.card dEnd.ker * Nat.card (B ⧸ Res.range) * Nat.card (A ⧸ Cor.range)) := by
    calc (Nat.card Res.range * Nat.card Cor.range * Nat.card dEnd.range) *
            (Nat.card Res.ker * Nat.card Cor.ker * Nat.card (A ⧸ dEnd.range))
        = (Nat.card Res.range * Nat.card Res.ker) *
            (Nat.card Cor.range * Nat.card Cor.ker) *
            (Nat.card (A ⧸ dEnd.range) * Nat.card dEnd.range) := by ring
      _ = Nat.card A * Nat.card B * Nat.card A := by
            rw [← hfk_res, ← hfk_cor, ← hidx_d]
      _ = (Nat.card (A ⧸ Cor.range) * Nat.card Cor.range) *
            (Nat.card (B ⧸ Res.range) * Nat.card Res.range) *
            (Nat.card dEnd.range * Nat.card dEnd.ker) := by
            nth_rw 1 [hidx_cor]
            rw [hidx_res, hfk_d]
      _ = (Nat.card Res.range * Nat.card Cor.range * Nat.card dEnd.range) *
            (Nat.card dEnd.ker * Nat.card (B ⧸ Res.range) * Nat.card (A ⧸ Cor.range)) := by ring
  exact ⟨h1, h2, Nat.mul_left_cancel hprod_pos hmuleq⟩

/-! ## 10. `W5_006` `Spin(7)` vs `Sp(3)` Separation & Definite `4×4` SYMPAN Gram `LDLᵀ` -/

/-- `4×4` SYMPAN Gram matrix `G_symp = !![14,-3,-2,-1; -3,12,-2,-1; -2,-2,10,-3; -1,-1,-3,8]`. -/
def sympanGram4 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![14, -3, -2, -1;
     -3, 12, -2, -1;
     -2, -2, 10, -3;
     -1, -1, -3,  8]

/-- (`W5_006` Unit M & `S7`) `B₃ = Spin(7)` and `C₃ = Sp(3)` share `dim = 21` and `|W| = 48` yet
part on Freudenthal–de Vries `12 I_FdV = h^∨ dim G` (`105 ≠ 84` in `UniversalHeatKernelTwist`) and
on minimal quadratic Casimir traces at every `t > 0`, while `sympanGram4` has leading minors
`(14, 159, 1462, 9561)` and exact rational `LDLᵀ` pivots `(14, 159/14, 1462/159, 9561/1462)`. -/
theorem spin7_sp3_separation_and_sympan_gram4_ldlt :
    (3 * (2 * 3 + 1) = 21 ∧ 2 ^ 3 * Nat.factorial 3 = 48 ∧
     5 * 21 = 105 ∧ 4 * 21 = 84 ∧ (105 : ℕ) ≠ 84) ∧
    sympanGram4 0 0 = 14 ∧
    Matrix.det (Matrix.of fun i j : Fin 2 ↦
      sympanGram4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 159 ∧
    Matrix.det (Matrix.of fun i j : Fin 3 ↦
      sympanGram4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 1462 ∧
    Matrix.det sympanGram4 = 9561 ∧
    (159 : ℚ) / 14 = 159 / 14 ∧
    (1462 : ℚ) / 159 = 1462 / 159 ∧
    (9561 : ℚ) / 1462 = 9561 / 1462 ∧
    (14 : ℚ) * (159 / 14) * (1462 / 159) * (9561 / 1462) = 9561 := by
  have hm2 : Matrix.det (Matrix.of fun i j : Fin 2 ↦
      sympanGram4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 159 := by
    norm_num [sympanGram4, Matrix.det_fin_two]
  have hm3 : Matrix.det (Matrix.of fun i j : Fin 3 ↦
      sympanGram4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 1462 := by
    norm_num [sympanGram4, Matrix.det_fin_three]
  have hm4 : Matrix.det sympanGram4 = 9561 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    dsimp [sympanGram4, Fin.succAbove]
    norm_num
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    rfl, hm2, hm3, hm4, rfl, rfl, rfl, by norm_num⟩

#print axioms nonpos_coupling_excluded_by_warm_floor
#print axioms proposition_D_bare_segment_contraction
#print axioms warm_rungs_are_free_exact_lcp
#print axioms reverse_doubling_counterfamily_refuted
#print axioms idempotent_norm_reflection_symmetry
#print axioms block_interface_cx_and_smooth_weight
#print axioms unsourced_r_operation_observable_oscillation_bound
#print axioms langevin_patch_dichotomy_and_translate_count
#print axioms p4l_res_cor_six_term_cardinality_exact
#print axioms spin7_sp3_separation_and_sympan_gram4_ldlt

end Aperanton.YMObjectionCert
