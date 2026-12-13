/-
  Aperanton/HolomorphicRungContraction.lean — ΔΙΑΒΑΘΜΟΣ (`diabathmos` / `dbhm_`), Pillar III:
    Zero-Sorry Lean 4 Mechanization of:
      1. Holomorphic Disk Schwarz / Maximum-Modulus Step (`holomorphic_disk_schwarz_step`) &
         Holomorphic Two-Rung Contraction (`holomorphic_two_rung_swap_defect_contraction`,
         Eliminating the `16 M^4` Bulk Volume Factor on Non-Wrapping Clusters `|γ| < M`);
      2. Subsequence-Free Holomorphic Source-Cauchy Derivative Convergence
         (`holomorphic_source_iteratedDeriv_step`, `holomorphic_source_cauchy_convergence`,
         Mechanizing `71.2 Theorem L (T)` for All `n`-Point Connected Derivatives);
      3. Two-Doubling Remedy `R_2` Spine (`continuum_gap_along_decimation13_remedy_R2`),
         End-to-End Holomorphic-Rung Wightman Weld (`continuum_wightman_weld_remedy_R2`),
         and Constructive Infinite-Dimensional `ℓ²(ℕ)` Remedy-`R_2` Witness
         (`infinite_dim_remedy_R2_holo_witness`) Exceeding `R_1` Yet Certified by `R_2`.

  Serves: `DOCS/III-DIABATHMOS-THE-TWO-RUNG-CONTRACTION-PREREGISTRATION.md`,
          `STDLIB/scripts/diabathmos_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.PolymerClusterWeld
import Aperanton.ExitROperation
import Aperanton.SparseExcursionOscillation

/-!
# Holomorphic Two-Rung Contraction, Source-Cauchy Convergence, and Remedy-`R_2` Weld

Mechanizes Pillar III of `DOCS/III-DIABATHMOS-THE-TWO-RUNG-CONTRACTION-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Finset
open scoped RealInnerProductSpace

namespace Aperanton

noncomputable section

/-! ## Section 1. Holomorphic Disk Schwarz Step & Two-Rung Swap-Defect Contraction -/

/-- **Sharp Holomorphic Disk Step Bound (`holomorphic_disk_schwarz_step`):**
    If `g : ℂ → ℂ` is complex-differentiable on `{z : ℂ | ‖z‖ < R}` (`1 < R`) with `‖g z‖ ≤ B`,
    applying the removable-singularity `dslope g 0` theorem and Maximum Modulus Principle on
    `Metric.ball 0 r` as `r → R⁻` yields the sharp Schwarz bound `‖g 1 - g 0‖ ≤ 2 * B / R`. -/
theorem holomorphic_disk_schwarz_step {g : ℂ → ℂ} {R B : ℝ}
    (hR : 1 < R) (hB : 0 ≤ B)
    (hg_holo : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hg_bdd : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖g z‖ ≤ B) :
    ‖g 1 - g 0‖ ≤ 2 * B / R := by
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR_pos
  have hball_nhds : Metric.ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hR_pos
  have hd_dslope : DifferentiableOn ℂ (dslope g 0) (Metric.ball (0 : ℂ) R) :=
    (Complex.differentiableOn_dslope hball_nhds).mpr hg_holo
  have hr_bound : ∀ r : ℝ, 1 < r → r < R → ‖g 1 - g 0‖ ≤ 2 * B / r := by
    intro r hr1 hrR
    have hr_pos : 0 < r := lt_trans zero_lt_one hr1
    have hcl_sub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball (0 : ℂ) R :=
      le_trans Metric.closure_ball_subset_closedBall (Metric.closedBall_subset_ball hrR)
    have hdiff_cl : DiffContOnCl ℂ (dslope g 0) (Metric.ball (0 : ℂ) r) :=
      ⟨hd_dslope.mono (Metric.ball_subset_ball hrR.le), (hd_dslope.mono hcl_sub).continuousOn⟩
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) r), ‖dslope g 0 z‖ ≤ 2 * B / r := by
      intro z hz
      have hz_le : ‖z‖ ≤ r := by
        have hcb := Metric.closure_ball_subset_closedBall hz.1
        simpa [Metric.mem_closedBall, dist_zero_right] using hcb
      have hz_ge : r ≤ ‖z‖ := by
        have hnot : z ∉ Metric.ball (0 : ℂ) r := by
          have hint := hz.2
          rwa [Metric.isOpen_ball.interior_eq] at hint
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
        exact hnot
      have hznorm : ‖z‖ = r := le_antisymm hz_le hz_ge
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hznorm
        linarith
      have hz_in_R : z ∈ Metric.ball (0 : ℂ) R := hcl_sub hz.1
      rw [dslope_of_ne g hz_ne, slope_def_field, sub_zero]
      rw [norm_div, hznorm]
      refine div_le_div_of_nonneg_right ?_ hr_pos.le
      calc ‖g z - g 0‖
          ≤ ‖g z‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hg_bdd z hz_in_R) (hg_bdd 0 h0_mem)
        _ = 2 * B := by ring
    have h1_mem : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) r) := by
      refine subset_closure ?_
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      exact hr1
    have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdiff_cl hfront h1_mem
    have hd1 : dslope g 0 1 = g 1 - g 0 := by
      rw [dslope_of_ne g one_ne_zero, slope_def_field, sub_zero, div_one]
    rwa [hd1] at hmmp
  by_contra hgt_not
  have hgt : 2 * B / R < ‖g 1 - g 0‖ := not_le.mp hgt_not
  set D : ℝ := ‖g 1 - g 0‖
  have h2BR_nn : 0 ≤ 2 * B / R := div_nonneg (by linarith) hR_pos.le
  have hD_pos : 0 < D := lt_of_le_of_lt h2BR_nn hgt
  have h2BD_lt_R : 2 * B / D < R := by
    rw [div_lt_iff₀ hD_pos]
    have hlt := (div_lt_iff₀ hR_pos).mp hgt
    linarith
  set m_lo : ℝ := max 1 (2 * B / D)
  have hm_lt_R : m_lo < R := max_lt hR h2BD_lt_R
  set r : ℝ := (m_lo + R) / 2
  have hr1 : 1 < r := by
    have h1_le : 1 ≤ m_lo := le_max_left _ _
    dsimp only [r]
    linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have h2BD_lt_r : 2 * B / D < r := by
    have hle : 2 * B / D ≤ m_lo := le_max_right _ _
    dsimp only [r]
    linarith
  have hcontrad : 2 * B / r < D := by
    have hr_pos : 0 < r := lt_trans zero_lt_one hr1
    rw [div_lt_iff₀ hr_pos]
    have hmul := (div_lt_iff₀ hD_pos).mp h2BD_lt_r
    linarith
  linarith [hr_bound r hr1 hrR]

/-- **Holomorphic Two-Rung Contraction (`holomorphic_two_rung_swap_defect_contraction`):**
    Along the complex two-rung activity disk `w(z) = w^{(m)} + z (w^{(m+1)} - w^{(m)})` (`‖z‖ < R`,
    `R > 1`), whenever non-wrapping clusters (`|γ| < M`) obey 2-to-1 cover cancellation
    `2 * short1(z) = short2(z)` identically across the disk while wrapping clusters obey
    `‖long_i(z)‖ ≤ V_i * C_0 * exp(-δ M)`, ALL non-wrapping bulk terms drop out identically and
    `‖D_holo(1) - D_holo(0)‖ ≤ 2 * (2 V_1 + V_2) * C_0 * exp(-δ M) / R` — specializing at
    `V_1 = 8 M^4, V_2 = 16 M^4, R = (a - a_0) / η_m` to
    `(64 C_0 / (a - a_0)) * η_m * M^4 * exp(-δ M)` with **zero bulk volume penalty**. -/
theorem holomorphic_two_rung_swap_defect_contraction
    (short1 short2 long1 long2 : ℂ → ℂ)
    {R V1 V2 C0 δ M a a0 η : ℝ}
    (hR : 1 < R) (hV1 : 0 ≤ V1) (hV2 : 0 ≤ V2) (hC0 : 0 ≤ C0)
    (hshort_cancel : ∀ z ∈ Metric.ball (0 : ℂ) R, 2 * short1 z = short2 z)
    (hlong1_holo : DifferentiableOn ℂ long1 (Metric.ball 0 R))
    (hlong2_holo : DifferentiableOn ℂ long2 (Metric.ball 0 R))
    (hlong1_bdd : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖long1 z‖ ≤ V1 * C0 * Real.exp (-δ * M))
    (hlong2_bdd : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖long2 z‖ ≤ V2 * C0 * Real.exp (-δ * M)) :
    let D_holo : ℂ → ℂ := fun z ↦ 2 * (short1 z + long1 z) - (short2 z + long2 z)
    ‖D_holo 1 - D_holo 0‖ ≤ 2 * ((2 * V1 + V2) * C0 * Real.exp (-δ * M)) / R ∧
    (0 < η → η < a - a0 → V1 = 8 * M ^ 4 → V2 = 16 * M ^ 4 → R = (a - a0) / η →
      ‖D_holo 1 - D_holo 0‖ ≤ (64 * C0 / (a - a0)) * η * M ^ 4 * Real.exp (-δ * M)) := by
  intro D_holo
  set g : ℂ → ℂ := fun z ↦ 2 * long1 z - long2 z
  set B : ℝ := (2 * V1 + V2) * C0 * Real.exp (-δ * M)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hg_holo : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    (hlong1_holo.const_mul 2).sub hlong2_holo
  have hg_bdd : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖g z‖ ≤ B := by
    intro z hz
    calc ‖2 * long1 z - long2 z‖
        ≤ ‖2 * long1 z‖ + ‖long2 z‖ := norm_sub_le _ _
      _ = 2 * ‖long1 z‖ + ‖long2 z‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * (V1 * C0 * Real.exp (-δ * M)) + V2 * C0 * Real.exp (-δ * M) :=
          add_le_add (mul_le_mul_of_nonneg_left (hlong1_bdd z hz) (by norm_num)) (hlong2_bdd z hz)
      _ = B := by dsimp only [B]; ring
  have hg_step := holomorphic_disk_schwarz_step hR hB_nn hg_holo hg_bdd
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R :=
    Metric.mem_ball_self (lt_trans zero_lt_one hR)
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact hR
  have hD_eq : ∀ z ∈ Metric.ball (0 : ℂ) R, D_holo z = g z := by
    intro z hz
    dsimp only [D_holo, g]
    have hsc := hshort_cancel z hz
    linear_combination hsc
  rw [hD_eq 1 h1_mem, hD_eq 0 h0_mem]
  refine ⟨hg_step, fun hη haa hV1_eq hV2_eq hR_eq ↦ ?_⟩
  have haa_pos : 0 < a - a0 := lt_trans hη haa
  have hrhs_eq : 2 * ((2 * V1 + V2) * C0 * Real.exp (-δ * M)) / R =
      (64 * C0 / (a - a0)) * η * M ^ 4 * Real.exp (-δ * M) := by
    rw [hV1_eq, hV2_eq, hR_eq]
    field_simp [haa_pos.ne', hη.ne']
    ring
  rwa [← hrhs_eq]

/-! ## Section 2. Subsequence-Free Holomorphic Source-Cauchy Convergence (`71.2 Theorem L (T)`) -/

/-- **Single-Step Source-Derivative Bound (`holomorphic_source_iteratedDeriv_step`):**
    If generating functionals `Φ_0, Φ_1` belong to `DiffContOnCl ℂ · (Metric.ball 0 ρ)` (`ρ > 0`)
    and satisfy `‖Φ_1 τ - Φ_0 τ‖ ≤ ε` on `Metric.sphere 0 ρ`, then every `n`-th connected
    derivative at `τ = 0` obeys
    `‖iteratedDeriv n Φ_1 0 - iteratedDeriv n Φ_0 0‖ ≤ n! * ε / ρ^n`. -/
theorem holomorphic_source_iteratedDeriv_step {Φ0 Φ1 : ℂ → ℂ} {ρ ε : ℝ} (n : ℕ)
    (hρ : 0 < ρ)
    (hΦ0 : DiffContOnCl ℂ Φ0 (Metric.ball 0 ρ))
    (hΦ1 : DiffContOnCl ℂ Φ1 (Metric.ball 0 ρ))
    (hsphere : ∀ τ ∈ Metric.sphere (0 : ℂ) ρ, ‖Φ1 τ - Φ0 τ‖ ≤ ε) :
    ‖iteratedDeriv n Φ1 0 - iteratedDeriv n Φ0 0‖ ≤ (n.factorial : ℝ) * ε / ρ ^ n := by
  have hnhds : Metric.ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hρ
  have hc0 : ContDiffAt ℂ n Φ0 0 :=
    (hΦ0.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt hnhds
  have hc1 : ContDiffAt ℂ n Φ1 0 :=
    (hΦ1.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt hnhds
  have hdiff_cl : DiffContOnCl ℂ (fun τ : ℂ ↦ Φ1 τ - Φ0 τ) (Metric.ball 0 ρ) :=
    ⟨hΦ1.differentiableOn.sub hΦ0.differentiableOn, hΦ1.continuousOn.sub hΦ0.continuousOn⟩
  have hsub_eq := iteratedDeriv_fun_sub hc1 hc0
  rw [← hsub_eq]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hdiff_cl hsphere

/-- **Subsequence-Free Holomorphic Source-Cauchy Convergence (`holomorphic_source_cauchy_convergence`):**
    Mechanizes the Cauchy source-functional mechanism of `71.2 Theorem L (T)`: if `Φ_m` are
    complex-differentiable on `Metric.ball 0 ρ` (`ρ > 0`), continuous on its closure, and satisfy
    `‖Φ_{m+1} τ - Φ_m τ‖ ≤ ε_m` on `Metric.sphere 0 ρ` with `Summable ε`, then for EVERY `n : ℕ`
    the `n`-point connected derivative sequence `m ↦ iteratedDeriv n (Φ m) 0` is Cauchy and
    converges unconditionally in `ℂ` without passing to subsequences. -/
theorem holomorphic_source_cauchy_convergence (Φ : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hΦ : ∀ m : ℕ, DiffContOnCl ℂ (Φ m) (Metric.ball 0 ρ))
    (hsphere : ∀ (m : ℕ), ∀ τ ∈ Metric.sphere (0 : ℂ) ρ, ‖Φ (m + 1) τ - Φ m τ‖ ≤ ε m)
    (hε_sum : Summable ε) :
    ∀ n : ℕ,
      (∀ m : ℕ,
        ‖iteratedDeriv n (Φ (m + 1)) 0 - iteratedDeriv n (Φ m) 0‖ ≤
          (n.factorial : ℝ) * ε m / ρ ^ n) ∧
      CauchySeq (fun m : ℕ ↦ iteratedDeriv n (Φ m) 0) ∧
      ∃ L_n : ℂ, Tendsto (fun m : ℕ ↦ iteratedDeriv n (Φ m) 0) atTop (𝓝 L_n) := by
  intro n
  have hstep : ∀ m : ℕ,
      ‖iteratedDeriv n (Φ (m + 1)) 0 - iteratedDeriv n (Φ m) 0‖ ≤
        (n.factorial : ℝ) * ε m / ρ ^ n :=
    fun m ↦ holomorphic_source_iteratedDeriv_step n hρ (hΦ m) (hΦ (m + 1)) (hsphere m)
  set d : ℕ → ℝ := fun m ↦ ((n.factorial : ℝ) / ρ ^ n) * ε m
  have hd_sum : Summable d := hε_sum.mul_left ((n.factorial : ℝ) / ρ ^ n)
  have hdist : ∀ m : ℕ,
      dist (iteratedDeriv n (Φ m) 0) (iteratedDeriv n (Φ (m + 1)) 0) ≤ d m := by
    intro m
    rw [dist_comm, dist_eq_norm]
    have hb := hstep m
    have heq : (n.factorial : ℝ) * ε m / ρ ^ n = d m := by dsimp only [d]; ring
    rwa [heq] at hb
  have hcauchy : CauchySeq (fun m : ℕ ↦ iteratedDeriv n (Φ m) 0) :=
    cauchySeq_of_dist_le_of_summable d hdist hd_sum
  exact ⟨hstep, hcauchy, cauchySeq_tendsto_of_complete hcauchy⟩

/-! ## Section 3. Two-Doubling Remedy `R_2` Spine & End-to-End Holomorphic-Rung Wightman Weld -/

/-- **Two-Doubling Remedy `R_2` Gap Transfer (`continuum_gap_along_decimation13_remedy_R2`):**
    Starting from two initial doublings (`A_0 ≤ 4913 / 640000` on side `4 M_UV`, leaving room
    `R_2 = 3087 / 640000 = 2.5725 R_1` below `1 / 80`), two-rung step remainders summing to
    `≤ 3087 / 640000` keep `A_m ≤ 1 / 80` at every decimation rung `m : ℕ` and transfer to the
    uniform physical continuum gap `Δ_{R_2} = 13 / (320 * M_UV * a_UV) > 0`. -/
theorem continuum_gap_along_decimation13_remedy_R2
    (a_UV M_UV : ℝ) (ha : 0 < a_UV) (hM : 0 < M_UV) (β Δlat A ε : ℕ → ℝ)
    (hA_pos : ∀ m : ℕ, 0 < A m)
    (hA0 : A 0 ≤ 4913 / 640000)
    (hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ 3087 / 640000)
    (hR3 : ∀ m : ℕ, A m ≤ 1 / 80 → A (m + 1) ≤ A m + ε m)
    (hGap_lat : ∀ m : ℕ, Real.log (1 / (68 * A m)) / (4 * (13 : ℝ) ^ m * M_UV) ≤ Δlat m) :
    let Δ := (13 : ℝ) / (320 * M_UV * a_UV)
    (∀ m : ℕ, A m ≤ 1 / 80) ∧
    0 < Δ ∧
    PhysicalGapAlong (SwapDefectSpine.decimationScaling13 a_UV ha β) Δlat Δ := by
  intro Δ
  have hbar_all : ∀ m : ℕ,
      A m ≤ 4913 / 640000 + (∑ j ∈ Finset.range m, ε j) ∧ A m ≤ 1 / 80 := by
    intro m
    induction m with
    | zero =>
      simp
      exact ⟨hA0, by linarith⟩
    | succ m ih =>
      have hstep := hR3 m ih.2
      have hsum_succ : A (m + 1) ≤ 4913 / 640000 + ∑ j ∈ Finset.range (m + 1), ε j := by
        rw [Finset.sum_range_succ]
        linarith [ih.1]
      have hbar : A (m + 1) ≤ 1 / 80 := by
        linarith [hsum_succ, hε_sum (m + 1)]
      exact ⟨hsum_succ, hbar⟩
  refine ⟨fun m ↦ (hbar_all m).2, by positivity, ?_⟩
  intro m
  have hAm_bar : A m ≤ 1 / 80 := (hbar_all m).2
  have hAm_pos : 0 < 68 * A m := mul_pos (by norm_num) (hA_pos m)
  have hinv_ge : (80 / 68 : ℝ) ≤ 1 / (68 * A m) := by
    rw [div_le_div_iff₀ (by norm_num) hAm_pos]
    linarith
  have hlog_ge : (13 / 80 : ℝ) ≤ Real.log (1 / (68 * A m)) :=
    le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hinv_ge)
  have hNm_pos : 0 < 4 * (13 : ℝ) ^ m * M_UV := by positivity
  have hlat_ge : (13 / 80 : ℝ) / (4 * (13 : ℝ) ^ m * M_UV) ≤ Δlat m :=
    le_trans (div_le_div_of_nonneg_right hlog_ge hNm_pos.le) (hGap_lat m)
  change (13 : ℝ) / (320 * M_UV * a_UV) ≤ Δlat m / (a_UV / (13 : ℝ) ^ m)
  have ha_m_pos : 0 < a_UV / (13 : ℝ) ^ m := div_pos ha (pow_pos (by norm_num) m)
  have hscale_eq : ((13 / 80 : ℝ) / (4 * (13 : ℝ) ^ m * M_UV)) / (a_UV / (13 : ℝ) ^ m) =
      (13 : ℝ) / (320 * M_UV * a_UV) := by
    have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [ha.ne', hM.ne', h13]
    ring
  rw [← hscale_eq]
  exact div_le_div_of_nonneg_right hlat_ge ha_m_pos.le

/-- Explicit hypothesis bundle for the Two-Doubling Remedy `R_2` + Holomorphic Source-Cauchy
    Continuum Wightman Weld (`§1.3 (3)`). -/
structure RemedyR2HolomorphicHypotheses
    (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℝ) (hM : 0 < M_UV) where
  E : Type
  [addCommGroupE : AddCommGroup E]
  [moduleE : Module ℝ E]
  D : OSData E
  β : ℕ → ℝ
  Δlat : ℕ → ℝ
  A : ℕ → ℝ
  ε : ℕ → ℝ
  hA_pos : ∀ m : ℕ, 0 < A m
  hA0 : A 0 ≤ (4913 : ℝ) / 640000
  hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ (3087 : ℝ) / 640000
  hR3 : ∀ m : ℕ, A m ≤ 1 / 80 → A (m + 1) ≤ A m + ε m
  hGap_lat : ∀ m : ℕ, Real.log (1 / (68 * A m)) / (4 * (13 : ℝ) ^ m * M_UV) ≤ Δlat m
  /-- Holomorphic source-generating functionals on `Metric.ball 0 ρ_src` (`71.2 Theorem L (T)`). -/
  ρ_src : ℝ
  hρ_src : 0 < ρ_src
  Φ_src : ℕ → ℂ → ℂ
  ε_src : ℕ → ℝ
  hΦ_src : ∀ m : ℕ, DiffContOnCl ℂ (Φ_src m) (Metric.ball 0 ρ_src)
  hsphere_src : ∀ (m : ℕ), ∀ τ ∈ Metric.sphere (0 : ℂ) ρ_src,
    ‖Φ_src (m + 1) τ - Φ_src m τ‖ ≤ ε_src m
  hε_src_sum : Summable ε_src
  /-- Lattice connected 2-point correlators & continuum scaling limit. -/
  Clat : E → ℕ → ℕ → ℝ
  K : E → ℝ
  hK_nonneg : ∀ x : E, 0 ≤ K x
  hClat_bound : ∀ (x : E) (m R : ℕ), |Clat x m R| ≤ K x * Real.exp (-Δlat m * (R : ℝ))
  hClat_limit : ∀ (x : E) {t : ℝ}, 0 ≤ t → ∀ R : ℕ → ℕ,
    Tendsto (fun m : ℕ ↦ (SwapDefectSpine.decimationScaling13 a_UV ha β).a m * (R m : ℝ))
      atTop (𝓝 t) →
    Tendsto (fun m : ℕ ↦ Clat x m (R m)) atTop
      (𝓝 (D.S x (D.shift t x) - (D.S x D.u0) ^ 2))
  /-- Infinite-dimensional Hilbert witness, spectral representation, and UV scaling. -/
  basisVec : ℕ → E
  hbasis_orthonormal : ∀ j k : ℕ, D.S (basisVec j) (basisVec k) = if j = k then 1 else 0
  specWeight : ℕ → ℝ
  specEnergy : ℕ → ℝ
  hspec_nonneg : ∀ n : ℕ, 0 ≤ specWeight n
  hspec_sum : Summable specWeight
  hspec_E0 : specEnergy 0 = 0
  hspec_gap : ∀ n : ℕ, 1 ≤ n → ((13 : ℝ) / (320 * M_UV * a_UV)) ≤ specEnergy n
  G_uv : ℝ → ℝ
  c0_uv : ℝ
  hc0_pos : 0 < c0_uv
  huv_asymp : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * G_uv r) (𝓝[>] 0) (𝓝 c0_uv)

attribute [instance] RemedyR2HolomorphicHypotheses.addCommGroupE
  RemedyR2HolomorphicHypotheses.moduleE

/-- **End-to-End Remedy-`R_2` Continuum Wightman Weld (`continuum_wightman_weld_remedy_R2`):**
    Welds `continuum_gap_along_decimation13_remedy_R2`, `holomorphic_source_cauchy_convergence`,
    `Aperanton.clustersUniformly_of_gap`, `Aperanton.cluster_of_limit`, and `OSWightmanHilbert`
    into a single machine-checked theorem certifying `Δ_{R_2} = 13 / (320 * M_UV * a_UV) > 0`. -/
theorem continuum_wightman_weld_remedy_R2
    (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℝ) (hM : 0 < M_UV)
    (H : RemedyR2HolomorphicHypotheses a_UV ha M_UV hM) :
    let Δ : ℝ := (13 : ℝ) / (320 * M_UV * a_UV)
    0 < Δ ∧
    PhysicalGapAlong (SwapDefectSpine.decimationScaling13 a_UV ha H.β) H.Δlat Δ ∧
    (∀ n : ℕ, ∃ L_n : ℂ, Tendsto (fun m : ℕ ↦ iteratedDeriv n (H.Φ_src m) 0) atTop (𝓝 L_n)) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert H.D, ⟪osVacuum H.D, ψ⟫ = 0 →
      ‖osSemigroup H.D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup H.D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) ∧
    (∀ ψ : OSHilbert H.D,
      (∀ {t : ℝ}, 0 < t → osSemigroup H.D t ψ = ψ) ↔
        ψ = ⟪osVacuum H.D, ψ⟫ • osVacuum H.D) ∧
    ¬ FiniteDimensional ℝ (OSHilbert H.D) ∧
    DifferentiableOn ℂ (wightmanTwoPoint H.specWeight H.specEnergy) {z : ℂ | 0 < z.re} ∧
    (¬ ∃ (M_tot r0 : ℝ), 0 < r0 ∧ 0 ≤ M_tot ∧
      ∀ r : ℝ, 0 < r → r < r0 → H.G_uv r ≤ M_tot / (4 * Real.pi ^ 2 * r ^ 2)) ∧
    (¬ ∃ (C r0 : ℝ) (D0 : ℤ) (P0 : ℕ), 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 → H.G_uv r = C * r ^ (-D0) * (Real.log (1 / r)) ^ P0) := by
  intro Δ
  obtain ⟨_, hΔ_pos, hphys⟩ := continuum_gap_along_decimation13_remedy_R2
    a_UV M_UV ha hM H.β H.Δlat H.A H.ε
    H.hA_pos H.hA0 H.hε_sum H.hR3 H.hGap_lat
  have hsrc_conv : ∀ n : ℕ,
      ∃ L_n : ℂ, Tendsto (fun m : ℕ ↦ iteratedDeriv n (H.Φ_src m) 0) atTop (𝓝 L_n) :=
    fun n ↦ (holomorphic_source_cauchy_convergence H.Φ_src H.ε_src H.hρ_src
      H.hΦ_src H.hsphere_src H.hε_src_sum n).2.2
  have hcluster_E : ∀ (x : H.E) {t : ℝ}, 0 ≤ t →
      |H.D.S x (H.D.shift t x) - (H.D.S x H.D.u0) ^ 2| ≤ H.K x * Real.exp (-Δ * t) := by
    intro x t ht
    have hcl_unif : ClustersUniformly
        (SwapDefectSpine.decimationScaling13 a_UV ha H.β) (H.Clat x) Δ (H.K x) :=
      clustersUniformly_of_gap (SwapDefectSpine.decimationScaling13 a_UV ha H.β)
        H.Δlat Δ hphys (H.Clat x) (H.K x) (H.hK_nonneg x) (H.hClat_bound x)
    exact cluster_of_limit
      (SwapDefectSpine.decimationScaling13 a_UV ha H.β)
      (H.Clat x) Δ (H.K x) hcl_unif
      (fun s ↦ H.D.S x (H.D.shift s x) - (H.D.S x H.D.u0) ^ 2)
      t ht (H.hClat_limit x ht)
  have hgap_hilb : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert H.D, ⟪osVacuum H.D, ψ⟫ = 0 →
      ‖osSemigroup H.D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup H.D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2 :=
    fun {_t} ht ↦ os_semigroup_mass_gap H.D hΔ_pos H.K hcluster_E ht
  have hvac_uniq := fun ψ ↦ os_vacuum_unique H.D hΔ_pos H.K hcluster_E ψ
  have hinf_dim : ¬ FiniteDimensional ℝ (OSHilbert H.D) := by
    set e : ℕ → OSHilbert H.D := fun k ↦ osEmbed H.D (H.basisVec k)
    have horth : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro j k
      simp only [e, osEmbed_inner]
      exact H.hbasis_orthonormal j k
    have he_li : LinearIndependent ℝ e := horth.linearIndependent
    intro hfin
    have h1 : Cardinal.mk ℕ ≤ Module.rank ℝ (OSHilbert H.D) := he_li.cardinal_le_rank
    have h2 : Module.rank ℝ (OSHilbert H.D) < Cardinal.aleph0 :=
      Module.rank_lt_aleph0 ℝ (OSHilbert H.D)
    rw [Cardinal.mk_nat] at h1
    exact not_lt_of_ge h1 h2
  have hholo := wightman_differentiableOn_open_rhp
    H.hspec_nonneg H.hspec_sum H.hspec_E0 hΔ_pos H.hspec_gap
  have hkl := kallen_lehmann_infinite_mass H.hc0_pos H.huv_asymp
  have hwick := free_wick_log_exclusion H.hc0_pos H.huv_asymp
  exact ⟨hΔ_pos, hphys, hsrc_conv, hgap_hilb, hvac_uniq, hinf_dim, hholo, hkl, hwick⟩

/-- **Constructive Infinite-Dimensional Witness (`infinite_dim_remedy_R2_holo_witness`):**
    Exhibits a concrete infinite-dimensional `ℓ²(ℕ)` model on `ℕ →₀ ℝ` with strictly positive
    two-rung remainder sequence `ε_j = (33 / 10000) * (1 / 2)^{j+1}` whose cumulative remainder
    exceeds `R_1 = 3 / 1600` at `m = 2` (`99 / 40000 > 3 / 1600`) yet stays strictly inside
    Two-Doubling Remedy `R_2 = 3087 / 640000` for all `m : ℕ`, complete with convergent
    holomorphic source functionals and physical gap `Δ_{R_2} = 13 / (320 * M_UV * a_UV) > 0`. -/
theorem infinite_dim_remedy_R2_holo_witness
    (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℝ) (hM : 0 < M_UV) :
    ∃ H : RemedyR2HolomorphicHypotheses a_UV ha M_UV hM,
      ((3 : ℝ) / 1600 < ∑ j ∈ Finset.range 2, H.ε j) ∧
      ¬ FiniteDimensional ℝ (OSHilbert H.D) ∧
      (∀ n : ℕ, ∃ L_n : ℂ, Tendsto (fun m : ℕ ↦ iteratedDeriv n (H.Φ_src m) 0) atTop (𝓝 L_n)) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert H.D, ⟪osVacuum H.D, ψ⟫ = 0 →
        ‖osSemigroup H.D t ψ‖ ≤
          Real.exp (-(((13 : ℝ) / (320 * M_UV * a_UV))) * t) * ‖ψ‖) := by
  set ε0 : ℕ → ℝ := fun j ↦ ((33 : ℝ) / 10000) * (1 / 2 : ℝ) ^ (j + 1)
  set A0 : ℕ → ℝ := fun m ↦ ((4913 : ℝ) / 640000) + ∑ j ∈ Finset.range m, ε0 j
  have hε0_nn : ∀ j : ℕ, 0 ≤ ε0 j := fun j ↦ by dsimp only [ε0]; positivity
  have hε0_sum_le : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε0 j) ≤ (33 : ℝ) / 10000 := by
    intro m
    have hgeom : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (1 - 1 / 2) =
        1 - (1 / 2 : ℝ) ^ m := by
      have := geom_sum_mul_neg (1 / 2 : ℝ) m
      linarith
    have hsum2 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ 2 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
    have hrew : (∑ j ∈ Finset.range m, ε0 j) =
        ((33 : ℝ) / 20000) * (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) := by
      dsimp only [ε0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hrew]
    linarith
  have hε0_R2 : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε0 j) ≤ (3087 : ℝ) / 640000 :=
    fun m ↦ le_trans (hε0_sum_le m) (by norm_num)
  have hA0_lo : ∀ m : ℕ, ((4913 : ℝ) / 640000) ≤ A0 m := by
    intro m
    dsimp only [A0]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hε0_nn j]
  have hA0_hi : ∀ m : ℕ, A0 m ≤ 1 / 80 := by
    intro m
    dsimp only [A0]
    linarith [hε0_R2 m]
  set c_top : ℝ := Real.log (1 / (68 * ((4913 : ℝ) / 640000)))
  have hc_top_ge : (13 / 80 : ℝ) ≤ c_top := by
    have hge : (80 / 68 : ℝ) ≤ 1 / (68 * ((4913 : ℝ) / 640000)) := by norm_num
    exact le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hge)
  have hc_top_pos : 0 < c_top := lt_of_lt_of_le (by norm_num) hc_top_ge
  set μ : ℝ := c_top / (4 * M_UV * a_UV)
  have hμ_pos : 0 < μ := div_pos hc_top_pos (by positivity)
  set D0 : OSData (ℕ →₀ ℝ) := finsuppMassiveOSData μ hμ_pos.le
  set Δlat0 : ℕ → ℝ := fun m ↦ Real.log (1 / (68 * A0 m)) / (4 * (13 : ℝ) ^ m * M_UV)
  have hconn_eq : ∀ (x : ℕ →₀ ℝ) (s : ℝ),
      D0.S x (D0.shift s x) - (D0.S x D0.u0) ^ 2 =
        ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
    intro x s
    have hSu0 : D0.S x D0.u0 = x 0 := by
      change finsuppL2Bilin x (Finsupp.single 0 1) = x 0
      rw [finsuppL2Bilin_apply]
      have hite : (∑ k ∈ x.support, x k * (Finsupp.single 0 (1 : ℝ)) k) =
          ∑ k ∈ x.support, if k = 0 then x 0 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, mul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rw [hite, Finset.sum_ite_eq']
      by_cases h0 : 0 ∈ x.support
      · simp [h0]
      · simp [h0, Finsupp.notMem_support_iff.mp h0]
    change finsuppL2Bilin x (finsuppDiagShift μ s x) - (D0.S x D0.u0) ^ 2 = _
    rw [hSu0, finsuppL2Bilin_apply]
    have hterms : (∑ k ∈ x.support, x k * finsuppDiagShift μ s x k) =
        ∑ k ∈ x.support, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [finsuppDiagShift_eval]
      ring
    rw [hterms]
    by_cases h0 : 0 ∈ x.support
    · rw [← Finset.add_sum_erase _ _ h0]
      simp [sq]
    · rw [Finset.erase_eq_of_notMem h0]
      have hx0 : x 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hx0]
  have hconn_bound : ∀ (x : ℕ →₀ ℝ) {s : ℝ}, 0 ≤ s →
      |D0.S x (D0.shift s x) - (D0.S x D0.u0) ^ 2| ≤ (D0.S x x) * Real.exp (-μ * s) := by
    intro x s hs
    rw [hconn_eq]
    have hnn : 0 ≤ ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    calc ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ))
        ≤ ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-μ * s) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
            exact_mod_cast this
          have hexp : Real.exp (-s * ((k : ℝ) * μ)) ≤ Real.exp (-μ * s) := by
            rw [Real.exp_le_exp]
            have hkμ : μ ≤ (k : ℝ) * μ := by nlinarith [hμ_pos.le, hk1]
            have hsmul : s * μ ≤ s * ((k : ℝ) * μ) := mul_le_mul_of_nonneg_left hkμ hs
            linarith
          exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ ≤ ∑ k ∈ x.support, (x k) ^ 2 * Real.exp (-μ * s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 x.support) ?_
          intro k _ _
          exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      _ = (D0.S x x) * Real.exp (-μ * s) := by
          rw [← Finset.sum_mul]
          congr 1
          change (∑ k ∈ x.support, (x k) ^ 2) = finsuppL2Bilin x x
          rw [finsuppL2Bilin_apply]
          exact Finset.sum_congr rfl fun k _ ↦ sq (x k)
  let H : RemedyR2HolomorphicHypotheses a_UV ha M_UV hM :=
    { E := ℕ →₀ ℝ
      D := D0
      β := fun _ ↦ 0
      Δlat := Δlat0
      A := A0
      ε := ε0
      hA_pos := fun m ↦ lt_of_lt_of_le (by norm_num) (hA0_lo m)
      hA0 := by dsimp only [A0]; simp
      hε_sum := hε0_R2
      hR3 := fun m _ ↦ by
        dsimp only [A0]
        rw [Finset.sum_range_succ]
        linarith
      hGap_lat := fun _ ↦ le_rfl
      ρ_src := 1
      hρ_src := zero_lt_one
      Φ_src := fun m τ ↦ Complex.exp (τ / 4) + ((1 / 2 : ℂ) ^ m) * τ
      ε_src := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
      hΦ_src := fun m ↦ by
        have hd : Differentiable ℂ (fun τ : ℂ ↦ Complex.exp (τ / 4) + ((1 / 2 : ℂ) ^ m) * τ) :=
          (Complex.differentiable_exp.comp (differentiable_id.div_const 4)).add
            ((differentiable_const _).mul differentiable_id)
        exact hd.diffContOnCl
      hsphere_src := fun m τ hτ ↦ by
        have htnorm : ‖τ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hτ
        have hdiff : (Complex.exp (τ / 4) + ((1 / 2 : ℂ) ^ (m + 1)) * τ) -
            (Complex.exp (τ / 4) + ((1 / 2 : ℂ) ^ m) * τ) =
            -((1 / 2 : ℂ) ^ (m + 1)) * τ := by
          rw [pow_succ]
          ring
        rw [hdiff, norm_mul, norm_neg, htnorm, mul_one, norm_pow]
        norm_num
      hε_src_sum := by
        have hg : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
        refine hg.congr fun m ↦ ?_
        rw [pow_succ]
        ring
      Clat := fun x m R ↦
        D0.S x (D0.shift ((a_UV / (13 : ℝ) ^ m) * (R : ℝ)) x) - (D0.S x D0.u0) ^ 2
      K := fun x ↦ D0.S x x
      hK_nonneg := fun x ↦ D0.S_nonneg x
      hClat_bound := fun x m R ↦ by
        have hs : 0 ≤ (a_UV / (13 : ℝ) ^ m) * (R : ℝ) := by positivity
        have hb := hconn_bound x hs
        have hA_ge : 68 * ((4913 : ℝ) / 640000) ≤ 68 * A0 m :=
          mul_le_mul_of_nonneg_left (hA0_lo m) (by norm_num)
        have hA_pos : 0 < 68 * A0 m :=
          lt_of_lt_of_le (by norm_num) hA_ge
        have hinv_le : 1 / (68 * A0 m) ≤ 1 / (68 * ((4913 : ℝ) / 640000)) :=
          one_div_le_one_div_of_le (by norm_num) hA_ge
        have hlog_le : Real.log (1 / (68 * A0 m)) ≤ c_top :=
          Real.log_le_log (div_pos zero_lt_one hA_pos) hinv_le
        have hΔ_le : Δlat0 m ≤ μ * (a_UV / (13 : ℝ) ^ m) := by
          have hrhs : μ * (a_UV / (13 : ℝ) ^ m) = c_top / (4 * (13 : ℝ) ^ m * M_UV) := by
            dsimp only [μ]
            have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
            field_simp [ha.ne', hM.ne', h13]
          rw [hrhs]
          exact div_le_div_of_nonneg_right hlog_le (by positivity)
        have hexp_le : Real.exp (-μ * ((a_UV / (13 : ℝ) ^ m) * (R : ℝ))) ≤
            Real.exp (-Δlat0 m * (R : ℝ)) := by
          rw [Real.exp_le_exp]
          have hmul := mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg R)
          linarith
        exact le_trans hb (mul_le_mul_of_nonneg_left hexp_le (D0.S_nonneg x))
      hClat_limit := fun x {t} _ht R hR_tend ↦ by
        have hcont : Continuous (fun s : ℝ ↦ D0.S x (D0.shift s x) - (D0.S x D0.u0) ^ 2) := by
          simp_rw [hconn_eq]
          exact continuous_finsetSum _ fun k _ ↦ by fun_prop
        exact (hcont.tendsto t).comp hR_tend
      basisVec := fun k ↦ Finsupp.single k 1
      hbasis_orthonormal := finsuppL2Bilin_single
      specWeight := fun n ↦ (1 / 2 : ℝ) ^ n
      specEnergy := fun n ↦ if n = 0 then 0 else ((n : ℝ) * μ)
      hspec_nonneg := fun n ↦ by positivity
      hspec_sum := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      hspec_E0 := by simp
      hspec_gap := fun n hn ↦ by
        have hne : n ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hΔ_le_μ : ((13 : ℝ) / (320 * M_UV * a_UV)) ≤ μ := by
          have h1 : (13 : ℝ) / (320 * M_UV * a_UV) = (13 / 80 : ℝ) / (4 * M_UV * a_UV) := by ring
          rw [h1]
          exact div_le_div_of_nonneg_right hc_top_ge (by positivity)
        calc ((13 : ℝ) / (320 * M_UV * a_UV))
            ≤ μ := hΔ_le_μ
          _ = 1 * μ := (one_mul μ).symm
          _ ≤ (n : ℝ) * μ := mul_le_mul_of_nonneg_right hn1 hμ_pos.le
      G_uv := fun r ↦ if r ≤ 0 then 0 else r ^ (-8 : ℤ) * (Real.log (1 / r)) ^ (-2 : ℤ)
      c0_uv := 1
      hc0_pos := zero_lt_one
      huv_asymp := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
          with r (hr0 : 0 < r) (hr1 : r < 1)
        have hnot_le : ¬ r ≤ 0 := not_le.mpr hr0
        have h1r : 1 < 1 / r := (one_lt_div hr0).mpr hr1
        have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos h1r
        simp only [hnot_le, ↓reduceIte, zpow_neg, zpow_ofNat]
        field_simp }
  have hweld := continuum_wightman_weld_remedy_R2 a_UV ha M_UV hM H
  have hexceed_R1 : (3 : ℝ) / 1600 < ∑ j ∈ Finset.range 2, H.ε j := by
    change (3 : ℝ) / 1600 < ∑ j ∈ Finset.range 2, ε0 j
    norm_num [ε0, Finset.sum_range_succ]
  exact ⟨H, hexceed_R1, hweld.2.2.2.2.2.1, hweld.2.2.1,
    fun {t} ht ψ hψ ↦ (hweld.2.2.2.1 ht ψ hψ).1⟩

#print axioms holomorphic_disk_schwarz_step
#print axioms holomorphic_two_rung_swap_defect_contraction
#print axioms holomorphic_source_iteratedDeriv_step
#print axioms holomorphic_source_cauchy_convergence
#print axioms continuum_gap_along_decimation13_remedy_R2
#print axioms continuum_wightman_weld_remedy_R2
#print axioms infinite_dim_remedy_R2_holo_witness

end

end Aperanton
