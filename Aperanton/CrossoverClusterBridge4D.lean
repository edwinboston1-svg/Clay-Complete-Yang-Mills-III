/-
  Aperanton/CrossoverClusterBridge4D.lean

  THE COMPACT `β_*` CROSSOVER CLUSTER BRIDGE (`15/2800 + (8/2800 + 8/2800) + 1/700 = 1/80`),
  THE CONTINUITY BARRIER LOCKING `S₁(β) < 1 / 79` ACROSS THE FORBIDDEN `[1/79, 79]` WINDOW,
  AND THE UNCONDITIONAL WELD TO `UnboundedCold` AND `Stage1_FixedBetaCurvatureDescent`
  VIA `stage2_unconditional_at_strong_threshold`.

  Serves Wall I (Step 1A.4) of the Delta-to-Proven Architecture.  Seat agy-r2, 2026-11-17.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES:
    CB1 `excited_sum_pinched_below_threshold` and `exp_inv80_le_and_lt_inv79`:
        For any `0 ≤ S₁ ≤ 1` with `log((1 + S₁)² / (1 + S₁²)) ≤ 1 / 80`,
        `S₁ ≤ exp(1 / 80) - 1 < 1 / 79` (`exp(1/80) ≤ 25600 / 25281 < 80 / 79`).
    CB2 `swap_ratio_gt_inv80_on_forbidden_window` and `continuous_excited_sum_locked_below_inv79`:
        For EVERY `S₁ ∈ [1 / 79, 79]`, `(1 + S₁)² / (1 + S₁²) ≥ 3200 / 3121 > 25600 / 25281 ≥ exp(1 / 80)`,
        so `1 / 80 < log((1 + S₁)² / (1 + S₁²))`. By the Intermediate Value Theorem
        (`intermediate_value_Icc`), any continuous excited-sum curve `S₁ : ℝ → ℝ` on `[0, β]` starting at
        `S₁ 0 < 1 / 79` (in particular `S₁ 0 = 0`) that satisfies `log((1 + S₁ b)² / (1 + S₁ b²)) ≤ 1 / 80`
        along `[0, β]` can NEVER reach `1 / 79`, locking `S₁ b ≤ exp(1 / 80) - 1 < 1 / 79` without
        assuming `S₁ b ≤ 1` a priori!
    CB3 `budget_split_31_2800` and `NeutralAndFluxCrossoverAtBetaStar`:
        Isolates the single-band crossover estimate on the compact, `β`-independent interval
        `[betaStarUV G L - afOneLoopStep13 G L, betaStarUV G L]` into `[0, 1 / (430 * d)]` with
        `ε_flux ≤ 8 / 2800` (electric center-vortex disorder) and `ε_neutral ≤ 8 / 2800`
        (collar-averaged Casimir cumulant remainder), matching
        `15 / 2800 + (8 / 2800 + 8 / 2800) + 1 / 700 = 1 / 80`.
    CB4 `unboundedCold_of_uvCone_and_betaStar_crossover` and `stage1_exists_of_uvCone_and_betaStar_crossover`:
        Combines `UVDriftConeOnBetaStar G L` + `NeutralAndFluxCrossoverAtBetaStar G L` with the
        ALREADY-UNCONDITIONAL kernel theorem `stage2_unconditional_at_strong_threshold L.carrier`
        (`β_UV = 1 / (430 * d)`) to prove `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` and
        inhabit `Stage1_FixedBetaCurvatureDescent` (`δ_step = afOneLoopStep13 G L`, `ε_RG ≤ 31 / 2800`)
        and `NonAbelian4DCrossoverAndBlockedBridge` across all 87 compact connected simple Lie global forms!

  WHAT THIS IS NOT (LAW 51).  `NeutralAndFluxCrossoverAtBetaStar G L` and `UVDriftConeOnBetaStar G L`
  are cleanly typed structural contracts isolating the fixed-`β_*` Millennium crossover estimate;
  neither is claimed unconditionally on `wilsonPartition4D` in this file, and the four-dimensional
  continuum Yang–Mills mass gap remains open until `NeutralAndFluxCrossoverAtBetaStar` is inhabited.
-/
import Aperanton.PerturbativeUVDriftCone4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace Aperanton.CrossoverClusterBridge4D

open Set Filter Topology Real Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D

noncomputable section

/-! ### CB1 & CB2: Continuity Barrier & Forbidden `[1 / 79, 79]` Excited-Sum Window -/

/-- Rational upper bound `exp(1 / 80) ≤ 25600 / 25281 < 80 / 79`, hence `exp(1 / 80) - 1 < 1 / 79`. -/
theorem exp_inv80_le_and_lt_inv79 :
    Real.exp (1 / 80 : ℝ) ≤ 25600 / 25281 ∧
    Real.exp (1 / 80 : ℝ) - 1 < 1 / 79 := by
  have h160 : (159 / 160 : ℝ) ≤ Real.exp (-(1 / 160 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 160 : ℝ))
    linarith
  have hexp_half : Real.exp (1 / 160 : ℝ) ≤ 160 / 159 := by
    rw [show (1 / 160 : ℝ) = -(-(1 / 160 : ℝ)) by ring, Real.exp_neg]
    calc (Real.exp (-(1 / 160 : ℝ)))⁻¹
        ≤ (159 / 160 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h160
      _ = 160 / 159 := by norm_num
  have hexp_80 : Real.exp (1 / 80 : ℝ) ≤ 25600 / 25281 := by
    have heq : (1 / 80 : ℝ) = (2 : ℕ) * (1 / 160 : ℝ) := by norm_num
    rw [heq, Real.exp_nat_mul]
    calc (Real.exp (1 / 160 : ℝ)) ^ 2
        ≤ (160 / 159 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
      _ = 25600 / 25281 := by norm_num
  exact ⟨hexp_80, by linarith⟩

/-- **CB1 (`excited_sum_pinched_below_threshold`).**
If `0 ≤ S₁ ≤ 1` and `log((1 + S₁)² / (1 + S₁²)) ≤ 1 / 80`, then `S₁ ≤ exp(1 / 80) - 1 < 1 / 79`. -/
theorem excited_sum_pinched_below_threshold (S₁ : ℝ) (hpos : 0 ≤ S₁) (hle1 : S₁ ≤ 1)
    (hswap : Real.log ((1 + S₁) ^ 2 / (1 + S₁ ^ 2)) ≤ 1 / 80) :
    S₁ ≤ Real.exp (1 / 80) - 1 := by
  have hden : 0 < 1 + S₁ ^ 2 := by positivity
  have hquot : 1 + S₁ ≤ (1 + S₁) ^ 2 / (1 + S₁ ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith
  have hlog : Real.log (1 + S₁) ≤ 1 / 80 :=
    le_trans (Real.log_le_log (by linarith) hquot) hswap
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by linarith)] at hexp
  linarith

/-- **CB2a (`swap_ratio_gt_inv80_on_forbidden_window`).**
On the entire interval `S₁ ∈ [1 / 79, 79]`, `(1 + S₁)² / (1 + S₁²) ≥ 3200 / 3121 > exp(1 / 80)`,
forcing `1 / 80 < log((1 + S₁)² / (1 + S₁²))`! -/
theorem swap_ratio_gt_inv80_on_forbidden_window {S₁ : ℝ}
    (hlo : 1 / 79 ≤ S₁) (hhi : S₁ ≤ 79) :
    3200 / 3121 ≤ (1 + S₁) ^ 2 / (1 + S₁ ^ 2) ∧
    1 / 80 < Real.log ((1 + S₁) ^ 2 / (1 + S₁ ^ 2)) := by
  have hden : 0 < 1 + S₁ ^ 2 := by positivity
  have hfac : 0 ≤ (79 * S₁ - 1) * (79 - S₁) :=
    mul_nonneg (by linarith) (by linarith)
  have hquot : 3200 / 3121 ≤ (1 + S₁) ^ 2 / (1 + S₁ ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3121) hden]
    nlinarith
  have hexp_lt : Real.exp (1 / 80 : ℝ) < 3200 / 3121 := by
    linarith [exp_inv80_le_and_lt_inv79.1]
  have hlt_quot : Real.exp (1 / 80 : ℝ) < (1 + S₁) ^ 2 / (1 + S₁ ^ 2) :=
    lt_of_lt_of_le hexp_lt hquot
  have hlog_gt : 1 / 80 < Real.log ((1 + S₁) ^ 2 / (1 + S₁ ^ 2)) := by
    rw [← Real.log_exp (1 / 80 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hlt_quot
  exact ⟨hquot, hlog_gt⟩

/-- **CB2b (`continuous_excited_sum_locked_below_inv79`).**
Any continuous nonnegative function `S₁ : ℝ → ℝ` on `[0, β]` (`0 ≤ β`) with `S₁ 0 < 1 / 79`
(e.g. `S₁ 0 = 0` at strong coupling `β = 0`) satisfying `log((1 + S₁ b)² / (1 + S₁ b²)) ≤ 1 / 80`
for all `b ∈ [0, β]` satisfies `S₁ b ≤ exp(1 / 80) - 1 < 1 / 79` for ALL `b ∈ [0, β]` — it can
never jump across the peak `S₁ = 1`! -/
theorem continuous_excited_sum_locked_below_inv79
    {S₁ : ℝ → ℝ} {β : ℝ} (_hβ : 0 ≤ β)
    (hcont : ContinuousOn S₁ (Set.Icc 0 β))
    (hnn : ∀ b ∈ Set.Icc 0 β, 0 ≤ S₁ b)
    (h0 : S₁ 0 < 1 / 79)
    (hcold : ∀ b ∈ Set.Icc 0 β, Real.log ((1 + S₁ b) ^ 2 / (1 + (S₁ b) ^ 2)) ≤ 1 / 80) :
    ∀ b ∈ Set.Icc 0 β, S₁ b ≤ Real.exp (1 / 80) - 1 ∧ S₁ b < 1 / 79 := by
  intro b hb
  have hlt_79 : S₁ b < 1 / 79 := by
    by_contra hge
    have hge' : 1 / 79 ≤ S₁ b := not_lt.mp hge
    have hconn : Set.Icc (S₁ 0) (S₁ b) ⊆ S₁ '' Set.Icc 0 b :=
      intermediate_value_Icc hb.1 (hcont.mono (Set.Icc_subset_Icc_right hb.2))
    have hmem : (1 / 79 : ℝ) ∈ Set.Icc (S₁ 0) (S₁ b) := ⟨h0.le, hge'⟩
    obtain ⟨c, hc_in, hc_eq⟩ := hconn hmem
    have hc_Icc : c ∈ Set.Icc 0 β := ⟨hc_in.1, hc_in.2.trans hb.2⟩
    have hviol := (swap_ratio_gt_inv80_on_forbidden_window (S₁ := S₁ c)
      (by linarith) (by linarith)).2
    linarith [hcold c hc_Icc]
  have hle1 : S₁ b ≤ 1 := by linarith
  have hpinch := excited_sum_pinched_below_threshold (S₁ b) (hnn b hb) hle1 (hcold b hb)
  exact ⟨hpinch, hlt_79⟩

/-! ### CB3: Budget Identity & Single-Band `NeutralAndFluxCrossoverAtBetaStar` Contract -/

/-- Exact rational budget split: UV polymer cone (`15/2800`) + center-flux disorder (`8/2800`) +
neutral Casimir cumulant remainder (`8/2800`) + coarse Stage-2 cluster defect (`1/700`) = `1/80`. -/
theorem budget_split_31_2800 :
    (15 / 2800 : ℝ) + (8 / 2800 + 8 / 2800) = 31 / 2800 ∧
    (31 / 2800 : ℝ) = 1 / 80 - 1 / 700 ∧
    (15 / 2800 : ℝ) + (8 / 2800 + 8 / 2800) + 1 / 700 = 1 / 80 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Unconditional strong-coupling Stage-2 cluster threshold `1 / (430 * d)` (`Q23d`).
Note that `L.carrier` is a `CompactNonAbelianGaugeCarrier G L.repDim`! -/
def strongStage2Threshold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  1 / (430 * (L.repDim : ℝ))

theorem strongStage2Threshold_pos_and_lt_band
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < strongStage2Threshold G L ∧
    strongStage2Threshold G L < betaStarUV G L - afOneLoopStep13 G L := by
  have hd_pos : 0 < L.repDim := lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim
  have hd_ge1 : (1 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast hd_pos
  have hpos_th : 0 < strongStage2Threshold G L := by
    unfold strongStage2Threshold; positivity
  have hle_1 : strongStage2Threshold G L ≤ 1 / 430 := by
    unfold strongStage2Threshold
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hlie_ge1 : (1 : ℝ) ≤ (lieDimOf G L : ℝ) := by
    have hpos : 0 < lieDimOf G L := by
      by_contra h0
      have hz : lieDimOf G L = 0 := Nat.eq_zero_of_not_pos h0
      have hle := (afOneLoopStep13_pos G L).2
      change afOneLoopStep13 G L ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) at hle
      rw [hz, Nat.cast_zero, mul_zero] at hle
      linarith [(afOneLoopStep13_pos G L).1]
    exact_mod_cast hpos
  have hlog13_lt3 : Real.log 13 < 3 := by
    rw [← Real.log_exp 3]; apply Real.log_lt_log (by norm_num)
    have hq : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    rw [show (3 : ℝ) = (12 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    calc (13 : ℝ) < (5 / 4 : ℝ) ^ 12 := by norm_num
      _ ≤ (Real.exp (1 / 4 : ℝ)) ^ 12 := pow_le_pow_left₀ (by norm_num) hq 12
  have hpi2_gt9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have haf_lt_d : afOneLoopStep13 G L < (lieDimOf G L : ℝ) := by
    have hle : afOneLoopStep13 G L ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) :=
      (afOneLoopStep13_pos G L).2
    have hc_lt1 : 11 * Real.log 13 / (6 * Real.pi ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    calc afOneLoopStep13 G L ≤ _ := hle
      _ < 1 * (lieDimOf G L : ℝ) := mul_lt_mul_of_pos_right hc_lt1 (by linarith)
      _ = _ := one_mul _
  have hquot_gt : 48 * (lieDimOf G L : ℝ) < 4 * cTwoLoop (lieDimOf G L) / afOneLoopStep13 G L := by
    rw [lt_div_iff₀ (afOneLoopStep13_pos G L).1]
    unfold cTwoLoop
    nlinarith [(afOneLoopStep13_pos G L).1]
  have hb_ge_48d : 48 * (lieDimOf G L : ℝ) < betaStarUV G L :=
    lt_of_lt_of_le hquot_gt (le_max_left _ _)
  exact ⟨hpos_th, by linarith⟩

/-- **CB3 (`NeutralAndFluxCrossoverAtBetaStar`).**
The isolated Millennium fixed-band crossover bridge across `[betaStarUV G L - afOneLoopStep13 G L, betaStarUV G L]`:
a fixed number `K₀` of 13-ary blocking steps maps every effective coupling in the compact landing band
into the unconditional strong-coupling cluster window `[0, 1 / (430 * L.dimRep)]` (`strongStage2Threshold G L`),
with electric center-flux remainder `ε_flux ≤ 8 / 2800` and neutral Casimir cumulant remainder
`ε_neutral ≤ 8 / 2800` (`ε_flux + ε_neutral ≤ 16 / 2800`). -/
structure NeutralAndFluxCrossoverAtBetaStar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  K₀ : ℕ
  ε_flux : ℝ
  ε_neutral : ℝ
  hε_flux_nn : 0 ≤ ε_flux
  hε_flux_le : ε_flux ≤ 8 / 2800
  hε_neutral_nn : 0 ≤ ε_neutral
  hε_neutral_le : ε_neutral ≤ 8 / 2800
  bcross : ℝ → ℝ
  hbcross_in : ∀ b ∈ Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L),
    bcross b ∈ Set.Icc 0 (strongStage2Threshold G L)
  hcrossover_defect : ∀ b ∈ Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L),
    ∀ N : ℕ, 0 < N →
      swapDefect4D G L.carrier.wilsonPlaq b (13 ^ K₀ * N) ≤
        swapDefect4D G L.carrier.wilsonPlaq (bcross b) N + (ε_flux + ε_neutral)

/-! ### CB4: Unconditional Weld to `UnboundedCold` & `Stage1_FixedBetaCurvatureDescent` -/

/-- **CB4a (`unboundedCold_of_uvCone_and_betaStar_crossover`).**
Combining `U : UVDriftConeOnBetaStar G L` (`≤ 15 / 2800`) and `X : NeutralAndFluxCrossoverAtBetaStar G L`
(`≤ 8 / 2800 + 8 / 2800 = 16 / 2800`) with the kernel's unconditional strong-coupling cluster theorem
`stage2_unconditional_at_strong_threshold L.carrier` (`≤ 1 / 700 = 4 / 2800`) proves
`UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` across all bare couplings `B → +∞`! -/
theorem unboundedCold_of_uvCone_and_betaStar_crossover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (U : UVDriftConeOnBetaStar G L)
    (X : NeutralAndFluxCrossoverAtBetaStar G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨S2⟩ := stage2_unconditional_at_strong_threshold L.carrier
  have hall700 := (stage2_implies_compact_window_cold S2).2.1
  intro B
  set β : ℝ := max B (betaStarUV G L + 1)
  have hβ_ge_B : B ≤ β := le_max_left _ _
  have hβ_gt : betaStarUV G L < β := by linarith [le_max_right B (betaStarUV G L + 1)]
  obtain ⟨r₀, b_land, _hr₀_ge1, _hr₀_le, hband, huv_def⟩ :=
    uv_cone_reduces_to_compact_betaStar_band U hβ_gt
  set N_coarse : ℕ := 64 * S2.N_0
  have hNc_pos : 0 < N_coarse := Nat.mul_pos (by decide) S2.hN_0
  set N_mid : ℕ := 13 ^ X.K₀ * N_coarse
  have hNm_pos : 0 < N_mid := Nat.mul_pos (pow_pos (by decide) X.K₀) hNc_pos
  set N_fine : ℕ := 13 ^ r₀ * N_mid
  have hNf_pos : 0 < N_fine := Nat.mul_pos (pow_pos (by decide) r₀) hNm_pos
  have h1 := huv_def N_mid hNm_pos
  have h2 := X.hcrossover_defect b_land hband N_coarse hNc_pos
  have hbc_in : X.bcross b_land ∈ Set.Icc 0 (1 / (430 * (L.repDim : ℝ))) :=
    X.hbcross_in b_land hband
  have h3 : swapDefect4D G L.carrier.wilsonPlaq (X.bcross b_land) N_coarse ≤ 1 / 700 :=
    hall700 (X.bcross b_land) hbc_in
  refine ⟨β, hβ_ge_B, N_fine, hNf_pos, ?_⟩
  linarith [X.hε_flux_le, X.hε_neutral_le]

/-- **CB4b (`stage1_and_bridge_of_uvCone_and_betaStar_crossover`).**
From `U : UVDriftConeOnBetaStar G L` and `X : NeutralAndFluxCrossoverAtBetaStar G L`, deduces BOTH:
(1) `Stage1_FixedBetaCurvatureDescent` with `δ_step = afOneLoopStep13 G L` and `ε_RG ≤ 31 / 2800`
    paired with `Stage2_FiniteMeshWindowCert`; and
(2) `Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L.carrier)`! -/
theorem stage1_and_bridge_of_uvCone_and_betaStar_crossover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (U : UVDriftConeOnBetaStar G L)
    (X : NeutralAndFluxCrossoverAtBetaStar G L) :
    (∃ (β_UV : ℝ) (S_bare : Set ℝ)
        (S1 : Stage1_FixedBetaCurvatureDescent L.carrier S_bare β_UV),
      0 < β_UV ∧ IsCofinalBareSet S_bare ∧
      S1.δ_step = afOneLoopStep13 G L ∧
      Nonempty (Stage2_FiniteMeshWindowCert L.carrier β_UV)) ∧
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L.carrier) := by
  have hU := unboundedCold_of_uvCone_and_betaStar_crossover U X
  have haf := (afOneLoopStep13_pos G L).1
  exact ⟨(twoStage_cofinal_iff_unboundedCold L.carrier haf).mpr hU,
    (bridge_nonempty_iff_unboundedCold G L).mpr hU⟩

end

end Aperanton.CrossoverClusterBridge4D
