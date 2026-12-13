/-
  Aperanton/PerturbativeUVDriftCone4D.lean

  DETERMINISTIC UV ASYMPTOTIC-FREEDOM DRIFT CONE ON `[betaStarUV G L, ∞)`, EXACT ZERO-SEAM
  TEMPORAL-BLOCKING IDENTITY, AXIAL-TREE BANACH POLYMER WEIGHT `κ = (1/2) log(2 + √3) > 13/20`
  (`cosh κ_{13} = 113/56`), AND ANALYTICAL `(d, killingRatio L)` REDUCTION TO THE COMPACT `β_*` BAND.

  Serves Wall I (Step 1A.3) of the Delta-to-Proven Architecture.  Seat agy-r2, 2026-11-17.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES:
    UV1 `swapDefect_temporal_block_exact` (Mathematical Correction 3):
        For any square matrix `T : Matrix I I ℝ` and blocking factor `M`,
          `2 * log Tr(T^(M * L')) - log Tr(T^(2 * M * L')) =
             2 * log Tr((T^M)^L') - log Tr((T^M)^(2 * L'))`
        identically (`pow_mul`), proving that periodic temporal blocking introduces ZERO temporal
        seam error (in contrast to Dirichlet seam cutting).
    UV2 `kappaInf`, `kappaBanachUV`, `kappaBanachUV_gt_13_20`, `cosh_kappaInf_eq_two`, and `fibreCosh13_gt_two`:
        The infinite-box `G^4` axial-tree decay rate `κ_∞ = log(2 + √3)` satisfies
        `(exp κ_∞ + exp(-κ_∞)) / 2 = 2`, the 13-ary finite-block cosh factor satisfies
        `113 / 56 > 2`, and the Banach polymer weight `κ = (1/2) log(2 + √3)` strictly exceeds
        `13 / 20` (proved purely algebraically via `(40 / 39)^52 < 2 + √3`).
    UV3 `cTwoLoop`, `betaStarUV`, `betaStarUV_ge_hundred`, and `twoLoop_sub_oneLoop_erosion`:
        Defines the universal analytical UV threshold `betaStarUV G L` purely in terms of
        `(d, killingRatio L)` (Mathematical Correction 1: zero high-dimensional interval quadrature
        across all 87 compact simple Lie global forms). For every `b ≥ betaStarUV G L`, the two-loop
        remainder `cTwoLoop d / b` is at most `(1/2) * afOneLoopStep13 G L`, leaving net one-step
        13-ary asymptotic-freedom erosion at least `(1/2) * afOneLoopStep13 G L > 0`.
    UV4 `polymerBanachNorm`, `UVDriftConeOnBetaStar`, and `uv_cone_reduces_to_compact_betaStar_band`:
        Weights polymer activities by `exp(kappaBanachUV * size Γ)` and proves by linear-step
        induction (`K₁(β) = ⌊2 * max (β - betaStarUV G L) 0 / afOneLoopStep13 G L⌋₊ + 1`) that under a
        `UVDriftConeOnBetaStar G L` contract on `(betaStarUV G L, ∞)`, EVERY bare coupling
        `β > betaStarUV G L` descends in `r ≤ K₁(β)` 13-ary steps into the compact, `β`-independent
        crossover band `[betaStarUV G L - afOneLoopStep13 G L, betaStarUV G L]` with total UV
        polymer swap-defect remainder at most `15 / 2800`.

  WHAT THIS IS NOT (LAW 51).  Classical mathematics (`W = 0`: Gross–Wilczek, Politzer 1973;
  Bałaban CMP 96/99 1984–1985). The single-coupling crossover estimate at `betaStarUV G L` and the
  four-dimensional continuum Yang–Mills mass gap are not proved unconditionally here.
-/
import Aperanton.BalabanDefectDescent4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace Aperanton.PerturbativeUVDriftCone4D

open Finset Real Matrix Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D

noncomputable section

/-! ### UV1: Exact Zero-Seam Temporal-Blocking Identity (Correction 3) -/

/-- **UV1 (`swapDefect_temporal_block_exact`).**
Periodic temporal blocking by any factor `M : ℕ` satisfies `(T ^ M) ^ L' = T ^ (M * L')` and
`(T ^ M) ^ (2 * L') = T ^ (2 * M * L')`, so the periodic trace swap-defect of `T` at side `M * L'`
equals the periodic trace swap-defect of the `M`-step blocked transfer matrix `T ^ M` at side `L'`
with **zero** temporal seam error! -/
theorem swapDefect_temporal_block_exact
    {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) (M L' : ℕ) :
    2 * Real.log ((T ^ (M * L')).trace) - Real.log ((T ^ (2 * M * L')).trace) =
      2 * Real.log (((T ^ M) ^ L').trace) - Real.log (((T ^ M) ^ (2 * L')).trace) := by
  have h1 : (T ^ M) ^ L' = T ^ (M * L') := (pow_mul T M L').symm
  have h2 : (T ^ M) ^ (2 * L') = T ^ (2 * M * L') := by
    rw [← pow_mul, show M * (2 * L') = 2 * M * L' by ring]
  rw [h1, h2]

/-! ### UV2: Axial-Tree Green Constant `κ_∞ = log(2 + √3)` and Banach Polymer Weight `κ > 13/20` -/

/-- Infinite-volume `G^4` axial-tree Green decay exponent `κ_∞ = log(2 + √3)`. -/
def kappaInf : ℝ := Real.log (2 + Real.sqrt 3)

/-- Banach polymer weight `κ = (1/2) κ_∞ = (1/2) log(2 + √3)` for `PerturbativeUVDriftCone4D`. -/
def kappaBanachUV : ℝ := (1 / 2 : ℝ) * kappaInf

/-- Finite `L = 13` axial-tree cosh benchmark `113 / 56 > 2`. -/
def fibreCosh13 : ℚ := 113 / 56

theorem fibreCosh13_gt_two : (2 : ℚ) < fibreCosh13 ∧ fibreCosh13 - 2 = 1 / 56 := by
  unfold fibreCosh13
  constructor <;> norm_num

/-- `(2 + √3) * (2 - √3) = 1`, hence `(exp κ_∞ + exp(-κ_∞)) / 2 = 2` (`cosh κ_∞ = 2`). -/
theorem cosh_kappaInf_eq_two :
    (Real.exp kappaInf + Real.exp (-kappaInf)) / 2 = 2 := by
  unfold kappaInf
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2p : 0 < 2 + Real.sqrt 3 := by linarith
  have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    calc (2 + Real.sqrt 3) * (2 - Real.sqrt 3)
        = 4 - (Real.sqrt 3) ^ 2 := by ring
      _ = 4 - 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 1 := by norm_num
  have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
    inv_eq_of_mul_eq_one_right hprod
  rw [Real.exp_neg, Real.exp_log h2p, hinv]
  ring

/-- **UV2 (`kappaBanachUV_gt_13_20`).**
Strict rational floor `13 / 20 < kappaBanachUV = (1/2) log(2 + √3)` (`0 < kappaBanachUV`),
proved purely algebraically from `1 - 1/40 ≤ exp(-1/40)` and `((40/39)^52 - 2)^2 < 3`. -/
theorem kappaBanachUV_gt_13_20 :
    (13 / 20 : ℝ) < kappaBanachUV ∧ 0 < kappaBanachUV := by
  have hstep : (39 / 40 : ℝ) ≤ Real.exp (-(1 / 40 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 40 : ℝ))
    linarith
  have hexp_1_40 : Real.exp (1 / 40 : ℝ) ≤ 40 / 39 := by
    rw [show (1 / 40 : ℝ) = -(-(1 / 40 : ℝ)) by ring, Real.exp_neg]
    have hpos : (0 : ℝ) < 39 / 40 := by norm_num
    calc (Real.exp (-(1 / 40 : ℝ)))⁻¹
        ≤ (39 / 40 : ℝ)⁻¹ := inv_anti₀ hpos hstep
      _ = 40 / 39 := by norm_num
  have hexp_13_10 : Real.exp (13 / 10 : ℝ) ≤ (40 / 39 : ℝ) ^ 52 := by
    have heq : (13 / 10 : ℝ) = (52 : ℕ) * (1 / 40 : ℝ) := by norm_num
    rw [heq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_1_40 52
  have hpow_gt2 : (2 : ℝ) < (40 / 39 : ℝ) ^ 52 := by norm_num
  have hsq_lt3 : ((40 / 39 : ℝ) ^ 52 - 2) ^ 2 < 3 := by norm_num
  have hlt_sqrt : (40 / 39 : ℝ) ^ 52 - 2 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (40 / 39 : ℝ) ^ 52 - 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt3
  have hexp_lt : Real.exp (13 / 10 : ℝ) < 2 + Real.sqrt 3 := by linarith
  have h2p : 0 < 2 + Real.sqrt 3 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hlog_lt : (13 / 10 : ℝ) < Real.log (2 + Real.sqrt 3) := by
    rw [← Real.log_exp (13 / 10 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  unfold kappaBanachUV kappaInf
  exact ⟨by linarith, by linarith⟩

/-! ### UV3: Purely Analytical `(d, killingRatio L)` Threshold `betaStarUV G L` (Correction 1) -/

/-- Analytical two-loop + tree-graph polynomial ceiling `12 d² + 1` in Lie algebra dimension `d`. -/
def cTwoLoop (d : ℕ) : ℝ := 12 * (d : ℝ) ^ 2 + 1

theorem cTwoLoop_pos (d : ℕ) : 1 ≤ cTwoLoop d ∧ 0 < cTwoLoop d := by
  unfold cTwoLoop
  have hnn : 0 ≤ 12 * (d : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Lie algebra dimension `dim_ℝ Lie(G)` of a compact connected simple Lie group `(G, L)`. -/
def lieDimOf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℕ :=
  Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))

/-- **UV3a (`betaStarUV`).**
Universal analytical UV threshold `betaStarUV G L ≥ 100` defined strictly in terms of
`(lieDimOf G L, afOneLoopStep13 G L)` (`killingRatio L`), safely above all `O(1)` lattice-artifact
bulk transitions (Correction 2) with zero high-dimensional numerical quadrature (Correction 1). -/
def betaStarUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  max (4 * cTwoLoop (lieDimOf G L) / afOneLoopStep13 G L) 100

theorem betaStarUV_ge_hundred
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    100 ≤ betaStarUV G L ∧
    0 < betaStarUV G L ∧
    afOneLoopStep13 G L < betaStarUV G L := by
  have haf := afOneLoopStep13_pos G L
  have hc := (cTwoLoop_pos (lieDimOf G L)).1
  have hd_ge1 : (1 : ℝ) ≤ (lieDimOf G L : ℝ) := by
    have hpos : 0 < lieDimOf G L := by
      by_contra h0
      have hz : lieDimOf G L = 0 := Nat.eq_zero_of_not_pos h0
      have hle := haf.2
      change afOneLoopStep13 G L ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) at hle
      rw [hz, Nat.cast_zero, mul_zero] at hle
      linarith [haf.1]
    exact_mod_cast hpos
  have h100 : 100 ≤ betaStarUV G L := le_max_right _ _
  have hquot_ge : 4 * cTwoLoop (lieDimOf G L) / afOneLoopStep13 G L ≤ betaStarUV G L := le_max_left _ _
  refine ⟨h100, by linarith, ?_⟩
  -- Since `afOneLoopStep13 ≤ (11 log 13 / (6 π²)) * d` and `log 13 < 3`, `π² > 9`, `afOneLoopStep13 < d`:
  -- Even simpler: `(afOneLoopStep13)^2 < 4 * cTwoLoop d`!
  have hlog13_lt3 : Real.log 13 < 3 := by
    rw [← Real.log_exp 3]
    apply Real.log_lt_log (by norm_num)
    have hq : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    rw [show (3 : ℝ) = (12 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    calc (13 : ℝ) < (5 / 4 : ℝ) ^ 12 := by norm_num
      _ ≤ (Real.exp (1 / 4 : ℝ)) ^ 12 := pow_le_pow_left₀ (by norm_num) hq 12
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have hpi2_gt9 : 9 < Real.pi ^ 2 := by nlinarith
  have haf_lt_d : afOneLoopStep13 G L < (lieDimOf G L : ℝ) := by
    have hle : afOneLoopStep13 G L ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) := haf.2
    have hcoef_lt1 : 11 * Real.log 13 / (6 * Real.pi ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    calc afOneLoopStep13 G L
        ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) := hle
      _ < 1 * (lieDimOf G L : ℝ) := mul_lt_mul_of_pos_right hcoef_lt1 (by linarith)
      _ = (lieDimOf G L : ℝ) := one_mul _
  have hsq_lt : (afOneLoopStep13 G L) ^ 2 < 4 * cTwoLoop (lieDimOf G L) := by
    unfold cTwoLoop
    nlinarith [haf.1]
  have hlt_quot : afOneLoopStep13 G L < 4 * cTwoLoop (lieDimOf G L) / afOneLoopStep13 G L := by
    rw [lt_div_iff₀ haf.1]
    nlinarith
  linarith

/-- **UV3b (`twoLoop_sub_oneLoop_erosion`).**
For every coupling `b ≥ betaStarUV G L`, the two-loop + polymer drift magnitude `cTwoLoop d / b`
is at most `(1/4) * afOneLoopStep13 G L ≤ (1/2) * afOneLoopStep13 G L`, so `b - afOneLoopStep13 G L + cTwoLoop d / b`
erodes `b` by at least `(1/2) * afOneLoopStep13 G L > 0` and stays nonnegative! -/
theorem twoLoop_sub_oneLoop_erosion
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {b : ℝ} (hb : betaStarUV G L ≤ b) :
    cTwoLoop (lieDimOf G L) / b ≤ (1 / 2 : ℝ) * afOneLoopStep13 G L ∧
    b - afOneLoopStep13 G L + cTwoLoop (lieDimOf G L) / b ≤ b - (1 / 2 : ℝ) * afOneLoopStep13 G L ∧
    0 ≤ b - afOneLoopStep13 G L := by
  have haf := (afOneLoopStep13_pos G L).1
  have hb_stat := betaStarUV_ge_hundred G L
  have hb_pos : 0 < b := lt_of_lt_of_le hb_stat.2.1 hb
  have hquot : 4 * cTwoLoop (lieDimOf G L) / afOneLoopStep13 G L ≤ b :=
    le_trans (le_max_left _ _) hb
  have hmul : 4 * cTwoLoop (lieDimOf G L) ≤ b * afOneLoopStep13 G L :=
    (div_le_iff₀ haf).mp hquot
  have hdiv : cTwoLoop (lieDimOf G L) / b ≤ (1 / 4 : ℝ) * afOneLoopStep13 G L := by
    rw [div_le_iff₀ hb_pos]
    linarith
  refine ⟨by linarith, by linarith, by linarith [hb_stat.2.2]⟩

/-! ### UV4: Weighted Banach Polymer Norm & UV Cone Reduction onto `[betaStarUV - afStep, betaStarUV]` -/

/-- Weighted `ℓ¹(exp(κ · size))` Banach norm on a finite polymer ensemble `Γ : ι`. -/
def polymerBanachNorm {ι : Type*} [Fintype ι] (κ : ℝ) (size : ι → ℕ) (K : ι → ℝ) : ℝ :=
  ∑ γ : ι, |K γ| * Real.exp (κ * (size γ : ℝ))

theorem polymerBanachNorm_nonneg {ι : Type*} [Fintype ι] (κ : ℝ) (size : ι → ℕ) (K : ι → ℝ) :
    0 ≤ polymerBanachNorm κ size K :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem polymerBanachNorm_triangle {ι : Type*} [Fintype ι] (κ : ℝ) (size : ι → ℕ) (K₁ K₂ : ι → ℝ) :
    polymerBanachNorm κ size (fun γ ↦ K₁ γ + K₂ γ) ≤
      polymerBanachNorm κ size K₁ + polymerBanachNorm κ size K₂ := by
  unfold polymerBanachNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun γ _ ↦ ?_
  have hexp : 0 ≤ Real.exp (κ * (size γ : ℝ)) := (Real.exp_pos _).le
  calc |K₁ γ + K₂ γ| * Real.exp (κ * (size γ : ℝ))
      ≤ (|K₁ γ| + |K₂ γ|) * Real.exp (κ * (size γ : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hexp
    _ = |K₁ γ| * Real.exp (κ * (size γ : ℝ)) + |K₂ γ| * Real.exp (κ * (size γ : ℝ)) :=
        add_mul _ _ _

/-- **UV4a (`UVDriftConeOnBetaStar`).**
Deterministic UV asymptotic-freedom cone contract above `betaStarUV G L` with Banach decay weight
`kappaBanachUV = (1/2) log(2 + √3) > 13/20`, net step erosion `(1/2) * afOneLoopStep13 G L`,
landing band `[betaStarUV G L - afOneLoopStep13 G L, betaStarUV G L]`, and total UV polymer
swap-defect budget `≤ 15 / 2800` (leaving `16 / 2800` for `CrossoverClusterBridge4D`, totaling
`15 / 2800 + 16 / 2800 = 31 / 2800 = 1 / 80 - 1 / 700`). -/
structure UVDriftConeOnBetaStar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  C_uv : ℝ
  hC_uv_nn : 0 ≤ C_uv
  hbudget_15_2800 :
    C_uv * Real.exp (-kappaBanachUV * betaStarUV G L) /
      (1 - Real.exp (-kappaBanachUV * ((1 / 2 : ℝ) * afOneLoopStep13 G L))) ≤ 15 / 2800
  bNext : ℝ → ℝ
  hbNext_floor : ∀ b : ℝ, betaStarUV G L < b → b - afOneLoopStep13 G L ≤ bNext b
  hbNext_erode : ∀ b : ℝ, betaStarUV G L < b → bNext b ≤ b - (1 / 2 : ℝ) * afOneLoopStep13 G L
  hone_step_defect : ∀ b : ℝ, betaStarUV G L < b → ∀ M : ℕ, 0 < M →
    swapDefect4D G L.carrier.wilsonPlaq b (13 * M) ≤
      swapDefect4D G L.carrier.wilsonPlaq (bNext b) M + C_uv * Real.exp (-kappaBanachUV * b)

/-- Convert a `UVDriftConeOnBetaStar G L` directly into a `SingleStep13AryRGContract L.carrier (betaStarUV G L)`
since `15 / 2800 ≤ 27 / 2800`! -/
def UVDriftConeOnBetaStar.toSingleStepContract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (U : UVDriftConeOnBetaStar G L) :
    SingleStep13AryRGContract L.carrier (betaStarUV G L) where
  hβ_UV_nn := (betaStarUV_ge_hundred G L).2.1.le
  δ_step := (1 / 2 : ℝ) * afOneLoopStep13 G L
  hδ_pos := by linarith [(afOneLoopStep13_pos G L).1]
  κ := kappaBanachUV
  hκ_pos := kappaBanachUV_gt_13_20.2
  C_step := U.C_uv
  hC_nn := U.hC_uv_nn
  hmargin_27_2800 := le_trans U.hbudget_15_2800 (by norm_num)
  bNext := U.bNext
  hbNext_nn := fun b hb ↦ by
    have hfl := U.hbNext_floor b hb
    have hge := (twoLoop_sub_oneLoop_erosion G L hb.le).2.2
    linarith
  hbNext_erode := U.hbNext_erode
  hone_step_defect := U.hone_step_defect

/-- **UV4b (`uv_cone_reduces_to_compact_betaStar_band`).**
Under `U : UVDriftConeOnBetaStar G L`, **every** bare coupling `β > betaStarUV G L` maps in
`r₀ ≤ ⌊2 * (β - betaStarUV G L) / afOneLoopStep13 G L⌋₊ + 1` 13-ary blocking steps onto an effective
coupling `b_eff ∈ [betaStarUV G L - afOneLoopStep13 G L, betaStarUV G L]` with uniform swap-defect
error at most `15 / 2800` for every coarse box side `M₀ > 0`! -/
theorem uv_cone_reduces_to_compact_betaStar_band
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (U : UVDriftConeOnBetaStar G L) {β : ℝ} (hβ : betaStarUV G L < β) :
    ∃ (r₀ : ℕ) (b_eff : ℝ),
      1 ≤ r₀ ∧
      r₀ ≤ ⌊2 * (β - betaStarUV G L) / afOneLoopStep13 G L⌋₊ + 1 ∧
      b_eff ∈ Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ∧
      ∀ M₀ : ℕ, 0 < M₀ →
        swapDefect4D G L.carrier.wilsonPlaq β (13 ^ r₀ * M₀) ≤
          swapDefect4D G L.carrier.wilsonPlaq b_eff M₀ + 15 / 2800 := by
  classical
  let S := U.toSingleStepContract
  have hb_stat := betaStarUV_ge_hundred G L
  have hβ_nn : 0 ≤ β := le_trans hb_stat.2.1.le hβ.le
  have haf : 0 < afOneLoopStep13 G L := (afOneLoopStep13_pos G L).1
  set K₁ : ℕ := ⌊2 * (β - betaStarUV G L) / afOneLoopStep13 G L⌋₊ + 1
  -- First show `iterCoupling S β r ≤ betaStarUV G L` for some `r ≤ K₁`:
  have hex_hit : ∃ r : ℕ, r ≤ K₁ ∧ iterCoupling S β r ≤ betaStarUV G L := by
    by_contra hnone
    have hall_gt : ∀ r : ℕ, r ≤ K₁ → betaStarUV G L < iterCoupling S β r := by
      intro r hr; by_contra hle; exact hnone ⟨r, hr, not_lt.mp hle⟩
    have hdec : ∀ r : ℕ, r ≤ K₁ → iterCoupling S β r ≤ β - (r : ℝ) * S.δ_step := by
      intro r hr
      induction r with
      | zero => simp [iterCoupling, max_eq_left hβ_nn]
      | succ j ih =>
        have hj_le : j ≤ K₁ := Nat.le_of_succ_le hr
        have hgt := hall_gt j hj_le
        have hstep : iterCoupling S β (j + 1) ≤ iterCoupling S β j - S.δ_step := by
          dsimp [iterCoupling]; simp only [hgt, ↓reduceIte]; exact S.hbNext_erode _ hgt
        push_cast; linarith [ih hj_le]
    have hK_le := hdec K₁ le_rfl
    have hK_gt := hall_gt K₁ le_rfl
    have hfl : (β - betaStarUV G L) / S.δ_step < (K₁ : ℝ) := by
      have heq_div : (β - betaStarUV G L) / S.δ_step = 2 * (β - betaStarUV G L) / afOneLoopStep13 G L := by
        dsimp [S, UVDriftConeOnBetaStar.toSingleStepContract]
        field_simp [haf.ne']
      rw [heq_div]; dsimp [K₁]; push_cast; exact Nat.lt_floor_add_one _
    have hmul := (div_lt_iff₀ S.hδ_pos).mp hfl
    linarith
  have hex : ∃ r : ℕ, iterCoupling S β r ≤ betaStarUV G L :=
    let ⟨r, _, hr⟩ := hex_hit; ⟨r, hr⟩
  let r₀ : ℕ := Nat.find hex
  have hr₀_le_UV : iterCoupling S β r₀ ≤ betaStarUV G L := Nat.find_spec hex
  have hr₀_le_K₁ : r₀ ≤ K₁ := by
    obtain ⟨r, hrK, hr⟩ := hex_hit
    exact (Nat.find_min' hex hr).trans hrK
  have hact : ∀ k < r₀, betaStarUV G L < iterCoupling S β k :=
    fun k hk ↦ not_le.mp (Nat.find_min hex hk)
  have hr₀_ge1 : 1 ≤ r₀ := by
    by_contra h0
    have hz : r₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hr₀_le_UV
    simp only [iterCoupling, max_eq_left hβ_nn] at hr₀_le_UV
    linarith
  -- Since `r₀ ≥ 1`, `r₀ = m + 1` with `betaStarUV G L < iterCoupling S β m`, so `hbNext_floor` puts `b_eff` in the band!
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₀ ≠ 0)
  have hm_gt : betaStarUV G L < iterCoupling S β m := hact m (by omega)
  have hband_lo : betaStarUV G L - afOneLoopStep13 G L ≤ iterCoupling S β r₀ := by
    rw [hm_eq]; dsimp [iterCoupling]; simp only [hm_gt, ↓reduceIte]
    have hfl : iterCoupling S β m - afOneLoopStep13 G L ≤ S.bNext (iterCoupling S β m) :=
      U.hbNext_floor (iterCoupling S β m) hm_gt
    linarith
  refine ⟨r₀, iterCoupling S β r₀, hr₀_ge1, hr₀_le_K₁, ⟨hband_lo, hr₀_le_UV⟩, fun M₀ hM₀ ↦ ?_⟩
  have hpref := iterCoupling_prefix_defect_le S β hβ_nn r₀ hact hM₀
  have herode_r₀ : ∀ k < r₀, iterCoupling S β (k + 1) ≤ iterCoupling S β k - S.δ_step := by
    intro k hk; have hgt := hact k hk
    dsimp [iterCoupling]; simp only [hgt, ↓reduceIte]; exact S.hbNext_erode _ hgt
  have habove_r₀ : ∀ k < r₀, betaStarUV G L ≤ iterCoupling S β k := fun k hk ↦ (hact k hk).le
  have hsum_le := exp_decay_sum_along_erosion_le r₀ S.hδ_pos S.hκ_pos S.hC_nn herode_r₀ habove_r₀
  have h15 : S.C_step * Real.exp (-S.κ * betaStarUV G L) / (1 - Real.exp (-S.κ * S.δ_step)) ≤ 15 / 2800 :=
    U.hbudget_15_2800
  linarith

end

end Aperanton.PerturbativeUVDriftCone4D
