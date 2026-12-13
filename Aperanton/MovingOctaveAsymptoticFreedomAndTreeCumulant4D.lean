/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

/-!
# Explicit Moving-Octave Two-Loop Asymptotic Freedom, 4D Tree-Vertex Convolution Bounds, and
# `SUNGroup 2` Connected Cumulant Reflection Positivity
# (`Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D`)

Establishes three structural bridges for short-distance 2-point asymptotic freedom (`Wall 2A.3`,
`hcoarse_af` / `hLat_af`) and 4-point non-Gaussian connected cumulants (`Wall 2A.4`, `hUrsell4_lb`):

* **`MOAF1` (`movingOctaveSel`, `movingOctaveRadiusCap`, `movingOctaveSel_spacing_and_log_window`,
  `movingOctaveSel_log_ratio_tendsto_one`, `movingOctaveSel_twoLoopBeta_squeeze_and_tendsto`,
  `movingOctaveSel_twoPointRadialAF_coupling_weld`):**
  Constructs the explicit computable dyadic moving-octave schedule
  `movingOctaveSel ℓ_conf M₁ q_uv r = ceil(log(ℓ_conf / (M₁ * r)) / log 2) + q_uv`, proves
  the `M₁`-exact spacing bracket `a_{s₁(r)} <= r / 2^{q_uv} < 2 * a_{s₁(r)}` and `M₁`-free
  logarithmic window `q_uv * log 2 <= log(1 / a_{s₁(r)}) - log(1 / r) < (q_uv + 1) * log 2`
  for `0 < r <= movingOctaveRadiusCap ℓ_conf M₁`, proves `log(1 / a_{s₁(r)}) / log(1 / r) -> 1`
  and `faithfulTwoLoopBetaSchedule ... (s₁(r)) / (c₁ * log(1 / r)) -> 1` as `r -> 0+`, and welds
  log-free coarse running-coupling Coulomb asymptotics `(c₁ / β_{s₁(r)})^2 * c_AF / |x₀ - x₁|^8`
  into `moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz`.
* **`MOAF2` (`treeVertexKer4D`, `treeVertexBallInt4D`, `treeVertexLatSum4D`, `latHalfBox4`,
  `treeVertexBallInt4D_and_latSum4D_upper_of_offDiagShell`,
  `treeVertexBallInt4D_and_latSum4D_lower_and_squareConfig4D_pinch`,
  `treeVertexBallInt4D_zero_diverges_as_inv_a_pow4`,
  `treeVertex_and_hUrsell4_lb_pointwise_box_weld`):**
  Proves unconditional uniform upper bounds `<= 1200000 / δ^4` (continuum ball integral) and
  `<= 307200000 / δ^4` (discrete `a ℤ^4` sum) on the 4-leg tree-vertex convolution kernel
  `prod_{i=0}^3 (|x_i - v| + a)^{-2}` on `offDiagShell4D 4 δ` (`0 < δ, a, R`), proves matching
  `>= (1 / 1048576) / r^4` continuum and discrete lower bounds on `[0, r]`-scale configurations
  (yielding two-sided `g^2 / r^4` pinching on `squareConfig4D r`), proves the coincident-point
  `(1 / 256) / a^4 -> +∞` divergence foil when `offDiagShell4D 4 δ` is dropped, and records the
  `g^4` 1-loop box (`ymFreeUrsell4`) vs `g^2` tree-vertex scaling comparison alongside
  `hUrsell4_lb_of_uv_pointwise_box`.
* **`MOAF3` (`ymConnCumulant4`, `connSiteCumulant4_signedPerm4_shift_perm_and_scale`,
  `su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale`,
  `ymExpect4D_zero_disjoint_link_cumulant4_eq_zero`,
  `su2_zero_coupling_posNeg_cube_cumulant4_eq_zero`,
  `su2_zero_coupling_overlapping_cumulant4_eq_one`,
  `ymConnCumulant4_refl_quadruple_lower_bound`,
  `su2_ymConnCumulant4_refl_quadruple_lower_bound`,
  `su2_connSiteCumulant4_cellRefl0_quadruple_lower_bound`,
  `su2_refl_negHalf_foil_and_ising_sharpness`):**
  Establishes unconditional `ymExpect4D (SUNGroup 2)` 4-point connected cumulant theorems:
  exact `384`-element `SignedPerm4`, translation, `Equiv.Perm (Fin 4)`, and `Z^4` covariance;
  exact `β = 0` vanishing across disjoint link supports (and positive- vs negative-half cubes on
  `cube4 (2 * n)`, `3 <= n`) contrasted with exact `= 1` nonvanishing on overlapping supports;
  and nonperturbative Osterwalder–Schrader reflection-positivity lower bounds at every `β : ℝ`
  on reflection-symmetric quadruples `(F ∘ θ, H ∘ θ, F, H)` and
  `![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂]`, together with `-2 < 0` negative-half violation on
  `SUNGroup 2` and exact `-2` Ising sharpness.

## Classical attribution (`W = 0`)

Dyadic running-coupling logarithm matching (Gross–Wilczek 1973, Politzer 1973,
Caswell–Jones 1974), 4D Euclidean `prod (|x_i - v| + a)^{-2}` dyadic shell estimation, product
Haar independence, and Osterwalder–Schrader reflection positivity (Osterwalder–Schrader
1973/1975, Seiler 1982) are classical (`W = 0`; the machine-checked 4D Haar–Wilson formalization
in Lean 4 is what is earned).

## What this file does not prove

* `movingOctaveSel_twoPointRadialAF_coupling_weld` takes the log-free coarse running-coupling
  `iterCoarseSiteCorr` approximation `hcoarse_coulomb` along `movingOctaveSel` as an explicit
  hypothesis; `hcoarse_coulomb`, `hcoarse_af`, `hLat_af`, and `hLat_af_sc` are not proved
  unconditionally from the bare 4D Wilson measure here.
* `treeVertex_and_hUrsell4_lb_pointwise_box_weld` takes the short-distance pointwise 4-point box
  approximation `hbox` as an explicit hypothesis; `hUrsell4_lb` is not proved unconditionally from
  the bare 4D Wilson measure here.
* `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved.
  The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGroup4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D
open Aperanton.SiteReflectionSchwarz4D
open SignedPerm4

noncomputable section

/-!
## Section 1 (`MOAF1`): Explicit Moving-Octave `s₁(r)` Schedule & Two-Loop Running-Coupling Squeeze
-/

/-- Explicit computable dyadic moving-octave selector:
    `s₁(r) = ⌈log(ℓ_conf / (M₁ * r)) / log 2⌉₊ + q_uv`, placing the coarse lattice spacing
    `twoLoopSpacing ℓ_conf M₁ (s₁(r))` in `(r / 2^{q_uv + 1}, r / 2^{q_uv}]`. -/
def movingOctaveSel (ℓ_conf : ℝ) (M₁ q_uv : ℕ) (r : ℝ) : ℕ :=
  Nat.ceil (Real.log (ℓ_conf / ((M₁ : ℝ) * r)) / Real.log 2) + q_uv

/-- Deep-UV continuum distance threshold `min (1 / 2) (ℓ_conf / (2 * M₁)) > 0` ensuring both
    `2 ≤ 1 / r` and `2 ≤ ℓ_conf / (M₁ * r)`. -/
def movingOctaveRadiusCap (ℓ_conf : ℝ) (M₁ : ℕ) : ℝ :=
  min (1 / 2) (ℓ_conf / (2 * (M₁ : ℝ)))

private lemma two_pow_eq_exp_mul_log (n : ℕ) :
    ((2 : ℝ) ^ n) = Real.exp ((n : ℝ) * Real.log 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Real.exp_add, Real.exp_log two_pos]

private lemma twoLoopSpacing_eq_div_pow_mul (ℓ_conf : ℝ) (M₁ m : ℕ) :
    twoLoopSpacing ℓ_conf M₁ m = ℓ_conf / ((2 : ℝ) ^ m * (M₁ : ℝ)) := by
  unfold twoLoopSpacing dyadicConfBase
  push_cast
  rfl

private lemma log_le_two_sqrt_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ Real.log y ∧ Real.log y ≤ 2 * Real.sqrt y := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  refine ⟨Real.log_nonneg hy, ?_⟩
  set u := Real.sqrt y
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hy0
  have hy_sq : y = u ^ 2 := (Real.sq_sqrt hy0.le).symm
  have hlog_eq : Real.log y = 2 * Real.log u := by
    rw [hy_sq, Real.log_pow]; ring
  have hu_exp : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1)
    linarith
  have hlog_u : Real.log u ≤ u - 1 := (Real.log_le_iff_le_exp hu_pos).mpr hu_exp
  linarith

private lemma tendsto_const_div_log_inv_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun r : ℝ ↦ c / Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M : ℝ := |c| / ε + 1
  let δ : ℝ := min (1 / 2) (Real.exp (-M))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨δ, hδ_pos, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hr_dist ⊢
  have hr0 : 0 < r := hr_pos
  have hr_lt : r < δ := by rwa [abs_of_pos hr0] at hr_dist
  have hr_exp : r < Real.exp (-M) := lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hinv_gt : Real.exp M < 1 / r := by
    rw [Real.exp_neg] at hr_exp
    have h1 := one_div_lt_one_div_of_lt hr0 hr_exp
    conv at h1 => lhs; rw [one_div, inv_inv]
    exact h1
  have hlog_gt : M < Real.log (1 / r) := by
    have h := Real.log_lt_log (Real.exp_pos M) hinv_gt
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (1 / r) := lt_trans hM_pos hlog_gt
  rw [abs_div, abs_of_pos hlog_pos]
  rw [div_lt_iff₀ hlog_pos]
  have h1 : |c| < ε * M := by
    dsimp only [M]
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    linarith
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hlog_gt.le hε.le)

private lemma tendsto_log_log_div_log_inv_nhdsWithin_zero :
    Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / r)) / Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M : ℝ := (2 / ε + 1) ^ 2 + 1
  let δ : ℝ := min (1 / 2) (Real.exp (-M))
  have hM_gt1 : 1 < M := by
    have hsq : 0 < (2 / ε + 1) ^ 2 := by positivity
    dsimp only [M]; linarith
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨δ, hδ_pos, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hr_dist ⊢
  have hr0 : 0 < r := hr_pos
  have hr_lt : r < Real.exp (-M) :=
    lt_of_lt_of_le (by rwa [abs_of_pos hr0] at hr_dist) (min_le_right _ _)
  have hinv_gt : Real.exp M < 1 / r := by
    rw [Real.exp_neg] at hr_lt
    have h1 := one_div_lt_one_div_of_lt hr0 hr_lt
    conv at h1 => lhs; rw [one_div, inv_inv]
    exact h1
  have hlog_gt : M < Real.log (1 / r) := by
    have h := Real.log_lt_log (Real.exp_pos M) hinv_gt
    rwa [Real.log_exp] at h
  set L := Real.log (1 / r)
  have hL_ge1 : 1 ≤ L := le_of_lt (lt_trans hM_gt1 hlog_gt)
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL_ge1
  obtain ⟨hll_nn, hll_le⟩ := log_le_two_sqrt_of_one_le hL_ge1
  have hsqrt_gt : 2 / ε + 1 < Real.sqrt L := by
    have hsq : (2 / ε + 1) ^ 2 < L := by dsimp only [M] at hlog_gt; linarith
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  rw [abs_of_nonneg (div_nonneg hll_nn hL_pos.le)]
  have hratio_le : Real.log L / L ≤ 2 / Real.sqrt L := by
    have hsqL : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
    calc Real.log L / L ≤ (2 * Real.sqrt L) / (Real.sqrt L * Real.sqrt L) := by
          rw [← hsqL]
          exact div_le_div_of_nonneg_right hll_le hL_pos.le
      _ = 2 / Real.sqrt L := mul_div_mul_right 2 (Real.sqrt L) hsqrt_pos.ne'
  refine lt_of_le_of_lt hratio_le ?_
  rw [div_lt_iff₀ hsqrt_pos]
  have h2 : 2 < ε * (2 / ε + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    linarith
  exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hsqrt_gt.le hε.le)

/-- **`MOAF1a` (`movingOctaveSel_spacing_and_log_window`):**
    For every `0 < ℓ_conf`, `0 < M₁`, `q_uv : ℕ`, and `0 < r ≤ movingOctaveRadiusCap ℓ_conf M₁`:
    1. `0 < movingOctaveRadiusCap ℓ_conf M₁` and `q_uv + 1 ≤ movingOctaveSel ℓ_conf M₁ q_uv r`,
    2. `twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / 2^{q_uv} < 2 * twoLoopSpacing ℓ_conf M₁ s₁`,
    3. `q_uv * log 2 ≤ log(1 / a_{s₁}) - log(1 / r) < (q_uv + 1) * log 2`, and
    4. `0 ≤ 1 - (log(1 / r) / log(1 / a_{s₁}))² ≤ 2 * (q_uv + 1) * log 2 / log(1 / r)`. -/
theorem movingOctaveSel_spacing_and_log_window
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) (q_uv : ℕ)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ movingOctaveRadiusCap ℓ_conf M₁) :
    let s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    let a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    0 < movingOctaveRadiusCap ℓ_conf M₁ ∧
    q_uv + 1 ≤ s₁ ∧
    a₁ ≤ r / (2 : ℝ) ^ q_uv ∧
    r / (2 : ℝ) ^ q_uv < 2 * a₁ ∧
    (q_uv : ℝ) * Real.log 2 ≤ Real.log (1 / a₁) - Real.log (1 / r) ∧
    Real.log (1 / a₁) - Real.log (1 / r) < ((q_uv : ℝ) + 1) * Real.log 2 ∧
    0 ≤ 1 - (Real.log (1 / r) / Real.log (1 / a₁)) ^ 2 ∧
    1 - (Real.log (1 / r) / Real.log (1 / a₁)) ^ 2 ≤
      2 * ((q_uv : ℝ) + 1) * Real.log 2 / Real.log (1 / r) := by
  intro s₁ a₁
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  have hr_half : r ≤ 1 / 2 := le_trans hr_le (min_le_left _ _)
  have hr_box : r ≤ ℓ_conf / (2 * (M₁ : ℝ)) := le_trans hr_le (min_le_right _ _)
  have hMr_pos : 0 < (M₁ : ℝ) * r := mul_pos hM₁R hr_pos
  have hquot_ge2 : 2 ≤ ℓ_conf / ((M₁ : ℝ) * r) := by
    rw [le_div_iff₀ hMr_pos]
    have hmul := mul_le_mul_of_nonneg_left hr_box (by positivity : (0 : ℝ) ≤ 2 * (M₁ : ℝ))
    rw [mul_div_cancel₀ _ (by positivity : (2 * (M₁ : ℝ)) ≠ 0)] at hmul
    linarith
  set X : ℝ := Real.log (ℓ_conf / ((M₁ : ℝ) * r)) / Real.log 2
  have hX_ge1 : 1 ≤ X := by
    dsimp only [X]
    rw [one_le_div hlog2]
    exact Real.log_le_log two_pos hquot_ge2
  have hX_pos : 0 < X := lt_of_lt_of_le one_pos hX_ge1
  set k : ℕ := Nat.ceil X
  have hk_ge1 : 1 ≤ k := Nat.ceil_pos.mpr hX_pos
  have hs₁_eq : s₁ = k + q_uv := rfl
  have hs₁_ge : q_uv + 1 ≤ s₁ := by omega
  have hk_lo : X ≤ (k : ℝ) := Nat.le_ceil X
  have hk_hi : (k : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
  have hs₁_log_lo : Real.log (ℓ_conf / ((M₁ : ℝ) * r)) + (q_uv : ℝ) * Real.log 2 ≤
      (s₁ : ℝ) * Real.log 2 := by
    have h1 : X * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hk_lo hlog2.le
    have hX_mul : X * Real.log 2 = Real.log (ℓ_conf / ((M₁ : ℝ) * r)) :=
      div_mul_cancel₀ _ hlog2.ne'
    rw [hs₁_eq, Nat.cast_add, add_mul, ← hX_mul]
    linarith
  have hs₁_log_hi : (s₁ : ℝ) * Real.log 2 <
      Real.log (ℓ_conf / ((M₁ : ℝ) * r)) + ((q_uv : ℝ) + 1) * Real.log 2 := by
    have h1 : (k : ℝ) * Real.log 2 < (X + 1) * Real.log 2 :=
      mul_lt_mul_of_pos_right hk_hi hlog2
    have hX_mul : X * Real.log 2 = Real.log (ℓ_conf / ((M₁ : ℝ) * r)) :=
      div_mul_cancel₀ _ hlog2.ne'
    rw [hs₁_eq, Nat.cast_add, add_mul]
    linarith
  have hquot_pos : 0 < ℓ_conf / ((M₁ : ℝ) * r) := div_pos hℓ hMr_pos
  have hpow_lo : (ℓ_conf / ((M₁ : ℝ) * r)) * (2 : ℝ) ^ q_uv ≤ (2 : ℝ) ^ s₁ := by
    have hexp := Real.exp_le_exp.mpr hs₁_log_lo
    rwa [Real.exp_add, Real.exp_log hquot_pos, ← two_pow_eq_exp_mul_log q_uv,
      ← two_pow_eq_exp_mul_log s₁] at hexp
  have hpow_hi : (2 : ℝ) ^ s₁ < (ℓ_conf / ((M₁ : ℝ) * r)) * ((2 : ℝ) ^ q_uv * 2) := by
    have hexp := Real.exp_lt_exp.mpr hs₁_log_hi
    have hq1 : ((q_uv : ℝ) + 1) * Real.log 2 = (q_uv : ℝ) * Real.log 2 + Real.log 2 := by ring
    rwa [Real.exp_add, Real.exp_log hquot_pos, hq1, Real.exp_add,
      ← two_pow_eq_exp_mul_log q_uv, Real.exp_log two_pos,
      ← two_pow_eq_exp_mul_log s₁] at hexp
  have ha₁_eq : a₁ = ℓ_conf / ((2 : ℝ) ^ s₁ * (M₁ : ℝ)) :=
    twoLoopSpacing_eq_div_pow_mul ℓ_conf M₁ s₁
  have ha₁_pos : 0 < a₁ := by rw [ha₁_eq]; positivity
  have ha₁_le : a₁ ≤ r / (2 : ℝ) ^ q_uv := by
    rw [ha₁_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ℓ_conf * (2 : ℝ) ^ q_uv ≤ (2 : ℝ) ^ s₁ * ((M₁ : ℝ) * r) := by
      have hp : (ℓ_conf / ((M₁ : ℝ) * r)) * (2 : ℝ) ^ q_uv =
          (ℓ_conf * (2 : ℝ) ^ q_uv) / ((M₁ : ℝ) * r) := div_mul_eq_mul_div _ _ _
      rw [hp, div_le_iff₀ hMr_pos] at hpow_lo
      exact hpow_lo
    linarith
  have ha₁_gt : r / (2 : ℝ) ^ q_uv < 2 * a₁ := by
    rw [ha₁_eq, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2 : (2 : ℝ) ^ s₁ * ((M₁ : ℝ) * r) < ℓ_conf * ((2 : ℝ) ^ q_uv * 2) := by
      have hp : (ℓ_conf / ((M₁ : ℝ) * r)) * ((2 : ℝ) ^ q_uv * 2) =
          (ℓ_conf * ((2 : ℝ) ^ q_uv * 2)) / ((M₁ : ℝ) * r) := div_mul_eq_mul_div _ _ _
      rw [hp, lt_div_iff₀ hMr_pos] at hpow_hi
      exact hpow_hi
    linarith
  have hlog_id : Real.log (1 / a₁) - Real.log (1 / r) =
      (s₁ : ℝ) * Real.log 2 - Real.log (ℓ_conf / ((M₁ : ℝ) * r)) := by
    have h1a : 1 / a₁ = ((2 : ℝ) ^ s₁ * (M₁ : ℝ)) / ℓ_conf := by
      rw [ha₁_eq, one_div_div]
    rw [h1a, Real.log_div (by positivity) hℓ.ne', Real.log_mul (by positivity) hM₁R.ne',
      two_pow_eq_exp_mul_log s₁, Real.log_exp,
      Real.log_div hℓ.ne' hMr_pos.ne', Real.log_mul hM₁R.ne' hr_pos.ne',
      Real.log_div one_ne_zero hr_pos.ne', Real.log_one]
    ring
  have hwin_lo : (q_uv : ℝ) * Real.log 2 ≤ Real.log (1 / a₁) - Real.log (1 / r) := by
    rw [hlog_id]; linarith
  have hwin_hi : Real.log (1 / a₁) - Real.log (1 / r) < ((q_uv : ℝ) + 1) * Real.log 2 := by
    rw [hlog_id]; linarith
  have hinv_r_ge2 : 2 ≤ 1 / r := by
    rw [le_div_iff₀ hr_pos]; linarith
  have hLr_pos : 0 < Real.log (1 / r) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hinv_r_ge2)
  have hdiff_nn : 0 ≤ Real.log (1 / a₁) - Real.log (1 / r) :=
    le_trans (by positivity) hwin_lo
  have hLa_ge_Lr : Real.log (1 / r) ≤ Real.log (1 / a₁) := by linarith
  have hLa_pos : 0 < Real.log (1 / a₁) := lt_of_lt_of_le hLr_pos hLa_ge_Lr
  have hrat_le1 : Real.log (1 / r) / Real.log (1 / a₁) ≤ 1 :=
    (div_le_one hLa_pos).mpr hLa_ge_Lr
  have hrat_nn : 0 ≤ Real.log (1 / r) / Real.log (1 / a₁) :=
    div_nonneg hLr_pos.le hLa_pos.le
  have hsq_nn : 0 ≤ 1 - (Real.log (1 / r) / Real.log (1 / a₁)) ^ 2 := by
    nlinarith [mul_le_mul hrat_le1 hrat_le1 hrat_nn zero_le_one]
  have hsq_hi : 1 - (Real.log (1 / r) / Real.log (1 / a₁)) ^ 2 ≤
      2 * ((q_uv : ℝ) + 1) * Real.log 2 / Real.log (1 / r) := by
    set u := Real.log (1 / r) / Real.log (1 / a₁)
    have h1mu : 1 - u = (Real.log (1 / a₁) - Real.log (1 / r)) / Real.log (1 / a₁) := by
      dsimp only [u]; rw [one_sub_div hLa_pos.ne']
    have h1mu_le : 1 - u ≤ ((q_uv : ℝ) + 1) * Real.log 2 / Real.log (1 / r) := by
      rw [h1mu]
      calc (Real.log (1 / a₁) - Real.log (1 / r)) / Real.log (1 / a₁)
          ≤ (Real.log (1 / a₁) - Real.log (1 / r)) / Real.log (1 / r) :=
            div_le_div_of_nonneg_left hdiff_nn hLr_pos hLa_ge_Lr
        _ ≤ (((q_uv : ℝ) + 1) * Real.log 2) / Real.log (1 / r) :=
            div_le_div_of_nonneg_right hwin_hi.le hLr_pos.le
    calc 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
      _ ≤ 2 * (1 - u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * (((q_uv : ℝ) + 1) * Real.log 2 / Real.log (1 / r)) :=
          mul_le_mul_of_nonneg_left h1mu_le zero_le_two
      _ = 2 * ((q_uv : ℝ) + 1) * Real.log 2 / Real.log (1 / r) := by ring
  exact ⟨hcap_pos, hs₁_ge, ha₁_le, ha₁_gt, hwin_lo, hwin_hi, hsq_nn, hsq_hi⟩

/-- **`MOAF1b` (`movingOctaveSel_log_ratio_tendsto_one`):**
    As `r → 0⁺`, `log(1 / a_{s₁(r)}) / log(1 / r) → 1` and
    `(log(1 / r) / log(1 / a_{s₁(r)}))² → 1`. -/
theorem movingOctaveSel_log_ratio_tendsto_one
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) (q_uv : ℕ) :
    Tendsto
      (fun r : ℝ ↦
        Real.log (1 / twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) /
          Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    Tendsto
      (fun r : ℝ ↦
        (Real.log (1 / r) /
          Real.log (1 / twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  let cap := movingOctaveRadiusCap ℓ_conf M₁
  have hcap_pos : 0 < cap := lt_min (by norm_num) (div_pos hℓ (by positivity))
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < r ∧ r ≤ cap := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hcap_pos] with r hr_ball hr_pos
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_ball
    exact ⟨hr_pos, hr_ball.le⟩
  have hrat : Tendsto
      (fun r : ℝ ↦
        Real.log (1 / twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) /
          Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hhi : Tendsto
        (fun r : ℝ ↦ 1 + (((q_uv : ℝ) + 1) * Real.log 2) / Real.log (1 / r))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_div_log_inv_nhdsWithin_zero (((q_uv : ℝ) + 1) * Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hev] with r ⟨hr_pos, hr_le⟩
      have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁ q_uv hr_pos hr_le
      have hLr : 0 < Real.log (1 / r) :=
        Real.log_pos (by
          have h1 : r ≤ 1 / 2 := le_trans hr_le (min_le_left _ _)
          rw [lt_div_iff₀ hr_pos]; linarith)
      have hq_nn : 0 ≤ (q_uv : ℝ) * Real.log 2 := by positivity
      have hlo : (q_uv : ℝ) * Real.log 2 ≤
          Real.log (1 / twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) -
            Real.log (1 / r) := hw.2.2.2.2.1
      rw [one_le_div hLr]
      linarith
    · filter_upwards [hev] with r ⟨hr_pos, hr_le⟩
      have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁ q_uv hr_pos hr_le
      have hLr : 0 < Real.log (1 / r) :=
        Real.log_pos (by
          have h1 : r ≤ 1 / 2 := le_trans hr_le (min_le_left _ _)
          rw [lt_div_iff₀ hr_pos]; linarith)
      have hdiv : Real.log (1 / twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) /
          Real.log (1 / r) =
          1 + (Real.log (1 / twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) -
            Real.log (1 / r)) / Real.log (1 / r) := by
        rw [one_add_div hLr.ne', add_sub_cancel]
      rw [hdiv]
      exact add_le_add_right (div_le_div_of_nonneg_right hw.2.2.2.2.2.1.le hLr.le) 1
  refine ⟨hrat, ?_⟩
  have hinv := hrat.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hsq := hinv.pow 2
  rw [one_pow] at hsq
  refine hsq.congr' ?_
  filter_upwards [hev] with r _
  simp only [inv_div]

/-- **`MOAF1c` (`movingOctaveSel_twoLoopBeta_squeeze_and_tendsto`):**
    Along `faithfulTwoLoopBetaSchedule F_sc β_cross δβ` (`2 * c₁ ≤ β_cross`, `-c₁ ≤ δβ m`,
    `|δβ m| ≤ B_δ`), at `s₁(r) = movingOctaveSel ℓ_conf M₁ q_uv r`:
    1. `0 < β_{s₁(r)}` for every `m : ℕ`,
    2. `|β_{s₁(r)} - c₁ * log(1 / r)| ≤ C_2l * (|log(log(1 / r))| + q_uv + 1)` for all
       `0 < r ≤ movingOctaveRadiusCap ℓ_conf M₁`, and
    3. `β_{s₁(r)} / (c₁ * log(1 / r)) → 1` and `(c₁ * log(1 / r) / β_{s₁(r)})² → 1` as `r → 0⁺`. -/
theorem movingOctaveSel_twoLoopBeta_squeeze_and_tendsto
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) (q_uv : ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ) :
    let c₁ := faithfulOneLoopSlope F_sc
    let β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
    let C_2l := |β_cross| + c₁ * |Real.log ((M₁ : ℝ) / ℓ_conf)| +
      2 * c₁ * Real.log 2 + B_δ +
      c₁ * (β_cross / c₁ + |Real.log ((M₁ : ℝ) / ℓ_conf)|) + c₁
    0 < c₁ ∧
    0 < C_2l ∧
    (∀ m : ℕ, 0 < β_sc m) ∧
    (∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      |β_sc (movingOctaveSel ℓ_conf M₁ q_uv r) - c₁ * Real.log (1 / r)| ≤
        C_2l * (|Real.log (Real.log (1 / r))| + (q_uv : ℝ) + 1)) ∧
    Tendsto (fun r : ℝ ↦ β_sc (movingOctaveSel ℓ_conf M₁ q_uv r) / (c₁ * Real.log (1 / r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    Tendsto
      (fun r : ℝ ↦ (c₁ * Real.log (1 / r) / β_sc (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  intro c₁ β_sc C_2l
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc₁ : 0 < c₁ := by dsimp only [c₁, faithfulOneLoopSlope]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hβc_div : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
  have hbc_nn : 0 ≤ β_cross / c₁ := le_trans (by norm_num) hβc_div
  have hC_pos : 0 < C_2l := by dsimp only [C_2l]; positivity
  have hβ_pos : ∀ m : ℕ, 0 < β_sc m := fun m ↦ by
    dsimp only [β_sc, faithfulTwoLoopBetaSchedule]
    have harg : 2 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 := by
      have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
      linarith
    have hlg_pos : 0 < Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log two_pos harg)
    have hd := hδ_lo m
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2l_pos : 0 < c₁ * (51 / 121 : ℝ) *
        Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) := by positivity
    linarith
  have hsqueeze : ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      |β_sc (movingOctaveSel ℓ_conf M₁ q_uv r) - c₁ * Real.log (1 / r)| ≤
        C_2l * (|Real.log (Real.log (1 / r))| + (q_uv : ℝ) + 1) := by
    intro r hr_pos hr_le
    have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁ q_uv hr_pos hr_le
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    have hr_half : r ≤ 1 / 2 := le_trans hr_le (min_le_left _ _)
    have hinv_ge2 : 2 ≤ 1 / r := by rw [le_div_iff₀ hr_pos]; linarith
    have hLr_ge : Real.log 2 ≤ Real.log (1 / r) := Real.log_le_log two_pos hinv_ge2
    have hLr_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le hlog2 hLr_ge
    have hs₁_log_eq : (s₁ : ℝ) * Real.log 2 =
        Real.log (1 / r) + (Real.log (1 / a₁) - Real.log (1 / r)) -
          Real.log ((M₁ : ℝ) / ℓ_conf) := by
      have ha₁_eq : a₁ = ℓ_conf / ((2 : ℝ) ^ s₁ * (M₁ : ℝ)) :=
        twoLoopSpacing_eq_div_pow_mul ℓ_conf M₁ s₁
      have h1a : 1 / a₁ = (2 : ℝ) ^ s₁ * ((M₁ : ℝ) / ℓ_conf) := by
        rw [ha₁_eq, one_div_div, mul_div_assoc]
      rw [h1a, Real.log_mul (by positivity) (div_pos hM₁R hℓ).ne',
        two_pow_eq_exp_mul_log s₁, Real.log_exp]
      ring
    set Δ := Real.log (1 / a₁) - Real.log (1 / r)
    have hΔ_nn : 0 ≤ Δ := le_trans (by positivity) hw.2.2.2.2.1
    have hΔ_le : Δ ≤ ((q_uv : ℝ) + 1) * Real.log 2 := hw.2.2.2.2.2.1.le
    set A_arg := β_cross / c₁ + (s₁ : ℝ) * Real.log 2
    have hA_ge2 : 2 ≤ A_arg := by
      dsimp only [A_arg]
      have hs_nn : 0 ≤ (s₁ : ℝ) * Real.log 2 := by positivity
      linarith
    have hA_pos : 0 < A_arg := lt_of_lt_of_le two_pos hA_ge2
    have hlogA_nn : 0 ≤ Real.log A_arg := Real.log_nonneg (by linarith)
    set W : ℝ := β_cross / c₁ + |Real.log ((M₁ : ℝ) / ℓ_conf)| + ((q_uv : ℝ) + 1) * Real.log 2
    have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
    have hA_le_LW : A_arg ≤ Real.log (1 / r) + W := by
      dsimp only [A_arg, W]
      rw [hs₁_log_eq]
      linarith [neg_abs_le (Real.log ((M₁ : ℝ) / ℓ_conf))]
    have hlogA_le : Real.log A_arg ≤ |Real.log (Real.log (1 / r))| + W := by
      have hexpW : W + 1 ≤ Real.exp W := Real.add_one_le_exp W
      by_cases hL1 : Real.log (1 / r) ≤ 1
      · have hA_exp : A_arg ≤ Real.exp W := by linarith
        have h1 : Real.log A_arg ≤ W := (Real.log_le_iff_le_exp hA_pos).mpr hA_exp
        linarith [abs_nonneg (Real.log (Real.log (1 / r)))]
      · push Not at hL1
        have hprod : Real.log (1 / r) + W ≤ Real.log (1 / r) * Real.exp W := by
          calc Real.log (1 / r) + W
              ≤ Real.log (1 / r) + Real.log (1 / r) * W := by
                nlinarith
            _ = Real.log (1 / r) * (W + 1) := by ring
            _ ≤ Real.log (1 / r) * Real.exp W :=
                mul_le_mul_of_nonneg_left hexpW hLr_pos.le
        have h1 : Real.log A_arg ≤ Real.log (Real.log (1 / r) * Real.exp W) :=
          Real.log_le_log hA_pos (le_trans hA_le_LW hprod)
        rw [Real.log_mul hLr_pos.ne' (Real.exp_pos W).ne', Real.log_exp] at h1
        linarith [le_abs_self (Real.log (Real.log (1 / r)))]
    have hdiff_eq : β_sc s₁ - c₁ * Real.log (1 / r) =
        β_cross + c₁ * Δ - c₁ * Real.log ((M₁ : ℝ) / ℓ_conf) +
          c₁ * (51 / 121 : ℝ) * Real.log A_arg + δβ s₁ := by
      dsimp only [β_sc, faithfulTwoLoopBetaSchedule, A_arg]
      rw [show (s₁ : ℝ) * (c₁ * Real.log 2) = c₁ * ((s₁ : ℝ) * Real.log 2) by ring, hs₁_log_eq]
      dsimp only [Δ]
      ring
    rw [hdiff_eq]
    have ht1 : |β_cross + c₁ * Δ - c₁ * Real.log ((M₁ : ℝ) / ℓ_conf) +
          c₁ * (51 / 121 : ℝ) * Real.log A_arg + δβ s₁| ≤
        |β_cross| + c₁ * Δ + c₁ * |Real.log ((M₁ : ℝ) / ℓ_conf)| +
          c₁ * Real.log A_arg + B_δ := by
      have hab1 := abs_add_le
        (β_cross + c₁ * Δ - c₁ * Real.log ((M₁ : ℝ) / ℓ_conf) +
          c₁ * (51 / 121 : ℝ) * Real.log A_arg) (δβ s₁)
      have hab2 := abs_add_le
        (β_cross + c₁ * Δ - c₁ * Real.log ((M₁ : ℝ) / ℓ_conf))
        (c₁ * (51 / 121 : ℝ) * Real.log A_arg)
      have hab3 := abs_sub (β_cross + c₁ * Δ) (c₁ * Real.log ((M₁ : ℝ) / ℓ_conf))
      have hab4 := abs_add_le β_cross (c₁ * Δ)
      rw [abs_of_nonneg (mul_nonneg hc₁.le hΔ_nn)] at hab4
      rw [abs_mul, abs_of_pos hc₁] at hab3
      rw [abs_of_nonneg (mul_nonneg (by positivity) hlogA_nn)] at hab2
      have h51 : c₁ * (51 / 121 : ℝ) * Real.log A_arg ≤ c₁ * Real.log A_arg := by nlinarith
      linarith [hδ_abs s₁]
    set Q := |Real.log (Real.log (1 / r))| + (q_uv : ℝ) + 1
    have hq_nn : 0 ≤ (q_uv : ℝ) := Nat.cast_nonneg q_uv
    have hQ_ge1 : 1 ≤ Q := by
      dsimp only [Q]; linarith [abs_nonneg (Real.log (Real.log (1 / r)))]
    have hQq : (q_uv : ℝ) + 1 ≤ Q := by
      dsimp only [Q]; linarith [abs_nonneg (Real.log (Real.log (1 / r)))]
    have hrhs : |β_cross| + c₁ * Δ + c₁ * |Real.log ((M₁ : ℝ) / ℓ_conf)| +
          c₁ * Real.log A_arg + B_δ ≤ C_2l * Q := by
      have hm_Δ : c₁ * Δ ≤ (c₁ * Real.log 2) * Q := by
        calc c₁ * Δ ≤ c₁ * (((q_uv : ℝ) + 1) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hΔ_le hc₁.le
          _ = (c₁ * Real.log 2) * ((q_uv : ℝ) + 1) := by ring
          _ ≤ (c₁ * Real.log 2) * Q :=
              mul_le_mul_of_nonneg_left hQq (by positivity)
      have hm_A : c₁ * Real.log A_arg ≤
          c₁ * Q + (c₁ * (β_cross / c₁ + |Real.log ((M₁ : ℝ) / ℓ_conf)|) +
            c₁ * Real.log 2) * Q := by
        have hW_le : c₁ * W ≤
            (c₁ * (β_cross / c₁ + |Real.log ((M₁ : ℝ) / ℓ_conf)|)) * Q +
              (c₁ * Real.log 2) * Q := by
          have hp1 : c₁ * (β_cross / c₁ + |Real.log ((M₁ : ℝ) / ℓ_conf)|) ≤
              (c₁ * (β_cross / c₁ + |Real.log ((M₁ : ℝ) / ℓ_conf)|)) * Q :=
            le_mul_of_one_le_right (by positivity) hQ_ge1
          have hp2 : c₁ * (((q_uv : ℝ) + 1) * Real.log 2) ≤ (c₁ * Real.log 2) * Q := by
            calc c₁ * (((q_uv : ℝ) + 1) * Real.log 2)
                = (c₁ * Real.log 2) * ((q_uv : ℝ) + 1) := by ring
              _ ≤ (c₁ * Real.log 2) * Q :=
                  mul_le_mul_of_nonneg_left hQq (by positivity)
          dsimp only [W]
          linarith
        have hll_le : c₁ * |Real.log (Real.log (1 / r))| ≤ c₁ * Q := by
          refine mul_le_mul_of_nonneg_left ?_ hc₁.le
          dsimp only [Q]; linarith
        have hlogA_mul := mul_le_mul_of_nonneg_left hlogA_le hc₁.le
        linarith
      have hc0 : |β_cross| + c₁ * |Real.log ((M₁ : ℝ) / ℓ_conf)| + B_δ ≤
          (|β_cross| + c₁ * |Real.log ((M₁ : ℝ) / ℓ_conf)| + B_δ) * Q :=
        le_mul_of_one_le_right (by positivity) hQ_ge1
      dsimp only [C_2l]
      linarith
    exact le_trans ht1 hrhs
  have hrat : Tendsto
      (fun r : ℝ ↦ β_sc (movingOctaveSel ℓ_conf M₁ q_uv r) / (c₁ * Real.log (1 / r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    let cap_e := min (movingOctaveRadiusCap ℓ_conf M₁) (Real.exp (-Real.exp 1))
    have hcap_e_pos : 0 < cap_e :=
      lt_min (lt_min (by norm_num) (div_pos hℓ (by positivity))) (Real.exp_pos _)
    have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < r ∧ r < cap_e := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hcap_e_pos] with r hr_ball hr_pos
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_ball
      exact ⟨hr_pos, hr_ball⟩
    have hmaj : Tendsto
        (fun r : ℝ ↦
          (C_2l / c₁) * (Real.log (Real.log (1 / r)) / Real.log (1 / r)) +
            ((C_2l * ((q_uv : ℝ) + 1) / c₁) / Real.log (1 / r)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have t1 := tendsto_log_log_div_log_inv_nhdsWithin_zero.const_mul (C_2l / c₁)
      have t2 := tendsto_const_div_log_inv_nhdsWithin_zero (C_2l * ((q_uv : ℝ) + 1) / c₁)
      simpa using t1.add t2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [hev] with r ⟨hr_pos, hr_lt⟩
    have hr_le : r ≤ movingOctaveRadiusCap ℓ_conf M₁ :=
      le_trans hr_lt.le (min_le_left _ _)
    have hr_exp : r < Real.exp (-Real.exp 1) :=
      lt_of_lt_of_le hr_lt (min_le_right _ _)
    have hinv_gt : Real.exp (Real.exp 1) < 1 / r := by
      rw [Real.exp_neg] at hr_exp
      have h1 := one_div_lt_one_div_of_lt hr_pos hr_exp
      conv at h1 => lhs; rw [one_div, inv_inv]
      exact h1
    have hLr_gt_e : Real.exp 1 < Real.log (1 / r) := by
      have h := Real.log_lt_log (Real.exp_pos _) hinv_gt
      rwa [Real.log_exp] at h
    have hLr_pos : 0 < Real.log (1 / r) := lt_trans (Real.exp_pos 1) hLr_gt_e
    have hll_pos : 0 < Real.log (Real.log (1 / r)) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hLr_gt_e
      rw [Real.log_exp] at h
      exact lt_trans zero_lt_one h
    have hsq_r := hsqueeze hr_pos hr_le
    rw [abs_of_pos hll_pos] at hsq_r
    have hden_pos : 0 < c₁ * Real.log (1 / r) := mul_pos hc₁ hLr_pos
    rw [Real.norm_eq_abs, div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
    calc |β_sc (movingOctaveSel ℓ_conf M₁ q_uv r) - c₁ * Real.log (1 / r)| /
          (c₁ * Real.log (1 / r))
        ≤ (C_2l * (Real.log (Real.log (1 / r)) + (q_uv : ℝ) + 1)) /
            (c₁ * Real.log (1 / r)) :=
          div_le_div_of_nonneg_right hsq_r hden_pos.le
      _ = (C_2l / c₁) * (Real.log (Real.log (1 / r)) / Real.log (1 / r)) +
            ((C_2l * ((q_uv : ℝ) + 1) / c₁) / Real.log (1 / r)) := by
          field_simp [hc₁.ne', hLr_pos.ne']; ring
  refine ⟨hc₁, hC_pos, hβ_pos, hsqueeze, hrat, ?_⟩
  have hinv := hrat.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hsq := hinv.pow 2
  rw [one_pow] at hsq
  exact hsq.congr fun r ↦ by simp only [inv_div]


private lemma euclidNormSq4_nonneg (z : Spacetime4) : 0 ≤ euclidNormSq4 z :=
  Finset.sum_nonneg fun μ _ ↦ sq_nonneg (z μ)

private lemma euclidNorm4_nonneg (z : Spacetime4) : 0 ≤ euclidNorm4 z :=
  Real.sqrt_nonneg _

private lemma euclidNorm4_sq (z : Spacetime4) : (euclidNorm4 z) ^ 2 = euclidNormSq4 z :=
  Real.sq_sqrt (euclidNormSq4_nonneg z)

private lemma euclidNorm4_neg (z : Spacetime4) : euclidNorm4 (-z) = euclidNorm4 z := by
  unfold euclidNorm4 euclidNormSq4
  simp only [Pi.neg_apply, neg_sq]

private lemma euclidNorm4_sub_comm (x y : Spacetime4) :
    euclidNorm4 (x - y) = euclidNorm4 (y - x) := by
  rw [← neg_sub y x, euclidNorm4_neg]

private lemma euclidNorm4_add_le (x y : Spacetime4) :
    euclidNorm4 (x + y) ≤ euclidNorm4 x + euclidNorm4 y := by
  have hlag : (∑ μ : Fin 4, x μ * y μ) ^ 2 ≤ euclidNormSq4 x * euclidNormSq4 y := by
    unfold euclidNormSq4
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 0 * y 3 - x 3 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
      sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hip : ∑ μ : Fin 4, x μ * y μ ≤ euclidNorm4 x * euclidNorm4 y := by
    have hsq : (euclidNorm4 x * euclidNorm4 y) ^ 2 = euclidNormSq4 x * euclidNormSq4 y := by
      rw [mul_pow, euclidNorm4_sq, euclidNorm4_sq]
    have hnn : 0 ≤ euclidNorm4 x * euclidNorm4 y :=
      mul_nonneg (euclidNorm4_nonneg x) (euclidNorm4_nonneg y)
    nlinarith [sq_nonneg (∑ μ : Fin 4, x μ * y μ - euclidNorm4 x * euclidNorm4 y),
      sq_nonneg (∑ μ : Fin 4, x μ * y μ + euclidNorm4 x * euclidNorm4 y)]
  have hexp : euclidNormSq4 (x + y) =
      euclidNormSq4 x + 2 * (∑ μ : Fin 4, x μ * y μ) + euclidNormSq4 y := by
    unfold euclidNormSq4
    simp only [Fin.sum_univ_four, Pi.add_apply]
    ring
  unfold euclidNorm4
  refine (Real.sqrt_le_iff).mpr ⟨add_nonneg (euclidNorm4_nonneg x) (euclidNorm4_nonneg y), ?_⟩
  have h1 : (euclidNorm4 x + euclidNorm4 y) ^ 2 =
      euclidNormSq4 x + 2 * (euclidNorm4 x * euclidNorm4 y) + euclidNormSq4 y := by
    calc (euclidNorm4 x + euclidNorm4 y) ^ 2
        = (euclidNorm4 x) ^ 2 + 2 * (euclidNorm4 x * euclidNorm4 y) + (euclidNorm4 y) ^ 2 := by
          ring
      _ = euclidNormSq4 x + 2 * (euclidNorm4 x * euclidNorm4 y) + euclidNormSq4 y := by
          rw [euclidNorm4_sq, euclidNorm4_sq]
  change euclidNormSq4 (x + y) ≤ (euclidNorm4 x + euclidNorm4 y) ^ 2
  linarith

private lemma euclidNorm4_sub_le (x y : Spacetime4) :
    euclidNorm4 (x - y) ≤ euclidNorm4 x + euclidNorm4 y := by
  simpa only [sub_eq_add_neg, euclidNorm4_neg] using euclidNorm4_add_le x (-y)

private lemma euclidNorm4_le_of_sq_le {z : Spacetime4} {b : ℝ} (hb : 0 ≤ b)
    (h : euclidNormSq4 z ≤ b ^ 2) : euclidNorm4 z ≤ b := by
  unfold euclidNorm4
  exact (Real.sqrt_le_iff).mpr ⟨hb, h⟩

/-- **`MOAF1d` (`movingOctaveSel_twoPointRadialAF_coupling_weld`):**
    Welds `MOAF1c` directly with
    `QuotientUrsell4AndMovingOctaveAFWeld4D.moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz`:
    along `β_sc = faithfulTwoLoopBetaSchedule F_sc β_cross δβ`, if at the explicit moving octave
    `s₁(r) = movingOctaveSel ℓ_conf M₁ q_uv r` the coarse 2-point correlator `iterCoarseSiteCorr`
    approximates the **log-free coarse running-coupling Coulomb kernel**
    `(faithfulOneLoopSlope F_sc / β_sc (s₁(r)))² * c_AF_sc / |x₀ - x₁|⁸`, then BOTH unshifted
    cover `hLat_af` and Hasenfratz-rescaled `hLat_af_sc` hold. -/
theorem movingOctaveSel_twoPointRadialAF_coupling_weld
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (aSeq : ℕ → ℕ → ℝ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hcoarse_coulomb : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r₀ : ℝ), 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ →
        let s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
        let β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
        let c₁ := faithfulOneLoopSlope F_sc
        let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L)
        ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          have : NeZero (uvCoarseSide M₁ K s₁ m) :=
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁))
              (fun _ ↦ K m) s₁).ne'⟩
          let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
          let φ_coarse := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
              (c₁ / β_sc s₁) ^ 2 * c_AF_sc / (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε) :
    let β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L)
    let c_AF_G := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
    let Z_sc := fun m : ℕ ↦
      killingAmplitudeRatio F_sc L *
        canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_G (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  intro β_sc c_AF_sc c_AF_G Z_sc
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hNg_pos : 0 < simpleLieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hc_AF_pos : 0 < c_AF_sc :=
    (cAFCube_and_twoPointRadialAF_laws F_sc L hNg_pos one_pos).2.1
  refine moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz (M₁ := M₁)
    F_sc L hℓ K β_sc aSeq ?_
  intro ε hε
  obtain ⟨q_uv, r_c, hr_c_pos, hcoul⟩ := hcoarse_coulomb (ε / 2) (half_pos hε)
  set c₁ := faithfulOneLoopSlope F_sc
  have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
    hβc hB_nn hδ_lo hδ_abs
  have hlim_coup : Tendsto
      (fun r : ℝ ↦ (c₁ * Real.log (1 / r) / β_sc (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := h2l.2.2.2.2.2
  have hlim_lo : Tendsto
      (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r) + Real.log 2) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have t1 := tendsto_const_div_log_inv_nhdsWithin_zero (1 : ℝ)
    have t2 := tendsto_const_div_log_inv_nhdsWithin_zero (Real.log 2)
    have hc1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
      tendsto_const_nhds
    have hden : Tendsto
        (fun r : ℝ ↦ (1 / Real.log (1 / r)) ^ 2 + (1 + Real.log 2 / Real.log (1 / r)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have hd := (t1.pow 2).add ((hc1.add t2).pow 2)
      simpa using hd
    have hinv := hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with r hr_b hr_p
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_p] at hr_b
    have hLr : 0 < Real.log (1 / r) :=
      Real.log_pos (by rw [lt_div_iff₀ hr_p]; linarith)
    field_simp [hLr.ne']
  have hlim_hi : Tendsto
      (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r) - Real.log 2) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have t1 := tendsto_const_div_log_inv_nhdsWithin_zero (1 : ℝ)
    have t2 := tendsto_const_div_log_inv_nhdsWithin_zero (Real.log 2)
    have hc1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
      tendsto_const_nhds
    have hden : Tendsto
        (fun r : ℝ ↦ (1 / Real.log (1 / r)) ^ 2 + (1 - Real.log 2 / Real.log (1 / r)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have hd := (t1.pow 2).add ((hc1.sub t2).pow 2)
      simpa using hd
    have hinv := hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with r hr_b hr_p
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_p] at hr_b
    have hLr : 0 < Real.log (1 / r) :=
      Real.log_pos (by rw [lt_div_iff₀ hr_p]; linarith)
    field_simp [hLr.ne']
  set η : ℝ := (ε / 2) / (512 * c_AF_sc)
  have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_coup η hη_pos
  obtain ⟨r₂, hr₂_pos, hr₂_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_lo η hη_pos
  obtain ⟨r₃, hr₃_pos, hr₃_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_hi η hη_pos
  let r_η : ℝ := min (min r₁ r₂) r₃
  have hr_η_pos : 0 < r_η := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  let r₀ : ℝ := min (min r_c (1 / 4)) (r_η / 2)
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min hr_c_pos (by norm_num)) (half_pos hr_η_pos)
  refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le ↦ ?_⟩
  refine ⟨movingOctaveSel ℓ_conf M₁ q_uv r, fun {δ} hδ h4δ ↦ ?_⟩
  have hr_le_rc : r ≤ r_c := le_trans hr_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_le_q : r ≤ 1 / 4 := le_trans hr_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr_dist : dist r 0 < r_η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    have h1 : r ≤ r_η / 2 := le_trans hr_le (min_le_right _ _)
    linarith
  have h_coup_η :
      |(c₁ * Real.log (1 / r) / β_sc (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 - 1| < η := by
    have h := hr₁_spec hr_pos
      (lt_of_lt_of_le hr_dist (le_trans (min_le_left _ _) (min_le_left _ _)))
    rwa [Real.dist_eq] at h
  have h_lo_η :
      |(Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r) + Real.log 2) ^ 2) - 1| < η := by
    have h := hr₂_spec hr_pos
      (lt_of_lt_of_le hr_dist (le_trans (min_le_left _ _) (min_le_right _ _)))
    rwa [Real.dist_eq] at h
  have h_hi_η :
      |(Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r) - Real.log 2) ^ 2) - 1| < η := by
    have h := hr₃_spec hr_pos (lt_of_lt_of_le hr_dist (min_le_right _ _))
    rwa [Real.dist_eq] at h
  filter_upwards [hcoul r hr_pos hr_le_rc hδ h4δ] with m hm hsm x hx0 hx1
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set u := euclidNorm4 (x 0 - x 1)
  have hn0 : euclidNorm4 (x 0) ≤ δ := euclidNorm4_le_of_sq_le hδ.le hx0
  have hn1 : euclidNorm4 (x 1 - ![r, 0, 0, 0]) ≤ δ := euclidNorm4_le_of_sq_le hδ.le hx1
  have hnr : euclidNorm4 (![r, 0, 0, 0]) = r := by
    have hsq : euclidNormSq4 (![r, 0, 0, 0]) = r ^ 2 := by
      unfold euclidNormSq4
      simp [Fin.sum_univ_four]
    unfold euclidNorm4
    rw [hsq, Real.sqrt_sq hr_pos.le]
  have hu_lo : r / 2 ≤ u := by
    have htri : euclidNorm4 (![r, 0, 0, 0]) ≤
        euclidNorm4 (x 1 - x 0) + euclidNorm4 (x 1 - ![r, 0, 0, 0]) + euclidNorm4 (x 0) := by
      have hid : (![r, 0, 0, 0] : Spacetime4) =
          (x 1 - x 0) - (x 1 - ![r, 0, 0, 0]) + x 0 := by abel
      calc euclidNorm4 (![r, 0, 0, 0])
          = euclidNorm4 (((x 1 - x 0) - (x 1 - ![r, 0, 0, 0])) + x 0) := by rw [← hid]
        _ ≤ euclidNorm4 ((x 1 - x 0) - (x 1 - ![r, 0, 0, 0])) + euclidNorm4 (x 0) :=
            euclidNorm4_add_le _ _
        _ ≤ euclidNorm4 (x 1 - x 0) + euclidNorm4 (x 1 - ![r, 0, 0, 0]) + euclidNorm4 (x 0) := by
            linarith [euclidNorm4_sub_le (x 1 - x 0) (x 1 - ![r, 0, 0, 0])]
    rw [hnr, euclidNorm4_sub_comm (x 1) (x 0)] at htri
    dsimp only [u]
    linarith
  have hu_hi : u ≤ 2 * r := by
    have htri : u ≤ euclidNorm4 (x 0) + euclidNorm4 (x 1 - ![r, 0, 0, 0]) +
        euclidNorm4 (![r, 0, 0, 0]) := by
      have hid : x 0 - x 1 = x 0 - (x 1 - ![r, 0, 0, 0]) - ![r, 0, 0, 0] := by abel
      dsimp only [u]
      calc euclidNorm4 (x 0 - x 1)
          = euclidNorm4 ((x 0 - (x 1 - ![r, 0, 0, 0])) - ![r, 0, 0, 0]) := by rw [← hid]
        _ ≤ euclidNorm4 (x 0 - (x 1 - ![r, 0, 0, 0])) + euclidNorm4 (![r, 0, 0, 0]) :=
            euclidNorm4_sub_le _ _
        _ ≤ euclidNorm4 (x 0) + euclidNorm4 (x 1 - ![r, 0, 0, 0]) +
            euclidNorm4 (![r, 0, 0, 0]) := by
            linarith [euclidNorm4_sub_le (x 0) (x 1 - ![r, 0, 0, 0])]
    rw [hnr] at htri
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hr_pos) hu_lo
  have hru_le2 : r / u ≤ 2 := by
    rw [div_le_iff₀ hu_pos]; linarith
  have hru8_le : (r / u) ^ 8 ≤ 256 := by
    calc (r / u) ^ 8 ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) hru_le2 8
      _ = 256 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_ge4 : 4 ≤ 1 / r := by rw [le_div_iff₀ hr_pos]; linarith
  have hLr_ge2log2 : 2 * Real.log 2 ≤ Real.log (1 / r) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h := Real.log_le_log (by norm_num) hinv_ge4
    rw [h4, Real.log_pow] at h
    simpa using h
  have hLu_lo : Real.log (1 / r) - Real.log 2 ≤ Real.log (1 / u) := by
    have h1 : 1 / (2 * r) ≤ 1 / u :=
      one_div_le_one_div_of_le hu_pos hu_hi
    have h := Real.log_le_log (by positivity) h1
    have hrew : (1 : ℝ) / (2 * r) = (2 : ℝ)⁻¹ * (1 / r) := by ring
    rw [hrew, Real.log_mul (by norm_num) (by positivity), Real.log_inv] at h
    linarith
  have hLu_hi : Real.log (1 / u) ≤ Real.log (1 / r) + Real.log 2 := by
    have h1 : 1 / u ≤ 2 / r := by
      rw [div_le_div_iff₀ hu_pos hr_pos]
      linarith
    have h := Real.log_le_log (one_div_pos.mpr hu_pos) h1
    rw [div_eq_mul_one_div 2 r, Real.log_mul two_pos.ne' (one_div_pos.mpr hr_pos).ne'] at h
    linarith
  have hLr_sub_pos : 0 < Real.log (1 / r) - Real.log 2 := by linarith
  have hLu_pos : 0 < Real.log (1 / u) := lt_of_lt_of_le hLr_sub_pos hLu_lo
  have hden_lo : 1 + (Real.log (1 / r) - Real.log 2) ^ 2 ≤ 1 + (Real.log (1 / u)) ^ 2 := by
    linarith [pow_le_pow_left₀ hLr_sub_pos.le hLu_lo 2]
  have hden_hi : 1 + (Real.log (1 / u)) ^ 2 ≤ 1 + (Real.log (1 / r) + Real.log 2) ^ 2 := by
    linarith [pow_le_pow_left₀ hLu_pos.le hLu_hi 2]
  have hrat_lo : (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r) + Real.log 2) ^ 2) ≤
      (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_hi
  have hrat_hi : (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2) ≤
      (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r) - Real.log 2) ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_lo
  have hrat_diff : |(Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2) - 1| ≤ η := by
    rw [abs_le]
    exact ⟨by linarith [(abs_lt.mp h_lo_η).1], by linarith [(abs_lt.mp h_hi_η).2]⟩
  have h_both : |(c₁ * Real.log (1 / r) / β_sc s₁) ^ 2 -
      (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2)| ≤ 2 * η := by
    have htri := abs_sub_le ((c₁ * Real.log (1 / r) / β_sc s₁) ^ 2) 1
      ((Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2))
    rw [abs_sub_comm 1] at htri
    linarith [h_coup_η.le, hrat_diff]
  have hkern_diff : r ^ 8 * (Real.log (1 / r)) ^ 2 *
      |(c₁ / β_sc s₁) ^ 2 * c_AF_sc / u ^ 8 - twoPointRadialAF c_AF_sc u| ≤ ε / 2 := by
    have hβ_ne : β_sc s₁ ≠ 0 := (h2l.2.2.1 s₁).ne'
    have hden_u_pos : 0 < 1 + (Real.log (1 / u)) ^ 2 := by positivity
    have hrew : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |(c₁ / β_sc s₁) ^ 2 * c_AF_sc / u ^ 8 - twoPointRadialAF c_AF_sc u| =
        c_AF_sc * (r / u) ^ 8 *
          |(c₁ * Real.log (1 / r) / β_sc s₁) ^ 2 -
            (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2)| := by
      unfold twoPointRadialAF
      have hid : (c₁ / β_sc s₁) ^ 2 * c_AF_sc / u ^ 8 -
            c_AF_sc / (u ^ 8 * (1 + (Real.log (1 / u)) ^ 2)) =
          (c_AF_sc / u ^ 8) *
            ((c₁ / β_sc s₁) ^ 2 - 1 / (1 + (Real.log (1 / u)) ^ 2)) := by
        field_simp [hu_pos.ne', hden_u_pos.ne']
      rw [hid, abs_mul, abs_of_pos (div_pos hc_AF_pos (pow_pos hu_pos 8))]
      have hid2 : (Real.log (1 / r)) ^ 2 *
            |(c₁ / β_sc s₁) ^ 2 - 1 / (1 + (Real.log (1 / u)) ^ 2)| =
          |(Real.log (1 / r)) ^ 2 *
            ((c₁ / β_sc s₁) ^ 2 - 1 / (1 + (Real.log (1 / u)) ^ 2))| := by
        symm
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hid3 : (Real.log (1 / r)) ^ 2 *
            ((c₁ / β_sc s₁) ^ 2 - 1 / (1 + (Real.log (1 / u)) ^ 2)) =
          (c₁ * Real.log (1 / r) / β_sc s₁) ^ 2 -
            (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2) := by
        field_simp [hβ_ne, hden_u_pos.ne']
      calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
            (c_AF_sc / u ^ 8 * |(c₁ / β_sc s₁) ^ 2 - 1 / (1 + (Real.log (1 / u)) ^ 2)|)
          = c_AF_sc * (r / u) ^ 8 *
              ((Real.log (1 / r)) ^ 2 *
                |(c₁ / β_sc s₁) ^ 2 - 1 / (1 + (Real.log (1 / u)) ^ 2)|) := by
            rw [div_pow]; field_simp [hu_pos.ne']
        _ = c_AF_sc * (r / u) ^ 8 *
              |(c₁ * Real.log (1 / r) / β_sc s₁) ^ 2 -
                (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2)| := by
            rw [hid2, hid3]
    rw [hrew]
    calc c_AF_sc * (r / u) ^ 8 *
          |(c₁ * Real.log (1 / r) / β_sc s₁) ^ 2 -
            (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / u)) ^ 2)|
        ≤ (c_AF_sc * 256) * (2 * η) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hru8_le hc_AF_pos.le)
            h_both (abs_nonneg _) (by positivity)
      _ = ε / 2 := by
          dsimp only [η]
          field_simp [hc_AF_pos.ne']
          ring
  have hc_m := hm hsm x hx0 hx1
  have : NeZero (uvCoarseSide M₁ K s₁ m) :=
    ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s₁).ne'⟩
  set I_m := iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
    (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x
  change r ^ 8 * (Real.log (1 / r)) ^ 2 *
    |I_m - (c₁ / β_sc s₁) ^ 2 * c_AF_sc / u ^ 8| ≤ ε / 2 at hc_m
  change r ^ 8 * (Real.log (1 / r)) ^ 2 *
    |I_m - twoPointRadialAF c_AF_sc u| ≤ ε
  have htri := abs_sub_le I_m ((c₁ / β_sc s₁) ^ 2 * c_AF_sc / u ^ 8) (twoPointRadialAF c_AF_sc u)
  have hmul_tri := mul_le_mul_of_nonneg_left htri
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2)
  rw [mul_add] at hmul_tri
  linarith

/-!
## Section 2 (`MOAF2`): Discrete & Continuum 4D Tree-Vertex Convolution Bounds (`≍ g² δ⁻⁴`)
-/

/-- Continuum regularized 4-leg tree-vertex kernel `∏_{i=0}^3 (|x_i - v| + a)⁻²` on `ℝ⁴`. -/
def treeVertexKer4D (a : ℝ) (x : SpacetimeN 4) (v : Spacetime4) : ℝ :=
  ∏ i : Fin 4, 1 / (euclidNorm4 (x i - v) + a) ^ 2

/-- Continuum 4D ball convolution `∫_{|v| ≤ R} ∏_{i=0}^3 (|x_i - v| + a)⁻² dv`. -/
def treeVertexBallInt4D (a R : ℝ) (x : SpacetimeN 4) : ℝ :=
  ∫ v in {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2}, treeVertexKer4D a x v

/-- Discrete 4D lattice vertex sum `a⁴ ∑_{n ∈ S} ∏_{i=0}^3 (|x_i - a n| + a)⁻²`. -/
def treeVertexLatSum4D (a : ℝ) (S : Finset (Fin 4 → ℤ)) (x : SpacetimeN 4) : ℝ :=
  a ^ 4 * ∑ n ∈ S, treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ))

/-- Nonnegative integer orthant box `{0, …, ⌊r / (2 a)⌋}⁴ ⊂ ℤ⁴` witnessing `[0, r / 2]⁴` lattice
    density for `treeVertexLatSum4D` lower bounds. -/
def latHalfBox4 (a r : ℝ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (0 : ℤ) (Nat.floor (r / (2 * a)) : ℤ)

private def cubeBox4 (c : Spacetime4) (L : ℝ) : Set Spacetime4 :=
  Set.Icc (fun μ ↦ c μ - L) (fun μ ↦ c μ + L)

private def supDist4 (x y : Spacetime4) : ℝ :=
  max (max |x 0 - y 0| |x 1 - y 1|) (max |x 2 - y 2| |x 3 - y 3|)

private lemma supDist4_comm (x y : Spacetime4) : supDist4 x y = supDist4 y x := by
  unfold supDist4
  simp only [abs_sub_comm]

private lemma mem_cubeBox4_iff {c v : Spacetime4} {L : ℝ} :
    v ∈ cubeBox4 c L ↔ supDist4 v c ≤ L := by
  unfold cubeBox4 supDist4
  simp only [Set.mem_Icc, Pi.le_def, max_le_iff, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨⟨by linarith [hlo 0], by linarith [hhi 0]⟩,
      ⟨by linarith [hlo 1], by linarith [hhi 1]⟩⟩,
      ⟨⟨by linarith [hlo 2], by linarith [hhi 2]⟩,
      ⟨by linarith [hlo 3], by linarith [hhi 3]⟩⟩⟩
  · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩⟩
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · interval_cases i
      · change c 0 - L ≤ v 0; linarith
      · change c 1 - L ≤ v 1; linarith
      · change c 2 - L ≤ v 2; linarith
      · change c 3 - L ≤ v 3; linarith
    · interval_cases i
      · change v 0 ≤ c 0 + L; linarith
      · change v 1 ≤ c 1 + L; linarith
      · change v 2 ≤ c 2 + L; linarith
      · change v 3 ≤ c 3 + L; linarith

private lemma supDist4_le_euclidNorm4_and_le_two (x y : Spacetime4) :
    0 ≤ supDist4 x y ∧
    supDist4 x y ≤ euclidNorm4 (x - y) ∧
    euclidNorm4 (x - y) ≤ 2 * supDist4 x y := by
  have h0 : 0 ≤ supDist4 x y := by
    unfold supDist4; exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hcoord_le : ∀ μ : Fin 4, |x μ - y μ| ≤ supDist4 x y := fun μ ↦ by
    unfold supDist4
    fin_cases μ
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hsq_lo : (supDist4 x y) ^ 2 ≤ euclidNormSq4 (x - y) := by
    unfold euclidNormSq4
    simp only [Fin.sum_univ_four, Pi.sub_apply]
    have hex : supDist4 x y = |x 0 - y 0| ∨ supDist4 x y = |x 1 - y 1| ∨
        supDist4 x y = |x 2 - y 2| ∨ supDist4 x y = |x 3 - y 3| := by
      unfold supDist4
      rcases max_choice (max |x 0 - y 0| |x 1 - y 1|) (max |x 2 - y 2| |x 3 - y 3|) with hL | hR
      · rw [hL]
        rcases max_choice |x 0 - y 0| |x 1 - y 1| with h00 | h01
        · exact Or.inl h00
        · exact Or.inr (Or.inl h01)
      · rw [hR]
        rcases max_choice |x 2 - y 2| |x 3 - y 3| with h02 | h03
        · exact Or.inr (Or.inr (Or.inl h02))
        · exact Or.inr (Or.inr (Or.inr h03))
    rcases hex with h | h | h | h <;>
      · rw [h, sq_abs]
        linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
          sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have hsq_hi : euclidNormSq4 (x - y) ≤ (2 * supDist4 x y) ^ 2 := by
    unfold euclidNormSq4
    have hμ : ∀ μ : Fin 4, (x μ - y μ) ^ 2 ≤ (supDist4 x y) ^ 2 := fun μ ↦ by
      rw [← sq_abs (x μ - y μ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le μ) 2
    simp only [Fin.sum_univ_four, Pi.sub_apply]
    linarith [hμ 0, hμ 1, hμ 2, hμ 3]
  refine ⟨h0, ?_, euclidNorm4_le_of_sq_le (by positivity) hsq_hi⟩
  unfold euclidNorm4
  exact (Real.le_sqrt h0 (euclidNormSq4_nonneg _)).mpr hsq_lo

private lemma volume_cubeBox4 (c : Spacetime4) {L : ℝ} (hL : 0 ≤ L) :
    volume (cubeBox4 c L) = ENNReal.ofReal ((2 * L) ^ 4) ∧
    (volume (cubeBox4 c L)).toReal = 16 * L ^ 4 := by
  have hvol : volume (cubeBox4 c L) = ENNReal.ofReal ((2 * L) ^ 4) := by
    have hpi : cubeBox4 c L = Set.univ.pi fun μ : Fin 4 ↦ Set.Icc (c μ - L) (c μ + L) := by
      ext v; simp [cubeBox4, Set.mem_Icc, Pi.le_def]
    rw [hpi]
    change ((Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ))
      (Set.univ.pi fun μ : Fin 4 ↦ Set.Icc (c μ - L) (c μ + L))) =
      ENNReal.ofReal ((2 * L) ^ 4)
    rw [Measure.pi_pi]
    have hsub : ∀ μ : Fin 4,
        (volume : Measure ℝ) (Set.Icc (c μ - L) (c μ + L)) = ENNReal.ofReal (2 * L) := fun μ ↦ by
      rw [Real.volume_Icc]
      congr 1; ring
    simp_rw [hsub]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity)]
  refine ⟨hvol, ?_⟩
  rw [hvol, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma continuous_euclidNorm4 : Continuous euclidNorm4 := by
  unfold euclidNorm4 euclidNormSq4
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum Finset.univ fun μ _ ↦ (continuous_apply μ).pow 2)

private lemma continuous_treeVertexKer4D {a : ℝ} (ha : 0 < a) (x : SpacetimeN 4) :
    Continuous (treeVertexKer4D a x) := by
  unfold treeVertexKer4D
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hden : Continuous (fun v : Spacetime4 ↦ (euclidNorm4 (x i - v) + a) ^ 2) :=
    ((continuous_euclidNorm4.comp (continuous_const.sub continuous_id)).add
      continuous_const).pow 2
  exact continuous_const.div hden fun v ↦ by
    have hnn := euclidNorm4_nonneg (x i - v)
    positivity

private lemma setIntegral_le_of_finset_cover
    {ι : Type*} (I : Finset ι) {f : Spacetime4 → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ v, 0 ≤ f v) {c₀ : Spacetime4} {L₀ : ℝ}
    {A : Set Spacetime4} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ cubeBox4 c₀ L₀)
    {E : ι → Set Spacetime4} (hE_meas : ∀ i ∈ I, MeasurableSet (E i))
    (hE_sub : ∀ i ∈ I, E i ⊆ cubeBox4 c₀ L₀)
    (hcov : A ⊆ ⋃ i ∈ I, E i) :
    ∫ v in A, f v ≤ ∑ i ∈ I, ∫ v in E i, f v := by
  have hf_box : IntegrableOn f (cubeBox4 c₀ L₀) volume :=
    hf_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hA_int : Integrable (A.indicator f) volume :=
    (hf_box.mono_set hA_sub).integrable_indicator hA_meas
  have hE_int : ∀ i ∈ I, Integrable ((E i).indicator f) volume :=
    fun i hi ↦ (hf_box.mono_set (hE_sub i hi)).integrable_indicator (hE_meas i hi)
  rw [← MeasureTheory.integral_indicator hA_meas]
  have hsum_eq : (∑ i ∈ I, ∫ v in E i, f v) = ∫ v, ∑ i ∈ I, (E i).indicator f v := by
    rw [MeasureTheory.integral_finsetSum I hE_int]
    exact Finset.sum_congr rfl fun i hi ↦ (MeasureTheory.integral_indicator (hE_meas i hi)).symm
  rw [hsum_eq]
  refine MeasureTheory.integral_mono hA_int (MeasureTheory.integrable_finsetSum I hE_int) fun v ↦ ?_
  by_cases hv : v ∈ A
  · have hvU := hcov hv
    rw [Set.mem_iUnion₂] at hvU
    obtain ⟨i₀, hi₀, hvi₀⟩ := hvU
    rw [Set.indicator_of_mem hv]
    calc f v = (E i₀).indicator f v := (Set.indicator_of_mem hvi₀ f).symm
      _ ≤ ∑ i ∈ I, (E i).indicator f v :=
          Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun u _ ↦ hf_nn u) v) hi₀
  · rw [Set.indicator_of_notMem hv]
    exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun u _ ↦ hf_nn u) v

private lemma setIntegral_le_const_mul_toReal
    {f : Spacetime4 → ℝ} (hf_cont : Continuous f)
    {c₀ : Spacetime4} {L₀ : ℝ}
    {E : Set Spacetime4} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ cubeBox4 c₀ L₀)
    {B : ℝ} (hB : ∀ v ∈ E, f v ≤ B) :
    ∫ v in E, f v ≤ B * (volume E).toReal := by
  have hf_E : IntegrableOn f E volume :=
    (hf_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set hE_sub
  have hconst_E : IntegrableOn (fun _ : Spacetime4 ↦ B) E volume :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set hE_sub
  calc ∫ v in E, f v ≤ ∫ _v in E, B :=
        MeasureTheory.setIntegral_mono_on hf_E hconst_E hE_meas hB
    _ = B * (volume E).toReal := by
        rw [MeasureTheory.setIntegral_const, Measure.real, smul_eq_mul, mul_comm]

private lemma diff_subset_biUnion_range {α : Type*} (S : ℕ → Set α) (M : ℕ) :
    S M \ S 0 ⊆ ⋃ k ∈ Finset.range M, (S (k + 1) \ S k) := by
  induction M with
  | zero => simp
  | succ m ih =>
      intro x hx
      by_cases hxm : x ∈ S m
      · have hsub := ih ⟨hxm, hx.2⟩
        rw [Set.mem_iUnion₂] at hsub ⊢
        obtain ⟨k, hk, hxk⟩ := hsub
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hxk⟩
      · exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self m)) ⟨hx.1, hxm⟩

private lemma subset_last_union_biUnion_diff {α : Type*} (S : ℕ → Set α) (M : ℕ) :
    S 0 ⊆ S M ∪ ⋃ k ∈ Finset.range M, (S k \ S (k + 1)) := by
  induction M with
  | zero => intro x hx; exact Or.inl hx
  | succ m ih =>
      intro x hx
      rcases ih hx with hxm | hU
      · by_cases hxm1 : x ∈ S (m + 1)
        · exact Or.inl hxm1
        · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self m)) ⟨hxm, hxm1⟩)
      · right
        rw [Set.mem_iUnion₂] at hU ⊢
        obtain ⟨k, hk, hxk⟩ := hU
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hxk⟩

private lemma geom_sum_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q) := by
  have htel : (1 - q) * ∑ k ∈ Finset.range M, q ^ k = 1 - q ^ M := by
    induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have h1mq : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1mq, mul_comm, htel]
  linarith [pow_nonneg hq0 M]

private lemma inner_cubeBox4_inv_sq_integral_le (c : Spacetime4) {r₀ a : ℝ}
    (hr₀ : 0 < r₀) (ha : 0 < a) :
    ∫ v in cubeBox4 c r₀, 1 / (euclidNorm4 (c - v) + a) ^ 2 ≤ 102 * r₀ ^ 2 := by
  set f : Spacetime4 → ℝ := fun v ↦ 1 / (euclidNorm4 (c - v) + a) ^ 2
  have hf_cont : Continuous f := by
    refine continuous_const.div ?_ fun v ↦ by
      have hnn := euclidNorm4_nonneg (c - v); positivity
    exact ((continuous_euclidNorm4.comp (continuous_const.sub continuous_id)).add
      continuous_const).pow 2
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
    dsimp only [f]; have hnn := euclidNorm4_nonneg (c - v); positivity
  obtain ⟨M_in, hM_in⟩ := pow_unbounded_of_one_lt (r₀ / a) one_lt_two
  let r_seq : ℕ → ℝ := fun k ↦ r₀ / (2 : ℝ) ^ k
  let S_seq : ℕ → Set Spacetime4 := fun k ↦ cubeBox4 c (r_seq k)
  have hr_pos : ∀ k : ℕ, 0 < r_seq k := fun k ↦ by dsimp only [r_seq]; positivity
  have hr_le0 : ∀ k : ℕ, r_seq k ≤ r₀ := fun k ↦ by
    dsimp only [r_seq]
    exact div_le_self hr₀.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hS_sub0 : ∀ k : ℕ, S_seq k ⊆ cubeBox4 c r₀ := fun k v hv ↦ by
    rw [mem_cubeBox4_iff] at hv ⊢
    exact le_trans hv (hr_le0 k)
  let E_all : Option (Fin M_in) → Set Spacetime4
    | none => S_seq M_in
    | some k => S_seq k.1 \ S_seq (k.1 + 1)
  have hE_meas : ∀ o ∈ (Finset.univ : Finset (Option (Fin M_in))), MeasurableSet (E_all o) := by
    intro o _
    cases o with
    | none => exact measurableSet_Icc
    | some _ => exact measurableSet_Icc.diff measurableSet_Icc
  have hE_sub : ∀ o ∈ (Finset.univ : Finset (Option (Fin M_in))),
      E_all o ⊆ cubeBox4 c r₀ := by
    intro o _
    cases o with
    | none => exact hS_sub0 M_in
    | some k => exact Set.sdiff_subset.trans (hS_sub0 k.1)
  have hcov : cubeBox4 c r₀ ⊆ ⋃ o ∈ (Finset.univ : Finset (Option (Fin M_in))), E_all o := by
    intro v hv
    have hs0 : v ∈ S_seq 0 := by simpa [S_seq, r_seq] using hv
    rcases subset_last_union_biUnion_diff S_seq M_in hs0 with hcore | hsh
    · exact Set.mem_biUnion (Finset.mem_univ none) hcore
    · rw [Set.mem_iUnion₂] at hsh
      obtain ⟨k, hk, hvk⟩ := hsh
      exact Set.mem_biUnion (Finset.mem_univ (some ⟨k, Finset.mem_range.mp hk⟩)) hvk
  have hsplit := setIntegral_le_of_finset_cover Finset.univ hf_cont hf_nn
    (A := cubeBox4 c r₀) measurableSet_Icc (Subset.rfl) hE_meas hE_sub hcov
  have huniv_sum : (∑ o : Option (Fin M_in), ∫ v in E_all o, f v) =
      (∫ v in S_seq M_in, f v) +
        ∑ k ∈ Finset.range M_in, ∫ v in (S_seq k \ S_seq (k + 1)), f v := by
    rw [Fintype.sum_option]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ v in (S_seq k \ S_seq (k + 1)), f v) M_in]
  have hcore_le : ∫ v in S_seq M_in, f v ≤ 16 * r₀ ^ 2 := by
    have hrM_lt_a : r_seq M_in < a := by
      dsimp only [r_seq]
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ ha).mp hM_in
      linarith
    have hb : ∀ v ∈ S_seq M_in, f v ≤ 1 / a ^ 2 := fun v _ ↦ by
      dsimp only [f]
      refine one_div_le_one_div_of_le (sq_pos_of_pos ha) ?_
      exact pow_le_pow_left₀ ha.le (by linarith [euclidNorm4_nonneg (c - v)]) 2
    have hint := setIntegral_le_const_mul_toReal hf_cont
      (E := S_seq M_in) measurableSet_Icc (hS_sub0 M_in) hb
    have hvolM : (volume (S_seq M_in)).toReal = 16 * (r_seq M_in) ^ 4 :=
      (volume_cubeBox4 c (hr_pos M_in).le).2
    rw [hvolM] at hint
    have hr4 : (r_seq M_in) ^ 4 ≤ a ^ 2 * r₀ ^ 2 := by
      have hs1 : (r_seq M_in) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (hr_pos M_in).le hrM_lt_a.le 2
      have hs2 : (r_seq M_in) ^ 2 ≤ r₀ ^ 2 :=
        pow_le_pow_left₀ (hr_pos M_in).le (hr_le0 M_in) 2
      calc (r_seq M_in) ^ 4 = (r_seq M_in) ^ 2 * (r_seq M_in) ^ 2 := by ring
        _ ≤ a ^ 2 * r₀ ^ 2 := mul_le_mul hs1 hs2 (sq_nonneg _) (sq_nonneg _)
    calc ∫ v in S_seq M_in, f v ≤ (1 / a ^ 2) * (16 * (r_seq M_in) ^ 4) := hint
      _ ≤ (1 / a ^ 2) * (16 * (a ^ 2 * r₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr4 (by norm_num)) (by positivity)
      _ = 16 * r₀ ^ 2 := by field_simp [ha.ne']
  have hshell_le : ∀ k : ℕ,
      ∫ v in (S_seq k \ S_seq (k + 1)), f v ≤ 64 * r₀ ^ 2 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hb : ∀ v ∈ S_seq k \ S_seq (k + 1), f v ≤ 1 / (r_seq (k + 1)) ^ 2 := by
      intro v hv
      have hnot : ¬ supDist4 v c ≤ r_seq (k + 1) := fun hle ↦ hv.2 (mem_cubeBox4_iff.mpr hle)
      push Not at hnot
      have hnorm : r_seq (k + 1) < euclidNorm4 (c - v) := by
        rw [supDist4_comm] at hnot
        exact lt_of_lt_of_le hnot (supDist4_le_euclidNorm4_and_le_two c v).2.1
      dsimp only [f]
      refine one_div_le_one_div_of_le (sq_pos_of_pos (hr_pos (k + 1))) ?_
      exact pow_le_pow_left₀ (hr_pos (k + 1)).le (by linarith) 2
    have hint := setIntegral_le_const_mul_toReal hf_cont
      (measurableSet_Icc.diff measurableSet_Icc)
      (Set.sdiff_subset.trans (hS_sub0 k)) hb
    have hvol_le : (volume (S_seq k \ S_seq (k + 1))).toReal ≤ 16 * (r_seq k) ^ 4 := by
      have hfin : volume (S_seq k) < ⊤ := by
        dsimp only [S_seq]
        rw [(volume_cubeBox4 c (hr_pos k).le).1]; exact ENNReal.ofReal_lt_top
      calc (volume (S_seq k \ S_seq (k + 1))).toReal
          ≤ (volume (S_seq k)).toReal :=
            ENNReal.toReal_mono hfin.ne (measure_mono Set.sdiff_subset)
        _ = 16 * (r_seq k) ^ 4 := (volume_cubeBox4 c (hr_pos k).le).2
    calc ∫ v in (S_seq k \ S_seq (k + 1)), f v
        ≤ (1 / (r_seq (k + 1)) ^ 2) * (16 * (r_seq k) ^ 4) :=
          le_trans hint (mul_le_mul_of_nonneg_left hvol_le (by positivity))
      _ = 64 * r₀ ^ 2 * (1 / 4 : ℝ) ^ k := by
          dsimp only [r_seq]
          rw [pow_succ (2 : ℝ) k, _root_.one_div_pow]
          have hp_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
          have h4_ne : ((4 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          field_simp [hr₀.ne', hp_ne, h4_ne]
          rw [h4k]
          ring
  have hsum_shells : ∑ k ∈ Finset.range M_in, ∫ v in (S_seq k \ S_seq (k + 1)), f v ≤
      (256 / 3 : ℝ) * r₀ ^ 2 := by
    calc ∑ k ∈ Finset.range M_in, ∫ v in (S_seq k \ S_seq (k + 1)), f v
        ≤ ∑ k ∈ Finset.range M_in, 64 * r₀ ^ 2 * (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hshell_le k
      _ = 64 * r₀ ^ 2 * ∑ k ∈ Finset.range M_in, (1 / 4 : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * r₀ ^ 2 * (1 / (1 - (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (geom_sum_lt_one_le (by norm_num) (by norm_num) M_in)
            (by positivity)
      _ = (256 / 3 : ℝ) * r₀ ^ 2 := by ring
  rw [huniv_sum] at hsplit
  nlinarith [sq_nonneg r₀]

private lemma outer_far_inv_pow8_integral_le (c : Spacetime4) {δ a R : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hR : 0 < R) :
    ∫ v in {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2 ∧ δ / 2 ≤ euclidNorm4 (c - v)},
      1 / (euclidNorm4 (c - v) + a) ^ 8 ≤ 1120000 / δ ^ 4 := by
  set f : Spacetime4 → ℝ := fun v ↦ 1 / (euclidNorm4 (c - v) + a) ^ 8
  have hf_cont : Continuous f := by
    refine continuous_const.div ?_ fun v ↦ by
      have hnn := euclidNorm4_nonneg (c - v); positivity
    exact ((continuous_euclidNorm4.comp (continuous_const.sub continuous_id)).add
      continuous_const).pow 8
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
    dsimp only [f]; have hnn := euclidNorm4_nonneg (c - v); positivity
  set ρ₀ : ℝ := δ / 8
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  obtain ⟨M_out, hM_out⟩ := pow_unbounded_of_one_lt ((R + euclidNorm4 c) / ρ₀) one_lt_two
  let R_seq : ℕ → ℝ := fun k ↦ ρ₀ * (2 : ℝ) ^ k
  let S_seq : ℕ → Set Spacetime4 := fun k ↦ cubeBox4 c (R_seq k)
  have hR_pos : ∀ k : ℕ, 0 < R_seq k := fun k ↦ by dsimp only [R_seq]; positivity
  have hS_subM : ∀ k ∈ Finset.range M_out,
      S_seq (k + 1) \ S_seq k ⊆ S_seq M_out := by
    intro k hk v hv
    have hk1 : k + 1 ≤ M_out := Finset.mem_range.mp hk
    have hv1 := mem_cubeBox4_iff.mp hv.1
    rw [mem_cubeBox4_iff]
    refine le_trans hv1 ?_
    dsimp only [R_seq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk1) hρ₀.le
  set A_far := {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2 ∧ δ / 2 ≤ euclidNorm4 (c - v)}
  have hns_cont : Continuous euclidNormSq4 :=
    continuous_finsetSum Finset.univ fun μ _ ↦ (continuous_apply μ).pow 2
  have hA_meas : MeasurableSet A_far := by
    exact (isClosed_le hns_cont continuous_const).measurableSet.inter
      (isClosed_le continuous_const
        (continuous_euclidNorm4.comp (continuous_const.sub continuous_id))).measurableSet
  have hA_diff : A_far ⊆ S_seq M_out \ S_seq 0 := by
    intro v ⟨hvR, hvδ⟩
    refine ⟨mem_cubeBox4_iff.mpr ?_, fun hv0 ↦ ?_⟩
    · have hnv : euclidNorm4 v ≤ R := euclidNorm4_le_of_sq_le hR.le hvR
      have hsd : supDist4 v c ≤ R + euclidNorm4 c := by
        have h1 := (supDist4_le_euclidNorm4_and_le_two v c).2.1
        have h2 := euclidNorm4_sub_le v c
        linarith
      have hlt : R + euclidNorm4 c < R_seq M_out := by
        dsimp only [R_seq]
        have h1 := (div_lt_iff₀ hρ₀).mp hM_out
        linarith
      exact le_of_lt (lt_of_le_of_lt hsd hlt)
    · have h0 := mem_cubeBox4_iff.mp hv0
      have h2 := (supDist4_le_euclidNorm4_and_le_two c v).2.2
      rw [supDist4_comm] at h0
      dsimp only [R_seq, ρ₀] at h0
      linarith
  have hcov : A_far ⊆ ⋃ k ∈ Finset.range M_out, (S_seq (k + 1) \ S_seq k) :=
    hA_diff.trans (diff_subset_biUnion_range S_seq M_out)
  have hsplit := setIntegral_le_of_finset_cover (Finset.range M_out) hf_cont hf_nn
    hA_meas (hA_diff.trans Set.sdiff_subset)
    (fun _ _ ↦ measurableSet_Icc.diff measurableSet_Icc) hS_subM hcov
  have hshell_le : ∀ k ∈ Finset.range M_out,
      ∫ v in (S_seq (k + 1) \ S_seq k), f v ≤ (1048576 / δ ^ 4) * (1 / 16 : ℝ) ^ k := by
    intro k hk
    have hb : ∀ v ∈ S_seq (k + 1) \ S_seq k, f v ≤ 1 / (R_seq k) ^ 8 := by
      intro v hv
      have hnot : ¬ supDist4 v c ≤ R_seq k := fun hle ↦ hv.2 (mem_cubeBox4_iff.mpr hle)
      push Not at hnot
      rw [supDist4_comm] at hnot
      have hnorm : R_seq k < euclidNorm4 (c - v) :=
        lt_of_lt_of_le hnot (supDist4_le_euclidNorm4_and_le_two c v).2.1
      dsimp only [f]
      refine one_div_le_one_div_of_le (pow_pos (hR_pos k) 8) ?_
      exact pow_le_pow_left₀ (hR_pos k).le (by linarith) 8
    have hint := setIntegral_le_const_mul_toReal hf_cont
      (measurableSet_Icc.diff measurableSet_Icc) (hS_subM k hk) hb
    have hvol_le : (volume (S_seq (k + 1) \ S_seq k)).toReal ≤ 16 * (R_seq (k + 1)) ^ 4 := by
      have hfin : volume (S_seq (k + 1)) < ⊤ := by
        dsimp only [S_seq]
        rw [(volume_cubeBox4 c (hR_pos (k + 1)).le).1]; exact ENNReal.ofReal_lt_top
      calc (volume (S_seq (k + 1) \ S_seq k)).toReal
          ≤ (volume (S_seq (k + 1))).toReal :=
            ENNReal.toReal_mono hfin.ne (measure_mono Set.sdiff_subset)
        _ = 16 * (R_seq (k + 1)) ^ 4 := (volume_cubeBox4 c (hR_pos (k + 1)).le).2
    calc ∫ v in (S_seq (k + 1) \ S_seq k), f v
        ≤ (1 / (R_seq k) ^ 8) * (16 * (R_seq (k + 1)) ^ 4) :=
          le_trans hint (mul_le_mul_of_nonneg_left hvol_le (by positivity))
      _ = (1048576 / δ ^ 4) * (1 / 16 : ℝ) ^ k := by
          dsimp only [R_seq, ρ₀]
          rw [pow_succ (2 : ℝ) k, _root_.one_div_pow]
          have hp_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
          have h16_ne : ((16 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          have h16k : (16 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 4 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          field_simp [hδ.ne', hp_ne, h16_ne]
          rw [h16k]
          ring
  calc ∫ v in A_far, f v
      ≤ ∑ k ∈ Finset.range M_out, (1048576 / δ ^ 4) * (1 / 16 : ℝ) ^ k :=
        le_trans hsplit (Finset.sum_le_sum hshell_le)
    _ = (1048576 / δ ^ 4) * ∑ k ∈ Finset.range M_out, (1 / 16 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1048576 / δ ^ 4) * (1 / (1 - (1 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_left (geom_sum_lt_one_le (by norm_num) (by norm_num) M_out)
          (by positivity)
    _ ≤ 1120000 / δ ^ 4 := by
        have hnum : (1048576 : ℝ) * (1 / (1 - (1 / 16 : ℝ))) ≤ 1120000 := by norm_num
        calc (1048576 / δ ^ 4) * (1 / (1 - (1 / 16 : ℝ)))
            = (1048576 * (1 / (1 - (1 / 16 : ℝ)))) / δ ^ 4 := by ring
          _ ≤ 1120000 / δ ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)

/-- **`MOAF2a` (`treeVertexBallInt4D_and_latSum4D_upper_of_offDiagShell`):**
    For any 4 well-separated points `x ∈ offDiagShell4D 4 δ` (`0 < δ`), any UV cutoff `0 < a`,
    any ball radius `0 < R`, and any finite lattice set `S : Finset (Fin 4 → ℤ)`:
    `0 ≤ treeVertexBallInt4D a R x ≤ 1200000 / δ⁴` and
    `0 ≤ treeVertexLatSum4D a S x ≤ 307200000 / δ⁴`. -/
theorem treeVertexBallInt4D_and_latSum4D_upper_of_offDiagShell
    {δ a R : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hR : 0 < R)
    {x : SpacetimeN 4} (hx : x ∈ offDiagShell4D 4 δ)
    (S : Finset (Fin 4 → ℤ)) :
    0 ≤ treeVertexBallInt4D a R x ∧
    treeVertexBallInt4D a R x ≤ 1200000 / δ ^ 4 ∧
    0 ≤ treeVertexLatSum4D a S x ∧
    treeVertexLatSum4D a S x ≤ 307200000 / δ ^ 4 := by
  have hker_nn : ∀ (x' : SpacetimeN 4) (v : Spacetime4), 0 ≤ treeVertexKer4D a x' v := by
    intro x' v
    unfold treeVertexKer4D
    exact Finset.prod_nonneg fun i _ ↦ by
      have hnn := euclidNorm4_nonneg (x' i - v); positivity
  have hball_bound : ∀ {R' : ℝ}, 0 < R' → treeVertexBallInt4D a R' x ≤ 1200000 / δ ^ 4 := by
    intro R' hR'
    set B_R := {v : Spacetime4 | euclidNormSq4 v ≤ R' ^ 2}
    have hB_meas : MeasurableSet B_R :=
      (isClosed_le (continuous_finsetSum Finset.univ fun μ _ ↦ (continuous_apply μ).pow 2)
        continuous_const).measurableSet
    have hB_sub : B_R ⊆ cubeBox4 0 R' := by
      intro v hv
      rw [mem_cubeBox4_iff]
      exact le_trans (supDist4_le_euclidNorm4_and_le_two v 0).2.1
        (by simpa using euclidNorm4_le_of_sq_le hR'.le hv)
    let E_part : Option (Fin 4) → Set Spacetime4
      | none => {v : Spacetime4 | euclidNormSq4 v ≤ R' ^ 2 ∧
          ∀ i : Fin 4, δ / 2 ≤ euclidNorm4 (x i - v)}
      | some i => {v : Spacetime4 | euclidNormSq4 v ≤ R' ^ 2 ∧
          euclidNorm4 (x i - v) < δ / 2}
    have hE_meas : ∀ o ∈ (Finset.univ : Finset (Option (Fin 4))),
        MeasurableSet (E_part o) := by
      intro o _
      cases o with
      | none =>
          have hi : E_part none = B_R ∩ ⋂ i : Fin 4,
              {v : Spacetime4 | δ / 2 ≤ euclidNorm4 (x i - v)} := by
            ext v; simp [E_part, B_R]
          rw [hi]
          refine hB_meas.inter (MeasurableSet.iInter fun i ↦ ?_)
          exact (isClosed_le continuous_const
            (continuous_euclidNorm4.comp (continuous_const.sub continuous_id))).measurableSet
      | some i =>
          exact hB_meas.inter (isOpen_lt
            (continuous_euclidNorm4.comp (continuous_const.sub continuous_id))
            continuous_const).measurableSet
    have hE_sub : ∀ o ∈ (Finset.univ : Finset (Option (Fin 4))),
        E_part o ⊆ cubeBox4 0 R' := by
      intro o _ v hv
      cases o with
      | none => exact hB_sub hv.1
      | some _ => exact hB_sub hv.1
    have hcov : B_R ⊆ ⋃ o ∈ (Finset.univ : Finset (Option (Fin 4))), E_part o := by
      intro v hv
      by_cases hfar : ∀ i : Fin 4, δ / 2 ≤ euclidNorm4 (x i - v)
      · exact Set.mem_biUnion (Finset.mem_univ none) ⟨hv, hfar⟩
      · push Not at hfar
        obtain ⟨i, hi⟩ := hfar
        exact Set.mem_biUnion (Finset.mem_univ (some i)) ⟨hv, hi⟩
    have hsplit := setIntegral_le_of_finset_cover Finset.univ (continuous_treeVertexKer4D ha x)
      (hker_nn x) hB_meas hB_sub hE_meas hE_sub hcov
    rw [Fintype.sum_option] at hsplit
    have hfar_le : ∫ v in E_part none, treeVertexKer4D a x v ≤ 1120000 / δ ^ 4 := by
      have hf_cont := continuous_treeVertexKer4D ha x
      have hf_E : IntegrableOn (treeVertexKer4D a x) (E_part none) volume :=
        (hf_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          (hE_sub none (Finset.mem_univ _))
      let g_i : Fin 4 → Spacetime4 → ℝ := fun i v ↦ 1 / (euclidNorm4 (x i - v) + a) ^ 8
      have hg_cont : ∀ i : Fin 4, Continuous (g_i i) := fun i ↦ by
        refine continuous_const.div ?_ fun v ↦ by
          have hnn := euclidNorm4_nonneg (x i - v); positivity
        exact ((continuous_euclidNorm4.comp (continuous_const.sub continuous_id)).add
          continuous_const).pow 8
      have hsum_cont : Continuous (fun v ↦ (1 / 4 : ℝ) * ∑ i : Fin 4, g_i i v) :=
        continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hg_cont i)
      have hsum_E : IntegrableOn (fun v ↦ (1 / 4 : ℝ) * ∑ i : Fin 4, g_i i v)
          (E_part none) volume :=
        (hsum_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          (hE_sub none (Finset.mem_univ _))
      have hamgm : ∀ v ∈ E_part none,
          treeVertexKer4D a x v ≤ (1 / 4 : ℝ) * ∑ i : Fin 4, g_i i v := by
        intro v _
        unfold treeVertexKer4D
        simp only [Fin.prod_univ_four, Fin.sum_univ_four, g_i]
        set b₀ := 1 / (euclidNorm4 (x 0 - v) + a) ^ 2
        set b₁ := 1 / (euclidNorm4 (x 1 - v) + a) ^ 2
        set b₂ := 1 / (euclidNorm4 (x 2 - v) + a) ^ 2
        set b₃ := 1 / (euclidNorm4 (x 3 - v) + a) ^ 2
        have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; have h := euclidNorm4_nonneg (x 0 - v); positivity
        have hb₁ : 0 ≤ b₁ := by dsimp only [b₁]; have h := euclidNorm4_nonneg (x 1 - v); positivity
        have hb₂ : 0 ≤ b₂ := by dsimp only [b₂]; have h := euclidNorm4_nonneg (x 2 - v); positivity
        have hb₃ : 0 ≤ b₃ := by dsimp only [b₃]; have h := euclidNorm4_nonneg (x 3 - v); positivity
        have hp0 : 1 / (euclidNorm4 (x 0 - v) + a) ^ 8 = b₀ ^ 4 := by
          dsimp only [b₀]; rw [div_pow, one_pow, ← pow_mul]
        have hp1 : 1 / (euclidNorm4 (x 1 - v) + a) ^ 8 = b₁ ^ 4 := by
          dsimp only [b₁]; rw [div_pow, one_pow, ← pow_mul]
        have hp2 : 1 / (euclidNorm4 (x 2 - v) + a) ^ 8 = b₂ ^ 4 := by
          dsimp only [b₂]; rw [div_pow, one_pow, ← pow_mul]
        have hp3 : 1 / (euclidNorm4 (x 3 - v) + a) ^ 8 = b₃ ^ 4 := by
          dsimp only [b₃]; rw [div_pow, one_pow, ← pow_mul]
        rw [hp0, hp1, hp2, hp3]
        have p01 : b₀ * b₁ ≤ (b₀ ^ 2 + b₁ ^ 2) / 2 := by nlinarith [sq_nonneg (b₀ - b₁)]
        have p23 : b₂ * b₃ ≤ (b₂ ^ 2 + b₃ ^ 2) / 2 := by nlinarith [sq_nonneg (b₂ - b₃)]
        have pmul : (b₀ * b₁) * (b₂ * b₃) ≤
            ((b₀ ^ 2 + b₁ ^ 2) / 2) * ((b₂ ^ 2 + b₃ ^ 2) / 2) :=
          mul_le_mul p01 p23 (mul_nonneg hb₂ hb₃) (by positivity)
        nlinarith [sq_nonneg ((b₀ ^ 2 + b₁ ^ 2) - (b₂ ^ 2 + b₃ ^ 2)),
          sq_nonneg (b₀ ^ 2 - b₁ ^ 2), sq_nonneg (b₂ ^ 2 - b₃ ^ 2)]
      have hm1 := MeasureTheory.setIntegral_mono_on hf_E hsum_E
        (hE_meas none (Finset.mem_univ _)) hamgm
      have hg_E : ∀ i : Fin 4, IntegrableOn (g_i i) (E_part none) volume := fun i ↦
        ((hg_cont i).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          (hE_sub none (Finset.mem_univ _))
      have hpull : ∫ v in E_part none, (1 / 4 : ℝ) * ∑ i : Fin 4, g_i i v =
          (1 / 4 : ℝ) * ∑ i : Fin 4, ∫ v in E_part none, g_i i v := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hg_E i]
      rw [hpull] at hm1
      have hi_le : ∀ i : Fin 4, ∫ v in E_part none, g_i i v ≤ 1120000 / δ ^ 4 := fun i ↦ by
        let A_i := {v : Spacetime4 | euclidNormSq4 v ≤ R' ^ 2 ∧ δ / 2 ≤ euclidNorm4 (x i - v)}
        have hAi_sub : A_i ⊆ cubeBox4 0 R' := fun v hv ↦ hB_sub hv.1
        have hg_Ai : IntegrableOn (g_i i) A_i volume :=
          ((hg_cont i).continuousOn.integrableOn_compact isCompact_Icc).mono_set hAi_sub
        have hsub_i : E_part none ⊆ A_i := fun v hv ↦ ⟨hv.1, hv.2 i⟩
        have hm_i : ∫ v in E_part none, g_i i v ≤ ∫ v in A_i, g_i i v :=
          MeasureTheory.setIntegral_mono_set hg_Ai
            (Eventually.of_forall fun v ↦ by
              dsimp only [g_i]; have h := euclidNorm4_nonneg (x i - v); positivity)
            hsub_i.eventuallyLE
        exact le_trans hm_i (outer_far_inv_pow8_integral_le (x i) hδ ha hR')
      have hsum4 : ∑ i : Fin 4, ∫ v in E_part none, g_i i v ≤ 4 * (1120000 / δ ^ 4) := by
        calc ∑ i : Fin 4, ∫ v in E_part none, g_i i v
            ≤ ∑ _i : Fin 4, (1120000 / δ ^ 4) := Finset.sum_le_sum fun i _ ↦ hi_le i
          _ = 4 * (1120000 / δ ^ 4) := by simp
      linarith
    have hnear_le : ∀ i : Fin 4,
        ∫ v in E_part (some i), treeVertexKer4D a x v ≤ 2604 * (1 / δ ^ 4) := fun i ↦ by
      -- On `E_part (some i)`, `euclidNorm4 (x i - v) < δ / 2`, so every `j ≠ i` has
      -- `euclidNorm4 (x j - v) ≥ δ / 2`, giving `≤ (64 / δ ^ 6) / (|x_i - v| + a)^2`
      -- and `E_part (some i) ⊆ cubeBox4 (x i) (δ / 2)`.
      let g₀ : Spacetime4 → ℝ := fun v ↦ 1 / (euclidNorm4 (x i - v) + a) ^ 2
      have hg₀_cont : Continuous g₀ := by
        refine continuous_const.div ?_ fun v ↦ by
          have hnn := euclidNorm4_nonneg (x i - v); positivity
        exact ((continuous_euclidNorm4.comp (continuous_const.sub continuous_id)).add
          continuous_const).pow 2
      have hsub_box : E_part (some i) ⊆ cubeBox4 (x i) (δ / 2) := by
        intro v hv
        rw [mem_cubeBox4_iff, supDist4_comm]
        exact le_trans (supDist4_le_euclidNorm4_and_le_two (x i) v).2.1 hv.2.le
      have hf_Ei : IntegrableOn (treeVertexKer4D a x) (E_part (some i)) volume :=
        ((continuous_treeVertexKer4D ha x).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set hsub_box
      have hg₀_box : IntegrableOn g₀ (cubeBox4 (x i) (δ / 2)) volume :=
        hg₀_cont.continuousOn.integrableOn_compact isCompact_Icc
      have hpt : ∀ v ∈ E_part (some i),
          treeVertexKer4D a x v ≤ (64 / δ ^ 6) * g₀ v := by
        intro v hv
        have hj_far : ∀ j : Fin 4, j ≠ i →
            1 / (euclidNorm4 (x j - v) + a) ^ 2 ≤ 4 / δ ^ 2 := by
          intro j hji
          have hsep : δ ≤ euclidNorm4 (x j - x i) := by
            have hsq := hx j i hji
            unfold euclidNorm4
            exact (Real.le_sqrt hδ.le (euclidNormSq4_nonneg _)).mpr hsq
          have htri : euclidNorm4 (x j - x i) ≤
              euclidNorm4 (x j - v) + euclidNorm4 (x i - v) := by
            have hid : x j - x i = (x j - v) - (x i - v) := by abel
            rw [hid]
            exact euclidNorm4_sub_le _ _
          have hj_lo : δ / 2 ≤ euclidNorm4 (x j - v) := by linarith [hv.2]
          have hden_ge : (δ / 2) ^ 2 ≤ (euclidNorm4 (x j - v) + a) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          calc 1 / (euclidNorm4 (x j - v) + a) ^ 2
              ≤ 1 / (δ / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hden_ge
            _ = 4 / δ ^ 2 := by field_simp [hδ.ne']; ring
        unfold treeVertexKer4D
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have herase : ∏ j ∈ Finset.univ.erase i, 1 / (euclidNorm4 (x j - v) + a) ^ 2 ≤
            ∏ _j ∈ Finset.univ.erase i, (4 / δ ^ 2) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ by have h := euclidNorm4_nonneg (x j - v); positivity)
            (fun j hj ↦ hj_far j (Finset.mem_erase.mp hj).1)
        have hcard : (Finset.univ.erase i).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_const, hcard] at herase
        have hcube : (4 / δ ^ 2) ^ 3 = 64 / δ ^ 6 := by field_simp [hδ.ne']; ring
        rw [hcube] at herase
        dsimp only [g₀]
        calc (1 / (euclidNorm4 (x i - v) + a) ^ 2) *
              ∏ j ∈ Finset.univ.erase i, 1 / (euclidNorm4 (x j - v) + a) ^ 2
            ≤ (1 / (euclidNorm4 (x i - v) + a) ^ 2) * (64 / δ ^ 6) :=
              mul_le_mul_of_nonneg_left herase
                (by have h := euclidNorm4_nonneg (x i - v); positivity)
          _ = (64 / δ ^ 6) * (1 / (euclidNorm4 (x i - v) + a) ^ 2) := mul_comm _ _
      have hm1 := MeasureTheory.setIntegral_mono_on hf_Ei
        ((hg₀_box.mono_set hsub_box).const_mul (64 / δ ^ 6))
        (hE_meas (some i) (Finset.mem_univ _)) hpt
      rw [MeasureTheory.integral_const_mul] at hm1
      have hm2 : ∫ v in E_part (some i), g₀ v ≤ ∫ v in cubeBox4 (x i) (δ / 2), g₀ v :=
        MeasureTheory.setIntegral_mono_set hg₀_box
          (Eventually.of_forall fun v ↦ by
            dsimp only [g₀]; have h := euclidNorm4_nonneg (x i - v); positivity)
          hsub_box.eventuallyLE
      have hin := inner_cubeBox4_inv_sq_integral_le (x i) (half_pos hδ) ha
      calc ∫ v in E_part (some i), treeVertexKer4D a x v
          ≤ (64 / δ ^ 6) * (102 * (δ / 2) ^ 2) :=
            le_trans hm1 (mul_le_mul_of_nonneg_left (le_trans hm2 hin) (by positivity))
        _ = 1632 * (1 / δ ^ 4) := by field_simp [hδ.ne']; ring
        _ ≤ 2604 * (1 / δ ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsum_near : ∑ i : Fin 4, ∫ v in E_part (some i), treeVertexKer4D a x v ≤
        10416 / δ ^ 4 := by
      calc ∑ i : Fin 4, ∫ v in E_part (some i), treeVertexKer4D a x v
          ≤ ∑ _i : Fin 4, (2604 * (1 / δ ^ 4)) := Finset.sum_le_sum fun i _ ↦ hnear_le i
        _ = 10416 / δ ^ 4 := by simp; ring
    have htot : 1120000 / δ ^ 4 + 10416 / δ ^ 4 ≤ 1200000 / δ ^ 4 := by
      have h1 : (1120000 : ℝ) + 10416 ≤ 1200000 := by norm_num
      calc 1120000 / δ ^ 4 + 10416 / δ ^ 4 = (1120000 + 10416) / δ ^ 4 :=
            (add_div _ _ _).symm
        _ ≤ 1200000 / δ ^ 4 := div_le_div_of_nonneg_right h1 (by positivity)
    unfold treeVertexBallInt4D
    linarith
  have hball_nn : 0 ≤ treeVertexBallInt4D a R x :=
    MeasureTheory.setIntegral_nonneg
      (isClosed_le (continuous_finsetSum Finset.univ fun μ _ ↦ (continuous_apply μ).pow 2)
        continuous_const).measurableSet
      fun v _ ↦ hker_nn x v
  have hlat_nn : 0 ≤ treeVertexLatSum4D a S x := by
    unfold treeVertexLatSum4D
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ hker_nn x _)
  have hlat_le : treeVertexLatSum4D a S x ≤ 307200000 / δ ^ 4 := by
    let cellIoc : (Fin 4 → ℤ) → Set Spacetime4 := fun n ↦
      Set.univ.pi fun μ : Fin 4 ↦
        Set.Ioc (a * (n μ : ℝ) - a / 2) (a * (n μ : ℝ) + a / 2)
    have hcell_meas : ∀ n : Fin 4 → ℤ, MeasurableSet (cellIoc n) := fun n ↦
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hcell_vol : ∀ n : Fin 4 → ℤ, (volume (cellIoc n)).toReal = a ^ 4 := fun n ↦ by
      have hv : volume (cellIoc n) = ENNReal.ofReal (a ^ 4) := by
        change ((Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ))
          (Set.univ.pi fun μ : Fin 4 ↦
            Set.Ioc (a * (n μ : ℝ) - a / 2) (a * (n μ : ℝ) + a / 2))) =
          ENNReal.ofReal (a ^ 4)
        rw [Measure.pi_pi]
        have h1 : ∀ μ : Fin 4,
            (volume : Measure ℝ) (Set.Ioc (a * (n μ : ℝ) - a / 2) (a * (n μ : ℝ) + a / 2)) =
              ENNReal.ofReal a := fun μ ↦ by
          rw [Real.volume_Ioc]
          congr 1; ring
        simp_rw [h1]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow ha.le]
      rw [hv, ENNReal.toReal_ofReal (by positivity)]
    have hcell_disj : ∀ {n m : Fin 4 → ℤ}, n ≠ m → Disjoint (cellIoc n) (cellIoc m) := by
      intro n m hne
      rw [Set.disjoint_left]
      intro v hvn hvm
      have hex_μ : ∃ μ : Fin 4, n μ ≠ m μ := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨μ, hμ⟩ := hex_μ
      have hnμ := hvn μ (Set.mem_univ μ)
      have hmμ := hvm μ (Set.mem_univ μ)
      rw [Set.mem_Ioc] at hnμ hmμ
      rcases lt_or_gt_of_ne hμ with hlt | hgt
      · have hle1 : (n μ : ℝ) + 1 ≤ (m μ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have hgap : a * (n μ : ℝ) + a / 2 ≤ a * (m μ : ℝ) - a / 2 := by nlinarith
        linarith
      · have hle1 : (m μ : ℝ) + 1 ≤ (n μ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have hgap : a * (m μ : ℝ) + a / 2 ≤ a * (n μ : ℝ) - a / 2 := by nlinarith
        linarith
    set R_S : ℝ := 1 + ∑ n ∈ S, (euclidNorm4 (fun μ ↦ a * (n μ : ℝ)) + a)
    have hRS_pos : 0 < R_S := by
      dsimp only [R_S]
      have hsum_nn : 0 ≤ ∑ n ∈ S, (euclidNorm4 (fun μ ↦ a * (n μ : ℝ)) + a) :=
        Finset.sum_nonneg fun n _ ↦ add_nonneg (euclidNorm4_nonneg _) ha.le
      linarith
    set B_RS := {v : Spacetime4 | euclidNormSq4 v ≤ R_S ^ 2}
    have hcell_in_B : ∀ n ∈ S, cellIoc n ⊆ B_RS := by
      intro n hn v hv
      have hdist_le : euclidNorm4 (v - fun μ ↦ a * (n μ : ℝ)) ≤ a := by
        refine euclidNorm4_le_of_sq_le ha.le ?_
        unfold euclidNormSq4
        have hμ : ∀ μ : Fin 4, (v μ - a * (n μ : ℝ)) ^ 2 ≤ (a / 2) ^ 2 := fun μ ↦ by
          have hvμ := hv μ (Set.mem_univ μ)
          rw [Set.mem_Ioc] at hvμ
          rw [← sq_abs (v μ - a * (n μ : ℝ))]
          refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        simp only [Fin.sum_univ_four, Pi.sub_apply]
        linarith [hμ 0, hμ 1, hμ 2, hμ 3]
      have hnv : euclidNorm4 v ≤ R_S := by
        have htri : euclidNorm4 v ≤
            euclidNorm4 (fun μ ↦ a * (n μ : ℝ)) +
              euclidNorm4 (v - fun μ ↦ a * (n μ : ℝ)) := by
          have hid : v = (fun μ ↦ a * (n μ : ℝ)) + (v - fun μ ↦ a * (n μ : ℝ)) := by abel
          calc euclidNorm4 v
              = euclidNorm4 ((fun μ ↦ a * (n μ : ℝ)) + (v - fun μ ↦ a * (n μ : ℝ))) := by
                rw [← hid]
            _ ≤ _ := euclidNorm4_add_le _ _
        have hle_sum : euclidNorm4 (fun μ ↦ a * (n μ : ℝ)) + a ≤
            ∑ m ∈ S, (euclidNorm4 (fun μ ↦ a * (m μ : ℝ)) + a) :=
          Finset.single_le_sum
            (f := fun m : Fin 4 → ℤ ↦ euclidNorm4 (fun μ ↦ a * (m μ : ℝ)) + a)
            (fun m _ ↦ add_nonneg (euclidNorm4_nonneg _) ha.le) hn
        dsimp only [R_S]
        linarith
      change euclidNormSq4 v ≤ R_S ^ 2
      rw [← euclidNorm4_sq v]
      exact pow_le_pow_left₀ (euclidNorm4_nonneg v) hnv 2
    have hB_RS_sub : B_RS ⊆ cubeBox4 0 R_S := by
      intro v hv
      rw [mem_cubeBox4_iff]
      exact le_trans (supDist4_le_euclidNorm4_and_le_two v 0).2.1
        (by simpa using euclidNorm4_le_of_sq_le hRS_pos.le hv)
    have hf_BRS : IntegrableOn (treeVertexKer4D a x) B_RS volume :=
      ((continuous_treeVertexKer4D ha x).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set hB_RS_sub
    have hterm_le : ∀ n ∈ S,
        a ^ 4 * treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) ≤
          256 * ∫ v in cellIoc n, treeVertexKer4D a x v := by
      intro n hn
      set c_n : Spacetime4 := fun μ ↦ a * (n μ : ℝ)
      have hpt : ∀ v ∈ cellIoc n,
          treeVertexKer4D a x c_n ≤ 256 * treeVertexKer4D a x v := by
        intro v hv
        have hvn_le : euclidNorm4 (c_n - v) ≤ a := by
          rw [euclidNorm4_sub_comm]
          refine euclidNorm4_le_of_sq_le ha.le ?_
          unfold euclidNormSq4
          have hμ : ∀ μ : Fin 4, (v μ - c_n μ) ^ 2 ≤ (a / 2) ^ 2 := fun μ ↦ by
            have hvμ := hv μ (Set.mem_univ μ)
            rw [Set.mem_Ioc] at hvμ
            rw [← sq_abs (v μ - c_n μ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
          simp only [Fin.sum_univ_four, Pi.sub_apply]
          linarith [hμ 0, hμ 1, hμ 2, hμ 3]
        have hfac : ∀ i : Fin 4,
            1 / (euclidNorm4 (x i - c_n) + a) ^ 2 ≤
              4 * (1 / (euclidNorm4 (x i - v) + a) ^ 2) := fun i ↦ by
          have htri : euclidNorm4 (x i - v) + a ≤ 2 * (euclidNorm4 (x i - c_n) + a) := by
            have hid : x i - v = (x i - c_n) + (c_n - v) := by abel
            have h1 : euclidNorm4 (x i - v) ≤ euclidNorm4 (x i - c_n) + euclidNorm4 (c_n - v) := by
              rw [hid]; exact euclidNorm4_add_le _ _
            have hnn := euclidNorm4_nonneg (x i - c_n)
            linarith
          have hd1 : 0 < euclidNorm4 (x i - c_n) + a := by
            have h := euclidNorm4_nonneg (x i - c_n); positivity
          have hd2 : 0 < euclidNorm4 (x i - v) + a := by
            have h := euclidNorm4_nonneg (x i - v); positivity
          have hsq : (euclidNorm4 (x i - v) + a) ^ 2 ≤ 4 * (euclidNorm4 (x i - c_n) + a) ^ 2 := by
            have h2 := pow_le_pow_left₀ hd2.le htri 2
            linarith [show (2 * (euclidNorm4 (x i - c_n) + a)) ^ 2 =
              4 * (euclidNorm4 (x i - c_n) + a) ^ 2 by ring]
          rw [div_le_iff₀ (sq_pos_of_pos hd1)]
          calc (1 : ℝ) = (1 / (euclidNorm4 (x i - v) + a) ^ 2) *
                (euclidNorm4 (x i - v) + a) ^ 2 := by field_simp [hd2.ne']
            _ ≤ (1 / (euclidNorm4 (x i - v) + a) ^ 2) *
                (4 * (euclidNorm4 (x i - c_n) + a) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 4 * (1 / (euclidNorm4 (x i - v) + a) ^ 2) *
                (euclidNorm4 (x i - c_n) + a) ^ 2 := by ring
        unfold treeVertexKer4D
        have hp : ∏ i : Fin 4, 1 / (euclidNorm4 (x i - c_n) + a) ^ 2 ≤
            ∏ i : Fin 4, (4 * (1 / (euclidNorm4 (x i - v) + a) ^ 2)) :=
          Finset.prod_le_prod₀
            (fun i _ ↦ by have h := euclidNorm4_nonneg (x i - c_n); positivity)
            (fun i _ ↦ hfac i)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
        simpa [show (4 : ℝ) ^ 4 = 256 by norm_num] using hp
      have hconst_cell : IntegrableOn (fun _ : Spacetime4 ↦ treeVertexKer4D a x c_n)
          (cellIoc n) volume :=
        (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          ((hcell_in_B n hn).trans hB_RS_sub)
      have hm := MeasureTheory.setIntegral_mono_on hconst_cell
        ((hf_BRS.mono_set (hcell_in_B n hn)).const_mul 256)
        (hcell_meas n) hpt
      rw [MeasureTheory.setIntegral_const, Measure.real, hcell_vol n, smul_eq_mul,
        MeasureTheory.integral_const_mul] at hm
      exact hm
    have hpack : ∑ n ∈ S, ∫ v in cellIoc n, treeVertexKer4D a x v ≤
        treeVertexBallInt4D a R_S x := by
      have hB_meas : MeasurableSet B_RS :=
        (isClosed_le (continuous_finsetSum Finset.univ fun μ _ ↦ (continuous_apply μ).pow 2)
          continuous_const).measurableSet
      have hcell_int : ∀ n ∈ S,
          Integrable ((cellIoc n).indicator (treeVertexKer4D a x)) volume :=
        fun n hn ↦ (hf_BRS.mono_set (hcell_in_B n hn)).integrable_indicator (hcell_meas n)
      have hB_int : Integrable (B_RS.indicator (treeVertexKer4D a x)) volume :=
        hf_BRS.integrable_indicator hB_meas
      have hsum_eq : (∑ n ∈ S, ∫ v in cellIoc n, treeVertexKer4D a x v) =
          ∫ v, ∑ n ∈ S, (cellIoc n).indicator (treeVertexKer4D a x) v := by
        rw [MeasureTheory.integral_finsetSum S hcell_int]
        exact Finset.sum_congr rfl fun n _ ↦
          (MeasureTheory.integral_indicator (hcell_meas n)).symm
      rw [hsum_eq]
      unfold treeVertexBallInt4D
      rw [← MeasureTheory.integral_indicator hB_meas]
      refine MeasureTheory.integral_mono
        (MeasureTheory.integrable_finsetSum S hcell_int) hB_int fun v ↦ ?_
      by_cases hex : ∃ n ∈ S, v ∈ cellIoc n
      · obtain ⟨n₀, hn₀S, hvn₀⟩ := hex
        have hsingle : ∑ n ∈ S, (cellIoc n).indicator (treeVertexKer4D a x) v =
            treeVertexKer4D a x v := by
          rw [Finset.sum_eq_single_of_mem n₀ hn₀S]
          · exact Set.indicator_of_mem hvn₀ _
          · intro m _ hmn
            have hnotm : v ∉ cellIoc m :=
              Set.disjoint_left.mp (hcell_disj hmn.symm) hvn₀
            exact Set.indicator_of_notMem hnotm _
        rw [hsingle, Set.indicator_of_mem (hcell_in_B n₀ hn₀S hvn₀)]
      · push Not at hex
        have hzero : ∑ n ∈ S, (cellIoc n).indicator (treeVertexKer4D a x) v = 0 :=
          Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (hex n hn) _
        rw [hzero]
        exact Set.indicator_nonneg (fun u _ ↦ hker_nn x u) v
    unfold treeVertexLatSum4D
    rw [Finset.mul_sum]
    calc ∑ n ∈ S, a ^ 4 * treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ))
        ≤ ∑ n ∈ S, 256 * ∫ v in cellIoc n, treeVertexKer4D a x v :=
          Finset.sum_le_sum hterm_le
      _ = 256 * ∑ n ∈ S, ∫ v in cellIoc n, treeVertexKer4D a x v :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (1200000 / δ ^ 4) :=
          mul_le_mul_of_nonneg_left (le_trans hpack (hball_bound hRS_pos)) (by norm_num)
      _ = 307200000 / δ ^ 4 := by ring
  exact ⟨hball_nn, hball_bound hR, hlat_nn, hlat_le⟩

/-- **`MOAF2b` (`treeVertexBallInt4D_and_latSum4D_lower_and_squareConfig4D_pinch`):**
    1. Whenever `0 < r ≤ R`, `0 < a ≤ r / 2`, `∀ i : Fin 4, euclidNormSq4 (x i) ≤ (2 * r)²`,
       and `latHalfBox4 a r ⊆ S`, BOTH `treeVertexBallInt4D a R x` and `treeVertexLatSum4D a S x`
       are bounded below by `(1 / 1048576) / r⁴`.
    2. Specializing to `squareConfig4D r` (`∈ offDiagShell4D 4 r`) and any real coupling `g : ℝ`
       gives explicit two-sided `g² / r⁴` bounds on both continuum and discrete convolutions. -/
theorem treeVertexBallInt4D_and_latSum4D_lower_and_squareConfig4D_pinch
    {r a R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (ha : 0 < a) (har : a ≤ r / 2)
    {S : Finset (Fin 4 → ℤ)} (hS : latHalfBox4 a r ⊆ S) (g : ℝ) :
    (∀ {x : SpacetimeN 4}, (∀ i : Fin 4, euclidNormSq4 (x i) ≤ (2 * r) ^ 2) →
      (1 / 1048576 : ℝ) / r ^ 4 ≤ treeVertexBallInt4D a R x ∧
      (1 / 1048576 : ℝ) / r ^ 4 ≤ treeVertexLatSum4D a S x) ∧
    squareConfig4D r ∈ offDiagShell4D 4 r ∧
    (1 / 1048576 : ℝ) * (g ^ 2 / r ^ 4) ≤
      g ^ 2 * treeVertexBallInt4D a R (squareConfig4D r) ∧
    g ^ 2 * treeVertexBallInt4D a R (squareConfig4D r) ≤
      1200000 * (g ^ 2 / r ^ 4) ∧
    (1 / 1048576 : ℝ) * (g ^ 2 / r ^ 4) ≤
      g ^ 2 * treeVertexLatSum4D a S (squareConfig4D r) ∧
    g ^ 2 * treeVertexLatSum4D a S (squareConfig4D r) ≤
      307200000 * (g ^ 2 / r ^ 4) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hrR
  have hgen : ∀ {x : SpacetimeN 4}, (∀ i : Fin 4, euclidNormSq4 (x i) ≤ (2 * r) ^ 2) →
      (1 / 1048576 : ℝ) / r ^ 4 ≤ treeVertexBallInt4D a R x ∧
      (1 / 1048576 : ℝ) / r ^ 4 ≤ treeVertexLatSum4D a S x := by
    intro x hx_rad
    set Q_lo : Set Spacetime4 := Set.Icc (fun _ : Fin 4 ↦ (0 : ℝ)) (fun _ : Fin 4 ↦ r / 2)
    have hQ_sub_B : Q_lo ⊆ {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2} := by
      intro v hv
      rw [Set.mem_Icc] at hv
      have hμ : ∀ μ : Fin 4, (v μ) ^ 2 ≤ (r / 2) ^ 2 := fun μ ↦
        pow_le_pow_left₀ (hv.1 μ) (hv.2 μ) 2
      change euclidNormSq4 v ≤ R ^ 2
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four]
      have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
      linarith [hμ 0, hμ 1, hμ 2, hμ 3]
    have hker_lo_on_Q : ∀ v ∈ Q_lo, 1 / (65536 * r ^ 8) ≤ treeVertexKer4D a x v := by
      intro v hv
      have hv_norm : euclidNorm4 v ≤ r := by
        refine euclidNorm4_le_of_sq_le hr.le ?_
        rw [Set.mem_Icc] at hv
        have hμ : ∀ μ : Fin 4, (v μ) ^ 2 ≤ (r / 2) ^ 2 := fun μ ↦
          pow_le_pow_left₀ (hv.1 μ) (hv.2 μ) 2
        unfold euclidNormSq4
        simp only [Fin.sum_univ_four]
        linarith [hμ 0, hμ 1, hμ 2, hμ 3]
      have hfac : ∀ i : Fin 4,
          1 / (4 * r) ^ 2 ≤ 1 / (euclidNorm4 (x i - v) + a) ^ 2 := fun i ↦ by
        have hxi : euclidNorm4 (x i) ≤ 2 * r :=
          euclidNorm4_le_of_sq_le (by positivity) (hx_rad i)
        have htri : euclidNorm4 (x i - v) + a ≤ 4 * r := by
          have h1 := euclidNorm4_sub_le (x i) v
          linarith
        have hd_pos : 0 < euclidNorm4 (x i - v) + a := by
          have h := euclidNorm4_nonneg (x i - v); positivity
        exact one_div_le_one_div_of_le (sq_pos_of_pos hd_pos)
          (pow_le_pow_left₀ hd_pos.le htri 2)
      unfold treeVertexKer4D
      have hp : ∏ _i : Fin 4, (1 / (4 * r) ^ 2) ≤
          ∏ i : Fin 4, 1 / (euclidNorm4 (x i - v) + a) ^ 2 :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ by positivity) (fun i _ ↦ hfac i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
      have h65 : (1 / (4 * r) ^ 2) ^ 4 = 1 / (65536 * r ^ 8) := by
        field_simp [hr.ne']; ring
      rwa [h65] at hp
    have hB_sub_box : {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2} ⊆ cubeBox4 0 R := by
      intro v hv
      rw [mem_cubeBox4_iff]
      exact le_trans (supDist4_le_euclidNorm4_and_le_two v 0).2.1
        (by simpa using euclidNorm4_le_of_sq_le hR_pos.le hv)
    have hf_B : IntegrableOn (treeVertexKer4D a x)
        {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2} volume :=
      ((continuous_treeVertexKer4D ha x).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set hB_sub_box
    have hQ_vol : volume Q_lo = ENNReal.ofReal ((r / 2) ^ 4) := by
      have hpi : Q_lo = Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) (r / 2) := by
        ext v; simp [Q_lo, Set.mem_Icc, Pi.le_def]
      rw [hpi]
      change ((Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) (r / 2))) =
        ENNReal.ofReal ((r / 2) ^ 4)
      rw [Measure.pi_pi]
      have h1 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) (r / 2)) = ENNReal.ofReal (r / 2) := by
        rw [Real.volume_Icc, sub_zero]
      rw [Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity)]
    have hconst_Q : IntegrableOn (fun _ : Spacetime4 ↦ 1 / (65536 * r ^ 8)) Q_lo volume :=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        (hQ_sub_B.trans hB_sub_box)
    have hm_Q : ∫ _v in Q_lo, (1 / (65536 * r ^ 8)) ≤ ∫ v in Q_lo, treeVertexKer4D a x v :=
      MeasureTheory.setIntegral_mono_on hconst_Q
        (hf_B.mono_set hQ_sub_B) measurableSet_Icc hker_lo_on_Q
    have hm_B : ∫ v in Q_lo, treeVertexKer4D a x v ≤ treeVertexBallInt4D a R x :=
      MeasureTheory.setIntegral_mono_set hf_B
        (Eventually.of_forall fun v ↦ by
          unfold treeVertexKer4D
          exact Finset.prod_nonneg fun i _ ↦ by
            have h := euclidNorm4_nonneg (x i - v); positivity)
        hQ_sub_B.eventuallyLE
    rw [MeasureTheory.setIntegral_const, Measure.real, hQ_vol,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hm_Q
    have hcont_lo : (1 / 1048576 : ℝ) / r ^ 4 ≤ treeVertexBallInt4D a R x := by
      have hid : (r / 2) ^ 4 * (1 / (65536 * r ^ 8)) = (1 / 1048576 : ℝ) / r ^ 4 := by
        field_simp [hr.ne']; ring
      linarith
    have hdisc_lo : (1 / 1048576 : ℝ) / r ^ 4 ≤ treeVertexLatSum4D a S x := by
      set K_n : ℕ := Nat.floor (r / (2 * a))
      have hbox_card : (latHalfBox4 a r).card = (K_n + 1) ^ 4 := by
        unfold latHalfBox4
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Int.card_Icc]
        simp only [sub_zero]
        have htoNat : ((K_n : ℤ) + 1).toNat = K_n + 1 := by omega
        rw [htoNat]
      have hpt_box : ∀ n ∈ latHalfBox4 a r,
          1 / (65536 * r ^ 8) ≤ treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) := by
        intro n hn
        refine hker_lo_on_Q (fun μ ↦ a * (n μ : ℝ)) ?_
        rw [Set.mem_Icc]
        unfold latHalfBox4 at hn
        rw [Fintype.mem_piFinset] at hn
        refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
        · have h0 := (Finset.mem_Icc.mp (hn μ)).1
          have h0R : (0 : ℝ) ≤ (n μ : ℝ) := by exact_mod_cast h0
          exact mul_nonneg ha.le h0R
        · have h1 := (Finset.mem_Icc.mp (hn μ)).2
          have h1R : (n μ : ℝ) ≤ (K_n : ℝ) := by exact_mod_cast h1
          have hfl : (K_n : ℝ) ≤ r / (2 * a) :=
            Nat.floor_le (div_nonneg hr.le (by positivity))
          calc a * (n μ : ℝ) ≤ a * (r / (2 * a)) :=
                mul_le_mul_of_nonneg_left (le_trans h1R hfl) ha.le
            _ = r / 2 := by field_simp [ha.ne']
      have hKn_gt : r / (2 * a) ≤ ((K_n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one (r / (2 * a))).le
      have haKn_ge : r / 2 ≤ a * ((K_n + 1 : ℕ) : ℝ) := by
        calc r / 2 = a * (r / (2 * a)) := by field_simp [ha.ne']
          _ ≤ a * ((K_n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hKn_gt ha.le
      have hpow4_ge : (r / 2) ^ 4 ≤ a ^ 4 * ((latHalfBox4 a r).card : ℝ) := by
        rw [hbox_card, Nat.cast_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) haKn_ge 4
      unfold treeVertexLatSum4D
      have hsub_sum : ∑ n ∈ latHalfBox4 a r,
            treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) ≤
          ∑ n ∈ S, treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun n _ _ ↦ by
          unfold treeVertexKer4D
          exact Finset.prod_nonneg fun i _ ↦ by
            have h := euclidNorm4_nonneg (x i - fun μ ↦ a * (n μ : ℝ)); positivity
      have hlo_sum : ((latHalfBox4 a r).card : ℝ) * (1 / (65536 * r ^ 8)) ≤
          ∑ n ∈ latHalfBox4 a r, treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) := by
        calc ((latHalfBox4 a r).card : ℝ) * (1 / (65536 * r ^ 8))
            = ∑ _n ∈ latHalfBox4 a r, (1 / (65536 * r ^ 8)) := by simp
          _ ≤ ∑ n ∈ latHalfBox4 a r, treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) :=
              Finset.sum_le_sum hpt_box
      calc (1 / 1048576 : ℝ) / r ^ 4
          = (r / 2) ^ 4 * (1 / (65536 * r ^ 8)) := by field_simp [hr.ne']; ring
        _ ≤ (a ^ 4 * ((latHalfBox4 a r).card : ℝ)) * (1 / (65536 * r ^ 8)) :=
            mul_le_mul_of_nonneg_right hpow4_ge (by positivity)
        _ = a ^ 4 * (((latHalfBox4 a r).card : ℝ) * (1 / (65536 * r ^ 8))) := by ring
        _ ≤ a ^ 4 * ∑ n ∈ S, treeVertexKer4D a x (fun μ ↦ a * (n μ : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hlo_sum hsub_sum) (by positivity)
    exact ⟨hcont_lo, hdisc_lo⟩
  have hsq_shell : squareConfig4D r ∈ offDiagShell4D 4 r := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    unfold euclidNormSq4
    interval_cases i <;> interval_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [squareConfig4D, Fin.sum_univ_four, Pi.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one];
          nlinarith [sq_nonneg r])
  have hsq_rad : ∀ i : Fin 4, euclidNormSq4 (squareConfig4D r i) ≤ (2 * r) ^ 2 := by
    rintro ⟨i, hi⟩
    unfold euclidNormSq4
    interval_cases i <;>
      (simp [squareConfig4D, Fin.sum_univ_four]; nlinarith [sq_nonneg r])
  obtain ⟨hlo_c, hlo_l⟩ := hgen hsq_rad
  have hup := treeVertexBallInt4D_and_latSum4D_upper_of_offDiagShell hr ha hR_pos hsq_shell S
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  refine ⟨hgen, hsq_shell, ?_, ?_, ?_, ?_⟩
  · calc (1 / 1048576 : ℝ) * (g ^ 2 / r ^ 4)
        = g ^ 2 * ((1 / 1048576 : ℝ) / r ^ 4) := by ring
      _ ≤ g ^ 2 * treeVertexBallInt4D a R (squareConfig4D r) :=
          mul_le_mul_of_nonneg_left hlo_c hg2
  · calc g ^ 2 * treeVertexBallInt4D a R (squareConfig4D r)
        ≤ g ^ 2 * (1200000 / r ^ 4) := mul_le_mul_of_nonneg_left hup.2.1 hg2
      _ = 1200000 * (g ^ 2 / r ^ 4) := by ring
  · calc (1 / 1048576 : ℝ) * (g ^ 2 / r ^ 4)
        = g ^ 2 * ((1 / 1048576 : ℝ) / r ^ 4) := by ring
      _ ≤ g ^ 2 * treeVertexLatSum4D a S (squareConfig4D r) :=
          mul_le_mul_of_nonneg_left hlo_l hg2
  · calc g ^ 2 * treeVertexLatSum4D a S (squareConfig4D r)
        ≤ g ^ 2 * (307200000 / r ^ 4) := mul_le_mul_of_nonneg_left hup.2.2.2 hg2
      _ = 307200000 * (g ^ 2 / r ^ 4) := by ring

/-- **`MOAF2c-1` (`treeVertexBallInt4D_zero_diverges_as_inv_a_pow4` — Sharpness Foil):**
    At coincident points `x = fun _ ↦ 0` (`x ∉ offDiagShell4D 4 δ` for every `0 < δ`),
    `(1 / 256) / a⁴ ≤ treeVertexBallInt4D a R (fun _ ↦ 0)` for all `0 < a ≤ R`, so
    `treeVertexBallInt4D a R (fun _ ↦ 0) → +∞` as `a → 0⁺` (certifying that `offDiagShell4D 4 δ`
    is indispensable in `MOAF2a`). -/
theorem treeVertexBallInt4D_zero_diverges_as_inv_a_pow4
    {R : ℝ} (hR : 0 < R) :
    (∀ {δ : ℝ}, 0 < δ → (fun _ : Fin 4 ↦ (0 : Spacetime4)) ∉ offDiagShell4D 4 δ) ∧
    (∀ {a : ℝ}, 0 < a → a ≤ R →
      (1 / 256 : ℝ) / a ^ 4 ≤ treeVertexBallInt4D a R (fun _ : Fin 4 ↦ (0 : Spacetime4))) ∧
    Tendsto (fun a : ℝ ↦ treeVertexBallInt4D a R (fun _ : Fin 4 ↦ (0 : Spacetime4)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let x₀ : SpacetimeN 4 := fun _ ↦ 0
  have hnot_shell : ∀ {δ : ℝ}, 0 < δ → x₀ ∉ offDiagShell4D 4 δ := by
    intro δ hδ hmem
    have h01 := hmem 0 1 (by decide)
    have hzero : euclidNormSq4 (x₀ 0 - x₀ 1) = 0 := by
      unfold euclidNormSq4; simp [x₀]
    rw [hzero] at h01
    linarith [sq_pos_of_pos hδ]
  have hlo : ∀ {a : ℝ}, 0 < a → a ≤ R →
      (1 / 256 : ℝ) / a ^ 4 ≤ treeVertexBallInt4D a R x₀ := by
    intro a ha haR
    set Q_a := cubeBox4 0 (a / 2)
    have hQ_sub : Q_a ⊆ {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2} := by
      intro v hv
      have hsd := mem_cubeBox4_iff.mp hv
      have hnv : euclidNorm4 v ≤ a := by
        have h2 := (supDist4_le_euclidNorm4_and_le_two v 0).2.2
        have hn0 : euclidNorm4 (v - 0) = euclidNorm4 v := by simp
        rw [hn0] at h2
        linarith
      change euclidNormSq4 v ≤ R ^ 2
      rw [← euclidNorm4_sq v]
      exact pow_le_pow_left₀ (euclidNorm4_nonneg v) (le_trans hnv haR) 2
    have hB_sub : {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2} ⊆ cubeBox4 0 R := by
      intro v hv
      rw [mem_cubeBox4_iff]
      exact le_trans (supDist4_le_euclidNorm4_and_le_two v 0).2.1
        (by simpa using euclidNorm4_le_of_sq_le hR.le hv)
    have hf_B : IntegrableOn (treeVertexKer4D a x₀)
        {v : Spacetime4 | euclidNormSq4 v ≤ R ^ 2} volume :=
      ((continuous_treeVertexKer4D ha x₀).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set hB_sub
    have hpt : ∀ v ∈ Q_a, 1 / (2 * a) ^ 8 ≤ treeVertexKer4D a x₀ v := by
      intro v hv
      have hsd := mem_cubeBox4_iff.mp hv
      have hnv : euclidNorm4 v ≤ a := by
        have h2 := (supDist4_le_euclidNorm4_and_le_two v 0).2.2
        rw [sub_zero] at h2
        linarith
      have hfac : ∀ i : Fin 4,
          1 / (2 * a) ^ 2 ≤ 1 / (euclidNorm4 (x₀ i - v) + a) ^ 2 := fun i ↦ by
        have hn_eq : euclidNorm4 (x₀ i - v) = euclidNorm4 v := by
          dsimp only [x₀]; rw [zero_sub, euclidNorm4_neg]
        rw [hn_eq]
        have hd_pos : 0 < euclidNorm4 v + a := by linarith [euclidNorm4_nonneg v]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hd_pos)
          (pow_le_pow_left₀ hd_pos.le (by linarith) 2)
      unfold treeVertexKer4D
      have hp : ∏ _i : Fin 4, (1 / (2 * a) ^ 2) ≤
          ∏ i : Fin 4, 1 / (euclidNorm4 (x₀ i - v) + a) ^ 2 :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ by positivity) (fun i _ ↦ hfac i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
      have h8 : (1 / (2 * a) ^ 2) ^ 4 = 1 / (2 * a) ^ 8 := by field_simp [ha.ne']
      rwa [h8] at hp
    have hconst_Qa : IntegrableOn (fun _ : Spacetime4 ↦ 1 / (2 * a) ^ 8) Q_a volume :=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        (hQ_sub.trans hB_sub)
    have hm1 := MeasureTheory.setIntegral_mono_on hconst_Qa
      (hf_B.mono_set hQ_sub) measurableSet_Icc hpt
    rw [MeasureTheory.setIntegral_const, Measure.real,
      (volume_cubeBox4 0 (half_pos ha).le).2, smul_eq_mul] at hm1
    have hm2 : ∫ v in Q_a, treeVertexKer4D a x₀ v ≤ treeVertexBallInt4D a R x₀ :=
      MeasureTheory.setIntegral_mono_set hf_B
        (Eventually.of_forall fun v ↦ by
          unfold treeVertexKer4D
          exact Finset.prod_nonneg fun i _ ↦ by
            have h := euclidNorm4_nonneg (x₀ i - v); positivity)
        hQ_sub.eventuallyLE
    have hid : (16 * (a / 2) ^ 4) * (1 / (2 * a) ^ 8) = (1 / 256 : ℝ) / a ^ 4 := by
      field_simp [ha.ne']; ring
    linarith
  refine ⟨hnot_shell, hlo, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
  set B' : ℝ := max B 1
  have h1_le_B' : 1 ≤ B' := le_max_right B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le one_pos h1_le_B'
  let δ_a : ℝ := min R (1 / (256 * B'))
  have hδ_pos : 0 < δ_a := lt_min hR (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with a ha_ball ha_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos] at ha_ball
  have ha_le_R : a ≤ R := le_of_lt (lt_of_lt_of_le ha_ball (min_le_left _ _))
  have ha_lt_inv : a < 1 / (256 * B') := lt_of_lt_of_le ha_ball (min_le_right _ _)
  have ha_lt1 : a ≤ 1 := by
    have h256B : 1 ≤ 256 * B' := by linarith
    have hinv_le1 : 1 / (256 * B') ≤ 1 := (div_le_one (by positivity)).mpr h256B
    exact le_trans ha_lt_inv.le hinv_le1
  have ha2_le_a : a ^ 2 ≤ a := by
    rw [sq]; exact mul_le_of_le_one_left ha_pos.le ha_lt1
  have ha3_le_a : a ^ 3 ≤ a := by
    calc a ^ 3 = a * a ^ 2 := by ring
      _ ≤ a * a := mul_le_mul_of_nonneg_left ha2_le_a ha_pos.le
      _ = a ^ 2 := (sq a).symm
      _ ≤ a := ha2_le_a
  have ha4_le_a : a ^ 4 ≤ a := by
    calc a ^ 4 = a * a ^ 3 := by ring
      _ ≤ a * a := mul_le_mul_of_nonneg_left ha3_le_a ha_pos.le
      _ = a ^ 2 := (sq a).symm
      _ ≤ a := ha2_le_a
  have hB_le : B ≤ (1 / 256 : ℝ) / a ^ 4 := by
    have h1 : B' ≤ (1 / 256 : ℝ) / a ^ 4 := by
      rw [le_div_iff₀ (pow_pos ha_pos 4)]
      have hmul : B' * a < 1 / 256 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 256 * B')).mp ha_lt_inv
        linarith
      have hBa4 : B' * a ^ 4 ≤ B' * a := mul_le_mul_of_nonneg_left ha4_le_a hB'_pos.le
      linarith
    exact le_trans (le_max_left B 1) h1
  exact le_trans hB_le (hlo ha_pos ha_le_R)

/-- **`MOAF2c-2` (`treeVertex_and_hUrsell4_lb_pointwise_box_weld`):**
    Pairs the unconditional `MOAF2b` `g² / r₀⁴` tree-vertex sandwich at
    `r₀ = uvOctaveScale ℓ_conf s₀ / 20` directly with `hUrsell4_lb_of_uv_pointwise_box`
    (`g_eff⁴ / r₀¹⁶` 1-loop `F²` box floor on `T₀ = uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀`). -/
theorem treeVertex_and_hUrsell4_lb_pointwise_box_weld
    {G_car G : Type*} [Group G_car] [TopologicalSpace G_car] [IsTopologicalGroup G_car]
    [CompactSpace G_car] [T2Space G_car] [SecondCountableTopology G_car]
    [MeasurableSpace G_car] [BorelSpace G_car]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G_car → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (s₀ : ℕ)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (ha_uv : ∀ᶠ m : ℕ in atTop,
      0 < a_lat m ∧ a_lat m ≤ (uvOctaveScale ℓ_conf s₀ / 20) / 2)
    (hbox : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G_car s (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField s)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    let r₀ := uvOctaveScale ℓ_conf s₀ / 20
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop,
      (1 / 1048576 : ℝ) * (g_floor ^ 2 / r₀ ^ 4) ≤
        (g_eff m) ^ 2 * treeVertexBallInt4D (a_lat m) ℓ_conf (squareConfig4D r₀) ∧
      (g_eff m) ^ 2 * treeVertexBallInt4D (a_lat m) ℓ_conf (squareConfig4D r₀) ≤
        1200000 * ((g_eff m) ^ 2 / r₀ ^ 4) ∧
      δ4 ≤ ‖ursellCumulant4
        (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (Z_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s))) T₀‖) := by
  intro T₀ r₀ δ4
  have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
  have hr₀_le_ℓ : r₀ ≤ ℓ_conf := by
    dsimp only [r₀, uvOctaveScale]
    have hp : (2 : ℝ)⁻¹ ^ s₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : (2 : ℝ)⁻¹ ^ s₀ * ℓ_conf ≤ 1 * ℓ_conf :=
      mul_le_mul_of_nonneg_right hp hℓ.le
    linarith
  have hweld := hUrsell4_lb_of_uv_pointwise_box L hs N_lat a_lat β_lat Z_lat hℓ s₀
    hg_floor g_eff hbox
  refine ⟨hweld.1, ?_⟩
  filter_upwards [ha_uv, hbox, hweld.2.2] with m ⟨ham_pos, ham_le⟩ ⟨hgm, _⟩ hcum_m
  have hpinch := treeVertexBallInt4D_and_latSum4D_lower_and_squareConfig4D_pinch
    hr₀ hr₀_le_ℓ ham_pos ham_le Finset.Subset.rfl (g_eff m)
  have hg2_ge : g_floor ^ 2 ≤ (g_eff m) ^ 2 := by
    rw [← sq_abs (g_eff m)]
    exact pow_le_pow_left₀ hg_floor.le hgm 2
  refine ⟨?_, hpinch.2.2.2.1, hcum_m⟩
  calc (1 / 1048576 : ℝ) * (g_floor ^ 2 / r₀ ^ 4)
      ≤ (1 / 1048576 : ℝ) * ((g_eff m) ^ 2 / r₀ ^ 4) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hg2_ge (by positivity)) (by norm_num)
    _ ≤ (g_eff m) ^ 2 * treeVertexBallInt4D (a_lat m) ℓ_conf (squareConfig4D r₀) :=
        hpinch.2.2.1


/-!
## Section 3 (`MOAF3`): Unconditional `SUNGroup 2` `ymExpect4D` 4-Point Connected Cumulant
## Symmetry, Disjoint-Link Factorization, and Osterwalder–Schrader Reflection Positivity
-/

/-- General 4-observable connected Wilson cumulant on `ymExpect4D G s β N` formed from the
    centered observables `Y_c i U = Y i U - ymExpect4D G s β N (Y i)`. -/
def ymConnCumulant4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (Y : Fin 4 → (Link4D N → G) → ℝ) : ℝ :=
  let Yc : Fin 4 → (Link4D N → G) → ℝ :=
    fun i U ↦ Y i U - ymExpect4D G s β N (Y i)
  ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Yc i U) -
    ymExpect4D G s β N (fun U ↦ Yc 0 U * Yc 1 U) *
      ymExpect4D G s β N (fun U ↦ Yc 2 U * Yc 3 U) -
    ymExpect4D G s β N (fun U ↦ Yc 0 U * Yc 2 U) *
      ymExpect4D G s β N (fun U ↦ Yc 1 U * Yc 3 U) -
    ymExpect4D G s β N (fun U ↦ Yc 0 U * Yc 3 U) *
      ymExpect4D G s β N (fun U ↦ Yc 1 U * Yc 2 U)

private lemma ymConnCumulant4_eq_connSiteCumulant4_of_shift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hshift : ∀ (x v : Site4D N) (U : Link4D N → G),
      φ (x + v) (shiftConfig v U) = φ x U)
    (σ : Fin 4 → Site4D N) :
    ymConnCumulant4 G s β N (fun i ↦ φ (σ i)) =
      connSiteCumulant4 G s β N φ σ := by
  have hmean : ∀ x : Site4D N, ymExpect4D G s β N (φ x) = fieldMean s β N φ := by
    intro x
    unfold fieldMean
    have h := ymExpect4D_shiftConfig (G := G) s β x (φ (0 + x))
    rw [zero_add] at h
    rw [← h]
    congr 1; funext U
    simpa [zero_add] using hshift 0 x U
  unfold ymConnCumulant4 connSiteCumulant4 centred
  simp only [hmean]

private lemma ymConnCumulant4_perm_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (Y : Fin 4 → (Link4D N → G) → ℝ) (π : Equiv.Perm (Fin 4)) :
    ymConnCumulant4 G s β N (fun i ↦ Y (π i)) = ymConnCumulant4 G s β N Y := by
  have hswap : ∀ (Z : Fin 4 → (Link4D N → G) → ℝ) (i j : Fin 4),
      ymConnCumulant4 G s β N (fun a ↦ Z (Equiv.swap i j a)) =
        ymConnCumulant4 G s β N Z := by
    intro Z i j
    by_cases hij : i = j
    · subst hij; simp
    · set Zc : Fin 4 → (Link4D N → G) → ℝ := fun a U ↦ Z a U - ymExpect4D G s β N (Z a)
      set P4 := ymExpect4D G s β N (fun U ↦ ∏ a : Fin 4, Zc a U)
      set c : Fin 4 → Fin 4 → ℝ :=
        fun a b ↦ ymExpect4D G s β N (fun U ↦ Zc a U * Zc b U)
      have hprod : ymExpect4D G s β N (fun U ↦ ∏ a : Fin 4, Zc (Equiv.swap i j a) U) = P4 := by
        dsimp only [P4]
        congr 1; funext U
        exact Equiv.prod_comp (Equiv.swap i j) (fun a ↦ Zc a U)
      have hsymm : ∀ a b : Fin 4, c b a = c a b := fun a b ↦ by
        dsimp only [c]; congr 1; funext U; exact mul_comm _ _
      have hc10 := hsymm 0 1
      have hc20 := hsymm 0 2
      have hc21 := hsymm 1 2
      have hc30 := hsymm 0 3
      have hc31 := hsymm 1 3
      have hc32 := hsymm 2 3
      unfold ymConnCumulant4
      change ymExpect4D G s β N (fun U ↦ ∏ a : Fin 4, Zc (Equiv.swap i j a) U) -
          c (Equiv.swap i j 0) (Equiv.swap i j 1) * c (Equiv.swap i j 2) (Equiv.swap i j 3) -
          c (Equiv.swap i j 0) (Equiv.swap i j 2) * c (Equiv.swap i j 1) (Equiv.swap i j 3) -
          c (Equiv.swap i j 0) (Equiv.swap i j 3) * c (Equiv.swap i j 1) (Equiv.swap i j 2) =
        P4 - c 0 1 * c 2 3 - c 0 2 * c 1 3 - c 0 3 * c 1 2
      rw [hprod]
      clear hprod
      have hfin4 : ∀ {Q : Fin 4 → Prop}, Q 0 → Q 1 → Q 2 → Q 3 → ∀ a : Fin 4, Q a := by
        intro Q q0 q1 q2 q3 ⟨a, ha⟩
        interval_cases a
        · exact q0
        · exact q1
        · exact q2
        · exact q3
      revert hij
      revert j
      revert i
      refine hfin4 ?_ ?_ ?_ ?_
      · refine hfin4 (fun h ↦ absurd rfl h) ?_ ?_ ?_
        · intro _; change P4 - c 1 0 * c 2 3 - c 1 2 * c 0 3 - c 1 3 * c 0 2 = _
          rw [hc10]; ring
        · intro _; change P4 - c 2 1 * c 0 3 - c 2 0 * c 1 3 - c 2 3 * c 1 0 = _
          rw [hc21, hc20, hc10]; ring
        · intro _; change P4 - c 3 1 * c 2 0 - c 3 2 * c 1 0 - c 3 0 * c 1 2 = _
          rw [hc31, hc20, hc32, hc10, hc30]; ring
      · refine hfin4 ?_ (fun h ↦ absurd rfl h) ?_ ?_
        · intro _; change P4 - c 1 0 * c 2 3 - c 1 2 * c 0 3 - c 1 3 * c 0 2 = _
          rw [hc10]; ring
        · intro _; change P4 - c 0 2 * c 1 3 - c 0 1 * c 2 3 - c 0 3 * c 2 1 = _
          rw [hc21]; ring
        · intro _; change P4 - c 0 3 * c 2 1 - c 0 2 * c 3 1 - c 0 1 * c 3 2 = _
          rw [hc21, hc31, hc32]; ring
      · refine hfin4 ?_ ?_ (fun h ↦ absurd rfl h) ?_
        · intro _; change P4 - c 2 1 * c 0 3 - c 2 0 * c 1 3 - c 2 3 * c 1 0 = _
          rw [hc21, hc20, hc10]; ring
        · intro _; change P4 - c 0 2 * c 1 3 - c 0 1 * c 2 3 - c 0 3 * c 2 1 = _
          rw [hc21]; ring
        · intro _; change P4 - c 0 1 * c 3 2 - c 0 3 * c 1 2 - c 0 2 * c 1 3 = _
          rw [hc32]; ring
      · refine hfin4 ?_ ?_ ?_ (fun h ↦ absurd rfl h)
        · intro _; change P4 - c 3 1 * c 2 0 - c 3 2 * c 1 0 - c 3 0 * c 1 2 = _
          rw [hc31, hc20, hc32, hc10, hc30]; ring
        · intro _; change P4 - c 0 3 * c 2 1 - c 0 2 * c 3 1 - c 0 1 * c 3 2 = _
          rw [hc21, hc31, hc32]; ring
        · intro _; change P4 - c 0 1 * c 3 2 - c 0 3 * c 1 2 - c 0 2 * c 1 3 = _
          rw [hc32]; ring
  revert Y
  refine Equiv.Perm.swap_induction_on π (fun _ ↦ rfl) ?_
  intro p i j _hij ih Y
  have hcomp : (fun a ↦ Y ((Equiv.swap i j * p) a)) =
      fun a ↦ (fun b ↦ Y (Equiv.swap i j b)) (p a) := rfl
  rw [hcomp, ih (fun b ↦ Y (Equiv.swap i j b)), hswap Y i j]

/-- **`MOAF3a-1` (`connSiteCumulant4_signedPerm4_shift_perm_and_scale`):**
    On any `F_car : FaithfulGaugeCarrier G d` and any isotropic 4-torus `cube4 M` (`[NeZero M]`):
    1. `connSiteCumulant4` of `plaqCubeCellField` is invariant under all `384` elements
       `g : SignedPerm4` (`actCellIso g`),
    2. `connSiteCumulant4` is invariant under lattice translations `v : Site4D (cube4 M)`,
    3. `connSiteCumulant4` is invariant under all `24` slot permutations `π : Equiv.Perm (Fin 4)`,
    4. `connSiteCumulant4` of `faithfulRescaledCubeField F_car Z β (cube4 M)` equals
       `Z⁴ * connSiteCumulant4 ... (plaqCubeCellField F_car.wilsonPlaq)`. -/
theorem connSiteCumulant4_signedPerm4_shift_perm_and_scale
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (β Z : ℝ) (M : ℕ) [NeZero M]
    (g : SignedPerm4) (v : Site4D (cube4 M)) (π : Equiv.Perm (Fin 4))
    (σ : Fin 4 → Site4D (cube4 M)) :
    connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) (fun i ↦ actCellIso g (σ i)) =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ ∧
    connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) (fun i ↦ σ i + v) =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ ∧
    connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) (fun i ↦ σ (π i)) =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ ∧
    connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (faithfulRescaledCubeField F_car Z β (cube4 M)) σ =
      Z ^ 4 * connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ := by
  have hs : Continuous F_car.wilsonPlaq := continuous_charPlaq G F_car.rep
  have hconj : ∀ h u : G, F_car.wilsonPlaq (h * u * h⁻¹) = F_car.wilsonPlaq u :=
    charPlaq_conj G F_car.rep
  have hinv : ∀ u : G, F_car.wilsonPlaq u⁻¹ = F_car.wilsonPlaq u :=
    charPlaq_inv G F_car.rep
  have hlaws := faithfulRescaledCubeField_laws F_car 1 β 1 M
  have hcen_iso : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      centred F_car.wilsonPlaq β (cube4 M) (plaqCubeCellField F_car.wilsonPlaq)
          (actCellIso g x) (actConfIso G g U) =
        centred F_car.wilsonPlaq β (cube4 M) (plaqCubeCellField F_car.wilsonPlaq) x U := by
    intro x U
    have h1 := hlaws.2.2.2.2.1 g x U
    unfold faithfulRescaledCubeField aff at h1
    unfold centred
    linarith
  have hiso : connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) (fun i ↦ actCellIso g (σ i)) =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ := by
    set φc := centred F_car.wilsonPlaq β (cube4 M) (plaqCubeCellField F_car.wilsonPlaq)
    have h4 : ymExpect4D G F_car.wilsonPlaq β (cube4 M)
          (fun U ↦ ∏ i : Fin 4, φc (actCellIso g (σ i)) U) =
        ymExpect4D G F_car.wilsonPlaq β (cube4 M) (fun U ↦ ∏ i : Fin 4, φc (σ i) U) := by
      calc ymExpect4D G F_car.wilsonPlaq β (cube4 M)
            (fun U ↦ ∏ i : Fin 4, φc (actCellIso g (σ i)) U)
          = ymExpect4D G F_car.wilsonPlaq β (cube4 M)
              (fun U ↦ ∏ i : Fin 4, φc (actCellIso g (σ i)) (actConfIso G g U)) :=
            (ymExpect4D_actConfIso G (L := M) g hconj hinv β
              (fun U ↦ ∏ i : Fin 4, φc (actCellIso g (σ i)) U)).symm
        _ = ymExpect4D G F_car.wilsonPlaq β (cube4 M) (fun U ↦ ∏ i : Fin 4, φc (σ i) U) := by
            congr 1; funext U
            exact Finset.prod_congr rfl fun i _ ↦ hcen_iso (σ i) U
    have h2 : ∀ a b : Fin 4,
        ymExpect4D G F_car.wilsonPlaq β (cube4 M)
            (fun U ↦ φc (actCellIso g (σ a)) U * φc (actCellIso g (σ b)) U) =
          ymExpect4D G F_car.wilsonPlaq β (cube4 M)
            (fun U ↦ φc (σ a) U * φc (σ b) U) := fun a b ↦ by
      calc ymExpect4D G F_car.wilsonPlaq β (cube4 M)
            (fun U ↦ φc (actCellIso g (σ a)) U * φc (actCellIso g (σ b)) U)
          = ymExpect4D G F_car.wilsonPlaq β (cube4 M)
              (fun U ↦ φc (actCellIso g (σ a)) (actConfIso G g U) *
                φc (actCellIso g (σ b)) (actConfIso G g U)) :=
            (ymExpect4D_actConfIso G (L := M) g hconj hinv β
              (fun U ↦ φc (actCellIso g (σ a)) U * φc (actCellIso g (σ b)) U)).symm
        _ = ymExpect4D G F_car.wilsonPlaq β (cube4 M)
              (fun U ↦ φc (σ a) U * φc (σ b) U) := by
            congr 1; funext U
            rw [hcen_iso (σ a) U, hcen_iso (σ b) U]
    unfold connSiteCumulant4
    change ymExpect4D G F_car.wilsonPlaq β (cube4 M)
          (fun U ↦ ∏ i : Fin 4, φc (actCellIso g (σ i)) U) - _ - _ - _ = _
    rw [h4, h2 0 1, h2 2 3, h2 0 2, h2 1 3, h2 0 3, h2 1 2]
  have hsh : connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) (fun i ↦ σ i + v) =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ :=
    connSiteCumulant4_shift F_car.wilsonPlaq β (cube4 M)
      (plaqCubeCellField F_car.wilsonPlaq)
      (fun x w U ↦ plaqCubeCellField_shift F_car.wilsonPlaq x w U) σ v
  have hperm : connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) (fun i ↦ σ (π i)) =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ := by
    rw [← ymConnCumulant4_eq_connSiteCumulant4_of_shift F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq)
        (fun x w U ↦ plaqCubeCellField_shift F_car.wilsonPlaq x w U) (fun i ↦ σ (π i)),
      ← ymConnCumulant4_eq_connSiteCumulant4_of_shift F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq)
        (fun x w U ↦ plaqCubeCellField_shift F_car.wilsonPlaq x w U) σ]
    exact ymConnCumulant4_perm_eq F_car.wilsonPlaq β (cube4 M)
      (fun i ↦ plaqCubeCellField F_car.wilsonPlaq (σ i)) π
  have hsc : connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (faithfulRescaledCubeField F_car Z β (cube4 M)) σ =
      Z ^ 4 * connSiteCumulant4 G F_car.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F_car.wilsonPlaq) σ :=
    connSiteCumulant4_aff hs β (cube4 M) Z
      (fieldMean F_car.wilsonPlaq β (cube4 M) (plaqCubeCellField F_car.wilsonPlaq))
      (plaqCubeCellField F_car.wilsonPlaq)
      (fun x ↦ continuous_plaqCubeCellField hs x) σ
  exact ⟨hiso, hsh, hperm, hsc⟩

/-- **`MOAF3a-2` (`su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale`):**
    Unconditional `SUNGroup 2` specialization of `MOAF3a-1` (`0` open hypotheses). -/
theorem su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale
    (β Z : ℝ) (M : ℕ) [NeZero M]
    (g : SignedPerm4) (v : Site4D (cube4 M)) (π : Equiv.Perm (Fin 4))
    (σ : Fin 4 → Site4D (cube4 M)) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) (fun i ↦ actCellIso g (σ i)) =
      connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) σ ∧
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) (fun i ↦ σ i + v) =
      connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) σ ∧
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) (fun i ↦ σ (π i)) =
      connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) σ ∧
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (faithfulRescaledCubeField F₂ Z β (cube4 M)) σ =
      Z ^ 4 * connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (plaqCubeCellField F₂.wilsonPlaq) σ :=
  connSiteCumulant4_signedPerm4_shift_perm_and_scale
    (sunFaithfulGaugeCarrier 2 le_rfl) β Z M g v π σ

private lemma ymExpect4D_zero_disjoint_link_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (P : Link4D N → Prop)
    {A B : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hA_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, P e → U e = V e) → A U = A V)
    (hB_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ P e → U e = V e) → B U = B V) :
    ymExpect4D G s 0 N (fun U ↦ A U * B U) =
      ymExpect4D G s 0 N A * ymExpect4D G s 0 N B := by
  classical
  let InT := {e : Link4D N // P e} → G
  let OutT := {e : Link4D N // ¬ P e} → G
  let μ_in : Measure InT := Measure.pi fun _ ↦ probHaar G
  let μ_out : Measure OutT := Measure.pi fun _ ↦ probHaar G
  have : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  let heqv := Homeomorph.piEquivPiSubtypeProd P (fun _ : Link4D N ↦ G)
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  have hme_coe : ∀ p : InT × OutT, (me.symm p : Link4D N → G) = heqv.symm p := fun _ ↦ rfl
  have hme_cont : Continuous (fun p : InT × OutT ↦ (me.symm p : Link4D N → G)) :=
    heqv.symm.continuous
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G N) := by
    unfold linkHaar4D μ_in μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D N ↦ probHaar G) P).symm
  let A_in : InT → ℝ := fun u_in ↦ A (me.symm (u_in, fun _ ↦ 1))
  let B_out : OutT → ℝ := fun w_out ↦ B (me.symm (fun _ ↦ 1, w_out))
  have hA_in_cont : Continuous A_in :=
    hA.comp (hme_cont.comp (continuous_id.prodMk continuous_const))
  have hB_out_cont : Continuous B_out :=
    hB.comp (hme_cont.comp (continuous_const.prodMk continuous_id))
  have hA_eq : ∀ p : InT × OutT, A (me.symm p) = A_in p.1 := by
    rintro ⟨u_in, w_out⟩
    dsimp only [A_in]
    refine hA_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have hB_eq : ∀ p : InT × OutT, B (me.symm p) = B_out p.2 := by
    rintro ⟨u_in, w_out⟩
    dsimp only [B_out]
    refine hB_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one, div_one, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map, me.symm.measurableEmbedding.integral_map]
  have hprod_fn : (fun p : InT × OutT ↦ A (me.symm p) * B (me.symm p)) =
      fun p ↦ A_in p.1 * B_out p.2 := by
    funext p; rw [hA_eq p, hB_eq p]
  have hA_fn : (fun p : InT × OutT ↦ A (me.symm p)) = fun p ↦ A_in p.1 * (1 : ℝ) := by
    funext p; rw [hA_eq p, mul_one]
  have hB_fn : (fun p : InT × OutT ↦ B (me.symm p)) = fun p ↦ (1 : ℝ) * B_out p.2 := by
    funext p; rw [hB_eq p, one_mul]
  rw [hprod_fn, hA_fn, hB_fn,
    MeasureTheory.integral_prod_mul A_in B_out,
    MeasureTheory.integral_prod_mul A_in (fun _ : OutT ↦ (1 : ℝ)),
    MeasureTheory.integral_prod_mul (fun _ : InT ↦ (1 : ℝ)) B_out,
    MeasureTheory.integral_const, MeasureTheory.integral_const,
    probReal_univ, probReal_univ]
  simp only [smul_eq_mul, mul_one, one_mul]

/-- **`MOAF3b-1` (`ymExpect4D_zero_disjoint_link_cumulant4_eq_zero`):**
    At `β = 0` (`linkHaar4D G N` product measure), whenever `Y 0, Y 1` depend only on `P`-links and
    `Y 2, Y 3` depend only on `(¬ P)`-links, the 4-point connected cumulant `ymConnCumulant4`
    vanishes identically (`= 0`). -/
theorem ymExpect4D_zero_disjoint_link_cumulant4_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (P : Link4D N → Prop)
    {Y : Fin 4 → (Link4D N → G) → ℝ} (hY_cont : ∀ i : Fin 4, Continuous (Y i))
    (hY0 : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → Y 0 U = Y 0 V)
    (hY1 : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → Y 1 U = Y 1 V)
    (hY2 : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → Y 2 U = Y 2 V)
    (hY3 : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → Y 3 U = Y 3 V) :
    ymConnCumulant4 G s 0 N Y = 0 := by
  set Yc : Fin 4 → (Link4D N → G) → ℝ := fun i U ↦ Y i U - ymExpect4D G s 0 N (Y i)
  have hYc_cont : ∀ i : Fin 4, Continuous (Yc i) :=
    fun i ↦ (hY_cont i).sub continuous_const
  have hYc_mean : ∀ i : Fin 4, ymExpect4D G s 0 N (Yc i) = 0 := fun i ↦ by
    set c_i := ymExpect4D G s 0 N (Y i)
    have hint_Yi : Integrable (Y i) (linkHaar4D G N) :=
      (hY_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc_eq : c_i = ∫ U, Y i U ∂linkHaar4D G N := by
      dsimp only [c_i]
      unfold ymExpect4D
      rw [wilsonPartition4D_beta_zero, div_one]
      simp only [wilsonBoltzmann4D_beta_zero, one_mul]
    unfold ymExpect4D
    rw [wilsonPartition4D_beta_zero, div_one]
    simp only [wilsonBoltzmann4D_beta_zero, one_mul, Yc]
    rw [MeasureTheory.integral_sub hint_Yi (MeasureTheory.integrable_const c_i),
      MeasureTheory.integral_const, probReal_univ, one_smul, ← hc_eq, sub_self]
  have h4_eq : ymExpect4D G s 0 N (fun U ↦ ∏ i : Fin 4, Yc i U) =
      ymExpect4D G s 0 N (fun U ↦ Yc 0 U * Yc 1 U) *
        ymExpect4D G s 0 N (fun U ↦ Yc 2 U * Yc 3 U) := by
    have hp : (fun U ↦ ∏ i : Fin 4, Yc i U) =
        fun U ↦ (Yc 0 U * Yc 1 U) * (Yc 2 U * Yc 3 U) := by
      funext U; simp only [Fin.prod_univ_four]; ring
    rw [hp]
    exact ymExpect4D_zero_disjoint_link_mul s P
      ((hYc_cont 0).mul (hYc_cont 1)) ((hYc_cont 2).mul (hYc_cont 3))
      (fun U V h ↦ by dsimp only [Yc]; rw [hY0 U V h, hY1 U V h])
      (fun U V h ↦ by dsimp only [Yc]; rw [hY2 U V h, hY3 U V h])
  have h02_eq : ymExpect4D G s 0 N (fun U ↦ Yc 0 U * Yc 2 U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul s P (hYc_cont 0) (hYc_cont 2)
      (fun U V h ↦ by dsimp only [Yc]; rw [hY0 U V h])
      (fun U V h ↦ by dsimp only [Yc]; rw [hY2 U V h]),
      hYc_mean 0, zero_mul]
  have h03_eq : ymExpect4D G s 0 N (fun U ↦ Yc 0 U * Yc 3 U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul s P (hYc_cont 0) (hYc_cont 3)
      (fun U V h ↦ by dsimp only [Yc]; rw [hY0 U V h])
      (fun U V h ↦ by dsimp only [Yc]; rw [hY3 U V h]),
      hYc_mean 0, zero_mul]
  unfold ymConnCumulant4
  change ymExpect4D G s 0 N (fun U ↦ ∏ i : Fin 4, Yc i U) -
      ymExpect4D G s 0 N (fun U ↦ Yc 0 U * Yc 1 U) *
        ymExpect4D G s 0 N (fun U ↦ Yc 2 U * Yc 3 U) -
      ymExpect4D G s 0 N (fun U ↦ Yc 0 U * Yc 2 U) *
        ymExpect4D G s 0 N (fun U ↦ Yc 1 U * Yc 3 U) -
      ymExpect4D G s 0 N (fun U ↦ Yc 0 U * Yc 3 U) *
        ymExpect4D G s 0 N (fun U ↦ Yc 1 U * Yc 2 U) = 0
  rw [h4_eq, h02_eq, h03_eq]
  ring

private lemma isNegHalfLink_of_strict_neg_time {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) {e : Link4D N} {m : ℤ}
    (hm_lo : (n : ℤ) + 1 ≤ m) (hm_hi : m < 2 * (n : ℤ))
    (hm : e.1 0 = ((m : ℤ) : ZMod (N 0))) :
    isNegHalfLink n e := by
  have hm0 : 0 ≤ m := by omega
  have hval : ((e.1 0).val : ℤ) = m := by
    rw [hm, ZMod.val_intCast]
    apply Int.emod_eq_of_lt hm0
    rw [hN0]; push_cast; exact hm_hi
  unfold isNegHalfLink
  split_ifs <;> omega

private lemma plaqCubeCellField_strict_negHalf
    {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) {x : Site4D N} {k : ℤ}
    (hk_lo : (n : ℤ) + 1 ≤ k) (hk_hi : k + 1 < 2 * (n : ℤ))
    (hx : x 0 = ((k : ℤ) : ZMod (N 0)))
    (U V : Link4D N → G) (hUV : ∀ e : Link4D N, isNegHalfLink n e → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  have hshift_time : ∀ ε : Fin 4 → Bool,
      cubeShiftSite x ε 0 = ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
    intro ε
    rw [cubeShiftSite_apply, hx]
    by_cases h : ε 0 = true <;> simp [h]
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, ha, _hb⟩
  have ha' : ε a = false := ha
  have hab' : a < b := hab
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab')
  have hy := hshift_time ε
  have hj0 : (0 : ℤ) ≤ (if ε 0 then 1 else 0) := by split_ifs <;> norm_num
  have hj1 : (if ε 0 then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  simp only [plaquetteHolonomy4D]
  by_cases ha0 : a = 0
  · subst ha0
    have hy0 : cubeShiftSite x ε 0 = ((k : ℤ) : ZMod (N 0)) := by
      rw [cubeShiftSite_apply, hx]; simp [ha']
    have ht2 : shiftSite4D (cubeShiftSite x ε) 0 0 = ((k + 1 : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D; rw [Function.update_self, hy0, Int.cast_add, Int.cast_one]
    have ht3 : shiftSite4D (cubeShiftSite x ε) b 0 = ((k : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D; rw [Function.update_of_ne (Ne.symm hb0), hy0]
    have h1 := isNegHalfLink_of_strict_neg_time hN0 hk_lo (by omega)
      (e := (cubeShiftSite x ε, (0 : Fin 4))) hy0
    have h2 := isNegHalfLink_of_strict_neg_time hN0 (m := k + 1) (by omega) hk_hi
      (e := (shiftSite4D (cubeShiftSite x ε) 0, b)) ht2
    have h3 := isNegHalfLink_of_strict_neg_time hN0 hk_lo (by omega)
      (e := (shiftSite4D (cubeShiftSite x ε) b, (0 : Fin 4))) ht3
    have h4 := isNegHalfLink_of_strict_neg_time hN0 hk_lo (by omega)
      (e := (cubeShiftSite x ε, b)) hy0
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  · have ht2 : shiftSite4D (cubeShiftSite x ε) a 0 =
        ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D; rw [Function.update_of_ne (Ne.symm ha0), hy]
    have ht3 : shiftSite4D (cubeShiftSite x ε) b 0 =
        ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D; rw [Function.update_of_ne (Ne.symm hb0), hy]
    have h1 := isNegHalfLink_of_strict_neg_time hN0 (m := k + (if ε 0 then 1 else 0))
      (by omega) (by omega) (e := (cubeShiftSite x ε, a)) hy
    have h2 := isNegHalfLink_of_strict_neg_time hN0 (m := k + (if ε 0 then 1 else 0))
      (by omega) (by omega) (e := (shiftSite4D (cubeShiftSite x ε) a, b)) ht2
    have h3 := isNegHalfLink_of_strict_neg_time hN0 (m := k + (if ε 0 then 1 else 0))
      (by omega) (by omega) (e := (shiftSite4D (cubeShiftSite x ε) b, a)) ht3
    have h4 := isNegHalfLink_of_strict_neg_time hN0 (m := k + (if ε 0 then 1 else 0))
      (by omega) (by omega) (e := (cubeShiftSite x ε, b)) hy
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

private theorem faithful_zero_coupling_posNeg_cube_cumulant4_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    {n : ℕ} [NeZero (2 * n)] (hn3 : 3 ≤ n)
    {σ : Fin 4 → Site4D (cube4 (2 * n))}
    {k₀ k₁ k₂ k₃ : ℤ}
    (hk₀_lo : 0 ≤ k₀) (hk₀_hi : k₀ < (n : ℤ))
    (hk₁_lo : 0 ≤ k₁) (hk₁_hi : k₁ < (n : ℤ))
    (hk₂_lo : (n : ℤ) + 1 ≤ k₂) (hk₂_hi : k₂ + 1 < 2 * (n : ℤ))
    (hk₃_lo : (n : ℤ) + 1 ≤ k₃) (hk₃_hi : k₃ + 1 < 2 * (n : ℤ))
    (hσ0 : σ 0 0 = ((k₀ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ1 : σ 1 0 = ((k₁ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ2 : σ 2 0 = ((k₂ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ3 : σ 3 0 = ((k₃ : ℤ) : ZMod (cube4 (2 * n) 0))) :
    connSiteCumulant4 G F_car.wilsonPlaq 0 (cube4 (2 * n))
      (plaqCubeCellField F_car.wilsonPlaq) σ = 0 := by
  have hn_pos : 0 < n := by omega
  have hs : Continuous F_car.wilsonPlaq := continuous_charPlaq G F_car.rep
  rw [← ymConnCumulant4_eq_connSiteCumulant4_of_shift F_car.wilsonPlaq 0 (cube4 (2 * n))
    (plaqCubeCellField F_car.wilsonPlaq)
    (fun x w U ↦ plaqCubeCellField_shift F_car.wilsonPlaq x w U) σ]
  exact ymExpect4D_zero_disjoint_link_cumulant4_eq_zero F_car.wilsonPlaq
    (fun e : Link4D (cube4 (2 * n)) ↦ ¬ isNegHalfLink n e)
    (fun i ↦ continuous_plaqCubeCellField hs (σ i))
    (plaqCubeCellField_posHalf F_car.wilsonPlaq rfl hn_pos hk₀_lo hk₀_hi hσ0)
    (plaqCubeCellField_posHalf F_car.wilsonPlaq rfl hn_pos hk₁_lo hk₁_hi hσ1)
    (fun U V h ↦ plaqCubeCellField_strict_negHalf F_car.wilsonPlaq rfl hk₂_lo hk₂_hi hσ2 U V
      fun e he ↦ h e (not_not.mpr he))
    (fun U V h ↦ plaqCubeCellField_strict_negHalf F_car.wilsonPlaq rfl hk₃_lo hk₃_hi hσ3 U V
      fun e he ↦ h e (not_not.mpr he))

/-- **`MOAF3b-2` (`su2_zero_coupling_posNeg_cube_cumulant4_eq_zero`):**
    On `ymExpect4D (SUNGroup 2)` at `β = 0` on `cube4 (2 * n)` (`3 ≤ n`), for any quadruple `σ`
    whose first two cells lie in `[0, n)` (`0 ≤ k₀, k₁ < n`) and whose last two cells lie strictly
    in the negative half (`n + 1 ≤ k₂, k₃` and `k₂ + 1, k₃ + 1 < 2 * n`), `connSiteCumulant4`
    of `plaqCubeCellField` vanishes identically (`= 0`, `0` open hypotheses). -/
theorem su2_zero_coupling_posNeg_cube_cumulant4_eq_zero
    {n : ℕ} [NeZero (2 * n)] (hn3 : 3 ≤ n)
    {σ : Fin 4 → Site4D (cube4 (2 * n))}
    {k₀ k₁ k₂ k₃ : ℤ}
    (hk₀_lo : 0 ≤ k₀) (hk₀_hi : k₀ < (n : ℤ))
    (hk₁_lo : 0 ≤ k₁) (hk₁_hi : k₁ < (n : ℤ))
    (hk₂_lo : (n : ℤ) + 1 ≤ k₂) (hk₂_hi : k₂ + 1 < 2 * (n : ℤ))
    (hk₃_lo : (n : ℤ) + 1 ≤ k₃) (hk₃_hi : k₃ + 1 < 2 * (n : ℤ))
    (hσ0 : σ 0 0 = ((k₀ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ1 : σ 1 0 = ((k₁ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ2 : σ 2 0 = ((k₂ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ3 : σ 3 0 = ((k₃ : ℤ) : ZMod (cube4 (2 * n) 0))) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 (2 * n))
      (plaqCubeCellField F₂.wilsonPlaq) σ = 0 :=
  faithful_zero_coupling_posNeg_cube_cumulant4_eq_zero
    (sunFaithfulGaugeCarrier 2 le_rfl) hn3
    hk₀_lo hk₀_hi hk₁_lo hk₁_hi hk₂_lo hk₂_hi hk₃_lo hk₃_hi hσ0 hσ1 hσ2 hσ3

private lemma su2_fund_char_im_zero_and_norm_sq (g : SUNGroup 2) :
    ((sunFundRep 2).char g).im = 0 ∧
    ‖(sunFundRep 2).char g‖ ^ 2 = (((sunFundRep 2).char g).re) ^ 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.1.1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd := sun_det g
    rwa [Matrix.det_fin_two] at hd
  have hu := sun_mul_conjTranspose g
  have h00 : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1 := by
    have h := congrFun (congrFun hu 0) 0
    simpa only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] using h
  have h10 : M 1 0 * star (M 0 0) + M 1 1 * star (M 0 1) = 0 := by
    have h := congrFun (congrFun hu 1) 0
    simpa only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] using h
  have hdiag : star (M 0 0) = M 1 1 := by
    have hid : M 1 1 - star (M 0 0) =
        star (M 0 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1) -
          (M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) - 1) * M 1 1 +
          M 0 1 * (M 1 0 * star (M 0 0) + M 1 1 * star (M 0 1)) := by ring
    rw [hdet, h00, h10] at hid
    have hr0 : star (M 0 0) * (1 - 1) - (1 - 1) * M 1 1 + M 0 1 * 0 = 0 := by ring
    rw [hr0] at hid
    exact (sub_eq_zero.mp hid).symm
  have hchar : (sunFundRep 2).char g = M 0 0 + star (M 0 0) := by
    simp only [ContUnitaryRep.char, sunFundRep, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    change M 0 0 + M 1 1 = M 0 0 + star (M 0 0)
    rw [← hdiag]
  have him : ((sunFundRep 2).char g).im = 0 := by
    rw [hchar]
    change (M 0 0 + starRingEnd ℂ (M 0 0)).im = 0
    simp
  refine ⟨him, ?_⟩
  have hreal : (sunFundRep 2).char g = (((sunFundRep 2).char g).re : ℂ) := by
    have h := Complex.re_add_im ((sunFundRep 2).char g)
    rw [him, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  conv_lhs => rw [hreal]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma su2_link_re_char_moments
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : SUNGroup 2 → ℝ) (e : Link4D N) :
    Continuous (fun U : Link4D N → SUNGroup 2 ↦ ((sunFundRep 2).char (U e)).re) ∧
    ymExpect4D (SUNGroup 2) s 0 N (fun U ↦ ((sunFundRep 2).char (U e)).re) = 0 ∧
    ymExpect4D (SUNGroup 2) s 0 N (fun U ↦ (((sunFundRep 2).char (U e)).re) ^ 2) = 1 := by
  have hcont : Continuous (fun U : Link4D N → SUNGroup 2 ↦ ((sunFundRep 2).char (U e)).re) :=
    Complex.continuous_re.comp ((sunFundRep 2).continuous_char.comp (continuous_apply e))
  have hirr := sunFundRep_isSubspaceIrreducible (le_rfl : 2 ≤ 2)
  have h0 := ymExpect4D_beta_zero_char_zero (SUNGroup 2) le_rfl (sunFundRep 2) hirr N s e
  have h2 := ymExpect4D_beta_zero_char_normSq_one (SUNGroup 2) le_rfl (sunFundRep 2) hirr N s e
  have hfn : (fun U : Link4D N → SUNGroup 2 ↦ (((sunFundRep 2).char (U e)).re) ^ 2) =
      fun U ↦ ‖(sunFundRep 2).char (U e)‖ ^ 2 := by
    funext U; exact (su2_fund_char_im_zero_and_norm_sq (U e)).2.symm
  rw [← hfn] at h2
  exact ⟨hcont, h0, h2⟩

private theorem su2_zero_coupling_overlapping_cumulant4_eq_one_of_plaq
    (M : ℕ) [NeZero M] (s : SUNGroup 2 → ℝ) :
    let e₀ : Link4D (cube4 M) := (0, 0)
    let e₁ : Link4D (cube4 M) := (0, 1)
    let e₂ : Link4D (cube4 M) := (0, 2)
    let X : Link4D (cube4 M) → (Link4D (cube4 M) → SUNGroup 2) → ℝ :=
      fun e U ↦ ((sunFundRep 2).char (U e)).re
    let Y : Fin 4 → (Link4D (cube4 M) → SUNGroup 2) → ℝ
      | ⟨0, _⟩ => X e₀
      | ⟨1, _⟩ => X e₁
      | ⟨2, _⟩ => X e₂
      | ⟨3, _⟩ => fun U ↦ X e₀ U * X e₁ U * X e₂ U
    (∀ i : Fin 4, ymExpect4D (SUNGroup 2) s 0 (cube4 M) (Y i) = 0) ∧
    ymConnCumulant4 (SUNGroup 2) s 0 (cube4 M) Y = 1 := by
  intro e₀ e₁ e₂ X Y
  have he01 : e₀ ≠ e₁ := fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd h)
  have he02 : e₀ ≠ e₂ := fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)
  have he12 : e₁ ≠ e₂ := fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd h)
  obtain ⟨hc0, hm0, hsq0⟩ := su2_link_re_char_moments s e₀
  obtain ⟨hc1, hm1, hsq1⟩ := su2_link_re_char_moments s e₁
  obtain ⟨hc2, hm2, hsq2⟩ := su2_link_re_char_moments s e₂
  have hc0_sq : Continuous (fun U : Link4D (cube4 M) → SUNGroup 2 ↦ (X e₀ U) ^ 2) := hc0.pow 2
  have hc1_sq : Continuous (fun U : Link4D (cube4 M) → SUNGroup 2 ↦ (X e₁ U) ^ 2) := hc1.pow 2
  have hc2_sq : Continuous (fun U : Link4D (cube4 M) → SUNGroup 2 ↦ (X e₂ U) ^ 2) := hc2.pow 2
  have hm01 : ymExpect4D (SUNGroup 2) s 0 (cube4 M) (fun U ↦ X e₀ U * X e₁ U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e = e₀) (A := X e₀) (B := X e₁) hc0 hc1
      (fun U V h ↦ by change ((sunFundRep 2).char (U e₀)).re = _; rw [h e₀ rfl])
      (fun U V h ↦ by change ((sunFundRep 2).char (U e₁)).re = _; rw [h e₁ he01.symm]),
      hm0, zero_mul]
  have hm02 : ymExpect4D (SUNGroup 2) s 0 (cube4 M) (fun U ↦ X e₀ U * X e₂ U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e = e₀) (A := X e₀) (B := X e₂) hc0 hc2
      (fun U V h ↦ by change ((sunFundRep 2).char (U e₀)).re = _; rw [h e₀ rfl])
      (fun U V h ↦ by change ((sunFundRep 2).char (U e₂)).re = _; rw [h e₂ he02.symm]),
      hm0, zero_mul]
  have hm012 : ymExpect4D (SUNGroup 2) s 0 (cube4 M)
      (fun U ↦ X e₀ U * X e₁ U * X e₂ U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e ≠ e₂)
      (A := fun U ↦ X e₀ U * X e₁ U) (B := X e₂) (hc0.mul hc1) hc2
      (fun U V h ↦ by
        change ((sunFundRep 2).char (U e₀)).re * ((sunFundRep 2).char (U e₁)).re = _
        rw [h e₀ he02, h e₁ he12])
      (fun U V h ↦ by
        change ((sunFundRep 2).char (U e₂)).re = _
        rw [h e₂ (not_not.mpr rfl)]),
      hm01, zero_mul]
  have hmean_all : ∀ i : Fin 4, ymExpect4D (SUNGroup 2) s 0 (cube4 M) (Y i) = 0 := by
    rintro ⟨i, hi⟩
    interval_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm012
  have hsq01 : ymExpect4D (SUNGroup 2) s 0 (cube4 M)
      (fun U ↦ (X e₀ U) ^ 2 * (X e₁ U) ^ 2) = 1 := by
    rw [ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e = e₀)
      (A := fun U ↦ (X e₀ U) ^ 2) (B := fun U ↦ (X e₁ U) ^ 2) hc0_sq hc1_sq
      (fun U V h ↦ by change (((sunFundRep 2).char (U e₀)).re) ^ 2 = _; rw [h e₀ rfl])
      (fun U V h ↦ by change (((sunFundRep 2).char (U e₁)).re) ^ 2 = _; rw [h e₁ he01.symm]),
      hsq0, hsq1, mul_one]
  have hsq012 : ymExpect4D (SUNGroup 2) s 0 (cube4 M)
      (fun U ↦ (X e₀ U) ^ 2 * (X e₁ U) ^ 2 * (X e₂ U) ^ 2) = 1 := by
    rw [ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e ≠ e₂)
      (A := fun U ↦ (X e₀ U) ^ 2 * (X e₁ U) ^ 2) (B := fun U ↦ (X e₂ U) ^ 2)
      (hc0_sq.mul hc1_sq) hc2_sq
      (fun U V h ↦ by
        change (((sunFundRep 2).char (U e₀)).re) ^ 2 *
          (((sunFundRep 2).char (U e₁)).re) ^ 2 = _
        rw [h e₀ he02, h e₁ he12])
      (fun U V h ↦ by
        change (((sunFundRep 2).char (U e₂)).re) ^ 2 = _
        rw [h e₂ (not_not.mpr rfl)]),
      hsq01, hsq2, mul_one]
  have h03 : ymExpect4D (SUNGroup 2) s 0 (cube4 M)
      (fun U ↦ X e₀ U * (X e₀ U * X e₁ U * X e₂ U)) = 0 := by
    have hrw : (fun U ↦ X e₀ U * (X e₀ U * X e₁ U * X e₂ U)) =
        fun U ↦ ((X e₀ U) ^ 2 * X e₁ U) * X e₂ U := by funext U; ring
    rw [hrw, ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e ≠ e₂)
      (A := fun U ↦ (X e₀ U) ^ 2 * X e₁ U) (B := X e₂)
      (hc0_sq.mul hc1) hc2
      (fun U V h ↦ by
        change (((sunFundRep 2).char (U e₀)).re) ^ 2 *
          ((sunFundRep 2).char (U e₁)).re = _
        rw [h e₀ he02, h e₁ he12])
      (fun U V h ↦ by
        change ((sunFundRep 2).char (U e₂)).re = _
        rw [h e₂ (not_not.mpr rfl)]),
      hm2, mul_zero]
  refine ⟨hmean_all, ?_⟩
  unfold ymConnCumulant4
  simp only [hmean_all, sub_zero]
  have hp4 : (fun U ↦ ∏ i : Fin 4, Y i U) =
      fun U ↦ (X e₀ U) ^ 2 * (X e₁ U) ^ 2 * (X e₂ U) ^ 2 := by
    funext U; simp only [Fin.prod_univ_four, Y]; ring
  change ymExpect4D (SUNGroup 2) s 0 (cube4 M) (fun U ↦ ∏ i : Fin 4, Y i U) -
      ymExpect4D (SUNGroup 2) s 0 (cube4 M) (fun U ↦ X e₀ U * X e₁ U) *
        ymExpect4D (SUNGroup 2) s 0 (cube4 M)
          (fun U ↦ X e₂ U * (X e₀ U * X e₁ U * X e₂ U)) -
      ymExpect4D (SUNGroup 2) s 0 (cube4 M) (fun U ↦ X e₀ U * X e₂ U) *
        ymExpect4D (SUNGroup 2) s 0 (cube4 M)
          (fun U ↦ X e₁ U * (X e₀ U * X e₁ U * X e₂ U)) -
      ymExpect4D (SUNGroup 2) s 0 (cube4 M)
        (fun U ↦ X e₀ U * (X e₀ U * X e₁ U * X e₂ U)) *
        ymExpect4D (SUNGroup 2) s 0 (cube4 M) (fun U ↦ X e₁ U * X e₂ U) = 1
  rw [hp4, hsq012, hm01, hm02, h03]
  ring

/-- **`MOAF3b-3` (`su2_zero_coupling_overlapping_cumulant4_eq_one` — Nonvanishing Overlap Foil):**
    On `ymExpect4D (SUNGroup 2)` at `β = 0` on `cube4 M` (`[NeZero M]`), when `Y 0, Y 1, Y 2`
    read three distinct links `e₀, e₁, e₂` and `Y 3 = Y 0 * Y 1 * Y 2` overlaps `{e₀, e₁}`
    (violating disjoint `(¬ P)`-support in `MOAF3b-1`), every 1-point and disconnected 2-point
    product vanishes while `ymConnCumulant4 = 1 ≠ 0` unconditionally. -/
theorem su2_zero_coupling_overlapping_cumulant4_eq_one
    (M : ℕ) [NeZero M] :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let e₀ : Link4D (cube4 M) := (0, 0)
    let e₁ : Link4D (cube4 M) := (0, 1)
    let e₂ : Link4D (cube4 M) := (0, 2)
    let X : Link4D (cube4 M) → (Link4D (cube4 M) → SUNGroup 2) → ℝ :=
      fun e U ↦ ((sunFundRep 2).char (U e)).re
    let Y : Fin 4 → (Link4D (cube4 M) → SUNGroup 2) → ℝ
      | ⟨0, _⟩ => X e₀
      | ⟨1, _⟩ => X e₁
      | ⟨2, _⟩ => X e₂
      | ⟨3, _⟩ => fun U ↦ X e₀ U * X e₁ U * X e₂ U
    (∀ i : Fin 4, ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 M) (Y i) = 0) ∧
    ymConnCumulant4 (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 M) Y = 1 :=
  su2_zero_coupling_overlapping_cumulant4_eq_one_of_plaq M
    (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq

/-- **`MOAF3c-1` (`ymConnCumulant4_refl_quadruple_lower_bound`):**
    Osterwalder–Schrader site reflection positivity for the 4-point connected Wilson cumulant at
    **every** coupling `β : ℝ` on `N 0 = 2 * n` (`0 < n`): for any two continuous observables
    `F, H` that do not read `isNegHalfLink n`, setting `Y = ![F ∘ θ, H ∘ θ, F, H]`:
    1. `0 ≤ E_β[(F_c ∘ θ) F_c]` and `0 ≤ E_β[(H_c ∘ θ) H_c]`,
    2. `(E_β[(F_c ∘ θ) H_c])² ≤ E_β[(F_c ∘ θ) F_c] * E_β[(H_c ∘ θ) H_c]`,
    3. `0 ≤ E_β[(F_c ∘ θ)(H_c ∘ θ) F_c H_c] - E_β[(F_c ∘ θ)(H_c ∘ θ)] * E_β[F_c H_c]`, and
    4. `-2 * E_β[(F_c ∘ θ) F_c] * E_β[(H_c ∘ θ) H_c] ≤ ymConnCumulant4 G s β N Y`. -/
theorem ymConnCumulant4_refl_quadruple_lower_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → F U = F V)
    (hH_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → H U = H V) :
    let Fc : (Link4D N → G) → ℝ := fun U ↦ F U - ymExpect4D G s β N F
    let Hc : (Link4D N → G) → ℝ := fun U ↦ H U - ymExpect4D G s β N H
    let Y : Fin 4 → (Link4D N → G) → ℝ :=
      ![fun U ↦ F (reflLinkConfig0 U), fun U ↦ H (reflLinkConfig0 U), F, H]
    0 ≤ ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) ∧
    0 ≤ ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    (ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    0 ≤ ymExpect4D G s β N
          (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) -
        ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) *
          ymExpect4D G s β N (fun U ↦ Fc U * Hc U) ∧
    -2 * ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ≤
      ymConnCumulant4 G s β N Y := by
  intro Fc Hc Y
  have hFc_cont : Continuous Fc := hF.sub continuous_const
  have hHc_cont : Continuous Hc := hH.sub continuous_const
  have hFc_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Fc U = Fc V :=
    fun U V h ↦ by dsimp only [Fc]; rw [hF_supp U V h]
  have hHc_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Hc U = Hc V :=
    fun U V h ↦ by dsimp only [Hc]; rw [hH_supp U V h]
  have hE1 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (1 : ℝ)) = 1 :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  have hFc_mean : ymExpect4D G s β N Fc = 0 := by
    have hrew : Fc = fun U ↦ 1 * F U + (-ymExpect4D G s β N F) * 1 + 0 * 1 + 0 * 1 := by
      funext U; dsimp only [Fc]; ring
    rw [hrew, Aperanton.OneStep4D.expect_lin4 hs β hF continuous_const
      continuous_const continuous_const, hE1]
    ring
  have hHc_mean : ymExpect4D G s β N Hc = 0 := by
    have hrew : Hc = fun U ↦ 1 * H U + (-ymExpect4D G s β N H) * 1 + 0 * 1 + 0 * 1 := by
      funext U; dsimp only [Hc]; ring
    rw [hrew, Aperanton.OneStep4D.expect_lin4 hs β hH continuous_const
      continuous_const continuous_const, hE1]
    ring
  have hFθ_mean : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U)) =
      ymExpect4D G s β N F :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F
  have hHθ_mean : ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U)) =
      ymExpect4D G s β N H :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N H
  have hvarF : 0 ≤ ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) := by
    have h := site_refl_var_nonneg hN0 hn hs hs_conj hs_inv β hFc_cont hFc_supp
    rwa [hFc_mean, sq, zero_mul, sub_zero] at h
  have hvarH : 0 ≤ ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) := by
    have h := site_refl_var_nonneg hN0 hn hs hs_conj hs_inv β hHc_cont hHc_supp
    rwa [hHc_mean, sq, zero_mul, sub_zero] at h
  have hcs : (ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) := by
    have h := site_refl_cov_sq_le hN0 hn hs hs_conj hs_inv β hFc_cont hHc_cont hFc_supp hHc_supp
    rwa [hFc_mean, hHc_mean, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, sub_zero, sub_zero] at h
  let Φ : (Link4D N → G) → ℝ := fun U ↦ Fc U * Hc U
  have hΦ_cont : Continuous Φ := hFc_cont.mul hHc_cont
  have hΦ_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Φ U = Φ V :=
    fun U V h ↦ by dsimp only [Φ]; rw [hFc_supp U V h, hHc_supp U V h]
  have hΦ_var := site_refl_var_nonneg hN0 hn hs hs_conj hs_inv β hΦ_cont hΦ_supp
  have hΦθ_mean : ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) =
      ymExpect4D G s β N Φ :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N Φ
  have hs_chan : 0 ≤ ymExpect4D G s β N
        (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) -
      ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) *
        ymExpect4D G s β N (fun U ↦ Fc U * Hc U) := by
    have hp : (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) =
        fun U ↦ Φ (reflLinkConfig0 U) * Φ U := by
      funext U; dsimp only [Φ]; ring
    rw [hp, hΦθ_mean, ← sq]
    exact hΦ_var
  have hsym_FH : ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Fc U) =
      ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc U) :=
    site_refl_form_symm hs_conj hs_inv β Fc Hc
  have hcum_eq : ymConnCumulant4 G s β N Y =
      (ymExpect4D G s β N
          (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) -
        ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) *
          ymExpect4D G s β N (fun U ↦ Fc U * Hc U)) -
      ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D G s β N (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) -
      (ymExpect4D G s β N (fun U ↦ Fc (reflLinkConfig0 U) * Hc U)) ^ 2 := by
    unfold ymConnCumulant4
    have hYc0 : ∀ U, Y 0 U - ymExpect4D G s β N (Y 0) = Fc (reflLinkConfig0 U) := fun U ↦ by
      dsimp only [Y, Fc]; simp only [Matrix.cons_val_zero, hFθ_mean]
    have hYc1 : ∀ U, Y 1 U - ymExpect4D G s β N (Y 1) = Hc (reflLinkConfig0 U) := fun U ↦ by
      dsimp only [Y, Hc]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hHθ_mean]
    have hYc2 : ∀ U, Y 2 U - ymExpect4D G s β N (Y 2) = Fc U := fun _ ↦ rfl
    have hYc3 : ∀ U, Y 3 U - ymExpect4D G s β N (Y 3) = Hc U := fun _ ↦ rfl
    simp only [Fin.prod_univ_four]
    simp_rw [hYc0, hYc1, hYc2, hYc3]
    rw [hsym_FH]
    ring
  refine ⟨hvarF, hvarH, hcs, hs_chan, ?_⟩
  rw [hcum_eq]
  linarith [hs_chan, hcs]

private theorem faithful_ymConnCumulant4_refl_quadruple_lower_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    {n : ℕ} [NeZero (2 * n)] (hn : 0 < n) (β : ℝ)
    {F H : (Link4D (cube4 (2 * n)) → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H)
    (hF_supp : ∀ U V : Link4D (cube4 (2 * n)) → G,
      (∀ e : Link4D (cube4 (2 * n)), ¬ isNegHalfLink n e → U e = V e) → F U = F V)
    (hH_supp : ∀ U V : Link4D (cube4 (2 * n)) → G,
      (∀ e : Link4D (cube4 (2 * n)), ¬ isNegHalfLink n e → U e = V e) → H U = H V) :
    let Fc : (Link4D (cube4 (2 * n)) → G) → ℝ :=
      fun U ↦ F U - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) F
    let Hc : (Link4D (cube4 (2 * n)) → G) → ℝ :=
      fun U ↦ H U - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) H
    let Y : Fin 4 → (Link4D (cube4 (2 * n)) → G) → ℝ :=
      ![fun U ↦ F (reflLinkConfig0 U), fun U ↦ H (reflLinkConfig0 U), F, H]
    0 ≤ ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) ∧
    0 ≤ ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    (ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Fc (reflLinkConfig0 U) * Hc U)) ^ 2 ≤
      ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    0 ≤ ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) -
        ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) *
          ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ Fc U * Hc U) ∧
    -2 * ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ≤
      ymConnCumulant4 G F_car.wilsonPlaq β (cube4 (2 * n)) Y :=
  ymConnCumulant4_refl_quadruple_lower_bound rfl hn
    (continuous_charPlaq G F_car.rep)
    (charPlaq_conj G F_car.rep) (charPlaq_inv G F_car.rep)
    β hF hH hF_supp hH_supp

/-- **`MOAF3c-2` (`su2_ymConnCumulant4_refl_quadruple_lower_bound`):**
    Unconditional `SUNGroup 2` specialization of `MOAF3c-1` on `cube4 (2 * n)` (`0 < n`) at every
    coupling `β : ℝ`. -/
theorem su2_ymConnCumulant4_refl_quadruple_lower_bound
    {n : ℕ} [NeZero (2 * n)] (hn : 0 < n) (β : ℝ)
    {F H : (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ}
    (hF : Continuous F) (hH : Continuous H)
    (hF_supp : ∀ U V : Link4D (cube4 (2 * n)) → SUNGroup 2,
      (∀ e : Link4D (cube4 (2 * n)), ¬ isNegHalfLink n e → U e = V e) → F U = F V)
    (hH_supp : ∀ U V : Link4D (cube4 (2 * n)) → SUNGroup 2,
      (∀ e : Link4D (cube4 (2 * n)), ¬ isNegHalfLink n e → U e = V e) → H U = H V) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let Fc : (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ :=
      fun U ↦ F U - ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n)) F
    let Hc : (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ :=
      fun U ↦ H U - ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n)) H
    let Y : Fin 4 → (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ :=
      ![fun U ↦ F (reflLinkConfig0 U), fun U ↦ H (reflLinkConfig0 U), F, H]
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) ∧
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    (ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Fc (reflLinkConfig0 U) * Hc U)) ^ 2 ≤
      ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) -
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) *
          ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ Fc U * Hc U) ∧
    -2 * ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ≤
      ymConnCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n)) Y :=
  faithful_ymConnCumulant4_refl_quadruple_lower_bound
    (sunFaithfulGaugeCarrier 2 le_rfl) hn β hF hH hF_supp hH_supp

private theorem faithful_connSiteCumulant4_cellRefl0_quadruple_lower_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    {n : ℕ} [NeZero (2 * n)] (hn : 0 < n) (β : ℝ)
    {y₁ y₂ : Site4D (cube4 (2 * n))} {k₁ k₂ : ℤ}
    (hk₁_lo : 0 ≤ k₁) (hk₁_hi : k₁ < (n : ℤ))
    (hk₂_lo : 0 ≤ k₂) (hk₂_hi : k₂ < (n : ℤ))
    (hy₁ : y₁ 0 = ((k₁ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hy₂ : y₂ 0 = ((k₂ : ℤ) : ZMod (cube4 (2 * n) 0))) :
    let φc := centred F_car.wilsonPlaq β (cube4 (2 * n)) (plaqCubeCellField F_car.wilsonPlaq)
    0 ≤ ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ φc (cellRefl0 y₁) U * φc y₁ U) ∧
    0 ≤ ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ φc (cellRefl0 y₂) U * φc y₂ U) ∧
    -2 * ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ φc (cellRefl0 y₁) U * φc y₁ U) *
        ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ φc (cellRefl0 y₂) U * φc y₂ U) ≤
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 (2 * n))
        (plaqCubeCellField F_car.wilsonPlaq) ![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂] := by
  intro φc
  have hs : Continuous F_car.wilsonPlaq := continuous_charPlaq G F_car.rep
  have hconj := charPlaq_conj G F_car.rep
  have hinv := charPlaq_inv G F_car.rep
  let F := plaqCubeCellField F_car.wilsonPlaq y₁
  let H := plaqCubeCellField F_car.wilsonPlaq y₂
  have hrp := ymConnCumulant4_refl_quadruple_lower_bound rfl hn hs hconj hinv β
    (continuous_plaqCubeCellField hs y₁) (continuous_plaqCubeCellField hs y₂)
    (plaqCubeCellField_posHalf F_car.wilsonPlaq rfl hn hk₁_lo hk₁_hi hy₁)
    (plaqCubeCellField_posHalf F_car.wilsonPlaq rfl hn hk₂_lo hk₂_hi hy₂)
  have hmean_eq : ∀ x : Site4D (cube4 (2 * n)),
      ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (plaqCubeCellField F_car.wilsonPlaq x) =
      fieldMean F_car.wilsonPlaq β (cube4 (2 * n)) (plaqCubeCellField F_car.wilsonPlaq) := by
    intro x
    unfold fieldMean
    have h := ymExpect4D_shiftConfig (G := G) F_car.wilsonPlaq β x
      (plaqCubeCellField F_car.wilsonPlaq (0 + x))
    rw [zero_add] at h; rw [← h]
    congr 1; funext U
    simpa [zero_add] using plaqCubeCellField_shift F_car.wilsonPlaq 0 x U
  have hFc1 : ∀ U, F (reflLinkConfig0 U) - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) F =
      φc (cellRefl0 y₁) U := fun U ↦ by
    dsimp only [F, φc, centred]
    rw [plaqCubeCellField_cellRefl0 F_car.wilsonPlaq hconj hinv y₁ U, hmean_eq y₁]
  have hHc2 : ∀ U, H (reflLinkConfig0 U) - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) H =
      φc (cellRefl0 y₂) U := fun U ↦ by
    dsimp only [H, φc, centred]
    rw [plaqCubeCellField_cellRefl0 F_car.wilsonPlaq hconj hinv y₂ U, hmean_eq y₂]
  have hFc_id : (fun U ↦ F U - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) F) = φc y₁ := by
    funext U; dsimp only [F, φc, centred]; rw [hmean_eq y₁]
  have hHc_id : (fun U ↦ H U - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) H) = φc y₂ := by
    funext U; dsimp only [H, φc, centred]; rw [hmean_eq y₂]
  have hY_eq : (![fun U ↦ F (reflLinkConfig0 U), fun U ↦ H (reflLinkConfig0 U), F, H] :
        Fin 4 → (Link4D (cube4 (2 * n)) → G) → ℝ) =
      fun i ↦ plaqCubeCellField F_car.wilsonPlaq
        (![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂] i) := by
    funext i U
    fin_cases i
    · exact (plaqCubeCellField_cellRefl0 F_car.wilsonPlaq hconj hinv y₁ U).symm
    · exact (plaqCubeCellField_cellRefl0 F_car.wilsonPlaq hconj hinv y₂ U).symm
    · rfl
    · rfl
  have hcum_eq : ymConnCumulant4 G F_car.wilsonPlaq β (cube4 (2 * n))
        ![fun U ↦ F (reflLinkConfig0 U), fun U ↦ H (reflLinkConfig0 U), F, H] =
      connSiteCumulant4 G F_car.wilsonPlaq β (cube4 (2 * n))
        (plaqCubeCellField F_car.wilsonPlaq) ![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂] := by
    rw [hY_eq]
    exact ymConnCumulant4_eq_connSiteCumulant4_of_shift F_car.wilsonPlaq β (cube4 (2 * n))
      (plaqCubeCellField F_car.wilsonPlaq)
      (fun x w U ↦ plaqCubeCellField_shift F_car.wilsonPlaq x w U) _
  have hv1 : ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ (F (reflLinkConfig0 U) -
          ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) F) *
          (F U - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) F)) =
      ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ φc (cellRefl0 y₁) U * φc y₁ U) := by
    congr 1; funext U; rw [hFc1 U, congrFun hFc_id U]
  have hv2 : ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ (H (reflLinkConfig0 U) -
          ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) H) *
          (H U - ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n)) H)) =
      ymExpect4D G F_car.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ φc (cellRefl0 y₂) U * φc y₂ U) := by
    congr 1; funext U; rw [hHc2 U, congrFun hHc_id U]
  refine ⟨hv1 ▸ hrp.1, hv2 ▸ hrp.2.1, ?_⟩
  rw [← hv1, ← hv2, ← hcum_eq]
  exact hrp.2.2.2.2

/-- **`MOAF3c-3` (`su2_connSiteCumulant4_cellRefl0_quadruple_lower_bound`):**
    Direct cell-quadruple Osterwalder–Schrader lower bound for `connSiteCumulant4` of
    `plaqCubeCellField` on `ymExpect4D (SUNGroup 2)` at **every** `β : ℝ` on `cube4 (2 * n)`
    (`0 < n`), evaluated on `![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂]` for any two positive-half
    cells `y₁, y₂` (`0 ≤ k₁, k₂ < n`, `0` open hypotheses). -/
theorem su2_connSiteCumulant4_cellRefl0_quadruple_lower_bound
    {n : ℕ} [NeZero (2 * n)] (hn : 0 < n) (β : ℝ)
    {y₁ y₂ : Site4D (cube4 (2 * n))} {k₁ k₂ : ℤ}
    (hk₁_lo : 0 ≤ k₁) (hk₁_hi : k₁ < (n : ℤ))
    (hk₂_lo : 0 ≤ k₂) (hk₂_hi : k₂ < (n : ℤ))
    (hy₁ : y₁ 0 = ((k₁ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hy₂ : y₂ 0 = ((k₂ : ℤ) : ZMod (cube4 (2 * n) 0))) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let φc := centred F₂.wilsonPlaq β (cube4 (2 * n)) (plaqCubeCellField F₂.wilsonPlaq)
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ φc (cellRefl0 y₁) U * φc y₁ U) ∧
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ φc (cellRefl0 y₂) U * φc y₂ U) ∧
    -2 * ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ φc (cellRefl0 y₁) U * φc y₁ U) *
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ φc (cellRefl0 y₂) U * φc y₂ U) ≤
      connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (plaqCubeCellField F₂.wilsonPlaq) ![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂] :=
  faithful_connSiteCumulant4_cellRefl0_quadruple_lower_bound
    (sunFaithfulGaugeCarrier 2 le_rfl) hn β hk₁_lo hk₁_hi hk₂_lo hk₂_hi hy₁ hy₂

private theorem su2_refl_negHalf_foil_of_plaq
    (s : SUNGroup 2 → ℝ) (hs : Continuous s) :
    let e_pos : Link4D (cube4 4) := (![1, 0, 0, 0], 1)
    let X₀ : (Link4D (cube4 4) → SUNGroup 2) → ℝ :=
      fun U ↦ ((sunFundRep 2).char (U e_pos)).re
    let F_anti : (Link4D (cube4 4) → SUNGroup 2) → ℝ :=
      fun U ↦ X₀ U - X₀ (reflLinkConfig0 U)
    ymExpect4D (SUNGroup 2) s 0 (cube4 4) F_anti = 0 ∧
    ymExpect4D (SUNGroup 2) s 0 (cube4 4)
      (fun U ↦ F_anti (reflLinkConfig0 U) * F_anti U) = -2 := by
  intro e_pos X₀ F_anti
  let e_neg : Link4D (cube4 4) := (![3, 0, 0, 0], 1)
  have he_ne : e_pos ≠ e_neg := fun h ↦
    absurd (congrFun (congrArg Prod.fst h) 0) (by decide)
  have hrefl_eval : ∀ U : Link4D (cube4 4) → SUNGroup 2,
      reflLinkConfig0 U e_pos = U e_neg := by
    intro U
    have he2 : e_pos.2 ≠ 0 := (by decide : (1 : Fin 4) ≠ 0)
    unfold reflLinkConfig0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h he2, reflLinkPerm0_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h he2]
    congr 1
    refine Prod.ext ?_ rfl
    funext μ
    by_cases hμ : μ = 0
    · subst hμ
      change reflSite0 e_pos.1 0 = e_neg.1 0
      rw [reflSite0, Function.update_self]
      dsimp only [e_pos, e_neg]
      simp only [Matrix.cons_val_zero]
      change -(1 : ZMod 4) = (3 : ZMod 4)
      calc -(1 : ZMod 4) = -(1 : ZMod 4) + ((4 : ℕ) : ZMod 4) := by
            rw [ZMod.natCast_self, add_zero]
        _ = (3 : ZMod 4) := by push_cast; ring
    · change reflSite0 e_pos.1 μ = e_neg.1 μ
      rw [reflSite0, Function.update_of_ne hμ]
      rcases μ with ⟨i, hi⟩
      interval_cases i
      · exact absurd rfl hμ
      · rfl
      · rfl
      · rfl
  obtain ⟨hc_pos, hm_pos, hsq_pos⟩ := su2_link_re_char_moments s e_pos
  obtain ⟨hc_neg, hm_neg, hsq_neg⟩ := su2_link_re_char_moments s e_neg
  let X_neg : (Link4D (cube4 4) → SUNGroup 2) → ℝ :=
    fun U ↦ ((sunFundRep 2).char (U e_neg)).re
  have hc_pos_sq : Continuous (fun U : Link4D (cube4 4) → SUNGroup 2 ↦ (X₀ U) ^ 2) := hc_pos.pow 2
  have hc_neg_sq : Continuous (fun U : Link4D (cube4 4) → SUNGroup 2 ↦ (X_neg U) ^ 2) :=
    hc_neg.pow 2
  have hXθ_eq : (fun U ↦ X₀ (reflLinkConfig0 U)) = X_neg := by
    funext U; dsimp only [X₀, X_neg]; rw [hrefl_eval U]
  have hcross : ymExpect4D (SUNGroup 2) s 0 (cube4 4) (fun U ↦ X₀ U * X_neg U) = 0 := by
    rw [ymExpect4D_zero_disjoint_link_mul s (fun e ↦ e = e_pos)
      (A := X₀) (B := X_neg) hc_pos hc_neg
      (fun U V h ↦ by change ((sunFundRep 2).char (U e_pos)).re = _; rw [h e_pos rfl])
      (fun U V h ↦ by change ((sunFundRep 2).char (U e_neg)).re = _; rw [h e_neg he_ne.symm]),
      hm_pos, zero_mul]
  have hF_mean : ymExpect4D (SUNGroup 2) s 0 (cube4 4) F_anti = 0 := by
    have hrew : F_anti =
        fun U ↦ 1 * X₀ U + (-1 : ℝ) * X_neg U + 0 * (1 : ℝ) + 0 * (1 : ℝ) := by
      funext U; dsimp only [F_anti]; rw [congrFun hXθ_eq U]; ring
    rw [hrew, Aperanton.OneStep4D.expect_lin4 hs 0 hc_pos hc_neg
      continuous_const continuous_const, hm_pos, hm_neg]
    ring
  have hF_refl_prod : (fun U ↦ F_anti (reflLinkConfig0 U) * F_anti U) =
      fun U ↦ (-1 : ℝ) * (X₀ U) ^ 2 + (-1 : ℝ) * (X_neg U) ^ 2 +
        2 * (X₀ U * X_neg U) + 0 * (1 : ℝ) := by
    funext U
    have hθθ : F_anti (reflLinkConfig0 U) = X_neg U - X₀ U := by
      dsimp only [F_anti]
      rw [reflLinkConfig0_involutive U, congrFun hXθ_eq U]
    have hU : F_anti U = X₀ U - X_neg U := by
      dsimp only [F_anti]; rw [congrFun hXθ_eq U]
    rw [hθθ, hU]; ring
  have hF_var : ymExpect4D (SUNGroup 2) s 0 (cube4 4)
      (fun U ↦ F_anti (reflLinkConfig0 U) * F_anti U) = -2 := by
    have hc_prod : Continuous (fun U : Link4D (cube4 4) → SUNGroup 2 ↦ X₀ U * X_neg U) :=
      hc_pos.mul hc_neg
    have hc_one : Continuous (fun _ : Link4D (cube4 4) → SUNGroup 2 ↦ (1 : ℝ)) :=
      continuous_const
    rw [hF_refl_prod, Aperanton.OneStep4D.expect_lin4 hs 0
      hc_pos_sq hc_neg_sq hc_prod hc_one,
      hsq_pos, hsq_neg, hcross]
    ring
  exact ⟨hF_mean, hF_var⟩

/-- **`MOAF3d` (`su2_refl_negHalf_foil_and_ising_sharpness`):**
    Two-sided sharpness controls for `MOAF3c`:
    1. **Genuine `ymExpect4D (SUNGroup 2)` negative-half foil:** On `cube4 4` (`n = 2`) at `β = 0`,
       the antisymmetrized observable `F U = X_{e_pos} U - X_{e_pos} (reflLinkConfig0 U)`
       (`e_pos = (![1, 0, 0, 0], 1)`) reads `isNegHalfLink 2` and satisfies `E_0[F] = 0` with
       `E_0[(F ∘ reflLinkConfig0) * F] = -2 < 0`, violating `MOAF3c`'s reflected-variance
       nonnegativity when `hF_supp` is omitted.
    2. **Exact `-2` constant sharpness:** For any centered unit-modulus observable
       (`Y_θ² = Y² = 1`), `E[Y_θ² Y²] - E[Y_θ²] E[Y²] - 2 E[Y_θ Y]² = -2 E[Y_θ Y]²`, hitting the
       `-2` prefactor in `MOAF3c` with exact equality. -/
theorem su2_refl_negHalf_foil_and_ising_sharpness :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let e_pos : Link4D (cube4 4) := (![1, 0, 0, 0], 1)
    let X₀ : (Link4D (cube4 4) → SUNGroup 2) → ℝ :=
      fun U ↦ ((sunFundRep 2).char (U e_pos)).re
    let F_anti : (Link4D (cube4 4) → SUNGroup 2) → ℝ :=
      fun U ↦ X₀ U - X₀ (reflLinkConfig0 U)
    ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 4) F_anti = 0 ∧
    ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 4)
      (fun U ↦ F_anti (reflLinkConfig0 U) * F_anti U) = -2 ∧
    (∀ (e4 e2a e2b c : ℝ), e4 = 1 → e2a = 1 → e2b = 1 →
      e4 - e2a * e2b - c * c - c * c = -2 * c * c) :=
  ⟨(su2_refl_negHalf_foil_of_plaq (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
      (continuous_charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep)).1,
    (su2_refl_negHalf_foil_of_plaq (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
      (continuous_charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep)).2,
    fun e4 e2a e2b c h4 h2a h2b ↦ by rw [h4, h2a, h2b]; ring⟩

end

end Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
