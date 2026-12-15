/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSlopeBound4D
import Aperanton.ColdCubeVarianceRate4D
import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D
import Aperanton.UnboundedColdDichotomy4D
import Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

/-!
# Unconditional Super-Exponential Dyadic `defectSlope` Decay at Cold Sublevel Couplings and
# `$16 L⁴$-Free` Transfer-Matrix Feynman–Hellmann Identities
# (`Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D`)

On every compact connected simple Lie group `G`, at every positive coupling `β > 0` and side
`N₀ > 0`
in the `1/75` sublevel (`swapDefect4D G L₀.carrier.wilsonPlaq β N₀ ≤ 1 / 75`), the positive part of
`m ↦ defectSlope L₀.carrier.wilsonPlaq β (2 ^ m * N₀)` decays super-exponentially to `0` as
`O((2 ^ m * N₀) ^ 4 * (17 / 20) ^ (2 ^ (m - 2)))`, together with the `$16 L⁴$-free`
transfer-matrix Feynman–Hellmann logarithmic-gap beta-function representation of the swap-defect
derivative.

`W = 0`: Landau second-derivative interpolation (`CV1`), dyadic swap-defect contraction (`CR2`),
transfer-matrix ground-state cancellation (`2 log(λ₀^L) - log(λ₀^{2L}) = 0`), and concave
Shannon-entropy Gibbs bound (`log u ≤ u - 1`).

## What this file proves

- `CSFH1` (`actionVariance_nonneg`, `actionVariance_le_card_mul_sq`,
  `defectCurvature_le_two_mul_fortyeight_sq`):
  Unconditional non-negativity `0 ≤ actionVariance G s β N`, upper bound `actionVariance G s β N ≤
  (Fintype.card (Plaquette4D N) * B) ^ 2` whenever `∀ u, |s u| ≤ B` (`0 ≤ B`), and universal
  curvature ceiling `defectCurvature s b L ≤ 2 * (48 * B * L ^ 4) ^ 2` at every real `b` and `L`.
- `CSFH2` (`cold_sublevel_dyadic_defectSlope_superexp_le`,
  `tendsto_cold_sublevel_dyadic_defectSlope_posPart_zero`):
  **Unconditional super-exponential dyadic slope decay:** for every simple Lie group `(G, L₀)`,
  `0 < β`, `0 < N₀`, and `swapDefect4D G L₀.carrier.wilsonPlaq β N₀ ≤ 1 / 75`, for every `m ≥ 1`
  with `(17 / 20) ^ (2 ^ (m - 1)) < β * (48 * L₀.repDim * (2 ^ (m + 1) * N₀) ^ 4)`,
  `defectSlope L₀.carrier.wilsonPlaq β (2 ^ (m + 1) * N₀) ≤
    96 * L₀.repDim * (2 ^ (m + 1) * N₀) ^ 4 * (17 / 20) ^ (2 ^ (m - 1))`,
  and `Tendsto (fun m ↦ max (defectSlope L₀.carrier.wilsonPlaq β (2 ^ m * N₀)) 0) atTop (𝓝 0)`.
- `CSFH3` (`spectralDefect_ground_cancel`, `excited_sum_le_exp_sub_one_of_spectralDefect`,
  `hasDerivAt_spectralDefect_feynman_hellmann`):
  Exact `$16 L⁴$-free` transfer-matrix Feynman–Hellmann derivative identity:
  1. Ground-eigenvalue volume cancellation `2 * log (λ₀ ^ L + ∑ (λ₀ * exp(-m_i)) ^ L) -
     log (λ₀ ^ (2 * L) + ∑ (λ₀ * exp(-m_i)) ^ (2 * L)) = 2 * log (1 + Σ_L) - log (1 + Σ_{2L})`;
  2. Automatic sublevel excited-trace bound `Σ_L ≤ exp A - 1` whenever `0 ≤ x_i ≤ 1` and
     `2 * log (1 + Σ_L) - log (1 + Σ_{2L}) ≤ A`;
  3. Exact `HasDerivAt` formula expressing `d/dβ` of the spectral defect with zero `L ^ 4` bulk
     factor via excited logarithmic gap derivatives `- m'_i / m_i`.
- `CSFH4` (`sum_mul_log_inv_le_shannon`, `spectralDefect_deriv_le_of_gap_beta_ratio`):
  Gibbs / Shannon inequality `∑_{i ∈ I} x_i * log (1 / x_i) ≤ S * log (I.card / S)`
  (`S = ∑ x_i > 0`), showing that a polynomial mode count and bounded logarithmic gap beta-ratio
  `- m'_i / m_i ≤ γ` produce the `O(k + 1)` linear slope growth matching `UR6b` (`CWCS1`).

- `CSFH5` (`Aperanton.WiderColdInterval`: `sqrt_lip_of_curvature`, `slope_zero`,
  `wilson_slope_and_sqrt`, `wider_interval`, `one_lt_of_cold_below_not_cold`, `last_cold_step`):
  the comparison `A (β; N)` of a compact non-abelian gauge carrier of dimension `d` is nonnegative,
  its slope vanishes at the coupling `0` and its second derivative is at most `2 (48 d N ^ 4) ^ 2`,
  so `|A' (x; N)| ≤ 2 (48 d N ^ 4) √(A (x; N))` and `√(A (·; N))` is Lipschitz with the constant
  `48 d N ^ 4` on `[0, ∞)`. A box of the side `N` cold at `b ≥ 0` gives, at every `x ≥ 0` with
  `576 √5 d N ^ 4 |x - b| ≤ 1`, the comparison at most `1 / 45` at the side `N` and a cold box of
  the side `16 N`; below a coupling `x` with no cold box, a box of the side `N` cold at `b` has
  `576 √5 d N ^ 4 (x - b) > 1`; and for a compact connected simple Lie group
  `lastColdOf N + 1 / (576 √5 d N ^ 4) ≤ lastColdOf (16 N)`.
- `CSFH6` (`Aperanton.EveryOrderOnColdSets`: `compact_geometric`, `diameter_bound`, `real_jet`,
  `all_order_decay`, `actionResponse`, `response_eq`, `growing_orders`):
  on a compact set `K` of cold couplings there is `q < 1` with `A (b; L) ≤ q ^ L` at every large
  side `L` and every `b ∈ K`; on a compact set of positive cold couplings there is `v < 1` with
  `|∂ⁿ A (b; L)| ≤ n! (1536 d L ^ 4) ^ n v ^ L` for every order `n`, every large `L` and every
  `b ∈ K`. With `actionResponse C N b n` the `n`-th derivative in the coupling of the logarithm
  of the partition function of the box `N` (the `n`-th cumulant of the action for `n ≥ 1`),
  `∂ⁿ A (b; L) = 2 actionResponse (half box) - actionResponse (full box)`, and there is `a > 0`
  with `|2 κₙ (half box) - κₙ (full box)| ≤ exp (-6 a L)` for every order `n` with
  `n log L ≤ a L`, every large `L` and every `b ∈ K`.

## The hypotheses of the closing theorems

`CSFH2` is stated at a fixed coupling `β > 0` at which the side `N₀` lies in the `1 / 75` sublevel.
`CSFH3` and `CSFH4` are statements about a finite spectrum; the bound of `CSFH4` takes the ratio
bound `- m'_i / m_i ≤ γ` as its hypothesis. `CSFH5` and `CSFH6` take no hypothesis beyond the
carrier, the cold box and the compact set they name.
-/

set_option autoImplicit false

namespace Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.DefectCurvatureSlopeBound4D
open Aperanton.ColdCubeVarianceRate4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

noncomputable section

/-! ## Section 1 (`CSFH1`). Unconditional action variance & `defectCurvature` bounds -/

section CurvatureCeiling

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`CSFH1a` (`actionVariance_nonneg`).**
    For every continuous `s`, real `β`, and box `N`, `0 ≤ actionVariance G s β N`. -/
theorem actionVariance_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    0 ≤ actionVariance (G := G) s β N := by
  set μ : ℝ := ymExpect4D G s β N (plaqSum s)
  have hS_cont : Continuous (plaqSum s : (Link4D N → G) → ℝ) :=
    continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hsq_cont : Continuous (fun U : Link4D N → G ↦ (plaqSum s U - μ) ^ 2) :=
    (hS_cont.sub continuous_const).pow 2
  have hsq_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ (plaqSum s U - μ) ^ 2) := by
    have hm := ymExpect4D_mono G hs β N (F := fun _ ↦ (0 : ℝ))
      (F' := fun U ↦ (plaqSum s U - μ) ^ 2)
      continuous_const hsq_cont (fun _ ↦ sq_nonneg _)
    rwa [ymExpect4D_const G hs β N 0] at hm
  have hexpand : (fun U : Link4D N → G ↦ (plaqSum s U - μ) ^ 2) =
      (fun U ↦ (plaqSum s U ^ 2 + (-2 * μ) * plaqSum s U) + μ ^ 2) := by
    funext U; ring
  have h1 : Continuous (fun U : Link4D N → G ↦ plaqSum s U ^ 2) := hS_cont.pow 2
  have h2 : Continuous (fun U : Link4D N → G ↦ (-2 * μ) * plaqSum s U) :=
    continuous_const.mul hS_cont
  have h12 : Continuous (fun U : Link4D N → G ↦
      plaqSum s U ^ 2 + (-2 * μ) * plaqSum s U) := h1.add h2
  rw [hexpand,
    ymExpect4D_add G hs β N
      (F := fun U ↦ plaqSum s U ^ 2 + (-2 * μ) * plaqSum s U)
      (F' := fun _ ↦ μ ^ 2) h12 continuous_const,
    ymExpect4D_add G hs β N
      (F := fun U ↦ plaqSum s U ^ 2)
      (F' := fun U ↦ (-2 * μ) * plaqSum s U) h1 h2,
    ymExpect4D_const G hs β N (μ ^ 2),
    ymExpect4D_const_mul G s β N (-2 * μ) (plaqSum s)] at hsq_nn
  unfold actionVariance
  dsimp only [μ] at hsq_nn
  linarith

/-- **`CSFH1b` (`actionVariance_le_card_mul_sq`).**
    Whenever `∀ u, |s u| ≤ B` (`0 ≤ B`),
    `actionVariance G s β N ≤ (card (Plaquette4D N) * B) ^ 2`. -/
theorem actionVariance_le_card_mul_sq {s : G → ℝ} (hs : Continuous s)
    {B : ℝ} (hB_nn : 0 ≤ B) (hsB : ∀ u : G, |s u| ≤ B) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    actionVariance (G := G) s β N ≤ ((Fintype.card (Plaquette4D N) : ℝ) * B) ^ 2 := by
  have hS_cont : Continuous (plaqSum s : (Link4D N → G) → ℝ) :=
    continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hpt : ∀ U : Link4D N → G,
      plaqSum s U ^ 2 ≤ ((Fintype.card (Plaquette4D N) : ℝ) * B) ^ 2 := fun U ↦ by
    have habs : |plaqSum s U| ≤ (Fintype.card (Plaquette4D N) : ℝ) * B := by
      unfold plaqSum
      calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D N, B := Finset.sum_le_sum fun p _ ↦ hsB _
        _ = (Fintype.card (Plaquette4D N) : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (by positivity)).symm)
  have hmono := ymExpect4D_mono G hs β N
    (F := fun U ↦ plaqSum s U ^ 2)
    (F' := fun _ ↦ ((Fintype.card (Plaquette4D N) : ℝ) * B) ^ 2)
    (hS_cont.pow 2) continuous_const hpt
  rw [ymExpect4D_const G hs β N (((Fintype.card (Plaquette4D N) : ℝ) * B) ^ 2)] at hmono
  unfold actionVariance
  have hmean_sq : 0 ≤ ymExpect4D G s β N (plaqSum s) ^ 2 := sq_nonneg _
  linarith

/-- **`CSFH1c` (`defectCurvature_le_two_mul_fortyeight_sq`).**
    For every `|s u| ≤ B` (`0 ≤ B`), real `b`, and side `L : ℕ`,
    `defectCurvature s b L ≤ 2 * (48 * B * L ^ 4) ^ 2`. -/
theorem defectCurvature_le_two_mul_fortyeight_sq {s : G → ℝ} (hs : Continuous s)
    {B : ℝ} (hB_nn : 0 ≤ B) (hsB : ∀ u : G, |s u| ≤ B) (b : ℝ) (L : ℕ) :
    defectCurvature (G := G) s b L ≤ 2 * (48 * B * (L : ℝ) ^ 4) ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · unfold defectCurvature actionVarianceHalf actionVarianceFull
    simp
  · have : NeZero L := ⟨hL.ne'⟩
    unfold defectCurvature
    rw [actionVarianceHalf_of_pos s b hL, actionVarianceFull_of_pos s b hL]
    have hfull_nn : 0 ≤ actionVariance (G := G) s b (boxFull4D L) :=
      actionVariance_nonneg G hs b (boxFull4D L)
    have hhalf_le := actionVariance_le_card_mul_sq G hs hB_nn hsB b (boxHalf4D L)
    have hcard_half : Fintype.card (Plaquette4D (boxHalf4D L)) = 48 * L ^ 4 := by
      rw [card_plaquette4D, Fin.prod_univ_four]
      have h0 : boxHalf4D L 0 = L := rfl
      have h1 : boxHalf4D L 1 = 2 * L := rfl
      have h2 : boxHalf4D L 2 = 2 * L := rfl
      have h3 : boxHalf4D L 3 = 2 * L := rfl
      rw [h0, h1, h2, h3]
      ring
    rw [hcard_half] at hhalf_le
    push_cast at hhalf_le
    have heq_sq : (48 * (L : ℝ) ^ 4 * B) ^ 2 = (48 * B * (L : ℝ) ^ 4) ^ 2 := by ring
    rw [heq_sq] at hhalf_le
    linarith

end CurvatureCeiling

/-! ## Section 2 (`CSFH2`). Unconditional super-exponential dyadic `defectSlope` decay -/

section ColdSublevelSuperExp

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma defect_le_exp_sub_one {A : ℝ} : A ≤ Real.exp A - 1 := by
  have := Real.add_one_le_exp A
  linarith

private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

/-- **`CSFH2a` (`cold_sublevel_dyadic_defectSlope_superexp_le`).**
    Unconditional super-exponential bound on `defectSlope` along dyadic doublings of any `(β, N₀)`
    in the `1/75` sublevel (`0 < β`, `0 < N₀`, `swapDefect4D ≤ 1/75`). -/
theorem cold_sublevel_dyadic_defectSlope_superexp_le
    (L₀ : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (_hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hsub : swapDefect4D G L₀.carrier.wilsonPlaq β N₀ ≤ 1 / 75)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hstep_lt : ((17 / 20 : ℝ) ^ (2 ^ (m - 1))) /
        (48 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4) < β) :
    defectSlope L₀.carrier.wilsonPlaq β (2 ^ (m + 1) * N₀) ≤
      96 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4 *
        (17 / 20 : ℝ) ^ (2 ^ (m - 1)) := by
  have hdbl : swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N₀) ≤ 1 / 80 :=
    general_double_of_le_seventy_five G L₀ β N₀ hsub
  have hcr2 := (coldCube_defect_le G L₀.carrier.rep hdbl m).2.2
  have hmul_eq : 2 ^ m * (2 * N₀) = 2 ^ (m + 1) * N₀ := by ring
  rw [hmul_eq] at hcr2
  change Real.exp (swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ (m + 1) * N₀)) - 1 ≤
    (17 / 20 : ℝ) ^ (2 ^ m) at hcr2
  have hA_le : swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ (m + 1) * N₀) ≤
      (17 / 20 : ℝ) ^ (2 ^ m) := defect_le_exp_sub_one.trans hcr2
  set L_m : ℕ := 2 ^ (m + 1) * N₀
  have hLm_pos : 0 < L_m := Nat.mul_pos (pow_pos two_pos _) hN₀
  have hd_pos : (0 : ℝ) < (L₀.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L₀.carrier.two_le_dim)
  set B_m : ℝ := 48 * (L₀.repDim : ℝ) * (L_m : ℝ) ^ 4
  have hBm_pos : 0 < B_m := by
    have : (0 : ℝ) < (L_m : ℝ) := Nat.cast_pos.mpr hLm_pos
    positivity
  set r_m : ℝ := (17 / 20 : ℝ) ^ (2 ^ (m - 1))
  have hrm_pos : 0 < r_m := by positivity
  have hpow_sq : (17 / 20 : ℝ) ^ (2 ^ m) = r_m ^ 2 := by
    dsimp only [r_m]
    rw [← pow_mul]
    congr 1
    have h2 : 2 ^ m = 2 ^ (m - 1 + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hm1).symm
    rw [h2, pow_succ]
  set h_m : ℝ := r_m / B_m
  have hhm_pos : 0 < h_m := div_pos hrm_pos hBm_pos
  have habs_s : ∀ u : G, |L₀.carrier.wilsonPlaq u| ≤ (L₀.repDim : ℝ) :=
    fun u ↦ abs_charPlaq_le_dim G L₀.carrier.rep u
  have hcurv : ∀ b ∈ Icc (β - h_m) β,
      defectCurvature L₀.carrier.wilsonPlaq b L_m ≤ 2 * B_m ^ 2 := fun b _ ↦ by
    dsimp only [B_m]
    exact defectCurvature_le_two_mul_fortyeight_sq G L₀.carrier.continuous_wilsonPlaq
      hd_pos.le habs_s b L_m
  have hcv1 := defectSlope_le_of_curvature_window G L₀ hLm_pos hhm_pos hstep_lt hcurv
  have hA_r2 : swapDefect4D G L₀.carrier.wilsonPlaq β L_m ≤ r_m ^ 2 := by
    rwa [hpow_sq] at hA_le
  have hdiv_le : swapDefect4D G L₀.carrier.wilsonPlaq β L_m / h_m ≤ r_m ^ 2 / h_m :=
    div_le_div_of_nonneg_right hA_r2 hhm_pos.le
  have halg : r_m ^ 2 / h_m + (2 * B_m ^ 2) * h_m / 2 = 2 * B_m * r_m := by
    dsimp only [h_m]
    have hBm_ne : B_m ≠ 0 := hBm_pos.ne'
    have hrm_ne : r_m ≠ 0 := hrm_pos.ne'
    field_simp [hBm_ne, hrm_ne]
    ring
  calc defectSlope L₀.carrier.wilsonPlaq β L_m
      ≤ swapDefect4D G L₀.carrier.wilsonPlaq β L_m / h_m + (2 * B_m ^ 2) * h_m / 2 := hcv1
    _ ≤ r_m ^ 2 / h_m + (2 * B_m ^ 2) * h_m / 2 := by linarith
    _ = 2 * B_m * r_m := halg
    _ = 96 * (L₀.repDim : ℝ) * (L_m : ℝ) ^ 4 * r_m := by dsimp only [B_m]; ring

/-- **`CSFH2b` (`tendsto_cold_sublevel_dyadic_defectSlope_posPart_zero`).**
    Unconditional convergence `max (defectSlope L₀.carrier.wilsonPlaq β (2 ^ m * N₀)) 0 → 0`
    for every `0 < β` and `0 < N₀` in the `1/75` sublevel. -/
theorem tendsto_cold_sublevel_dyadic_defectSlope_posPart_zero
    (L₀ : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hsub : swapDefect4D G L₀.carrier.wilsonPlaq β N₀ ≤ 1 / 75) :
    Tendsto (fun m : ℕ ↦ max (defectSlope L₀.carrier.wilsonPlaq β (2 ^ m * N₀)) 0)
      atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  set γ : ℝ := Real.log (20 / 17 : ℝ) / 2
  have hlog_pos : 0 < Real.log (20 / 17 : ℝ) := Real.log_pos (by norm_num)
  have hγ_pos : 0 < γ := div_pos hlog_pos zero_lt_two
  have hd_pos : (0 : ℝ) < (L₀.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L₀.carrier.two_le_dim)
  set C_pref : ℝ := 96 * (L₀.repDim : ℝ) * (4 * (N₀ : ℝ)) ^ 4 * (256 / γ ^ 4)
  have hmaj_zero : Tendsto (fun m : ℕ ↦ C_pref * Real.exp (-γ * (m : ℝ))) atTop (𝓝 0) := by
    have hpow_exp : (fun m : ℕ ↦ C_pref * Real.exp (-γ * (m : ℝ))) =
        fun m : ℕ ↦ C_pref * (Real.exp (-γ)) ^ m := by
      funext m
      rw [← Real.exp_nat_mul]
      congr 2; ring
    rw [hpow_exp]
    have hlt1 : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul C_pref
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ le_max_right _ 0) ?_ hmaj_zero
  have hr_zero : Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ (m - 1))) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (m - 1)) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 17 / 20) (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun m ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_) hpow0
    exact le_trans (Nat.le_succ _) (succ_le_two_pow (m - 1))
  have hβ_floor : 0 < β * (48 * (L₀.repDim : ℝ)) := by positivity
  have hev := (hr_zero.eventually (gt_mem_nhds hβ_floor)).and (Filter.eventually_ge_atTop 1)
  filter_upwards [hev] with m ⟨hr_lt, hm1⟩
  have hLm_ge1 : (1 : ℝ) ≤ ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4 := by
    have hpos : 1 ≤ 2 ^ (m + 1) * N₀ := Nat.mul_pos (pow_pos two_pos _) hN₀
    exact one_le_pow₀ (by exact_mod_cast hpos)
  have hden_pos : 0 < 48 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4 := by positivity
  have hstep_m : ((17 / 20 : ℝ) ^ (2 ^ (m - 1))) /
      (48 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4) < β := by
    rw [div_lt_iff₀ hden_pos]
    have h1 : β * (48 * (L₀.repDim : ℝ)) ≤
        β * (48 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4) := by
      have : 48 * (L₀.repDim : ℝ) * 1 ≤
          48 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hLm_ge1 (by positivity)
      nlinarith
    linarith
  have hsl := cold_sublevel_dyadic_defectSlope_superexp_le G L₀ hβ hN₀ hsub hm1 hstep_m
  -- Bound `(2 ^ (m + 1) * N₀) ^ 4 * (17 / 20) ^ (2 ^ (m - 1))` by `(4 * N₀) ^ 4 * (256 / γ ^ 4) *
  -- exp (- γ * m)`.
  set x : ℝ := ((2 ^ (m - 1) : ℕ) : ℝ)
  have hx_nn : 0 ≤ x := Nat.cast_nonneg _
  have hm_le_x : (m : ℝ) ≤ x := by
    dsimp only [x]
    have hnat : m ≤ 2 ^ (m - 1) := by
      have h := succ_le_two_pow (m - 1)
      have hs : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      rwa [hs] at h
    exact_mod_cast hnat
  have hLm_eq : ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) = 4 * (N₀ : ℝ) * x := by
    dsimp only [x]
    have hpow2 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      have hs : m + 1 = (m - 1) + 2 := by omega
      rw [hs, pow_add]
      ring
    rw [hpow2]
    push_cast
    ring
  have hr_exp : (17 / 20 : ℝ) ^ (2 ^ (m - 1)) = Real.exp (-γ * x) * Real.exp (-γ * x) := by
    have hpos : (0 : ℝ) < 17 / 20 := by norm_num
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 1
    have hinv : (17 / 20 : ℝ) = (20 / 17 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
    dsimp only [γ, x]
    ring
  have hx4_exp : x ^ 4 * Real.exp (-γ * x) ≤ 256 / γ ^ 4 :=
    pow_four_mul_exp_neg_le hx_nn hγ_pos
  have hexp_m : Real.exp (-γ * x) ≤ Real.exp (-γ * (m : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm_le_x (by linarith))
  have hrhs_bound : 96 * (L₀.repDim : ℝ) * ((2 ^ (m + 1) * N₀ : ℕ) : ℝ) ^ 4 *
      (17 / 20 : ℝ) ^ (2 ^ (m - 1)) ≤ C_pref * Real.exp (-γ * (m : ℝ)) := by
    rw [hLm_eq, hr_exp]
    have halg1 : 96 * (L₀.repDim : ℝ) * (4 * (N₀ : ℝ) * x) ^ 4 *
        (Real.exp (-γ * x) * Real.exp (-γ * x)) =
        96 * (L₀.repDim : ℝ) * (4 * (N₀ : ℝ)) ^ 4 *
          (x ^ 4 * Real.exp (-γ * x)) * Real.exp (-γ * x) := by ring
    rw [halg1]
    have h1 : 96 * (L₀.repDim : ℝ) * (4 * (N₀ : ℝ)) ^ 4 * (x ^ 4 * Real.exp (-γ * x)) ≤
        C_pref := by
      dsimp only [C_pref]
      exact mul_le_mul_of_nonneg_left hx4_exp (by positivity)
    exact mul_le_mul h1 hexp_m (Real.exp_pos _).le (by dsimp only [C_pref]; positivity)
  exact max_le (hsl.trans hrhs_bound) (by dsimp only [C_pref]; positivity)

end ColdSublevelSuperExp

/-! ## Section 3 (`CSFH3`, `CSFH4`). `$16 L⁴$-Free` Feynman–Hellmann & Shannon Bound -/

/-- **`CSFH3a` (`spectralDefect_ground_cancel`).**
    Ground-state eigenvalue `λ₀ ^ L` cancels identically between `2 * log (Tr T^L)` and
    `log (Tr T^{2L})` for every `0 < λ₀` and non-negative excited ratios `0 ≤ x i`. -/
theorem spectralDefect_ground_cancel {ι : Type*} (I : Finset ι)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (L : ℕ) (x : ι → ℝ) (hx_nn : ∀ i ∈ I, 0 ≤ x i) :
    2 * Real.log (lam₀ ^ L * (1 + ∑ i ∈ I, x i)) -
        Real.log (lam₀ ^ (2 * L) * (1 + ∑ i ∈ I, x i ^ 2)) =
      2 * Real.log (1 + ∑ i ∈ I, x i) - Real.log (1 + ∑ i ∈ I, x i ^ 2) := by
  have h1_pos : 0 < 1 + ∑ i ∈ I, x i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hx_nn)
  have h2_pos : 0 < 1 + ∑ i ∈ I, x i ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hpowL : 0 < lam₀ ^ L := pow_pos hlam₀ L
  have hpow2L : 0 < lam₀ ^ (2 * L) := pow_pos hlam₀ (2 * L)
  rw [Real.log_mul hpowL.ne' h1_pos.ne', Real.log_mul hpow2L.ne' h2_pos.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **`CSFH3b` (`excited_sum_le_exp_sub_one_of_spectralDefect`).**
    Whenever `0 ≤ x i ≤ 1` on `I` and `2 * log (1 + ∑ x i) - log (1 + ∑ x i ^ 2) ≤ A`,
    the total excited spectral weight satisfies `∑_{i ∈ I} x i ≤ exp A - 1`. -/
theorem excited_sum_le_exp_sub_one_of_spectralDefect {ι : Type*} (I : Finset ι)
    (x : ι → ℝ) (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i ≤ 1)
    {A : ℝ}
    (hdef : 2 * Real.log (1 + ∑ i ∈ I, x i) - Real.log (1 + ∑ i ∈ I, x i ^ 2) ≤ A) :
    ∑ i ∈ I, x i ≤ Real.exp A - 1 := by
  set S1 : ℝ := ∑ i ∈ I, x i
  set S2 : ℝ := ∑ i ∈ I, x i ^ 2
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg hx0
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS2_le_S1 : S2 ≤ S1 := Finset.sum_le_sum fun i hi ↦ by
    have h0 := hx0 i hi
    have h1 := hx1 i hi
    nlinarith
  have h1S1 : 0 < 1 + S1 := by linarith
  have h1S2 : 0 < 1 + S2 := by linarith
  have hexp_def : (1 + S1) ^ 2 / (1 + S2) ≤ Real.exp A := by
    have hrw : Real.exp (2 * Real.log (1 + S1) - Real.log (1 + S2)) = (1 + S1) ^ 2 / (1 + S2) := by
      rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log h1S1, Real.exp_log h1S2, sq]
    rw [← hrw]
    exact Real.exp_le_exp.mpr hdef
  have hquot : 1 + S1 ≤ (1 + S1) ^ 2 / (1 + S2) := by
    rw [le_div_iff₀ h1S2]
    nlinarith
  linarith

/-- **`CSFH3c` (`hasDerivAt_spectralDefect_feynman_hellmann`).**
    Exact `$16 L⁴$-free` transfer-matrix Feynman–Hellmann identity (`DOSSIER_F` Route F2):
    for excited gaps `m i : ℝ → ℝ` (`0 < m i β`, `HasDerivAt (m i) (m' i) β`) and
    `x_i(b) = exp(- L * m i b)`, the derivative of
    `b ↦ 2 * log (1 + ∑ x_i b) - log (1 + ∑ x_i b ^ 2)` at `β` equals
    `∑_{i ∈ I} 2 * (- m' i / m i β) * (x_i β * (L * m i β)) *
      (1 / (1 + Σ_L) - x_i β / (1 + Σ_{2L}))`. -/
theorem hasDerivAt_spectralDefect_feynman_hellmann {ι : Type*} (I : Finset ι)
    (L : ℕ) (m : ι → ℝ → ℝ) (m' : ι → ℝ) (β : ℝ)
    (hm_pos : ∀ i ∈ I, 0 < m i β)
    (hm_deriv : ∀ i ∈ I, HasDerivAt (m i) (m' i) β) :
    HasDerivAt
      (fun b ↦ 2 * Real.log (1 + ∑ i ∈ I, Real.exp (-(L : ℝ) * m i b)) -
        Real.log (1 + ∑ i ∈ I, (Real.exp (-(L : ℝ) * m i b)) ^ 2))
      (∑ i ∈ I, 2 * (-m' i / m i β) *
        (Real.exp (-(L : ℝ) * m i β) *
          Real.log (1 / Real.exp (-(L : ℝ) * m i β))) *
        (1 / (1 + ∑ j ∈ I, Real.exp (-(L : ℝ) * m j β)) -
          Real.exp (-(L : ℝ) * m i β) /
            (1 + ∑ j ∈ I, (Real.exp (-(L : ℝ) * m j β)) ^ 2))) β := by
  let x : ι → ℝ → ℝ := fun i b ↦ Real.exp (-(L : ℝ) * m i b)
  let S1 : ℝ → ℝ := fun b ↦ ∑ i ∈ I, x i b
  let S2 : ℝ → ℝ := fun b ↦ ∑ i ∈ I, (x i b) ^ 2
  have hx_deriv : ∀ i ∈ I, HasDerivAt (x i) (x i β * (-(L : ℝ) * m' i)) β := fun i hi ↦ by
    have h1 : HasDerivAt (fun b ↦ -(L : ℝ) * m i b) (-(L : ℝ) * m' i) β :=
      (hm_deriv i hi).const_mul (-(L : ℝ))
    exact (Real.hasDerivAt_exp _).comp β h1
  have hx2_deriv : ∀ i ∈ I,
      HasDerivAt (fun b ↦ (x i b) ^ 2) (2 * x i β * (x i β * (-(L : ℝ) * m' i))) β :=
    fun i hi ↦ by
      have hmul := (hx_deriv i hi).mul (hx_deriv i hi)
      refine (hmul.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ ?_)
      change (x i b) ^ 2 = x i b * x i b
      ring
  have hS1_deriv : HasDerivAt (fun b ↦ 1 + S1 b)
      (∑ i ∈ I, x i β * (-(L : ℝ) * m' i)) β := by
    refine (((hasDerivAt_const β (1 : ℝ)).add (HasDerivAt.sum hx_deriv)).congr_deriv
      (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
    simp [S1]
  have hS2_deriv : HasDerivAt (fun b ↦ 1 + S2 b)
      (∑ i ∈ I, 2 * x i β * (x i β * (-(L : ℝ) * m' i))) β := by
    refine (((hasDerivAt_const β (1 : ℝ)).add (HasDerivAt.sum hx2_deriv)).congr_deriv
      (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
    simp [S2]
  have h1S1_pos : 0 < 1 + S1 β :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
  have h1S2_pos : 0 < 1 + S2 β :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hlog1 := ((hS1_deriv.log h1S1_pos.ne').const_mul 2).sub (hS2_deriv.log h1S2_pos.ne')
  refine hlog1.congr_deriv ?_
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmi_ne : m i β ≠ 0 := (hm_pos i hi).ne'
  have hlog_inv : Real.log (1 / Real.exp (-(L : ℝ) * m i β)) = (L : ℝ) * m i β := by
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  rw [hlog_inv]
  have h1S1_ne : 1 + ∑ j ∈ I, Real.exp (-(L : ℝ) * m j β) ≠ 0 := h1S1_pos.ne'
  have h1S2_ne : 1 + ∑ j ∈ I, (Real.exp (-(L : ℝ) * m j β)) ^ 2 ≠ 0 := h1S2_pos.ne'
  dsimp only [x, S1, S2]
  field_simp [hmi_ne, h1S1_ne, h1S2_ne]
  ring

/-- **`CSFH4a` (`sum_mul_log_inv_le_shannon`).**
    Gibbs / Shannon entropy bound: for `0 ≤ x i` on `I` with `S = ∑_{i ∈ I} x i > 0`,
    `∑_{i ∈ I} x i * log (1 / x i) ≤ S * log (I.card / S)`. -/
theorem sum_mul_log_inv_le_shannon {ι : Type*} (I : Finset ι)
    (x : ι → ℝ) (hx_nn : ∀ i ∈ I, 0 ≤ x i)
    (hS_pos : 0 < ∑ i ∈ I, x i) :
    (∑ i ∈ I, x i * Real.log (1 / x i)) ≤
      (∑ i ∈ I, x i) * Real.log ((I.card : ℝ) / ∑ i ∈ I, x i) := by
  set S : ℝ := ∑ i ∈ I, x i
  have hI_nonempty : I.Nonempty := by
    by_contra hemp
    have hemp' : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hS0 : S = 0 := by simp [S, hemp']
    linarith
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_nonempty.card_pos
  -- Pointwise for each `i ∈ I`: `x i * log (1 / x i) - x i * log (I.card / S) ≤ S / I.card - x i`
  have hterm : ∀ i ∈ I,
      x i * Real.log (1 / x i) - x i * Real.log ((I.card : ℝ) / S) ≤
        S / (I.card : ℝ) - x i := fun i hi ↦ by
    rcases eq_or_lt_of_le (hx_nn i hi) with hx0 | hx_pos
    · rw [← hx0]
      simp only [zero_mul, sub_zero]
      exact div_nonneg hS_pos.le hcard_pos.le
    · have hq_pos : 0 < (S / (I.card : ℝ)) / x i :=
        div_pos (div_pos hS_pos hcard_pos) hx_pos
      have hlog := Real.log_le_sub_one_of_pos hq_pos
      have hlog_eq : Real.log ((S / (I.card : ℝ)) / x i) =
          Real.log (1 / x i) - Real.log ((I.card : ℝ) / S) := by
        rw [Real.log_div (div_pos hS_pos hcard_pos).ne' hx_pos.ne',
          one_div, Real.log_inv,
          Real.log_div hS_pos.ne' hcard_pos.ne',
          Real.log_div hcard_pos.ne' hS_pos.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      have hcancel : x i * ((S / (I.card : ℝ)) / x i - 1) = S / (I.card : ℝ) - x i := by
        field_simp [hx_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'] at hsum
  dsimp only [S] at hsum ⊢
  linarith

/-- **`CSFH4b` (`spectralDefect_deriv_le_of_gap_beta_ratio`).**
    Under `2 * log (1 + Σ_L) - log (1 + Σ_{2L}) ≤ A` (`0 ≤ A ≤ 1 / 4`, which includes `1 / 75`)
    and logarithmic gap beta-ratio `- m' i / m i β ≤ γ` (`0 ≤ γ`), the Feynman–Hellmann derivative
    of `CSFH3c` is at most `2 * γ * ((exp A - 1) * max (log I.card) 0 + 1)`. -/
theorem spectralDefect_deriv_le_of_gap_beta_ratio {ι : Type*} (I : Finset ι)
    (L : ℕ) (m : ι → ℝ → ℝ) (m' : ι → ℝ) (β : ℝ)
    (hm_pos : ∀ i ∈ I, 0 < m i β)
    {A γ : ℝ} (hA_le : A ≤ 1 / 4) (hγ_nn : 0 ≤ γ)
    (hdef : 2 * Real.log (1 + ∑ i ∈ I, Real.exp (-(L : ℝ) * m i β)) -
        Real.log (1 + ∑ i ∈ I, Real.exp (-(L : ℝ) * m i β) ^ 2) ≤ A)
    (hgap_beta : ∀ i ∈ I, -m' i / m i β ≤ γ) :
    (∑ i ∈ I, 2 * (-m' i / m i β) *
      (Real.exp (-(L : ℝ) * m i β) * Real.log (1 / Real.exp (-(L : ℝ) * m i β))) *
      (1 / (1 + ∑ j ∈ I, Real.exp (-(L : ℝ) * m j β)) -
        Real.exp (-(L : ℝ) * m i β) / (1 + ∑ j ∈ I, Real.exp (-(L : ℝ) * m j β) ^ 2))) ≤
      2 * γ * ((Real.exp A - 1) * max (Real.log (I.card : ℝ)) 0 + 1) := by
  set x : ι → ℝ := fun i ↦ Real.exp (-(L : ℝ) * m i β)
  set S1 : ℝ := ∑ i ∈ I, x i
  set S2 : ℝ := ∑ i ∈ I, (x i) ^ 2
  have hx0 : ∀ i ∈ I, 0 ≤ x i := fun i _ ↦ (Real.exp_pos _).le
  have hx1 : ∀ i ∈ I, x i ≤ 1 := fun i hi ↦
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg L)) (hm_pos i hi).le)
  have hS1_le : S1 ≤ Real.exp A - 1 :=
    excited_sum_le_exp_sub_one_of_spectralDefect I x hx0 hx1 hdef
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg hx0
  have hexpA_nn : 0 ≤ Real.exp A - 1 := hS1_nn.trans hS1_le
  have hexp_quarter : Real.exp A ≤ 4 / 3 := by
    have h1 := Real.add_one_le_exp (-A)
    have hprod : Real.exp A * Real.exp (-A) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hge : 3 / 4 ≤ Real.exp (-A) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge (Real.exp_pos A).le
    rw [hprod] at hmul
    linarith
  have hS1_half : S1 ≤ 1 / 3 := by linarith
  by_cases hI : I.Nonempty
  · have hS1_pos : 0 < S1 := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hI
    have h1S1 : 0 < 1 + S1 := by linarith
    have h1S2 : 0 < 1 + S2 := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hweight : ∀ i ∈ I,
        0 ≤ 1 / (1 + S1) - x i / (1 + S2) ∧
          1 / (1 + S1) - x i / (1 + S2) ≤ 1 := fun i hi ↦ by
      have hxi_le_S1 : x i ≤ S1 := Finset.single_le_sum hx0 hi
      have hxi_third : x i ≤ 1 / 3 := hxi_le_S1.trans hS1_half
      have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine ⟨?_, ?_⟩
      · rw [sub_nonneg, div_le_div_iff₀ h1S2 h1S1]
        nlinarith
      · have h1 : 1 / (1 + S1) ≤ 1 := (div_le_one h1S1).mpr (by linarith)
        have h2 : 0 ≤ x i / (1 + S2) := div_nonneg (hx0 i hi) h1S2.le
        linarith
    have hterm_le : ∀ i ∈ I,
        2 * (-m' i / m i β) * (x i * Real.log (1 / x i)) *
          (1 / (1 + S1) - x i / (1 + S2)) ≤
          2 * γ * (x i * Real.log (1 / x i)) := fun i hi ↦ by
      have hw := hweight i hi
      have hlog_nn : 0 ≤ Real.log (1 / x i) := by
        dsimp only [x]
        rw [one_div, Real.log_inv, Real.log_exp, neg_mul, neg_neg]
        exact mul_nonneg (Nat.cast_nonneg L) (hm_pos i hi).le
      have hxlog_nn : 0 ≤ x i * Real.log (1 / x i) := mul_nonneg (hx0 i hi) hlog_nn
      by_cases hmi_nn : 0 ≤ -m' i / m i β
      · calc 2 * (-m' i / m i β) * (x i * Real.log (1 / x i)) *
              (1 / (1 + S1) - x i / (1 + S2))
            ≤ 2 * (-m' i / m i β) * (x i * Real.log (1 / x i)) * 1 :=
              mul_le_mul_of_nonneg_left hw.2 (by positivity)
          _ = 2 * (-m' i / m i β) * (x i * Real.log (1 / x i)) := mul_one _
          _ ≤ 2 * γ * (x i * Real.log (1 / x i)) :=
              mul_le_mul_of_nonneg_right (by linarith [hgap_beta i hi]) hxlog_nn
      · push Not at hmi_nn
        have hnonpos : 2 * (-m' i / m i β) * (x i * Real.log (1 / x i)) *
            (1 / (1 + S1) - x i / (1 + S2)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) hxlog_nn) hw.1
        exact hnonpos.trans (by positivity)
    have hsum1 : (∑ i ∈ I, 2 * (-m' i / m i β) * (x i * Real.log (1 / x i)) *
        (1 / (1 + S1) - x i / (1 + S2))) ≤
        2 * γ * ∑ i ∈ I, x i * Real.log (1 / x i) := by
      calc _ ≤ ∑ i ∈ I, 2 * γ * (x i * Real.log (1 / x i)) := Finset.sum_le_sum hterm_le
        _ = 2 * γ * ∑ i ∈ I, x i * Real.log (1 / x i) := (Finset.mul_sum _ _ _).symm
    have hshan := sum_mul_log_inv_le_shannon I x hx0 hS1_pos
    have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hlog_split : S1 * Real.log ((I.card : ℝ) / S1) ≤
        (Real.exp A - 1) * max (Real.log (I.card : ℝ)) 0 + 1 := by
      rw [Real.log_div hcard_pos.ne' hS1_pos.ne', mul_sub]
      have h1 : S1 * Real.log (I.card : ℝ) ≤ (Real.exp A - 1) * max (Real.log (I.card : ℝ)) 0 := by
        calc S1 * Real.log (I.card : ℝ)
            ≤ S1 * max (Real.log (I.card : ℝ)) 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hS1_nn
          _ ≤ (Real.exp A - 1) * max (Real.log (I.card : ℝ)) 0 :=
              mul_le_mul_of_nonneg_right hS1_le (le_max_right _ _)
      have h2 : -(S1 * Real.log S1) ≤ 1 := by
        have hinv_pos : 0 < 1 / S1 := one_div_pos.mpr hS1_pos
        have hl := Real.log_le_sub_one_of_pos hinv_pos
        rw [one_div, Real.log_inv] at hl
        have hm := mul_le_mul_of_nonneg_left hl hS1_pos.le
        have hc : S1 * (S1⁻¹ - 1) = 1 - S1 := by field_simp [hS1_pos.ne']
        linarith
      linarith
    calc _ ≤ 2 * γ * ∑ i ∈ I, x i * Real.log (1 / x i) := hsum1
      _ ≤ 2 * γ * (S1 * Real.log ((I.card : ℝ) / S1)) :=
          mul_le_mul_of_nonneg_left hshan (by positivity)
      _ ≤ 2 * γ * ((Real.exp A - 1) * max (Real.log (I.card : ℝ)) 0 + 1) :=
          mul_le_mul_of_nonneg_left hlog_split (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.sum_empty]
    positivity

end

end Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D


/-! ## CSFH5. The square root of the comparison and the wider cold interval -/

namespace Aperanton.WiderColdInterval

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

noncomputable section

private theorem parabola {A p q : ℝ → ℝ} {K : ℝ} (hc : Continuous A)
    (ha : ∀ t > 0, HasDerivAt A (p t) t) (hp : ∀ t, HasDerivAt p (q t) t)
    (hq : ∀ t, q t ≤ 2 * K ^ 2) :
    Antitone (fun t ↦ p t - 2 * K ^ 2 * t) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → A y ≤ A x + p x * (y - x) + K ^ 2 * (y - x) ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun z ↦ p z - 2*K^2*z) (q t - 2*K^2) t := by
    exact ((hp t).sub ((hasDerivAt_id' t).const_mul (2*K^2))).congr_deriv (by ring)
  have hm : Antitone (fun t ↦ p t - 2*K^2*t) := by
    apply antitone_of_deriv_nonpos (fun t ↦ (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact sub_nonpos.mpr (hq t)
  refine ⟨hm, ?_⟩
  intro x y hx hy
  let f := fun z ↦ A z - p x*(z-x) - K^2*(z-x)^2
  let g := fun z ↦ p z - p x - 2*K^2*(z-x)
  have hfc : Continuous f := by unfold f; fun_prop
  have hf (z : ℝ) (hz : 0 < z) : HasDerivAt f (g z) z := by
    have e := (hasDerivAt_id' z).sub_const x
    exact (((ha z hz).sub (e.const_mul (p x))).sub
      ((e.pow 2).const_mul (K^2))).congr_deriv (by unfold g; norm_num; ring)
  have le : f y ≤ f x := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g h hfc.continuousOn
        (fun z hz ↦ hf z (hx.trans_lt hz.1))
      have hg : g z ≤ 0 := by
        have hh : p z - 2*K^2*z ≤ p x - 2*K^2*x := hm hz.1.le
        unfold g
        linarith only [hh]
      rw [eq_div_iff (sub_pos.mpr h).ne'] at he
      exact sub_nonpos.mp (he ▸ mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr h.le))
    · rw [h]
    · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g h hfc.continuousOn
        (fun z hz ↦ hf z (hy.trans_lt hz.1))
      have hg : 0 ≤ g z := by
        have hh : p x - 2*K^2*x ≤ p z - 2*K^2*z := hm hz.2.le
        unfold g
        linarith only [hh]
      rw [eq_div_iff (sub_pos.mpr h).ne'] at he
      exact sub_nonneg.mp (he ▸ mul_nonneg hg (sub_nonneg.mpr h.le))
  dsimp [f] at le
  nlinarith only [le]

/-- A nonnegative function on `[0, ∞)` whose slope vanishes at `0` and whose second derivative is
    at most `2 K ^ 2`: its slope is at most `2 K` times its square root, and its square root is
    Lipschitz with the constant `K`. -/
theorem sqrt_lip_of_curvature {A p q : ℝ → ℝ} {K : ℝ} (hK : 0 < K) (hc : Continuous A)
    (ha : ∀ t > 0, HasDerivAt A (p t) t) (hp : ∀ t, HasDerivAt p (q t) t)
    (hq : ∀ t, q t ≤ 2 * K ^ 2) (h0 : p 0 = 0) (hn : ∀ t, 0 ≤ A t) :
    (∀ x : ℝ, 0 ≤ x → |p x| ≤ 2 * K * Real.sqrt (A x)) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |Real.sqrt (A y) - Real.sqrt (A x)| ≤ K * |y - x| := by
  obtain ⟨hm, ht⟩ := parabola hc ha hp hq
  have slope (x : ℝ) (hx : 0 ≤ x) : |p x| ≤ 2*K*Real.sqrt (A x) := by
    have hmono : p x - 2*K^2*x ≤ p 0 - 2*K^2*0 := hm hx
    have hr : 0 ≤ x - p x / (2*K^2) := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity : 0 < 2*K^2)]
      linarith
    have hs := (hn _).trans (ht _ _ hx hr)
    rw [sub_right_comm x _ x, sub_self, zero_sub] at hs
    field_simp at hs
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (hn _)]
    nlinarith only [hs]
  have one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Real.sqrt (A y) - Real.sqrt (A x) ≤ K*|y-x| := by
    have he : p x * (y-x) ≤ 2*K*Real.sqrt (A x)*|y-x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (slope x hx) (abs_nonneg _)
    rw [sub_le_iff_le_add]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, sq_abs, Real.sq_sqrt (hn _)]
    linarith only [he, ht x y hx hy]
  refine ⟨slope, fun x y hx hy ↦ abs_sub_le_iff.mpr ⟨one x y hx hy, ?_⟩⟩
  rw [abs_sub_comm y x]
  exact one y x hy hx

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- The slope of the comparison vanishes at the coupling `0`: there the mean action of each box
    is `0`. -/
theorem slope_zero (C : CompactNonAbelianGaugeCarrier G d) {N : ℕ} (hN : 0 < N) :
    defectSlope C.wilsonPlaq 0 N = 0 := by
  let _ : NeZero N := ⟨hN.ne'⟩
  unfold defectSlope
  rw [meanActionHalf_of_pos _ _ hN, meanActionFull_of_pos _ _ hN,
    ymExpect4D_zero_coupling, ymExpect4D_zero_coupling]
  have h (M : Fin 4 → ℕ) [∀ i, NeZero (M i)]
      (hM : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, 1 < M pq.1.2) :
      ∫ U : Link4D M → G, plaqSum C.wilsonPlaq U ∂(linkHaar4D G M) = 0 :=
    integral_action_eq_zero_of_mean_zero C.continuous_wilsonPlaq M
      (fun p ↦ carrier_plaquette_mean_zero C p (hM p.2))
  rw [h _ (boxHalf4D_snd_gt_one hN), h _ (boxFull4D_snd_gt_one hN)]
  ring

/-- The slope of the comparison of the side `N` is at most `2 (48 d N ^ 4)` times its square
    root, and the square root of the comparison is Lipschitz in the coupling with the constant
    `48 d N ^ 4`. -/
theorem wilson_slope_and_sqrt (C : CompactNonAbelianGaugeCarrier G d) {N : ℕ} (hN : 0 < N) :
    (∀ x : ℝ, 0 ≤ x → |defectSlope C.wilsonPlaq x N| ≤
      2 * (48 * (d : ℝ) * (N : ℝ) ^ 4) * Real.sqrt (swapDefect4D G C.wilsonPlaq x N)) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |Real.sqrt (swapDefect4D G C.wilsonPlaq y N) -
       Real.sqrt (swapDefect4D G C.wilsonPlaq x N)| ≤ 48 * (d : ℝ) * (N : ℝ) ^ 4 * |y - x| := by
  have hd : 0 < d := by have := C.two_le_dim; omega
  exact sqrt_lip_of_curvature (by positivity) (carrier_defect_continuous C N)
    (fun _ ht ↦ hasDerivAt_swapDefect4D C.continuous_wilsonPlaq ht hN)
    (fun t ↦ hasDerivAt_defectSlope C.continuous_wilsonPlaq t N)
    (fun t ↦ defectCurvature_le_two_mul_fortyeight_sq G C.continuous_wilsonPlaq
      (Nat.cast_nonneg d) (abs_charPlaq_le_dim G C.rep) t N)
    (slope_zero C hN) (fun t ↦ C.interfaceICrit_swapDefect4D.hA_nonneg t N)

/-- A box of the side `N` cold at `b` gives, at every coupling `x ≥ 0` with
    `576 √5 d N ^ 4 |x - b| ≤ 1`, the comparison at most `1 / 45` at the side `N` and a cold box
    of the side `16 N`. -/
theorem wider_interval (C : CompactNonAbelianGaugeCarrier G d) {N : ℕ} (hN : 0 < N)
    {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hc : swapDefect4D G C.wilsonPlaq b N ≤ 1 / 80)
    (hs : 576 * Real.sqrt 5 * d * (N : ℝ) ^ 4 * |x - b| ≤ 1) :
    swapDefect4D G C.wilsonPlaq x N ≤ 1 / 45 ∧
    swapDefect4D G C.wilsonPlaq x (16 * N) ≤ 1 / 80 := by
  have hn := C.interfaceICrit_swapDefect4D.hA_nonneg
  have hb' : Real.sqrt (swapDefect4D G C.wilsonPlaq b N) * Real.sqrt 5 ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (hn _ _), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    linarith
  have h := mul_le_mul_of_nonneg_right
    (le_trans (le_abs_self _) ((wilson_slope_and_sqrt C hN).2 b x hb hx)) (Real.sqrt_nonneg 5)
  have hh : Real.sqrt (swapDefect4D G C.wilsonPlaq x N) * Real.sqrt 5 ≤ 1/3 := by
    linarith only [h, hb', hs]
  have sq := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow, Real.sq_sqrt (hn _ _), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at sq
  have h45 : swapDefect4D G C.wilsonPlaq x N ≤ 1/45 := by linarith only [sq]
  exact ⟨h45, swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G C.rep x N h45⟩

/-- A box of the side `N` cold at `b`, below a coupling `x` at which no box is cold:
    `576 √5 d N ^ 4 (x - b) > 1`. -/
theorem one_lt_of_cold_below_not_cold (C : CompactNonAbelianGaugeCarrier G d) {N : ℕ}
    (hN : 0 < N) {b x : ℝ} (hb : 0 ≤ b) (hbx : b ≤ x)
    (hc : swapDefect4D G C.wilsonPlaq b N ≤ 1 / 80) (hx : x ∉ coldSet C) :
    1 < 576 * Real.sqrt 5 * d * (N : ℝ) ^ 4 * (x - b) := by
  by_contra hn
  rw [not_lt] at hn
  have h := (wider_interval C hN hb (hb.trans hbx) hc
    (by rwa [abs_of_nonneg (sub_nonneg.mpr hbx)])).2
  exact hx ⟨16 * N, Nat.mul_pos (by norm_num) hN, h⟩

/-- The last cold coupling of the side `16 N` exceeds the last cold coupling of the side `N` by
    at least `1 / (576 √5 d N ^ 4)`. -/
theorem last_cold_step (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    lastColdOf G L N + 1 / (576 * Real.sqrt 5 * L.repDim * (N : ℝ) ^ 4) ≤
      lastColdOf G L (16 * N) := by
  have hb := lastColdOf_pos G L hN
  have hd : 0 < L.repDim := lt_of_lt_of_le (by decide) L.carrier.two_le_dim
  apply le_lastColdOf G L (by omega)
  refine (wider_interval L.carrier hN hb.le (by positivity) (lastColdOf_mem G L hN) ?_).2
  rw [add_sub_cancel_left, abs_of_pos (by positivity), mul_one_div, div_self (by positivity)]

end
end Aperanton.WiderColdInterval

/-! ## CSFH6. The derivatives of every order on compact sets of cold couplings -/

namespace Aperanton.EveryOrderOnColdSets

open Filter Set Topology MeasureTheory Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.OneColdBoxClusteringRate4D Aperanton.UnboundedColdDichotomy
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D
open Aperanton.ComplexCouplingStripTwoConstants4D

noncomputable section

/-- A holomorphic function on the closed unit disc, at most `M` there and at most `exp (-t)` on
    the real diameter, is at most `M exp (-t / 2)` on the disc of radius `1 / 8`. -/
theorem diameter_bound {f : ℂ → ℂ} {M t : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im = 0 → ‖f z‖ ≤ Real.exp (-t))
    (w : ℂ) (hw : ‖w‖ ≤ 1 / 8) : ‖f w‖ ≤ M * Real.exp (-t / 2) := by
  obtain ⟨s,hs,hw'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s*w.im := by
    rcases le_total 0 w.im with h | h
    · exact ⟨1,.inl rfl,by simpa⟩
    · exact ⟨-1,.inr rfl,by simpa⟩
  let p := fun z : ℂ ↦ s*z.im
  let U := closedBall (0:ℂ) 1 ∩ (p ⁻¹' Ici 0)
  let g := fun z : ℂ ↦ -(z^2) + 2*(s:ℂ)*Complex.I*z
  let F := fun z : ℂ ↦ f z * Complex.exp ((t:ℂ)*g z)
  have hp : Continuous p := continuous_const.mul Complex.continuous_im
  have hU : IsClosed U := isClosed_closedBall.inter (isClosed_Ici.preimage hp)
  have hG (z : ℂ) : (g z).re = -z.re^2 + z.im^2 - 2*s*z.im := by
    simp [g,pow_two]
    ring
  have hF (z : ℂ) : ‖F z‖ = ‖f z‖ * Real.exp (t * (g z).re) := by
    simp [F,Complex.norm_exp]
  have hdiff : DifferentiableOn ℂ F U := by
    apply (hf.mono (show U ⊆ closedBall (0:ℂ) 1 from inter_subset_left)).mul
    unfold g
    fun_prop
  have hbd (z : ℂ) (hz : z ∈ frontier U) : ‖F z‖ ≤ M * Real.exp (-t) := by
    have hu : z ∈ U := hU.frontier_subset hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hu.1
    rw [hF]
    rcases frontier_inter_subset _ _ hz with ha | ha
    · have he := ha.1
      rw [frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right] at he
      have hlin : 0 ≤ s*z.im := hu.2
      have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz1)
      have hl : z.im^2 ≤ s*z.im := by
        rcases hs with rfl | rfl <;> nlinarith [hi.1,hi.2]
      have hg : (g z).re ≤ -1 := by
        rw [hG]
        have hn := Complex.sq_norm_sub_sq_re z
        rw [he] at hn
        linarith
      exact mul_le_mul (hb z hz1)
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by linarith)
    · have he := hp.frontier_preimage_subset (Ici 0) ha.2
      rw [frontier_Ici] at he
      have hi : z.im = 0 := (mul_eq_zero.mp (show s*z.im = 0 from he)).resolve_left
        (by rcases hs with rfl | rfl <;> norm_num)
      have hg : (g z).re ≤ 0 := by rw [hG,hi]; nlinarith [sq_nonneg z.re]
      have hu' : Real.exp (t*(g z).re) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ht hg)
      rw [mul_comm M]
      exact mul_le_mul (hd z hz1 hi) (hu'.trans hM) (Real.exp_pos _).le (Real.exp_pos _).le
  have hwU : w ∈ U := ⟨mem_closedBall_zero_iff.mpr (by linarith),hw'⟩
  have hc : DiffContOnCl ℂ F U :=
    ⟨hdiff,by rw [hU.closure_eq]; exact hdiff.continuousOn⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset inter_subset_left) hc hbd (subset_closure hwU)
  rw [hF] at h
  have hlow : -1/2 ≤ (g w).re := by
    have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    have hi := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
    rw [hG]
    rcases hs with rfl | rfl <;> nlinarith [hr.1,hr.2,hi.1,hi.2,sq_nonneg w.im]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*(g w).re))
  rw [mul_assoc M, ← Real.exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith))

/-- The derivatives of a real function that is the real part of a holomorphic function on the
    real axis are the real parts of the complex derivatives. -/
theorem real_jet {f : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hd : DifferentiableOn ℂ F U) (n : ℕ) {b : ℝ} (hb : (b : ℂ) ∈ U)
    (he : ∀ᶠ x : ℝ in 𝓝 b, f x = (F x).re) :
    iteratedDeriv n f b = (iteratedDeriv n F b).re := by
  induction n generalizing b with
  | zero => simpa using he.self_of_nhds
  | succ n ih =>
    have hdn : DifferentiableOn ℂ (iteratedDeriv n F) U := by
      clear ih
      induction n with
      | zero => simpa using hd
      | succ n h => rw [iteratedDeriv_succ]; exact (h.analyticOnNhd ho).deriv.differentiableOn
    have hloc : iteratedDeriv n f =ᶠ[𝓝 b] fun x : ℝ ↦ (iteratedDeriv n F x).re := by
      filter_upwards [(ho.preimage Complex.continuous_ofReal).mem_nhds hb,
        eventually_eventually_nhds.mpr he] with x hx h
      exact ih hx h
    rw [iteratedDeriv_succ,iteratedDeriv_succ,hloc.deriv_eq]
    exact (hdn.differentiableAt (ho.mem_nhds hb)).hasDerivAt.real_of_complex.deriv

private theorem scaled_cauchy {F : ℂ → ℂ} {f : ℝ → ℝ} {b r M t : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (ht : 0 ≤ t)
    (hf : DifferentiableOn ℂ F (ball (b : ℂ) (2 * r)))
    (hb : ∀ z ∈ closedBall (b : ℂ) r, ‖F z‖ ≤ M)
    (hd : ∀ x ∈ closedBall b r, F (x : ℂ) = (f x : ℂ) ∧ |f x| ≤ Real.exp (-t))
    (n : ℕ) : |iteratedDeriv n f b| ≤
      (n.factorial : ℝ) * (M * Real.exp (-t / 2)) / (r / 8) ^ n := by
  let φ := fun z : ℂ ↦ (b:ℂ) + (r:ℂ)*z
  have hφ (z : ℂ) (hz : ‖z‖ ≤ 1) : φ z ∈ closedBall (b:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm]
    simp only [φ,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have hφd : DifferentiableOn ℂ (F ∘ φ) (closedBall 0 1) :=
    hf.comp (by unfold φ; fun_prop) fun z hz ↦
      closedBall_subset_ball (by linarith : r < 2*r) (hφ z (mem_closedBall_zero_iff.mp hz))
  have hreal (z : ℂ) (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
      ‖(F ∘ φ) z‖ ≤ Real.exp (-t) := by
    have hx : b+r*z.re ∈ closedBall b r := by
      rw [mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le ((Complex.abs_re_le_norm z).trans hz)
    have he : φ z = ((b+r*z.re : ℝ):ℂ) := by
      have hz' : (z.re:ℂ) = z := Complex.ext (by simp) (by simp [hi])
      simp [φ,hz']
    rw [Function.comp_apply,he,(hd _ hx).1,Complex.norm_real,Real.norm_eq_abs]
    exact (hd _ hx).2
  have hs (w : ℂ) (hw : w ∈ sphere (b:ℂ) (r/8)) : ‖F w‖ ≤ M * Real.exp (-t/2) := by
    have hw' : ‖(w-(b:ℂ))/(r:ℂ)‖ ≤ 1/8 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm,
        mem_sphere.mp hw]
      exact (div_le_iff₀ hr).mpr (by linarith)
    have h := diameter_bound hM ht hφd (fun z hz ↦ hb _ (hφ z hz)) hreal _ hw'
    have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simpa only [Function.comp_apply,φ,mul_div_cancel₀ _ hrc,add_sub_cancel] using h
  have hcont : DiffContOnCl ℂ F (ball (b:ℂ) (r/8)) := by
    refine ⟨hf.mono (ball_subset_ball (by linarith)),hf.continuousOn.mono ?_⟩
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hloc : ∀ᶠ x : ℝ in 𝓝 b, f x = (F x).re := by
    filter_upwards [closedBall_mem_nhds b hr] with x hx
    rw [(hd _ hx).1,Complex.ofReal_re]
  rw [real_jet isOpen_ball hf n (mem_ball_self (by positivity)) hloc]
  exact (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) hcont hs)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- On a compact set of cold couplings the comparison is at most `q ^ L`, with one `q < 1`, at every
    large side `L`. -/
theorem compact_geometric (C : CompactNonAbelianGaugeCarrier G d)
    {K : Set ℝ} (hk : IsCompact K) (h : K ⊆ coldSet C) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ L : ℕ in atTop, ∀ b ∈ K,
      swapDefect4D G C.wilsonPlaq b L ≤ q ^ L := by
  obtain ⟨N,hN,hc⟩ := uniform_side_of_isCompact C hk h
  let q := (1/2 : ℝ) ^ (1/(64*(N:ℝ)))
  refine ⟨q, by unfold q; positivity, Real.rpow_lt_one (by norm_num) (by norm_num)
    (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (32*N)] with L hL
  intro b hb
  have h₁ := forty_mul_swapDefect4D_le_half_rpow C b hN
    ((hc b hb N le_rfl).trans (by norm_num)) hL
  have e : q^L = (1/2 : ℝ) ^ ((L:ℝ)/(64*(N:ℝ))) := by
    unfold q
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    ring
  rw [e]
  linarith [C.interfaceICrit_swapDefect4D.hA_nonneg b L]

/-- On a compact set of positive cold couplings every derivative of the comparison in the coupling
    decays: `|∂ⁿ A (b; L)| ≤ n! (1536 d L ^ 4) ^ n v ^ L` with one `v < 1`, at every large side. -/
theorem all_order_decay (C : CompactNonAbelianGaugeCarrier G d)
    {K : Set ℝ} (hk : IsCompact K) (h : K ⊆ coldSet C ∩ Ioi 0) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ ∀ᶠ L : ℕ in atTop, ∀ b ∈ K, ∀ n : ℕ,
      |iteratedDeriv n (fun x ↦ swapDefect4D G C.wilsonPlaq x L) b| ≤
        (n.factorial : ℝ) * (1536 * (d : ℝ) * (L : ℝ) ^ 4) ^ n * v ^ L := by
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open
    ((carrier_isOpen_coldSet C).inter isOpen_Ioi) h
  obtain ⟨q,hq,hq1,hg⟩ := compact_geometric C (hk.cthickening (r := δ))
    (hsub.trans inter_subset_left)
  obtain ⟨B,hB⟩ := hk.bddAbove
  let c := 384*(d:ℝ)*(|B|+2)
  let v := Real.exp (Real.log q / 4)
  have hlog := Real.log_neg hq hq1
  have hv : 0 < v := Real.exp_pos _
  have hv1 : v < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlim : Tendsto (fun L : ℕ ↦ v^L + c*((L:ℝ)^4 * v^L)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hv.le hv1).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hv.le hv1).const_mul c)
  have hd : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hrad : Tendsto (fun L : ℕ ↦ (192*(d:ℝ)*(L:ℝ)^4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity : 0 < 192*(d:ℝ))
      ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop))
  refine ⟨v,hv,hv1,?_⟩
  filter_upwards [hg, hlim.eventually (Iio_mem_nhds zero_lt_one),
    hrad.eventually (Iio_mem_nhds (lt_min hδ zero_lt_one)), eventually_ge_atTop 1]
    with L hL hsmall hrsmall hpos
  intro b hb n
  have hl : 0 < L := hpos
  let _ : NeZero L := ⟨hl.ne'⟩
  let r := (192*(d:ℝ)*(L:ℝ)^4)⁻¹
  let t := -((L:ℝ)*Real.log q)
  let M := 1 + c*(L:ℝ)^4
  have hr : 0 < r := by unfold r; positivity
  change r < min δ 1 at hrsmall
  have hr1 := (lt_min_iff.mp hrsmall).2
  have hb0 : 0 ≤ b := le_of_lt (h hb).2
  have hbB : b ≤ |B| := (hB hb).trans (le_abs_self B)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by unfold c; positivity)
  have ht : 0 ≤ t := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog.le)
  have hR : 2*r * (96*(d:ℝ)*(L:ℝ)^4) < Real.pi / 2 := by
    have e : 2*r * (96*(d:ℝ)*(L:ℝ)^4) = 1 := by unfold r; field_simp; ring
    linarith [Real.pi_gt_three]
  let P := trivialZeroFreeLogPair (s := C.wilsonPlaq) (continuous_charPlaq G C.rep)
    (abs_charPlaq_le_dim G C.rep) b L hR
  have hf : DifferentiableOn ℂ P.complexDefect (ball (b:ℂ) (2*r)) :=
    (P.diff_Lh.const_mul 2).sub P.diff_Lf
  have hdia (x : ℝ) (hx : x ∈ closedBall b r) :
      P.complexDefect (x:ℂ) = (swapDefect4D G C.wilsonPlaq x L : ℂ) ∧
      |swapDefect4D G C.wilsonPlaq x L| ≤ Real.exp (-t) := by
    have hxK := closedBall_subset_cthickening hb δ
      (closedBall_subset_closedBall (lt_min_iff.mp hrsmall).1.le hx)
    have hx0 : 0 < x := (hsub hxK).2
    have hdist := abs_le.mp (show |x-b| ≤ r by simpa [mem_closedBall,Real.dist_eq] using hx)
    refine ⟨P.complexDefect_ofReal ⟨by linarith [hdist.1],by linarith [hdist.2]⟩ hx0.le,?_⟩
    rw [abs_of_nonneg (C.interfaceICrit_swapDefect4D.hA_nonneg x L)]
    unfold t
    rw [neg_neg,Real.exp_nat_mul,Real.exp_log hq]
    exact hL x hxK
  have hout (z : ℂ) (hz : z ∈ closedBall (b:ℂ) r) : ‖P.complexDefect z‖ ≤ M := by
    have hbc := borelCaratheodory_complexDefect_ball C hb0 (by positivity) hr.le
      (by linarith : r < 2*r) L P z hz
    have he : 384*(d:ℝ)*(L:ℝ)^4*(b+2*r)*r/(2*r-r) =
        384*(d:ℝ)*(L:ℝ)^4*(b+2*r) := by
      rw [show 2*r-r = r by ring, mul_div_cancel_right₀ _ hr.ne']
    rw [he] at hbc
    have htri := norm_le_norm_sub_add (P.complexDefect z) (swapDefect4D G C.wilsonPlaq b L : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at htri
    have ha := (hdia b (mem_closedBall_self hr.le)).2.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have he' := mul_le_mul_of_nonneg_left (show b+2*r ≤ |B|+2 by linarith)
      (by positivity : 0 ≤ 384*(d:ℝ)*(L:ℝ)^4)
    unfold M c
    linarith only [htri,hbc,ha,he']
  have hder := scaled_cauchy (f := fun x ↦ swapDefect4D G C.wilsonPlaq x L)
    hr hM ht hf hout hdia n
  have he : Real.exp (-t/2) = v^L * v^L := by
    unfold v t
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hi : (r/8)⁻¹ = 1536*(d:ℝ)*(L:ℝ)^4 := by unfold r; rw [inv_div,div_inv_eq_mul]; ring
  rw [he,div_eq_mul_inv,← inv_pow,hi] at hder
  change v^L + c*((L:ℝ)^4*v^L) < 1 at hsmall
  have hmv : M * v^L ≤ 1 := by unfold M; linarith only [hsmall]
  refine hder.trans ?_
  have hf' := mul_le_mul_of_nonneg_left hmv
    (by positivity : 0 ≤ (n.factorial:ℝ) * (1536*(d:ℝ)*(L:ℝ)^4)^n * v^L)
  linarith only [hf']

/-- The `n`-th derivative in the coupling of the logarithm of the partition function of the box
    `N`: the `n`-th cumulant of the action for `n ≥ 1`, and `log Z` at the order `0`. -/
def actionResponse (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (b : ℝ) (n : ℕ) :=
  iteratedDeriv n (fun x ↦ Real.log (wilsonPartition4D G C.wilsonPlaq x N)) b

/-- The `n`-th derivative of the comparison at a positive coupling is twice the response of the
    half box minus the response of the full box. -/
theorem response_eq (C : CompactNonAbelianGaugeCarrier G d) {b : ℝ} (hb : 0 < b)
    {L : ℕ} [NeZero L] (n : ℕ) :
    iteratedDeriv n (fun x ↦ swapDefect4D G C.wilsonPlaq x L) b =
      2 * actionResponse C (boxHalf4D L) b n - actionResponse C (boxFull4D L) b n := by
  let H := fun x ↦ Real.log (wilsonPartition4D G C.wilsonPlaq x (boxHalf4D L))
  let F := fun x ↦ Real.log (wilsonPartition4D G C.wilsonPlaq x (boxFull4D L))
  have he : (fun x ↦ swapDefect4D G C.wilsonPlaq x L) =ᶠ[𝓝 b] ((fun x ↦ 2*H x) - F) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    exact swapDefect4D_of_nonneg G C.wilsonPlaq (le_of_lt hx) (NeZero.pos L)
  have ha : ContDiffAt ℝ n H b :=
    (analyticAt_log_wilsonPartition4D C.continuous_wilsonPlaq b (boxHalf4D L)).contDiffAt
  have hf : ContDiffAt ℝ n F b :=
    (analyticAt_log_wilsonPartition4D C.continuous_wilsonPlaq b (boxFull4D L)).contDiffAt
  rw [he.iteratedDeriv_eq n,iteratedDeriv_sub (contDiffAt_const.mul ha) hf,
    iteratedDeriv_const_mul_field]
  rfl

/-- On a compact set of positive cold couplings there is `a > 0` with
    `|2 κₙ (half box) - κₙ (full box)| ≤ exp (-6 a L)` for every order `n` with `n log L ≤ a L`,
    at every large side `L`. -/
theorem growing_orders (C : CompactNonAbelianGaugeCarrier G d)
    {K : Set ℝ} (hk : IsCompact K) (h : K ⊆ coldSet C ∩ Ioi 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ b ∈ K, ∀ n : ℕ,
      (n : ℝ) * Real.log L ≤ a * L →
      |2 * actionResponse C (boxHalf4D L) b n - actionResponse C (boxFull4D L) b n| ≤
        Real.exp (-6 * a * L) := by
  obtain ⟨v,hv,hv1,hvL⟩ := all_order_decay C hk h
  let a := -Real.log v / 12
  have ha : 0 < a := by unfold a; linarith [Real.log_neg hv hv1]
  refine ⟨a,ha,?_⟩
  have htop : Tendsto (fun L : ℕ ↦ (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hvL,htop.eventually (eventually_ge_atTop (1536*(d:ℝ))),
    (Real.tendsto_log_atTop.comp htop).eventually (eventually_ge_atTop a)]
    with L hL hd hl
  intro hne b hb n hn
  change 1536*(d:ℝ) ≤ L at hd
  change a ≤ Real.log L at hl
  have hnl : (n:ℝ) ≤ L := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  have hfac : (n.factorial:ℝ) ≤ (L:ℝ)^n :=
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
      (pow_le_pow_left₀ (by positivity) hnl n)
  have hp : (n.factorial:ℝ) * (1536*(d:ℝ)*(L:ℝ)^4)^n ≤ ((L:ℝ)^6)^n := by
    have h5 : 1536*(d:ℝ)*(L:ℝ)^4 ≤ (L:ℝ)^5 := by
      exact (mul_le_mul_of_nonneg_right hd
        (by positivity : (0:ℝ) ≤ (L:ℝ)^4)).trans_eq (by ring)
    refine (mul_le_mul hfac (pow_le_pow_left₀ (by positivity) h5 n) (by positivity)
      (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring
  rw [← response_eq C (show 0 < b from (h hb).2)]
  refine (hL b hb n).trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_)
  have hLp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_exp]
  have hvlog : Real.log v = -12*a := by unfold a; ring
  rw [hvlog]
  push_cast
  linarith only [hn]

end
end Aperanton.EveryOrderOnColdSets
