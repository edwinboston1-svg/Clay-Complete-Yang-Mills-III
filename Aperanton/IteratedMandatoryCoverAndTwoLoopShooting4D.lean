/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D
import Aperanton.CurvedSchurSaddlePushforward4D
import Aperanton.CoupledSchurExitAndDressedHeatBath4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# Iterated Mandatory-Cover Descent, `Y ↦ -Y` Fluctuation Parity, and Two-Loop IVT Shooting
(`IMCS1`–`IMCS4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 41
(staked strictly before any file of this module existed in `LEAN/`).

## What this file proves

1. **`IMCS1` (`originSymm_integral_odd_mul_even_eq_zero`,
   `originSymm_gaussian_exp_odd_even_eq_cosh`,
   `cosh_sandwich_and_fourth_order_bounds`, `parity_cumulant_second_order_drop_vs_inv_sqrt_div`):**
   Proves on arbitrary finite-dimensional fluctuation spaces `I → ℝ` with Lebesgue `volume` that on
   every measurable origin-symmetric domain `S` (`∀ ξ, ξ ∈ S → -ξ ∈ S`), all odd moments against
   even weights vanish (`∫ ξ in S, f ξ * W ξ = 0`) and `∫ ξ in S, exp(V_odd + V_even) * W_gauss`
   equals `∫ ξ in S, cosh(V_odd) * exp(V_even) * W_gauss` with zero truncation approximation.
   Pairs `∑_{s < m} 1 / √(u₀ + s * d) → +∞` (proving `O(β_s^{-1/2})` cubic tadpoles diverge across
   `m` steps without parity) with exact `1 ≤ cosh u ≤ exp(u^2 / 2)` and `|cosh u - (1 + u^2 / 2)| ≤
   u^4 / 12` (`|u| ≤ 1`), dropping the log-ratio to `O(δ_odd^2 + δ_even) = O(β⁻¹)` and the centered
   non-Gaussian log-cumulant residual after subtracting `E_S[V_odd^2 / 2 + V_even]` to
   `12 * (δ_odd^4 + δ_even^2) = O(β⁻² polylog β)`.
2. **`IMCS2` (`polylog_div_sq_le_inv_sqrt_diff`, `iterDownCoupling`,
   `faithfulTwoLoop_polylog_drift_telescope`, `upward_twoLoop_ivt_schedule_exact_exit`,
   `depthParam_twoLoop_ivt_shooting_exact_exit`):**
   Proves for arbitrary polylogarithmic degree `p : ℕ` and `x ≥ 1` that
   `(1 + |Real.log x|) ^ p ≤ (2 * (p + 1)) ^ p * Real.sqrt x`, upgrading `FTS3b` to arbitrary
   `O((1 + |Real.log β|) ^ p / β ^ 2)` step remainders via `1 / √u` telescoping. By upward step-by-
   step `intermediate_value_Icc` + `(1 + α_s) * Δ_{s+1} = Δ_s - r_s - δ_ref` contraction +
   `HasSum.tendsto_sum_nat`, proves that for every `H_exit` above threshold there exist
   `(β_sc₀, δβ_sc)` satisfying `2 * faithfulOneLoopSlope F ≤ β_sc₀`,
   `∀ m, -faithfulOneLoopSlope F ≤ δβ_sc m`, `Tendsto δβ_sc atTop (𝓝 0)`, AND exact `m`-independent
   exit `iterDownCoupling g m (faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m) = H_exit` for all `m`,
   alongside general depth-dependent `m`-step IVT shooting (`|T_N.β_eff - T_K.β_eff| = 0`).
3. **`IMCS3` (`sharpSiteReblockRadius`, `sharpSite_reblock_sitePolymerNorm_half_contract`,
   `sitePolymerNorm_le_origin_pinned_banach`, `MandatoryCoverWrappingExitTube`,
   `inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube`,
   `multiscale_mandatoryCover_from_bareWilson_descent`):**
   Resolves the `16^s` translation-invariant volume factor in `FCBM4a` (`417` contracts unnormalized
   `polymerBanachNorm` by `1/2` while expanding `sitePolymerNorm` by `8`) by proving that at
   `sharpSiteReblockRadius := 2081` (`5 * 416 + 1`), `reblockPolymerActivity` contracts
   `polymerBanachNorm` by `≤ 1 / 32` and contracts volume-normalized `sitePolymerNorm` by `≤ 1 / 2`
   across all `m` steps (`0` `16^s` and `0` `M₀^4` factors), bridged to `ISCC2e` via
   `sitePolymerNorm_le_origin_pinned_banach`. Defines the DAG-pure (`0` `ColdAt` / `defect` /
   `swapDefect4D` / `theoryDefect` tokens) wrapping-only exit tube `MandatoryCoverWrappingExitTube`
   (`#168` Conclusion 1), bridges `ISCC3` `InGeneralAmplitudeCoupledTube` at `(1 / 2560, 1 / 5120)`
   with two-sided hot-Wilson exclusion, and proves continuity-free (`δβ_sc = 0`) simultaneous
   `m`-step downward descent from bare Wilson (`c_rect m = 0`, `Φ_step m = 0`, `K_long m = 0`,
   `E_lf m = 0`) across all four channels.
4. **`IMCS4` (`exists_logExitRadius_and_side_for_mandatoryCover`,
   `twoDepth_exact_shot_swapDefect_diff_le`, `mandatoryCover_shooting_and_taperedKnabe_formB`):**
   Selects `r_exit = O(ln M₀)` (`sharpSiteReblockRadius ≤ r_exit`) unconditionally discharging both
   `16 * M₀^4 * 2 * δ_site * exp(-κ_0 * (r_exit + 1)) ≤ 1 / 2560` (cancelling `M₀^4` at correlation-
   length exit side) and `O((ln M₀)^{10} / M₀^2) → 0` tapered-Knabe / `CSXD3c` Lieb–Robinson bounds,
   eliminates `|T_N.β_eff - T_K.β_eff|` in `ISCC4b` under exact shooting, and welds
   `MandatoryCoverWrappingExitTube` + `CSXD3c` + `CubicColdBoxEquivalence4D` to the exact
   `Layer1UnbContract.formB_faithful` target.

## Attribution & Candor (`W = 0` on classical tools)

Gaussian reflection parity, Bolzano–Cauchy intermediate value shooting, Bałaban multiscale Banach
contraction, and Dobrushin–Knabe heat-bath covariance bounds are classical (`W = 0`).

## What this file does not prove

* `IMCS2` takes a continuous per-rung step-coupling map `g` as an explicit hypothesis; `IMCS3e`
  takes per-step witness bounds (`|β_step s - ...| ≤ ...`, `c_rect` `1 / 4`-contraction,
  `sitePolymerNorm ≤ δ_site`, and wrapping increment bounds) from bare Wilson; and `IMCS4c` takes
  the `m`-step `MandatoryCoverWrappingExitTube` witness and tapered-Knabe
  `dressedCutMidBoltzmann4D` Poincaré lower bound explicitly.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CurvedSchurSaddlePushforward4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.ColdClassHotWilsonGuard4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.IntraBlockHessianDecay4D

noncomputable section

/-! ## Section 1 (`IMCS1`): `Y ↦ -Y` Fluctuation Parity & Quartic Cumulant `O(β⁻²)` Drop -/

private def negPiMeasEquiv (I : Type*) [Fintype I] : (I → ℝ) ≃ᵐ (I → ℝ) where
  toEquiv := Equiv.neg (I → ℝ)
  measurable_toFun := continuous_neg.measurable
  measurable_invFun := continuous_neg.measurable

private lemma measurePreserving_negPi (I : Type*) [Fintype I] :
    MeasurePreserving (negPiMeasEquiv I) volume volume := by
  have h := volume_preserving_pi (fun _ : I ↦ Measure.measurePreserving_neg (volume : Measure ℝ))
  have heq : (fun (v : I → ℝ) (i : I) ↦ -v i) = (negPiMeasEquiv I : (I → ℝ) → (I → ℝ)) := rfl
  rwa [heq] at h

private lemma integral_negPi {I : Type*} [Fintype I] (g : (I → ℝ) → ℝ) :
    (∫ ξ : I → ℝ, g (-ξ)) = ∫ ξ : I → ℝ, g ξ :=
  MeasurePreserving.integral_comp' (f := negPiMeasEquiv I) (measurePreserving_negPi I) g

private lemma indicator_negPi_eq {I : Type*} {S : Set (I → ℝ)}
    (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S) (g : (I → ℝ) → ℝ) (ξ : I → ℝ) :
    S.indicator (fun η ↦ g (-η)) ξ = S.indicator g (-ξ) := by
  by_cases hξ : ξ ∈ S
  · have hneg : -ξ ∈ S := hS_symm ξ hξ
    unfold Set.indicator; simp [hξ, hneg]
  · have hneg : -ξ ∉ S := fun hm ↦ hξ (by simpa using hS_symm (-ξ) hm)
    unfold Set.indicator; simp [hξ, hneg]

private lemma setIntegral_negPi_eq {I : Type*} [Fintype I] {S : Set (I → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
    (g : (I → ℝ) → ℝ) :
    (∫ ξ in S, g (-ξ)) = ∫ ξ in S, g ξ := by
  rw [← MeasureTheory.integral_indicator hS_meas, ← MeasureTheory.integral_indicator hS_meas]
  simp_rw [indicator_negPi_eq hS_symm g]
  exact integral_negPi (S.indicator g)

private lemma integrableOn_negPi_of_symm {I : Type*} [Fintype I] {S : Set (I → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
    {g : (I → ℝ) → ℝ} (hg : IntegrableOn g S volume) :
    IntegrableOn (fun ξ ↦ g (-ξ)) S volume := by
  have hint : Integrable (S.indicator g) volume :=
    (MeasureTheory.integrable_indicator_iff hS_meas).mpr hg
  have hcomp := (measurePreserving_negPi I).integrable_comp_of_integrable hint
  have heq : S.indicator (fun η ↦ g (-η)) = (S.indicator g) ∘ negPiMeasEquiv I :=
    funext (indicator_negPi_eq hS_symm g)
  exact (MeasureTheory.integrable_indicator_iff hS_meas).mp (heq ▸ hcomp)

private lemma quadFormMat_neg {I : Type*} [Fintype I] (H : Matrix I I ℝ) (ξ : I → ℝ) :
    quadFormMat H (-ξ) = quadFormMat H ξ := by
  unfold quadFormMat
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- **`IMCS1a` (`originSymm_integral_odd_mul_even_eq_zero`):**
    On any measurable origin-symmetric domain `S ⊆ I → ℝ` (`∀ ξ, ξ ∈ S → -ξ ∈ S`), every odd
    function `f (-ξ) = -f ξ` integrates to `0` against every even weight `W (-ξ) = W ξ` (killing
    all `O(B² Y) + O(B Y³) + O(Y³)` tree/Haar-Jacobian tadpoles identically). -/
theorem originSymm_integral_odd_mul_even_eq_zero
    {I : Type*} [Fintype I] {S : Set (I → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
    {f W : (I → ℝ) → ℝ}
    (hf_odd : ∀ ξ : I → ℝ, f (-ξ) = -f ξ)
    (hW_even : ∀ ξ : I → ℝ, W (-ξ) = W ξ) :
    (∫ ξ in S, f ξ * W ξ) = 0 := by
  have h1 := setIntegral_negPi_eq hS_meas hS_symm (fun ξ ↦ f ξ * W ξ)
  have hpt : (fun ξ : I → ℝ ↦ f (-ξ) * W (-ξ)) = fun ξ ↦ -(f ξ * W ξ) := by
    funext ξ
    rw [hf_odd ξ, hW_even ξ, neg_mul]
  rw [hpt, MeasureTheory.integral_neg] at h1
  linarith

/-- **`IMCS1b` (`originSymm_gaussian_exp_odd_even_eq_cosh`):**
    Exact `ξ ↦ -ξ` parity symmetrization of the non-Gaussian truncated saddle integral: on any
    origin-symmetric measurable domain `S ⊆ I → ℝ`, replacing `exp(V_odd ξ + V_even ξ)` by
    `cosh(V_odd ξ) * exp(V_even ξ)` holds with **exact equality** (`=`, zero truncation error). -/
theorem originSymm_gaussian_exp_odd_even_eq_cosh
    {I : Type*} [Fintype I] {S : Set (I → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
    (H : Matrix I I ℝ)
    {V_odd V_even : (I → ℝ) → ℝ}
    (hodd : ∀ ξ : I → ℝ, V_odd (-ξ) = -V_odd ξ)
    (heven : ∀ ξ : I → ℝ, V_even (-ξ) = V_even ξ)
    (hint : IntegrableOn
      (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ))
      S volume) :
    (∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)) =
      ∫ ξ in S,
        Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ) := by
  let g_plus : (I → ℝ) → ℝ :=
    fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)
  let g_minus : (I → ℝ) → ℝ :=
    fun ξ ↦ Real.exp (-V_odd ξ + V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)
  have hneg_eq : (fun ξ ↦ g_plus (-ξ)) = g_minus := by
    funext ξ
    dsimp [g_plus, g_minus]
    rw [hodd ξ, heven ξ, quadFormMat_neg H ξ]
  have hint_minus : IntegrableOn g_minus S volume :=
    hneg_eq ▸ integrableOn_negPi_of_symm hS_meas hS_symm hint
  have heq_int : (∫ ξ in S, g_minus ξ) = ∫ ξ in S, g_plus ξ := by
    rw [← hneg_eq]
    exact setIntegral_negPi_eq hS_meas hS_symm g_plus
  have hcosh_pt : ∀ ξ : I → ℝ,
      Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ) =
        (1 / 2 : ℝ) * (g_plus ξ + g_minus ξ) := fun ξ ↦ by
    dsimp [g_plus, g_minus]
    rw [Real.cosh_eq, Real.exp_add, Real.exp_add]
    ring
  simp_rw [hcosh_pt]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint hint_minus, heq_int]
  ring

/-- **`IMCS1c` (`cosh_sandwich_and_fourth_order_bounds`):**
    Global `1 ≤ cosh u ≤ exp(u^2 / 2)` sandwich across all `u : ℝ`, paired with the 4th-order bound
    `|cosh u - (1 + u^2 / 2)| ≤ u^4 / 12` for `|u| ≤ 1` (`u` and `u^3 / 6` cancel identically). -/
theorem cosh_sandwich_and_fourth_order_bounds :
    (∀ u : ℝ, 1 ≤ Real.cosh u ∧ Real.cosh u ≤ Real.exp (u ^ 2 / 2)) ∧
    (∀ u : ℝ, |u| ≤ 1 → |Real.cosh u - (1 + u ^ 2 / 2)| ≤ u ^ 4 / 12) := by
  refine ⟨fun u ↦ ⟨Real.one_le_cosh u, Real.cosh_le_exp_half_sq u⟩, fun u hu ↦ ?_⟩
  have hb1 := Real.exp_bound hu (n := 4) (by norm_num)
  have hu_neg : |-u| ≤ 1 := by rwa [abs_neg]
  have hb2 := Real.exp_bound hu_neg (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb1 hb2
  have habs4 : |u| ^ 4 = u ^ 4 := by
    calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [sq_abs]
      _ = u ^ 4 := by ring
  have habs4_neg : |-u| ^ 4 = u ^ 4 := by rw [abs_neg, habs4]
  rw [habs4] at hb1
  rw [habs4_neg] at hb2
  have hsplit : Real.cosh u - (1 + u ^ 2 / 2) =
      ((Real.exp u - (0 + u ^ 0 / ↑1 + u ^ 1 / ↑1 + u ^ 2 / ↑2 + u ^ 3 / ↑6)) +
       (Real.exp (-u) -
         (0 + (-u) ^ 0 / ↑1 + (-u) ^ 1 / ↑1 + (-u) ^ 2 / ↑2 + (-u) ^ 3 / ↑6))) / 2 := by
    rw [Real.cosh_eq]
    ring
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [hsplit, abs_div, h2abs]
  have htri := abs_add_le
    (Real.exp u - (0 + u ^ 0 / ↑1 + u ^ 1 / ↑1 + u ^ 2 / ↑2 + u ^ 3 / ↑6))
    (Real.exp (-u) - (0 + (-u) ^ 0 / ↑1 + (-u) ^ 1 / ↑1 + (-u) ^ 2 / ↑2 + (-u) ^ 3 / ↑6))
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  push_cast at hb1 hb2 htri
  linarith

private lemma abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx_bd := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have hhi : Real.log (1 + x) - x ≤ 2 * x ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg x]
  have hlo : -(2 * x ^ 2) ≤ Real.log (1 + x) - x := by
    have hinv_log : -Real.log (1 + x) = Real.log ((1 + x)⁻¹) := (Real.log_inv (1 + x)).symm
    have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [← hinv_log] at hsub
    have hfrac : x - ((1 - (1 + x)⁻¹)) = x ^ 2 / (1 + x) := by
      field_simp [hpos.ne']
      ring
    have h1 : x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by linarith
    have h2 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma cosh_mul_exp_second_order_rem {u v δ_odd δ_even : ℝ}
    (hu : |u| ≤ δ_odd) (hv : |v| ≤ δ_even)
    (hδ_odd : δ_odd ≤ 1 / 3) (hδ_even : δ_even ≤ 1 / 4) :
    |Real.cosh u * Real.exp v - 1 - (u ^ 2 / 2 + v)| ≤
      (1 / 2 : ℝ) * δ_odd ^ 4 + (3 / 2 : ℝ) * δ_even ^ 2 := by
  have hδo_nn : 0 ≤ δ_odd := (abs_nonneg u).trans hu
  have hδe_nn : 0 ≤ δ_even := (abs_nonneg v).trans hv
  have hu1 : |u| ≤ 1 := hu.trans (by linarith)
  have hv1 : |v| ≤ 1 := hv.trans (by linarith)
  have hrc_bd : |Real.cosh u - (1 + u ^ 2 / 2)| ≤ δ_odd ^ 4 / 12 := by
    have h1 := cosh_sandwich_and_fourth_order_bounds.2 u hu1
    have hpow : u ^ 4 ≤ δ_odd ^ 4 := by
      have hsq : |u| ^ 4 = u ^ 4 := by
        calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
          _ = u ^ 4 := by rw [sq_abs]; ring
      rw [← hsq]
      exact pow_le_pow_left₀ (abs_nonneg u) hu 4
    linarith
  have hre_bd : |Real.exp v - (1 + v)| ≤ δ_even ^ 2 := by
    have hb := Real.exp_bound hv1 (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    push_cast at hb
    have h1 : |Real.exp v - (1 + v)| ≤ |v| ^ 2 * (3 / 4 : ℝ) := by
      convert hb using 2 <;> ring
    have hpow : |v| ^ 2 ≤ δ_even ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    nlinarith [sq_nonneg δ_even]
  set r_c := Real.cosh u - (1 + u ^ 2 / 2)
  set r_e := Real.exp v - (1 + v)
  have hident : Real.cosh u * Real.exp v - 1 - (u ^ 2 / 2 + v) =
      (u ^ 2 / 2) * v + (1 + u ^ 2 / 2) * r_e + r_c * Real.exp v := by
    dsimp [r_c, r_e]; ring
  rw [hident]
  have hu2_le : u ^ 2 ≤ δ_odd ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have ht1 : |(u ^ 2 / 2) * v| ≤ (1 / 4 : ℝ) * δ_odd ^ 4 + (1 / 4 : ℝ) * δ_even ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
    have hm : (u ^ 2 / 2) * |v| ≤ (δ_odd ^ 2 / 2) * δ_even :=
      mul_le_mul (by linarith) hv (abs_nonneg v) (by positivity)
    nlinarith [sq_nonneg (δ_odd ^ 2 - δ_even)]
  have ht2 : |(1 + u ^ 2 / 2) * r_e| ≤ (5 / 4 : ℝ) * δ_even ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + u ^ 2 / 2)]
    have h1u : 1 + u ^ 2 / 2 ≤ 5 / 4 := by nlinarith [hu2_le, hδ_odd, hδo_nn]
    exact mul_le_mul h1u hre_bd (abs_nonneg r_e) (by norm_num)
  have ht3 : |r_c * Real.exp v| ≤ (1 / 4 : ℝ) * δ_odd ^ 4 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos v)]
    have hexp_le3 : Real.exp v ≤ 3 := by
      have hv_le1 : v ≤ 1 := (le_abs_self v).trans hv1
      exact (Real.exp_le_exp.mpr hv_le1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hm := mul_le_mul hrc_bd hexp_le3 (Real.exp_pos v).le (by positivity)
    linarith
  linarith [abs_add_le ((u ^ 2 / 2) * v + (1 + u ^ 2 / 2) * r_e) (r_c * Real.exp v),
    abs_add_le ((u ^ 2 / 2) * v) ((1 + u ^ 2 / 2) * r_e)]

/-- **`IMCS1d` (`parity_cumulant_second_order_drop_vs_inv_sqrt_div`):**
    Two-sided `Y ↦ -Y` cumulant order-drop theorem:
    1. Without parity, `O(β_s^{-1/2})` step shifts diverge across `m` rungs
       (`∑_{s < m} 1 / √(u₀ + s * d) → +∞`);
    2. With `ξ ↦ -ξ` parity on an origin-symmetric domain `S`, odd `V_odd` (`|V_odd| ≤ δ_odd ≤ 1/3`)
       and even `V_even` (`|V_even| ≤ δ_even ≤ 1/4`) satisfy BOTH:
       - `|log(∫_S exp(V_odd + V_even) W₀ / ∫_S W₀)| ≤ δ_odd ^ 2 / 2 + δ_even` (`O(β⁻¹)`), and
       - `|log(∫_S exp(V_odd + V_even) W₀ / ∫_S W₀) - E_S[V_odd ^ 2 / 2 + V_even]| ≤
          12 * (δ_odd ^ 4 + δ_even ^ 2)` (`O(β⁻² polylog β)`). -/
theorem parity_cumulant_second_order_drop_vs_inv_sqrt_div :
    (∀ {u₀ d : ℝ}, 0 < u₀ → 0 < d →
      Tendsto (fun m : ℕ ↦ ∑ s ∈ Finset.range m, 1 / Real.sqrt (u₀ + (s : ℝ) * d))
        atTop atTop) ∧
    (∀ {I : Type*} [Fintype I] {S : Set (I → ℝ)}
      (_hS_meas : MeasurableSet S) (_hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
      {W₀ V_odd V_even : (I → ℝ) → ℝ} {δ_odd δ_even : ℝ},
      (∀ ξ : I → ℝ, 0 ≤ W₀ ξ) →
      (∀ ξ : I → ℝ, W₀ (-ξ) = W₀ ξ) →
      IntegrableOn W₀ S volume →
      0 < (∫ ξ in S, W₀ ξ) →
      (∀ ξ : I → ℝ, V_odd (-ξ) = -V_odd ξ) →
      (∀ ξ : I → ℝ, V_even (-ξ) = V_even ξ) →
      (∀ ξ ∈ S, |V_odd ξ| ≤ δ_odd) →
      (∀ ξ ∈ S, |V_even ξ| ≤ δ_even) →
      δ_odd ≤ 1 / 3 →
      δ_even ≤ 1 / 4 →
      IntegrableOn (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) S volume →
      IntegrableOn (fun ξ ↦ (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) S volume →
      |Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ))| ≤
        δ_odd ^ 2 / 2 + δ_even ∧
      |Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ)) -
          (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ)| ≤
        12 * (δ_odd ^ 4 + δ_even ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro u₀ d hu₀ hd
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max (u₀ / d) (2 * d * M ^ 2)))
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hm_ge : max 1 (max (u₀ / d) (2 * d * M ^ 2)) ≤ (m : ℝ) :=
      hN.trans (Nat.cast_le.mpr hm)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
    have hm_u0 : u₀ / d ≤ (m : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
    have hm_M2 : 2 * d * M ^ 2 ≤ (m : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge
    have hu_pos : 0 < u₀ + (m : ℝ) * d := by positivity
    have hterm_le : ∀ s ∈ Finset.range m,
        1 / Real.sqrt (u₀ + (m : ℝ) * d) ≤ 1 / Real.sqrt (u₀ + (s : ℝ) * d) := fun s hs ↦ by
      have hs_lt : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hs))
      have hs_pos : 0 < u₀ + (s : ℝ) * d := by positivity
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs_pos)
        (Real.sqrt_le_sqrt (by nlinarith))
    have hsum_ge : (m : ℝ) / Real.sqrt (u₀ + (m : ℝ) * d) ≤
        ∑ s ∈ Finset.range m, 1 / Real.sqrt (u₀ + (s : ℝ) * d) := by
      have h1 := Finset.sum_le_sum hterm_le
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div] at h1
      exact h1
    have hM_le_div : M ≤ (m : ℝ) / Real.sqrt (u₀ + (m : ℝ) * d) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hu_pos)]
      have hu0_le : u₀ ≤ (m : ℝ) * d := (div_le_iff₀ hd).mp hm_u0
      have hsq : (M * Real.sqrt (u₀ + (m : ℝ) * d)) ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu_pos.le]
        nlinarith [hm_M2, hu0_le, hm_pos]
      nlinarith [hsq, Real.sqrt_pos.mpr hu_pos, hM_pos, hm_pos]
    exact (le_max_left B 1).trans (hM_le_div.trans hsum_ge)
  · intro I _ S hS_meas hS_symm W₀ V_odd V_even δ_odd δ_even hW_nn hW_even hW_int hZ_pos
      hodd heven hVo_bd hVe_bd hδo_le hδe_le hint_exp hint_quad
    set Z_S : ℝ := ∫ ξ in S, W₀ ξ
    let g_plus : (I → ℝ) → ℝ := fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * W₀ ξ
    let g_minus : (I → ℝ) → ℝ := fun ξ ↦ Real.exp (-V_odd ξ + V_even ξ) * W₀ ξ
    let g_cosh : (I → ℝ) → ℝ := fun ξ ↦ Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * W₀ ξ
    have hneg_eq : (fun ξ ↦ g_plus (-ξ)) = g_minus := by
      funext ξ; dsimp [g_plus, g_minus]; rw [hodd ξ, heven ξ, hW_even ξ]
    have hint_minus : IntegrableOn g_minus S volume :=
      hneg_eq ▸ integrableOn_negPi_of_symm hS_meas hS_symm hint_exp
    have heq_int : (∫ ξ in S, g_minus ξ) = ∫ ξ in S, g_plus ξ := by
      rw [← hneg_eq]; exact setIntegral_negPi_eq hS_meas hS_symm g_plus
    have hcosh_pt : g_cosh = fun ξ ↦ (1 / 2 : ℝ) * (g_plus ξ + g_minus ξ) := by
      funext ξ; dsimp [g_cosh, g_plus, g_minus]
      rw [Real.cosh_eq, Real.exp_add, Real.exp_add]; ring
    have hint_cosh : IntegrableOn g_cosh S volume := by
      rw [hcosh_pt]; exact (hint_exp.add hint_minus).const_mul (1 / 2 : ℝ)
    have hI_eq : (∫ ξ in S, g_plus ξ) = ∫ ξ in S, g_cosh ξ := by
      rw [hcosh_pt, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hint_exp hint_minus, heq_int]
      ring
    by_cases hS_empty : S = ∅
    · subst hS_empty
      simp [Z_S] at hZ_pos
    · obtain ⟨ξ₀, hξ₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      have hδo_nn : 0 ≤ δ_odd := (abs_nonneg _).trans (hVo_bd ξ₀ hξ₀)
      have hδe_nn : 0 ≤ δ_even := (abs_nonneg _).trans (hVe_bd ξ₀ hξ₀)
      set η₁ : ℝ := δ_odd ^ 2 / 2 + δ_even
      have hlo_pt : ∀ ξ ∈ S, Real.exp (-η₁) * W₀ ξ ≤ g_cosh ξ := fun ξ hξ ↦ by
        dsimp [g_cosh]
        have hc1 : 1 ≤ Real.cosh (V_odd ξ) := Real.one_le_cosh _
        have he_lo : Real.exp (-η₁) ≤ Real.exp (V_even ξ) := by
          refine Real.exp_le_exp.mpr ?_
          have hv := (abs_le.mp (hVe_bd ξ hξ)).1
          dsimp [η₁]; nlinarith
        have hprod : Real.exp (-η₁) ≤ Real.cosh (V_odd ξ) * Real.exp (V_even ξ) := by
          calc Real.exp (-η₁) = 1 * Real.exp (-η₁) := (one_mul _).symm
            _ ≤ Real.cosh (V_odd ξ) * Real.exp (V_even ξ) :=
                mul_le_mul hc1 he_lo (Real.exp_pos _).le (by linarith)
        exact mul_le_mul_of_nonneg_right hprod (hW_nn ξ)
      have hhi_pt : ∀ ξ ∈ S, g_cosh ξ ≤ Real.exp η₁ * W₀ ξ := fun ξ hξ ↦ by
        dsimp [g_cosh]
        have hc_hi : Real.cosh (V_odd ξ) ≤ Real.exp (δ_odd ^ 2 / 2) := by
          refine (Real.cosh_le_exp_half_sq (V_odd ξ)).trans (Real.exp_le_exp.mpr ?_)
          have hsq : (V_odd ξ) ^ 2 ≤ δ_odd ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVo_bd ξ hξ) 2
          linarith
        have he_hi : Real.exp (V_even ξ) ≤ Real.exp δ_even :=
          Real.exp_le_exp.mpr (abs_le.mp (hVe_bd ξ hξ)).2
        have hprod : Real.cosh (V_odd ξ) * Real.exp (V_even ξ) ≤ Real.exp η₁ := by
          calc Real.cosh (V_odd ξ) * Real.exp (V_even ξ)
              ≤ Real.exp (δ_odd ^ 2 / 2) * Real.exp δ_even :=
                mul_le_mul hc_hi he_hi (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp η₁ := (Real.exp_add _ _).symm
        exact mul_le_mul_of_nonneg_right hprod (hW_nn ξ)
      have hI_lo : Real.exp (-η₁) * Z_S ≤ ∫ ξ in S, g_cosh ξ := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_mono_on (hW_int.const_mul _) hint_cosh hS_meas hlo_pt
      have hI_hi : (∫ ξ in S, g_cosh ξ) ≤ Real.exp η₁ * Z_S := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_mono_on hint_cosh (hW_int.const_mul _) hS_meas hhi_pt
      have hI_pos : 0 < ∫ ξ in S, g_cosh ξ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ_pos) hI_lo
      have hrat_pos : 0 < (∫ ξ in S, g_cosh ξ) / Z_S := div_pos hI_pos hZ_pos
      have hfirst : |Real.log ((∫ ξ in S, g_plus ξ) / Z_S)| ≤ η₁ := by
        rw [hI_eq, abs_le]
        constructor
        · have hl := Real.log_le_log (Real.exp_pos (-η₁))
            ((le_div_iff₀ hZ_pos).mpr hI_lo)
          rwa [Real.log_exp] at hl
        · have hl := Real.log_le_log hrat_pos ((div_le_iff₀ hZ_pos).mpr hI_hi)
          rwa [Real.log_exp] at hl
      refine ⟨hfirst, ?_⟩
      set μ₂ : ℝ := (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) / Z_S
      let rem_fn : (I → ℝ) → ℝ := fun ξ ↦
        (Real.cosh (V_odd ξ) * Real.exp (V_even ξ) - 1 - (V_odd ξ ^ 2 / 2 + V_even ξ)) * W₀ ξ
      have hrem_eq : rem_fn =
          fun ξ ↦ g_cosh ξ - W₀ ξ - (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ := by
        funext ξ; dsimp [rem_fn, g_cosh]; ring
      have hint_rem : IntegrableOn rem_fn S volume := by
        rw [hrem_eq]; exact (hint_cosh.sub hW_int).sub hint_quad
      set θ : ℝ := (∫ ξ in S, rem_fn ξ) / Z_S
      have hrat_decomp : (∫ ξ in S, g_cosh ξ) / Z_S = 1 + (μ₂ + θ) := by
        let sub1 : (I → ℝ) → ℝ := fun ξ ↦ g_cosh ξ - W₀ ξ
        have hsub1_int : IntegrableOn sub1 S volume := hint_cosh.sub hW_int
        have hrem_eq2 : rem_fn = fun ξ ↦ sub1 ξ - (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ := hrem_eq
        have hint_sum : (∫ ξ in S, rem_fn ξ) =
            (∫ ξ in S, g_cosh ξ) - Z_S - ∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ := by
          rw [hrem_eq2, MeasureTheory.integral_sub hsub1_int hint_quad,
            MeasureTheory.integral_sub hint_cosh hW_int]
        dsimp [μ₂, θ]
        rw [hint_sum]
        field_simp [hZ_pos.ne']
        ring
      have hθ_bd : |θ| ≤ (1 / 2 : ℝ) * δ_odd ^ 4 + (3 / 2 : ℝ) * δ_even ^ 2 := by
        rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
        refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
        have hpt : ∀ ξ ∈ S, |rem_fn ξ| ≤
            ((1 / 2 : ℝ) * δ_odd ^ 4 + (3 / 2 : ℝ) * δ_even ^ 2) * W₀ ξ := fun ξ hξ ↦ by
          dsimp [rem_fn]
          rw [abs_mul, abs_of_nonneg (hW_nn ξ)]
          exact mul_le_mul_of_nonneg_right
            (cosh_mul_exp_second_order_rem (hVo_bd ξ hξ) (hVe_bd ξ hξ) hδo_le hδe_le) (hW_nn ξ)
        calc (∫ ξ in S, |rem_fn ξ|)
            ≤ ∫ ξ in S, ((1 / 2 : ℝ) * δ_odd ^ 4 + (3 / 2 : ℝ) * δ_even ^ 2) * W₀ ξ :=
              MeasureTheory.setIntegral_mono_on hint_rem.abs (hW_int.const_mul _) hS_meas hpt
          _ = ((1 / 2 : ℝ) * δ_odd ^ 4 + (3 / 2 : ℝ) * δ_even ^ 2) * Z_S :=
              MeasureTheory.integral_const_mul _ _
      have hμ₂_bd : |μ₂| ≤ η₁ := by
        rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
        refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
        have hpt : ∀ ξ ∈ S, |(V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ| ≤ η₁ * W₀ ξ := fun ξ hξ ↦ by
          rw [abs_mul, abs_of_nonneg (hW_nn ξ)]
          have hsq : V_odd ξ ^ 2 ≤ δ_odd ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVo_bd ξ hξ) 2
          have hab : |V_odd ξ ^ 2 / 2 + V_even ξ| ≤ η₁ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (by positivity : 0 ≤ V_odd ξ ^ 2 / 2)]
            have hv := hVe_bd ξ hξ
            dsimp [η₁]; linarith
          exact mul_le_mul_of_nonneg_right hab (hW_nn ξ)
        calc (∫ ξ in S, |(V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ|)
            ≤ ∫ ξ in S, η₁ * W₀ ξ :=
              MeasureTheory.setIntegral_mono_on hint_quad.abs (hW_int.const_mul _) hS_meas hpt
          _ = η₁ * Z_S := MeasureTheory.integral_const_mul _ _
      have hη₁_small : η₁ ≤ 11 / 36 := by
        dsimp [η₁]; nlinarith [hδo_nn, hδe_nn, hδo_le, hδe_le]
      have hθ_small : |θ| ≤ 1 / 9 := by
        have h1 : δ_odd ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hδo_nn hδo_le 4
        have h2 : δ_even ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδe_nn hδe_le 2
        linarith [hθ_bd]
      have hx_small : |μ₂ + θ| ≤ 1 / 2 :=
        (abs_add_le μ₂ θ).trans (by linarith [hμ₂_bd, hη₁_small, hθ_small])
      have hlog_rem := abs_log_one_add_sub_self_le hx_small
      rw [hI_eq, hrat_decomp]
      have htri_log : |Real.log (1 + (μ₂ + θ)) - μ₂| ≤ 2 * (μ₂ + θ) ^ 2 + |θ| := by
        have hid : Real.log (1 + (μ₂ + θ)) - μ₂ =
            (Real.log (1 + (μ₂ + θ)) - (μ₂ + θ)) + θ := by ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add hlog_rem le_rfl)
      have hsq_sum : (μ₂ + θ) ^ 2 ≤ 2 * μ₂ ^ 2 + 2 * θ ^ 2 := by
        nlinarith [sq_nonneg (μ₂ - θ)]
      have hμ2_sq : μ₂ ^ 2 ≤ (1 / 2 : ℝ) * δ_odd ^ 4 + 2 * δ_even ^ 2 := by
        have h1 : μ₂ ^ 2 ≤ η₁ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hμ₂_bd 2
        have h2 : η₁ ^ 2 ≤ (1 / 2 : ℝ) * δ_odd ^ 4 + 2 * δ_even ^ 2 := by
          dsimp [η₁]
          nlinarith [sq_nonneg (δ_odd ^ 2 / 2 - δ_even)]
        exact h1.trans h2
      have hθ_sq : θ ^ 2 ≤ (1 / 9 : ℝ) * |θ| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg θ, hθ_small]
      nlinarith [htri_log, hsq_sum, hμ2_sq, hθ_sq, hθ_bd, abs_nonneg θ]

/-! ## Section 2 (`IMCS2`): Polylog Two-Loop Telescoping & Continuous IVT Shooting onto `H_exit` -/

private lemma log_two_bounds_imcs : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hlo : (1 / 2 : ℝ) < Real.log 2 := by
    rw [lt_iff_not_ge]
    intro hle
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    have h1 : (9 / 16 : ℝ) ≤ Real.exp (-7 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-7 / 16 : ℝ)]
    have h3 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hprod :
        Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hmul : (9 / 16 : ℝ) * (15 / 16 : ℝ) ≤
        Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) :=
      mul_le_mul h1 h3 (by norm_num) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hhi : Real.log 2 < 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ha 2
    have hexp2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp2] at hpow
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by nlinarith)
  exact ⟨hlo, hhi⟩

private lemma inv_u_three_halves_le_four_diff {u : ℝ} (hu2 : 2 ≤ u) :
    let d := Real.log 2
    1 / ((u + d) * Real.sqrt (u + d)) ≤ 4 * (1 / Real.sqrt u - 1 / Real.sqrt (u + d)) ∧
    1 / (u + d) ^ 2 ≤ 4 * (1 / Real.sqrt u - 1 / Real.sqrt (u + d)) := by
  intro d
  obtain ⟨hd_lo, _⟩ := log_two_bounds_imcs
  have hd_pos : 0 < d := by linarith
  have hu_pos : 0 < u := by linarith
  have hu' : 0 < u + d := by linarith
  set su := Real.sqrt u
  set sv := Real.sqrt (u + d)
  have hsu : 0 < su := Real.sqrt_pos.mpr hu_pos
  have hsv : 0 < sv := Real.sqrt_pos.mpr hu'
  have hsv_sq : sv ^ 2 = u + d := Real.sq_sqrt hu'.le
  have hsu_sq : su ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hbase : d / (2 * (u + d) * sv) ≤ 1 / su - 1 / sv := by
    have hd_eq : (sv - su) * (sv + su) = d := by nlinarith [hsv_sq, hsu_sq]
    have hden_pos : 0 < su * sv * (sv + su) := by positivity
    have hden_le : su * sv * (sv + su) ≤ 2 * (u + d) * sv := by
      have hle_sv : su ≤ sv := Real.sqrt_le_sqrt (by linarith)
      have h1 : su * sv ≤ u + d := by nlinarith [hsv_sq, mul_le_mul_of_nonneg_right hle_sv hsv.le]
      nlinarith
    have hdiv_le : d / (2 * (u + d) * sv) ≤ d / (su * sv * (sv + su)) :=
      div_le_div_of_nonneg_left hd_pos.le hden_pos hden_le
    have hident : d / (su * sv * (sv + su)) = 1 / su - 1 / sv := by
      have hsum_ne : sv + su ≠ 0 := (add_pos hsv hsu).ne'
      rw [← hd_eq]
      field_simp [hsu.ne', hsv.ne', hsum_ne]
    linarith
  have h32 : 1 / ((u + d) * sv) ≤ 4 * (1 / su - 1 / sv) := by
    have hstep : 1 / ((u + d) * sv) ≤ (2 * d) / ((u + d) * sv) :=
      div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * d) (by positivity)
    have heq4 : (2 * d) / ((u + d) * sv) = 4 * (d / (2 * (u + d) * sv)) := by
      field_simp [hu'.ne', hsv.ne']; ring
    linarith
  have hsv_ge1 : 1 ≤ sv := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have h2_le : 1 / (u + d) ^ 2 ≤ 1 / ((u + d) * sv) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsv_le_ud : sv ≤ u + d := by nlinarith [hsv_sq, hsv_ge1]
    calc (u + d) * sv ≤ (u + d) * (u + d) := mul_le_mul_of_nonneg_left hsv_le_ud hu'.le
      _ = (u + d) ^ 2 := (sq (u + d)).symm
  exact ⟨h32, h2_le.trans h32⟩

/-- **`IMCS2a` (`polylog_div_sq_le_inv_sqrt_diff`):**
    For every polylog degree `p : ℕ` and `x ≥ 1`, `(1 + |Real.log x|) ^ p ≤
    (2 * (p + 1)) ^ p * Real.sqrt x`; consequently on `(1 / 2) * c₁ * (u + Real.log 2) ≤ β`
    (`2 ≤ u`, `1 ≤ β`, `0 < c₁`), `(1 + |Real.log β|) ^ p / β ^ 2` is bounded by an explicit
    multiple of the telescoping increment `1 / √u - 1 / √(u + Real.log 2)`. -/
theorem polylog_div_sq_le_inv_sqrt_diff (p : ℕ) :
    (∀ {x : ℝ}, 1 ≤ x →
      (1 + |Real.log x|) ^ p ≤ (2 * ((p + 1 : ℕ) : ℝ)) ^ p * Real.sqrt x) ∧
    (∀ {c₁ u β : ℝ}, 0 < c₁ → 2 ≤ u → 1 ≤ β →
      (1 / 2 : ℝ) * c₁ * (u + Real.log 2) ≤ β →
      ((1 + |Real.log β|) ^ p) / β ^ 2 ≤
        (16 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p / (c₁ * Real.sqrt c₁)) *
          (1 / Real.sqrt u - 1 / Real.sqrt (u + Real.log 2))) := by
  have hpoly : ∀ {x : ℝ}, 1 ≤ x →
      (1 + |Real.log x|) ^ p ≤ (2 * ((p + 1 : ℕ) : ℝ)) ^ p * Real.sqrt x := by
    intro x hx1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [abs_of_nonneg hlog_nn]
    let K : ℝ := 2 * ((p + 1 : ℕ) : ℝ)
    have hK_ge2 : 2 ≤ K := by
      dsimp [K]
      have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
      linarith
    have hK_pos : 0 < K := by linarith
    let c : ℝ := 1 / K
    have hc_pos : 0 < c := one_div_pos.mpr hK_pos
    have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx_pos c
    have hlog_xc : c * Real.log x ≤ x ^ c - 1 := by
      rw [← Real.log_rpow hx_pos c]
      exact Real.log_le_sub_one_of_pos hxc_pos
    have h1_add : 1 + Real.log x ≤ K * x ^ c := by
      have hmul := mul_le_mul_of_nonneg_left hlog_xc hK_pos.le
      have hKc : K * (c * Real.log x) = Real.log x := by
        dsimp [c]; field_simp [hK_pos.ne']
      rw [hKc] at hmul
      linarith [hK_ge2]
    have hpow_le : (1 + Real.log x) ^ p ≤ K ^ p * (x ^ c) ^ p := by
      calc (1 + Real.log x) ^ p
          ≤ (K * x ^ c) ^ p := pow_le_pow_left₀ (by linarith) h1_add p
        _ = K ^ p * (x ^ c) ^ p := mul_pow K (x ^ c) p
    have hxcp_le : (x ^ c) ^ p ≤ Real.sqrt x := by
      rw [← Real.rpow_natCast (x ^ c) p, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      dsimp [c, K]
      rw [one_div_mul_eq_div, div_le_div_iff₀ hK_pos two_pos]
      have hp_le : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
      linarith
    exact hpow_le.trans (mul_le_mul_of_nonneg_left hxcp_le (pow_nonneg hK_pos.le p))
  refine ⟨hpoly, fun {c₁ u β} hc₁ hu2 hβ1 hβ_ge ↦ ?_⟩
  set K_p : ℝ := (2 * ((p + 1 : ℕ) : ℝ)) ^ p
  have hKp_pos : 0 < K_p := by dsimp [K_p]; positivity
  obtain ⟨hd_lo, _⟩ := log_two_bounds_imcs
  have hu' : 0 < u + Real.log 2 := by linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hnum := hpoly hβ1
  have hstep1 : ((1 + |Real.log β|) ^ p) / β ^ 2 ≤ K_p / (β * Real.sqrt β) := by
    have h1 : ((1 + |Real.log β|) ^ p) / β ^ 2 ≤ (K_p * Real.sqrt β) / β ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg β)
    have hsq : β ^ 2 = (β * Real.sqrt β) * Real.sqrt β := by
      calc β ^ 2 = β * (Real.sqrt β ^ 2) := by rw [Real.sq_sqrt hβ_pos.le]; ring
        _ = (β * Real.sqrt β) * Real.sqrt β := by ring
    have heq : (K_p * Real.sqrt β) / β ^ 2 = K_p / (β * Real.sqrt β) := by
      rw [hsq, mul_div_mul_right _ _ hsβ.ne']
    exact h1.trans_eq heq
  have hden_ge : (1 / 4 : ℝ) * (c₁ * Real.sqrt c₁) *
      ((u + Real.log 2) * Real.sqrt (u + Real.log 2)) ≤ β * Real.sqrt β := by
    have hs_ge : Real.sqrt ((1 / 2 : ℝ) * c₁ * (u + Real.log 2)) ≤ Real.sqrt β :=
      Real.sqrt_le_sqrt hβ_ge
    have hs_split : Real.sqrt ((1 / 2 : ℝ) * c₁ * (u + Real.log 2)) =
        Real.sqrt (1 / 2 : ℝ) * Real.sqrt c₁ * Real.sqrt (u + Real.log 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have hs_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    have hs_lo : (1 / 2 : ℝ) * Real.sqrt c₁ * Real.sqrt (u + Real.log 2) ≤ Real.sqrt β := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs_half (Real.sqrt_nonneg c₁))
        (Real.sqrt_nonneg (u + Real.log 2))
      exact hm.trans (hs_split ▸ hs_ge)
    have hprod := mul_le_mul hβ_ge hs_lo (by positivity) hβ_pos.le
    calc (1 / 4 : ℝ) * (c₁ * Real.sqrt c₁) * ((u + Real.log 2) * Real.sqrt (u + Real.log 2))
        = ((1 / 2 : ℝ) * c₁ * (u + Real.log 2)) *
            ((1 / 2 : ℝ) * Real.sqrt c₁ * Real.sqrt (u + Real.log 2)) := by ring
      _ ≤ β * Real.sqrt β := hprod
  have hstep2 : K_p / (β * Real.sqrt β) ≤
      (4 * K_p / (c₁ * Real.sqrt c₁)) *
        (1 / ((u + Real.log 2) * Real.sqrt (u + Real.log 2))) := by
    have h1 := div_le_div_of_nonneg_left hKp_pos.le (by positivity) hden_ge
    refine h1.trans_eq ?_
    have hc1s : Real.sqrt c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁).ne'
    have hus : Real.sqrt (u + Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr hu').ne'
    field_simp [hc₁.ne', hc1s, hu'.ne', hus]
  have h32 := (inv_u_three_halves_le_four_diff hu2).1
  have hstep3 := mul_le_mul_of_nonneg_left h32 (by positivity : 0 ≤ 4 * K_p / (c₁ * Real.sqrt c₁))
  exact hstep1.trans (hstep2.trans (hstep3.trans_eq (by ring)))

/-- Recursive `m`-step downward coupling evolution from bare rung `m` down to coarse rung `0`:
    `iterDownCoupling g 0 β = β` and `iterDownCoupling g (m + 1) β = iterDownCoupling g m (g m β)`.
    At `m = 2`, `iterDownCoupling g 2 β = g 0 (g 1 β)`. -/
def iterDownCoupling (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, β => β
  | m + 1, β => iterDownCoupling g m (g m β)

/-- Explicit polylog drift envelope constant controlling `1 / √u` telescoping at degree `p`. -/
def polylogDriftEnvelopeConst {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (p : ℕ) (C_rem : ℝ) : ℝ :=
  let c₁ := faithfulOneLoopSlope F
  8 * c₁ + (16 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)

/-- **`IMCS2b` (`faithfulTwoLoop_polylog_drift_telescope`):**
    Upgrades `FTS3b` (`faithfulTwoLoop_step_drift_telescope`) to arbitrary polylogarithmic step
    remainders `|βseq (k + 1) - (βseq k - c₁ * log 2 - c₂ / βseq k)| ≤ C_rem * (1 + |log(βseq k)|)^p
    / (βseq k)^2` (`p : ℕ`), proving `m`-uniform `O(1 / √(β_cross / c₁))` terminal tracking of
    `faithfulTwoLoopTargetCenter F β_cross`. -/
theorem faithfulTwoLoop_polylog_drift_telescope
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (p : ℕ)
    {β_cross C_rem : ℝ}
    (hβc : max 2 (2 * faithfulOneLoopSlope F) ≤ β_cross)
    (hcap : polylogDriftEnvelopeConst F p C_rem /
      Real.sqrt (β_cross / faithfulOneLoopSlope F) ≤ (1 / 2 : ℝ) * faithfulOneLoopSlope F)
    (m : ℕ) (βseq : ℕ → ℝ)
    (h0 : βseq 0 = faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) m)
    (hstep : ∀ k < m,
      (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) (m - k) ≤ βseq k →
      |βseq (k + 1) - (βseq k - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ 2 * Real.log 2) / βseq k)| ≤
        max C_rem 0 * (1 + |Real.log (βseq k)|) ^ p / (βseq k) ^ 2) :
    |βseq m - faithfulTwoLoopTargetCenter F β_cross| ≤
      polylogDriftEnvelopeConst F p C_rem / Real.sqrt (β_cross / faithfulOneLoopSlope F) := by
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by
    unfold c₁ faithfulOneLoopSlope
    have hcR := F.hc_R_pos
    positivity
  have hβc_ge2 : 2 ≤ β_cross := (le_max_left _ _).trans hβc
  have hβc_slope : 2 * c₁ ≤ β_cross := (le_max_right _ _).trans hβc
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds_imcs
  have hd_pos : 0 < Real.log 2 := lt_trans (by norm_num) hd_lo
  let u : ℕ → ℝ := fun n ↦ β_cross / c₁ + (n : ℝ) * Real.log 2
  let B : ℕ → ℝ := fun n ↦ faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) n
  have href := (faithfulTwoLoop_step_drift_telescope F hβc_slope m).1
  have hu0_eq : u 0 = β_cross / c₁ := by dsimp [u]; simp
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hd_pos.le
    have h2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc_slope
    linarith
  have hB_ge : ∀ n : ℕ, max (c₁ * u n) β_cross ≤ B n := fun n ↦ by
    have hB_eq : B n = c₁ * u n + c₁ * (51 / 121 : ℝ) * Real.log (u n) := by
      dsimp [B, u]
      unfold faithfulTwoLoopBetaSchedule
      dsimp only
      rw [add_zero]
      have h1 : β_cross + (n : ℝ) * (c₁ * Real.log 2) =
          c₁ * (β_cross / c₁ + (n : ℝ) * Real.log 2) := by field_simp [hc₁.ne']
      linarith
    have hln : 0 < Real.log (u n) := Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have hpos2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u n) := mul_nonneg (by positivity) hln.le
    have hcu_ge : β_cross ≤ c₁ * u n := by
      dsimp [u]
      have h1 : c₁ * (β_cross / c₁ + (n : ℝ) * Real.log 2) =
          β_cross + c₁ * ((n : ℝ) * Real.log 2) := by field_simp [hc₁.ne']
      have hnn : 0 ≤ c₁ * ((n : ℝ) * Real.log 2) :=
        mul_nonneg hc₁.le (mul_nonneg (Nat.cast_nonneg n) hd_pos.le)
      linarith
    rw [hB_eq]
    exact max_le (by linarith) (by linarith)
  set M_err := polylogDriftEnvelopeConst F p C_rem
  have hM_nn : 0 ≤ M_err := by unfold M_err polylogDriftEnvelopeConst; positivity
  have hind : ∀ k ≤ m,
      |βseq k - B (m - k)| ≤ M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
    intro k
    induction k with
    | zero => intro _; dsimp [B]; simp [h0]
    | succ k ih =>
      intro hk1
      have hkm : k < m := Nat.lt_of_succ_le hk1
      have hprev := ih hkm.le
      set j := m - (k + 1)
      have hmj1 : m - k = j + 1 := by dsimp [j]; omega
      rw [hmj1] at hprev
      have hu_le : u 0 ≤ u (j + 1) := by
        dsimp [u]
        have : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_nonneg (Nat.cast_nonneg _) hd_pos.le
        linarith
      have hinv_le : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
          1 / Real.sqrt (β_cross / c₁) := by
        have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hu_ge2 0]))
            (Real.sqrt_le_sqrt hu_le)
        have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
        rw [← hu0_eq]; linarith
      have herr_half_c1 : |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ := by
        calc |βseq k - B (j + 1)|
            ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
          _ ≤ M_err * (1 / Real.sqrt (β_cross / c₁)) :=
              mul_le_mul_of_nonneg_left hinv_le hM_nn
          _ = M_err / Real.sqrt (β_cross / c₁) := mul_one_div _ _
          _ ≤ (1 / 2 : ℝ) * c₁ := hcap
      have hBj1_cu : c₁ * u (j + 1) ≤ B (j + 1) := (le_max_left _ _).trans (hB_ge (j + 1))
      have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
        have h1 : c₁ * 2 ≤ c₁ * u (j + 1) := mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
        linarith
      have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
        linarith [hBj1_ge2c, (abs_le.mp herr_half_c1).1]
      have hβ_ge1 : 1 ≤ βseq k := by
        have hBj1_ge2 : 2 ≤ B (j + 1) := hβc_ge2.trans ((le_max_right _ _).trans (hB_ge (j + 1)))
        linarith [hβ_half]
      have hrk := hstep k hkm (by rwa [hmj1])
      set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
      set Δs := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
      have huj1_eq : u (j + 1) = u j + Real.log 2 := by dsimp [u]; push_cast; ring
      have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
      have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) hBj1_cu
      have hβ_cu : (1 / 2 : ℝ) * c₁ * (u j + Real.log 2) ≤ βseq k := by
        have h1 : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ βseq k :=
          (mul_le_mul_of_nonneg_left hBj1_cu (by norm_num)).trans hβ_half
        rw [huj1_eq] at h1; linarith
      have hβ_pos : 0 < βseq k := lt_of_lt_of_le zero_lt_one hβ_ge1
      have hr_inv2 : 1 / u (j + 1) ^ 2 ≤ 4 * Δs := by
        have h := (inv_u_three_halves_le_four_diff (hu_ge2 j)).2
        rwa [← huj1_eq] at h
      have hlip : |c₂ * (1 / B (j + 1) - 1 / βseq k)| ≤ 4 * c₁ * Δs := by
        have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / βseq k) =
            c₂ * (βseq k - B (j + 1)) / (B (j + 1) * βseq k) := by
          field_simp [hBj1_pos.ne', hβ_pos.ne']
        rw [hdiff_eq, abs_div, abs_mul,
          abs_of_pos (by dsimp [c₂]; positivity : 0 < c₂),
          abs_of_pos (mul_pos hBj1_pos hβ_pos)]
        have hβ_cu' : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ βseq k := by rw [huj1_eq]; linarith
        have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * βseq k := by
          have hm := mul_le_mul hBj1_cu hβ_cu' (by positivity) hBj1_pos.le
          have halg : (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
              (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 := by ring
          linarith [halg]
        have hc2_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
          dsimp [c₂]
          have hm1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
          exact hm1.trans (by nlinarith [sq_nonneg c₁])
        have hnum : c₂ * |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
          have herr_c1 : |βseq k - B (j + 1)| ≤ c₁ := by linarith
          exact (mul_le_mul hc2_le herr_c1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hstep1 : c₂ * |βseq k - B (j + 1)| / (B (j + 1) * βseq k) ≤
            ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
            c₁ * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
        rw [hsimp] at hstep1
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hr_inv2 hc₁.le).trans_eq (by ring))
      have hpoly_step := (polylog_div_sq_le_inv_sqrt_diff p).2 hc₁ (hu_ge2 j) hβ_ge1 hβ_cu
      rw [← huj1_eq] at hpoly_step
      have hrem_bd : max C_rem 0 * (1 + |Real.log (βseq k)|) ^ p / (βseq k) ^ 2 ≤
          ((16 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) * Δs := by
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hpoly_step (le_max_right C_rem 0)).trans_eq (by ring)
      have hδB : |B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)| ≤ 4 * c₁ * Δs := href j
      set r_step := βseq (k + 1) - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)
      set δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
      have hdecomp : βseq (k + 1) - B j =
          (βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k) + r_step + δ_ref := by
        dsimp [r_step, δ_ref]; ring
      have htri : |βseq (k + 1) - B j| ≤
          |βseq k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / βseq k)| +
            |r_step| + |δ_ref| := by
        rw [hdecomp]
        linarith [abs_add_le
            ((βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k) + r_step) δ_ref,
          abs_add_le ((βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k)) r_step,
          abs_add_le (βseq k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / βseq k))]
      have hM_def : M_err =
          8 * c₁ + (16 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁) := rfl
      calc |βseq (k + 1) - B j|
          ≤ |βseq k - B (j + 1)| + M_err * Δs := by
              rw [hM_def]; linarith [htri, hlip, hrk, hrem_bd, hδB]
        _ ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
              linarith [hprev]
        _ = M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by dsimp [Δs]; ring
  have hm_bd := hind m le_rfl
  simp only [Nat.sub_self, hu0_eq] at hm_bd
  have hpos_um : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
  calc |βseq m - faithfulTwoLoopTargetCenter F β_cross|
      = |βseq m - B 0| := rfl
    _ ≤ M_err * (1 / Real.sqrt (β_cross / c₁) - 1 / Real.sqrt (u m)) := hm_bd
    _ ≤ M_err * (1 / Real.sqrt (β_cross / c₁)) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nn
    _ = M_err / Real.sqrt (β_cross / c₁) := mul_one_div _ _

private lemma exists_faithfulBetaCross_for_target
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_min β_target : ℝ} (hmin : 2 * faithfulOneLoopSlope F ≤ β_min)
    (htgt : faithfulTwoLoopTargetCenter F β_min ≤ β_target) :
    ∃ β_cross : ℝ, β_min ≤ β_cross ∧ faithfulTwoLoopTargetCenter F β_cross = β_target := by
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hmin_pos : 0 < β_min := by linarith
  have hdiv_ge2 : 2 ≤ β_min / c₁ := (le_div_iff₀ hc₁).mpr hmin
  set b_hi := max β_min β_target
  have hlo_le_hi : β_min ≤ b_hi := le_max_left _ _
  have hhi_div : 2 ≤ b_hi / c₁ := hdiv_ge2.trans (div_le_div_of_nonneg_right hlo_le_hi hc₁.le)
  have hlog_hi_pos : 0 < Real.log (b_hi / c₁) := Real.log_pos (by linarith)
  have hcenter_eq : ∀ x : ℝ, faithfulTwoLoopTargetCenter F x =
      x + c₁ * (51 / 121 : ℝ) * Real.log (x / c₁) := fun x ↦ by
    unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule
    simp [c₁]
  have hhi_ge : β_target ≤ faithfulTwoLoopTargetCenter F b_hi := by
    rw [hcenter_eq]
    have h1 : β_target ≤ b_hi := le_max_right _ _
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (b_hi / c₁) :=
      mul_nonneg (by positivity) hlog_hi_pos.le
    linarith
  have hcont : ContinuousOn (faithfulTwoLoopTargetCenter F) (Set.Icc β_min b_hi) := by
    rw [funext hcenter_eq]
    refine ContinuousOn.add continuousOn_id
      (continuousOn_const.mul (Real.continuousOn_log.comp
        (continuousOn_id.div_const c₁) fun x hx ↦ ?_))
    exact (div_pos (lt_of_lt_of_le hmin_pos hx.1) hc₁).ne'
  obtain ⟨β_cross, h_in, h_eq⟩ := intermediate_value_Icc hlo_le_hi hcont ⟨htgt, hhi_ge⟩
  exact ⟨β_cross, h_in.1, h_eq⟩

private lemma exists_upward_step_preimage
    {c₁ C_rem β_min : ℝ} {p : ℕ}
    (hc₁ : 0 < c₁)
    {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ s : ℕ, ContinuousOn (g s) (Set.Ici β_min))
    (hg_step : ∀ (s : ℕ) {β : ℝ}, β_min ≤ β →
      |g s β - (β - c₁ * Real.log 2 - ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / β)| ≤
        max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2)
    (s : ℕ) {y : ℝ}
    (hy_min : max 1 (max β_min (max (4 * c₁)
      (4 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p / (c₁ * Real.log 2)))) ≤ y) :
    ∃ x : ℝ, y + (3 / 4 : ℝ) * c₁ * Real.log 2 ≤ x ∧
      x ≤ y + 2 * c₁ * Real.log 2 ∧ g s x = y := by
  obtain ⟨hd_lo, _⟩ := log_two_bounds_imcs
  have hd_pos : 0 < Real.log 2 := lt_trans (by norm_num) hd_lo
  set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  set K_p := (2 * ((p + 1 : ℕ) : ℝ)) ^ p
  have hy_ge1 : 1 ≤ y := (le_max_left _ _).trans hy_min
  have hy_ge_bmin : β_min ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy_min
  have hy_ge4c : 4 * c₁ ≤ y :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_min
  have hy_ge_rem : 4 * max C_rem 0 * K_p / (c₁ * Real.log 2) ≤ y :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_min
  have herr_quarter : ∀ {β : ℝ}, y ≤ β →
      c₂ / β ≤ (1 / 4 : ℝ) * c₁ * Real.log 2 ∧
      max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2 ≤ (1 / 4 : ℝ) * c₁ * Real.log 2 := by
    intro β hβ
    have hβ_ge1 : 1 ≤ β := hy_ge1.trans hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
    have hβ_ge4c : 4 * c₁ ≤ β := hy_ge4c.trans hβ
    have hc2_bd : c₂ / β ≤ (1 / 4 : ℝ) * c₁ * Real.log 2 := by
      rw [div_le_iff₀ hβ_pos]
      dsimp [c₂]
      have hm_c1 : (4 * c₁) * (c₁ * Real.log 2) ≤ β * (c₁ * Real.log 2) :=
        mul_le_mul_of_nonneg_right hβ_ge4c (mul_pos hc₁ hd_pos).le
      linarith [hm_c1, mul_pos (sq_pos_of_pos hc₁) hd_pos]
    have hpoly := (polylog_div_sq_le_inv_sqrt_diff p).1 hβ_ge1
    have hsβ_ge1 : 1 ≤ Real.sqrt β := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ_ge1
    have hrem1 : max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2 ≤ max C_rem 0 * K_p / β := by
      have hm := mul_le_mul_of_nonneg_left hpoly (le_max_right C_rem 0)
      have hdiv1 : max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2 ≤
          (max C_rem 0 * (K_p * Real.sqrt β)) / β ^ 2 :=
        div_le_div_of_nonneg_right hm (sq_nonneg β)
      have hsb_le_b : Real.sqrt β ≤ β := by
        nlinarith [Real.sq_sqrt hβ_pos.le, hsβ_ge1]
      have hdiv2 : (max C_rem 0 * (K_p * Real.sqrt β)) / β ^ 2 ≤
          (max C_rem 0 * (K_p * β)) / β ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsb_le_b (by dsimp [K_p]; positivity))
            (le_max_right C_rem 0))
          (sq_nonneg β)
      have hsimp : (max C_rem 0 * (K_p * β)) / β ^ 2 = max C_rem 0 * K_p / β := by
        rw [sq]; field_simp [hβ_pos.ne']
      exact hdiv1.trans (hdiv2.trans_eq hsimp)
    have hrem2 : max C_rem 0 * K_p / β ≤ (1 / 4 : ℝ) * c₁ * Real.log 2 := by
      rw [div_le_iff₀ hβ_pos]
      have h1 : 4 * max C_rem 0 * K_p ≤ β * (c₁ * Real.log 2) :=
        (div_le_iff₀ (mul_pos hc₁ hd_pos)).mp (hy_ge_rem.trans hβ)
      linarith
    exact ⟨hc2_bd, hrem1.trans hrem2⟩
  set b_hi := y + 2 * c₁ * Real.log 2
  have hy_le_b : y ≤ b_hi := by dsimp [b_hi]; linarith [mul_pos hc₁ hd_pos]
  have hga : g s y ≤ y := by
    have hst := (abs_le.mp (hg_step s hy_ge_bmin)).2
    have hq := (herr_quarter le_rfl).2
    have hc2_nn : 0 ≤ c₂ / y := by
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
      dsimp [c₂]; positivity
    linarith [mul_pos hc₁ hd_pos]
  have hgb : y ≤ g s b_hi := by
    have hst := (abs_le.mp (hg_step s (hy_ge_bmin.trans hy_le_b))).1
    obtain ⟨hq1, hq2⟩ := herr_quarter hy_le_b
    dsimp [b_hi] at hst
    linarith [mul_pos hc₁ hd_pos]
  have hcont : ContinuousOn (g s) (Set.Icc y b_hi) :=
    (hg_cont s).mono fun z hz ↦ hy_ge_bmin.trans hz.1
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hy_le_b hcont ⟨hga, hgb⟩
  refine ⟨x, ?_, hx_mem.2, hx_eq⟩
  have hst := (abs_le.mp (hg_step s (hy_ge_bmin.trans hx_mem.1))).2
  have hq2 := (herr_quarter hx_mem.1).2
  have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hy_ge1) hx_mem.1
  have hc2_nn : 0 ≤ c₂ / x := by dsimp [c₂]; positivity
  rw [hx_eq] at hst
  linarith

private lemma exists_upward_bare_seq
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hd_pos : 0 < Real.log 2)
    {β_shoot_floor H_exit : ℝ} (hH : β_shoot_floor ≤ H_exit)
    {g : ℕ → ℝ → ℝ}
    (hstep_ex : ∀ (s : ℕ) {y : ℝ}, β_shoot_floor ≤ y →
      ∃ x : ℝ, y + (3 / 4 : ℝ) * c₁ * Real.log 2 ≤ x ∧
        x ≤ y + 2 * c₁ * Real.log 2 ∧ g s x = y) :
    ∃ β_bare : ℕ → ℝ,
      β_bare 0 = H_exit ∧
      (∀ s : ℕ, β_shoot_floor ≤ β_bare s) ∧
      (∀ s : ℕ,
        β_bare s + (3 / 4 : ℝ) * c₁ * Real.log 2 ≤ β_bare (s + 1) ∧
        β_bare (s + 1) ≤ β_bare s + 2 * c₁ * Real.log 2 ∧
        g s (β_bare (s + 1)) = β_bare s) := by
  let nextBeta : ℕ → {y : ℝ // β_shoot_floor ≤ y} → {y : ℝ // β_shoot_floor ≤ y} :=
    fun s y ↦
      let h := hstep_ex s y.2
      ⟨Classical.choose h, by
        have h1 := (Classical.choose_spec h).1
        have h2 : 0 ≤ (3 / 4 : ℝ) * c₁ * Real.log 2 := mul_nonneg (by positivity) hd_pos.le
        linarith [y.2]⟩
  let β_sub : ℕ → {y : ℝ // β_shoot_floor ≤ y} := Nat.rec ⟨H_exit, hH⟩ nextBeta
  refine ⟨fun s ↦ (β_sub s).1, rfl, fun s ↦ (β_sub s).2,
    fun s ↦ Classical.choose_spec (hstep_ex s (β_sub s).2)⟩

private lemma upward_delta_one_step_contraction
    {c₁ C_rem M_r M_tot : ℝ} {p : ℕ}
    (hc₁ : 0 < c₁) (hd_hi : Real.log 2 < 1)
    (hMr : M_r = (16 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁))
    (hMtot : M_tot = M_r + 4 * c₁)
    {u_s u_s1 β1 B0_s B0_1 g_val : ℝ}
    (hus2 : 2 ≤ u_s) (hus1_eq : u_s1 = u_s + Real.log 2)
    (hβ1_ge1 : 1 ≤ β1) (hB1_cu : c₁ * u_s1 ≤ B0_1)
    (hβ1_half_B1 : (1 / 2 : ℝ) * B0_1 ≤ β1)
    (hg_step_s : |g_val - (β1 - c₁ * Real.log 2 - ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / β1)| ≤
      max C_rem 0 * (1 + |Real.log β1|) ^ p / β1 ^ 2)
    (href_s : |B0_1 - B0_s - c₁ * Real.log 2 - ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / B0_1| ≤
      4 * c₁ * (1 / Real.sqrt u_s - 1 / Real.sqrt u_s1))
    {Δ_s Δ_s1 : ℝ}
    (hΔ_s : Δ_s = g_val - B0_s) (hΔ_s1 : Δ_s1 = β1 - B0_1) :
    let Δu := 1 / Real.sqrt u_s - 1 / Real.sqrt u_s1
    |Δ_s1| ≤ |Δ_s| + M_tot * Δu ∧
    (∀ {C_b : ℝ}, |Δ_s1| ≤ C_b → |Δ_s1 - Δ_s| ≤ (4 * C_b + M_tot) * Δu) := by
  intro Δu
  have hus1_pos : 0 < u_s1 := by linarith [hus2, Real.log_pos one_lt_two]
  have hβ1_pos : 0 < β1 := lt_of_lt_of_le zero_lt_one hβ1_ge1
  have hB1_pos : 0 < B0_1 := lt_of_lt_of_le (mul_pos hc₁ hus1_pos) hB1_cu
  have hβ1_cu1 : (1 / 2 : ℝ) * (c₁ * u_s1) ≤ β1 :=
    (mul_le_mul_of_nonneg_left hB1_cu (by norm_num)).trans hβ1_half_B1
  have hβ1_cu : (1 / 2 : ℝ) * c₁ * (u_s + Real.log 2) ≤ β1 := by
    rw [hus1_eq] at hβ1_cu1; linarith
  obtain ⟨c₂, hc₂_eq, hc₂_pos⟩ : ∃ c₂ : ℝ, c₂ = (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ∧ 0 < c₂ :=
    ⟨_, rfl, mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc₁)) (Real.log_pos one_lt_two)⟩
  let r_s := g_val - (β1 - c₁ * Real.log 2 - c₂ / β1)
  let δ_ref := B0_1 - B0_s - c₁ * Real.log 2 - c₂ / B0_1
  have hrs_bd : |r_s| ≤ M_r * Δu := by
    have h1 : |r_s| ≤ max C_rem 0 * (1 + |Real.log β1|) ^ p / β1 ^ 2 := by
      dsimp [r_s]; rw [hc₂_eq]; exact hg_step_s
    have h2 := (polylog_div_sq_le_inv_sqrt_diff p).2 hc₁ hus2 hβ1_ge1 hβ1_cu
    rw [← hus1_eq] at h2
    have h3 : max C_rem 0 * (1 + |Real.log β1|) ^ p / β1 ^ 2 ≤ M_r * Δu := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h2 (le_max_right C_rem 0)).trans_eq
        (by rw [hMr]; dsimp [Δu]; ring)
    exact h1.trans h3
  have hδ_bd : |δ_ref| ≤ 4 * c₁ * Δu := by dsimp [δ_ref, Δu]; rw [hc₂_eq]; exact href_s
  let α_s := c₂ / (β1 * B0_1)
  have hα_pos : 0 < α_s := div_pos hc₂_pos (mul_pos hβ1_pos hB1_pos)
  have hlin_id : (1 + α_s) * Δ_s1 = Δ_s - r_s - δ_ref := by
    dsimp [α_s, r_s, δ_ref]
    rw [hΔ_s, hΔ_s1]
    field_simp [hβ1_pos.ne', hB1_pos.ne']
    ring
  have habs_next : |Δ_s1| ≤ |Δ_s| + M_tot * Δu := by
    have h1 : (1 + α_s) * |Δ_s1| = |(1 + α_s) * Δ_s1| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + α_s)]
    have h2 : |Δ_s - r_s - δ_ref| ≤ |Δ_s| + |r_s| + |δ_ref| := by
      have ha : Δ_s - r_s - δ_ref = (Δ_s + (-r_s)) + (-δ_ref) := by ring
      rw [ha]
      linarith [abs_add_le (Δ_s + (-r_s)) (-δ_ref), abs_add_le Δ_s (-r_s),
        abs_neg r_s, abs_neg δ_ref]
    rw [hlin_id] at h1
    have hle1 : |Δ_s1| ≤ (1 + α_s) * |Δ_s1| :=
      le_mul_of_one_le_left (abs_nonneg Δ_s1) (by linarith)
    rw [hMtot]
    linarith [hle1, h1, h2, hrs_bd, hδ_bd]
  refine ⟨habs_next, fun {C_b} hCb ↦ ?_⟩
  have hdiff_id : Δ_s1 - Δ_s = -(α_s * Δ_s1) - r_s - δ_ref := by linarith [hlin_id]
  have hα_bd : α_s * |Δ_s1| ≤ 4 * C_b * Δu := by
    have hden : (1 / 2 : ℝ) * (c₁ * u_s1) ^ 2 ≤ β1 * B0_1 := by
      have hm := mul_le_mul hβ1_cu1 hB1_cu (by positivity) hβ1_pos.le
      have halg : ((1 / 2 : ℝ) * (c₁ * u_s1)) * (c₁ * u_s1) =
          (1 / 2 : ℝ) * (c₁ * u_s1) ^ 2 := by ring
      linarith [halg]
    have hc2_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
      rw [hc₂_eq]
      have hm1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
      have hm2 : (51 / 121 : ℝ) * c₁ ^ 2 * 1 ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
        linarith [sq_nonneg c₁]
      exact hm1.trans hm2
    have hα_u : α_s ≤ 1 / u_s1 ^ 2 := by
      dsimp [α_s]
      have hstep1 : c₂ / (β1 * B0_1) ≤
          ((1 / 2 : ℝ) * c₁ ^ 2) / ((1 / 2 : ℝ) * (c₁ * u_s1) ^ 2) :=
        (div_le_div_of_nonneg_right hc2_le (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      refine hstep1.trans_eq ?_
      field_simp [hc₁.ne', hus1_pos.ne']
    have hr_inv2 : 1 / u_s1 ^ 2 ≤ 4 * Δu := by
      have h := (inv_u_three_halves_le_four_diff hus2).2
      dsimp [Δu]
      rwa [← hus1_eq] at h
    calc α_s * |Δ_s1|
        ≤ (4 * Δu) * C_b :=
          mul_le_mul (hα_u.trans hr_inv2) hCb (abs_nonneg Δ_s1)
            ((by positivity : 0 ≤ 1 / u_s1 ^ 2).trans hr_inv2)
      _ = 4 * C_b * Δu := by ring
  have htri : |Δ_s1 - Δ_s| ≤ α_s * |Δ_s1| + |r_s| + |δ_ref| := by
    have ha : Δ_s1 - Δ_s = (-(α_s * Δ_s1) + (-r_s)) + (-δ_ref) := by linarith [hdiff_id]
    rw [ha]
    have habs_mul : |-(α_s * Δ_s1)| = α_s * |Δ_s1| := by
      rw [abs_neg, abs_mul, abs_of_pos hα_pos]
    linarith [abs_add_le (-(α_s * Δ_s1) + (-r_s)) (-δ_ref),
      abs_add_le (-(α_s * Δ_s1)) (-r_s), habs_mul, abs_neg r_s, abs_neg δ_ref]
  rw [hMtot]
  linarith [htri, hα_bd, hrs_bd, hδ_bd]

private lemma upward_schedule_offset_tendsto_zero
    {c₁ x₀ Δ_inf : ℝ} (hc₁ : 0 < c₁) (hd_pos : 0 < Real.log 2)
    (hx₀_4c : 4 * c₁ ≤ x₀)
    {Δ δβ_sc : ℕ → ℝ}
    (hΔ_quarter : ∀ m : ℕ, |Δ m| ≤ (1 / 4 : ℝ) * c₁)
    (hΔ_inf_bd : |Δ_inf| ≤ (1 / 4 : ℝ) * c₁)
    (hΔ_tend : Tendsto Δ atTop (𝓝 Δ_inf))
    (hδ_decomp : ∀ m : ℕ, δβ_sc m =
      (Δ m - Δ_inf) + c₁ * (51 / 121 : ℝ) *
        (Real.log (x₀ / c₁ + (m : ℝ) * Real.log 2) -
          Real.log ((x₀ + Δ_inf) / c₁ + (m : ℝ) * Real.log 2))) :
    2 * c₁ ≤ x₀ + Δ_inf ∧
    (∀ m : ℕ, -c₁ ≤ δβ_sc m) ∧
    Tendsto δβ_sc atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun m ↦ x₀ / c₁ + (m : ℝ) * Real.log 2
  let u_sc : ℕ → ℝ := fun m ↦ (x₀ + Δ_inf) / c₁ + (m : ℝ) * Real.log 2
  have hβ_sc₀_ge : 2 * c₁ ≤ x₀ + Δ_inf := by linarith [hx₀_4c, (abs_le.mp hΔ_inf_bd).1]
  have hu_ge4 : ∀ m : ℕ, 4 ≤ u m := fun m ↦ by
    dsimp [u]
    have h0 : 4 ≤ x₀ / c₁ := (le_div_iff₀ hc₁).mpr hx₀_4c
    have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hd_pos.le
    linarith
  have hu_sc_ge2 : ∀ m : ℕ, 2 ≤ u_sc m := fun m ↦ by
    dsimp [u_sc]
    have h0 : 2 ≤ (x₀ + Δ_inf) / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₀_ge
    have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hd_pos.le
    linarith
  have hδ_lo : ∀ m : ℕ, -c₁ ≤ δβ_sc m := fun m ↦ by
    have h1 : |Δ m - Δ_inf| ≤ (1 / 2 : ℝ) * c₁ :=
      (abs_sub _ _).trans (by linarith [hΔ_quarter m, hΔ_inf_bd])
    have hu_pos : 0 < u m := by linarith [hu_ge4 m]
    have husc_pos : 0 < u_sc m := by linarith [hu_sc_ge2 m]
    have hdiff_u : |u m - u_sc m| = |Δ_inf| / c₁ := by
      dsimp [u, u_sc]
      have hsub : x₀ / c₁ + (m : ℝ) * Real.log 2 -
          ((x₀ + Δ_inf) / c₁ + (m : ℝ) * Real.log 2) = -(Δ_inf / c₁) := by
        field_simp [hc₁.ne']; ring
      rw [hsub, abs_neg, abs_div, abs_of_pos hc₁]
    have hd4 : |Δ_inf| / c₁ ≤ 1 / 4 := (div_le_iff₀ hc₁).mpr (by linarith [hΔ_inf_bd])
    have hlog_diff : |Real.log (u m) - Real.log (u_sc m)| ≤ 1 / 4 := by
      rw [abs_le]
      constructor
      · have hl := Real.log_le_sub_one_of_pos (div_pos husc_pos hu_pos)
        rw [Real.log_div husc_pos.ne' hu_pos.ne'] at hl
        have h2 : u_sc m / u m - 1 = (u_sc m - u m) / u m := by field_simp [hu_pos.ne']
        have h3 : (u_sc m - u m) / u m ≤ (|Δ_inf| / c₁) / 2 := by
          have ha : u_sc m - u m ≤ |u m - u_sc m| := by rw [abs_sub_comm]; exact le_abs_self _
          rw [hdiff_u] at ha
          exact (div_le_div_of_nonneg_right ha hu_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) two_pos (by linarith [hu_ge4 m]))
        linarith
      · have hl := Real.log_le_sub_one_of_pos (div_pos hu_pos husc_pos)
        rw [Real.log_div hu_pos.ne' husc_pos.ne'] at hl
        have h2 : u m / u_sc m - 1 = (u m - u_sc m) / u_sc m := by field_simp [husc_pos.ne']
        have h3 : (u m - u_sc m) / u_sc m ≤ (|Δ_inf| / c₁) / 2 := by
          have ha : u m - u_sc m ≤ |u m - u_sc m| := le_abs_self _
          rw [hdiff_u] at ha
          exact (div_le_div_of_nonneg_right ha husc_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) two_pos (hu_sc_ge2 m))
        linarith
    have hterm2 : |c₁ * (51 / 121 : ℝ) * (Real.log (u m) - Real.log (u_sc m))| ≤
        (1 / 4 : ℝ) * c₁ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c₁ * (51 / 121 : ℝ))]
      have hm := mul_le_mul_of_nonneg_left hlog_diff (by positivity : 0 ≤ c₁ * (51 / 121 : ℝ))
      linarith [hm, hc₁]
    have habs_tot : |δβ_sc m| ≤ c₁ := by
      rw [hδ_decomp m]
      exact (abs_add_le _ _).trans (by linarith [h1, hterm2])
    exact (abs_le.mp habs_tot).1
  refine ⟨hβ_sc₀_ge, hδ_lo, ?_⟩
  have ht1 : Tendsto (fun m : ℕ ↦ Δ m - Δ_inf) atTop (𝓝 0) := by
    simpa using hΔ_tend.sub (tendsto_const_nhds (x := Δ_inf))
  have husc_top : Tendsto u_sc atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hd_pos tendsto_natCast_atTop_atTop)
  let Δc : ℝ := -Δ_inf / c₁
  have hdiv0 : Tendsto (fun m : ℕ ↦ Δc / u_sc m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop husc_top
  have hlog_tend : Tendsto (fun m : ℕ ↦ Real.log (1 + Δc / u_sc m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + Δc / u_sc m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv0
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at h2
  have ht2 := hlog_tend.const_mul (c₁ * (51 / 121 : ℝ))
  rw [mul_zero] at ht2
  have ht2' : Tendsto
      (fun m : ℕ ↦ c₁ * (51 / 121 : ℝ) * (Real.log (u m) - Real.log (u_sc m)))
      atTop (𝓝 0) := by
    refine ht2.congr' ?_
    filter_upwards [Filter.Eventually.of_forall hu_ge4,
      Filter.Eventually.of_forall hu_sc_ge2] with m hum husc
    have hu_pos : 0 < u m := by linarith
    have husc_pos : 0 < u_sc m := by linarith
    have hrat : u m / u_sc m = 1 + Δc / u_sc m := by
      have hsum : u m = u_sc m + Δc := by
        dsimp [u, u_sc, Δc]; field_simp [hc₁.ne']; ring
      rw [hsum]; field_simp [husc_pos.ne']
    rw [← Real.log_div hu_pos.ne' husc_pos.ne', hrat]
  have hsum := ht1.add ht2'
  rw [add_zero] at hsum
  exact hsum.congr fun m ↦ (hδ_decomp m).symm

/-- **`IMCS2c` (`upward_twoLoop_ivt_schedule_exact_exit`):**
    **Exact Upward 2-Loop IVT Shooting & `δβ_sc → 0` Schedule Theorem:**
    For any `F : FaithfulGaugeCarrier G d`, polylog degree `p : ℕ`, `C_rem : ℝ`, and sequence of
    continuous downward step maps `g : ℕ → ℝ → ℝ` on `Set.Ici β_min` with step defect
    `≤ C_rem * (1 + |log β|)^p / β^2`, there exists an explicit entrance threshold `β_shoot_floor`
    such that for EVERY target coarse coupling
    `H_exit ≥ faithfulTwoLoopTargetCenter F β_shoot_floor`,
    there exist `(β_sc₀, δβ_sc)` satisfying **all `Layer1UnbContract` schedule hypotheses** AND
    hitting `iterDownCoupling g m (faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m) = H_exit`
    **with zero terminal coupling error across every `m : ℕ`**. -/
theorem upward_twoLoop_ivt_schedule_exact_exit
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (p : ℕ) (C_rem β_min : ℝ)
    (g : ℕ → ℝ → ℝ)
    (hg_cont : ∀ s : ℕ, ContinuousOn (g s) (Set.Ici β_min))
    (hg_step : ∀ (s : ℕ) {β : ℝ}, β_min ≤ β →
      |g s β - (β - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ 2 * Real.log 2) / β)| ≤
        max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2) :
    ∃ β_shoot_floor : ℝ,
      max β_min (4 * faithfulOneLoopSlope F) ≤ β_shoot_floor ∧
      ∀ {H_exit : ℝ}, faithfulTwoLoopTargetCenter F β_shoot_floor ≤ H_exit →
        ∃ (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
          2 * faithfulOneLoopSlope F ≤ β_sc₀ ∧
          (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ_sc m) ∧
          Tendsto δβ_sc atTop (𝓝 0) ∧
          (∀ m : ℕ, H_exit ≤ faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m) ∧
          (∀ m : ℕ,
            iterDownCoupling g m (faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m) = H_exit) := by
  let c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds_imcs
  have hd_pos : 0 < Real.log 2 := lt_trans (by norm_num) hd_lo
  obtain ⟨M_r, hMr_eq, hMr_nn⟩ :
      ∃ M_r : ℝ, M_r = (16 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁) ∧
        0 ≤ M_r :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨M_tot, hMtot_eq, hMtot_nn⟩ : ∃ M_tot : ℝ, M_tot = M_r + 4 * c₁ ∧ 0 ≤ M_tot :=
    ⟨_, rfl, by linarith⟩
  obtain ⟨β_shoot_floor, hfl_ge1, hfl_bmin, hfl_4c, hfl_rem, hfl_M⟩ :
      ∃ β_shoot_floor : ℝ,
        1 ≤ β_shoot_floor ∧
        β_min ≤ β_shoot_floor ∧
        4 * c₁ ≤ β_shoot_floor ∧
        4 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p / (c₁ * Real.log 2) ≤ β_shoot_floor ∧
        c₁ * (4 * M_tot / c₁) ^ 2 ≤ β_shoot_floor := by
    refine ⟨max 1 (max β_min (max (4 * c₁)
      (max (4 * max C_rem 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p / (c₁ * Real.log 2))
        (c₁ * (4 * M_tot / c₁) ^ 2)))),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))),
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))⟩
  refine ⟨β_shoot_floor, max_le hfl_bmin hfl_4c, fun {H_exit} hH_exit ↦ ?_⟩
  obtain ⟨x₀, hx₀_ge, hx₀_center⟩ :=
    exists_faithfulBetaCross_for_target F (by linarith : 2 * c₁ ≤ β_shoot_floor) hH_exit
  have hx₀_div4 : 4 ≤ x₀ / c₁ := (le_div_iff₀ hc₁).mpr (hfl_4c.trans hx₀_ge)
  have hx₀_le_H : x₀ ≤ H_exit := by
    rw [← hx₀_center]
    unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hln : 0 < Real.log (x₀ / c₁) := Real.log_pos (by linarith)
    have hnn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (x₀ / c₁) :=
      mul_nonneg (by positivity) hln.le
    linarith
  have hstep_ex : ∀ (s : ℕ) {y : ℝ}, β_shoot_floor ≤ y →
      ∃ x : ℝ, y + (3 / 4 : ℝ) * c₁ * Real.log 2 ≤ x ∧
        x ≤ y + 2 * c₁ * Real.log 2 ∧ g s x = y := fun s {y} hy ↦
    exists_upward_step_preimage hc₁ hg_cont hg_step s
      (max_le (hfl_ge1.trans hy)
        (max_le (hfl_bmin.trans hy) (max_le (hfl_4c.trans hy) (hfl_rem.trans hy))))
  obtain ⟨β_bare, hβ0, hβ_fl, hβ_spec⟩ :=
    exists_upward_bare_seq hc₁ hd_pos (hx₀_ge.trans hx₀_le_H) hstep_ex
  have hβ_growth : ∀ s : ℕ, H_exit + (3 / 4 : ℝ) * (s : ℝ) * c₁ * Real.log 2 ≤ β_bare s := by
    intro s
    induction s with
    | zero => simp [hβ0]
    | succ s ih =>
      have h1 := (hβ_spec s).1
      push_cast; linarith
  have hiter_eq : ∀ m : ℕ, iterDownCoupling g m (β_bare m) = H_exit := by
    intro m
    induction m with
    | zero => exact hβ0
    | succ m ih =>
      unfold iterDownCoupling
      rw [(hβ_spec m).2.2, ih]
  let u : ℕ → ℝ := fun s ↦ x₀ / c₁ + (s : ℝ) * Real.log 2
  let B₀ : ℕ → ℝ := fun s ↦ faithfulTwoLoopBetaSchedule F x₀ (fun _ ↦ 0) s
  have hu_ge4 : ∀ s : ℕ, 4 ≤ u s := fun s ↦ by
    dsimp [u]
    have hs_nn : 0 ≤ (s : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg s) hd_pos.le
    linarith
  have hB₀_eq : ∀ s : ℕ, B₀ s = c₁ * u s + c₁ * (51 / 121 : ℝ) * Real.log (u s) := fun s ↦ by
    dsimp [B₀, u]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only; rw [add_zero]
    have h1 : x₀ + (s : ℝ) * (c₁ * Real.log 2) = c₁ * (x₀ / c₁ + (s : ℝ) * Real.log 2) := by
      field_simp [hc₁.ne']
    linarith
  have hB₀_ge_cu : ∀ s : ℕ, c₁ * u s ≤ B₀ s := fun s ↦ by
    rw [hB₀_eq s]
    have hln : 0 < Real.log (u s) := Real.log_pos (by linarith [hu_ge4 s])
    have hnn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u s) :=
      mul_nonneg (by positivity) hln.le
    linarith
  have hhalf_B₀_le : ∀ s : ℕ, (1 / 2 : ℝ) * B₀ s ≤ β_bare s := fun s ↦ by
    have hus : 0 < u s := by linarith [hu_ge4 s]
    have hln_le : Real.log (u s) ≤ u s := by linarith [Real.log_le_sub_one_of_pos hus]
    have hB_hi : B₀ s ≤ (3 / 2 : ℝ) * (c₁ * u s) := by
      rw [hB₀_eq s]
      have h1 := mul_le_mul_of_nonneg_left hln_le (by positivity : 0 ≤ c₁ * (51 / 121 : ℝ))
      have h2 : c₁ * (51 / 121 : ℝ) * u s ≤ (1 / 2 : ℝ) * (c₁ * u s) := by
        have hpos : 0 < c₁ * u s := mul_pos hc₁ hus
        linarith
      linarith
    have hcu_eq : c₁ * u s = x₀ + (s : ℝ) * c₁ * Real.log 2 := by
      dsimp [u]; field_simp [hc₁.ne']
    have hx₀_pos : 0 < x₀ := by linarith [hfl_4c, hx₀_ge]
    linarith [hB_hi, hcu_eq, hβ_growth s, hx₀_le_H, hx₀_pos]
  let Δ : ℕ → ℝ := fun s ↦ β_bare s - B₀ s
  have hΔ0 : Δ 0 = 0 := by
    dsimp [Δ, B₀]
    change β_bare 0 - faithfulTwoLoopTargetCenter F x₀ = 0
    rw [hβ0, hx₀_center, sub_self]
  have href := (faithfulTwoLoop_step_drift_telescope F
    (β_cross := x₀) (by linarith [hfl_4c, hx₀_ge]) 0).1
  have hstep_Δ : ∀ s : ℕ,
      let Δu := 1 / Real.sqrt (u s) - 1 / Real.sqrt (u (s + 1))
      |Δ (s + 1)| ≤ |Δ s| + M_tot * Δu ∧
      (∀ {C_b : ℝ}, |Δ (s + 1)| ≤ C_b →
        |Δ (s + 1) - Δ s| ≤ (4 * C_b + M_tot) * Δu) := fun s ↦
    upward_delta_one_step_contraction hc₁ hd_hi hMr_eq hMtot_eq
      (by linarith [hu_ge4 s]) (by dsimp [u]; push_cast; ring)
      (hfl_ge1.trans (hβ_fl (s + 1))) (hB₀_ge_cu (s + 1)) (hhalf_B₀_le (s + 1))
      (hg_step s (hfl_bmin.trans (hβ_fl (s + 1)))) (href s)
      (by rw [(hβ_spec s).2.2]) rfl
  have hΔ_tel : ∀ s : ℕ, |Δ s| ≤ M_tot * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u s)) := by
    intro s
    induction s with
    | zero => simp [hΔ0]
    | succ s ih => linarith [(hstep_Δ s).1]
  have hM_quarter : M_tot / Real.sqrt (x₀ / c₁) ≤ (1 / 4 : ℝ) * c₁ := by
    have h1 : c₁ * (4 * M_tot / c₁) ^ 2 ≤ x₀ := hfl_M.trans hx₀_ge
    have hdiv : (4 * M_tot / c₁) ^ 2 ≤ x₀ / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
    have hsq := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_sq (by positivity : 0 ≤ 4 * M_tot / c₁)] at hsq
    have hsx_pos : 0 < Real.sqrt (x₀ / c₁) := Real.sqrt_pos.mpr (by linarith [hx₀_div4])
    rw [div_le_iff₀ hsx_pos]
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 4 : ℝ) * c₁)
    calc M_tot = ((1 / 4 : ℝ) * c₁) * (4 * M_tot / c₁) := by field_simp [hc₁.ne']
      _ ≤ ((1 / 4 : ℝ) * c₁) * Real.sqrt (x₀ / c₁) := hm
      _ = (1 / 4 : ℝ) * c₁ * Real.sqrt (x₀ / c₁) := by ring
  have hΔ_quarter : ∀ s : ℕ, |Δ s| ≤ (1 / 4 : ℝ) * c₁ := fun s ↦ by
    have hu0 : u 0 = x₀ / c₁ := by dsimp [u]; simp
    have hus_nn : 0 ≤ 1 / Real.sqrt (u s) := by have := hu_ge4 s; positivity
    calc |Δ s|
        ≤ M_tot * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u s)) := hΔ_tel s
      _ ≤ M_tot * (1 / Real.sqrt (x₀ / c₁)) := by
          rw [hu0]; exact mul_le_mul_of_nonneg_left (by linarith) hMtot_nn
      _ = M_tot / Real.sqrt (x₀ / c₁) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hM_quarter
  let dΔ : ℕ → ℝ := fun s ↦ Δ (s + 1) - Δ s
  have hdΔ_summ : Summable dΔ := by
    let maj : ℕ → ℝ := fun s ↦ (c₁ + M_tot) * (1 / Real.sqrt (u s) - 1 / Real.sqrt (u (s + 1)))
    have hmaj_nn : ∀ s : ℕ, 0 ≤ maj s := fun s ↦ by
      dsimp [maj]
      have hle : u s ≤ u (s + 1) := by dsimp [u]; push_cast; linarith
      have hdiff : 0 ≤ 1 / Real.sqrt (u s) - 1 / Real.sqrt (u (s + 1)) := by
        have := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hu_ge4 s]))
          (Real.sqrt_le_sqrt hle)
        linarith
      exact mul_nonneg (by positivity) hdiff
    have hmaj_sum_le : ∀ n : ℕ, (∑ s ∈ Finset.range n, maj s) ≤
        (c₁ + M_tot) / Real.sqrt (u 0) := by
      intro n
      have htel : (∑ s ∈ Finset.range n, (1 / Real.sqrt (u s) - 1 / Real.sqrt (u (s + 1)))) =
          1 / Real.sqrt (u 0) - 1 / Real.sqrt (u n) := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      dsimp [maj]
      rw [← Finset.mul_sum, htel]
      have hun : 0 ≤ 1 / Real.sqrt (u n) := by have := hu_ge4 n; positivity
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_one_div _ _)
    refine Summable.of_norm_bounded (summable_of_sum_range_le hmaj_nn hmaj_sum_le) fun s ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := (hstep_Δ s).2 (hΔ_quarter (s + 1))
    dsimp [dΔ, maj]
    convert h1 using 2; ring
  set Δ_inf : ℝ := ∑' s : ℕ, dΔ s
  have hΔ_sum_eq : ∀ s : ℕ, (∑ k ∈ Finset.range s, dΔ k) = Δ s := by
    intro s
    induction s with
    | zero => simp [hΔ0]
    | succ s ih => rw [Finset.sum_range_succ, ih]; dsimp [dΔ]; ring
  have hΔ_tend : Tendsto Δ atTop (𝓝 Δ_inf) :=
    hdΔ_summ.hasSum.tendsto_sum_nat.congr hΔ_sum_eq
  have hΔ_inf_bd : |Δ_inf| ≤ (1 / 4 : ℝ) * c₁ :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hΔ_tend)
      (Filter.Eventually.of_forall hΔ_quarter)
  let β_sc₀ : ℝ := x₀ + Δ_inf
  let δβ_sc : ℕ → ℝ := fun m ↦ β_bare m - faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m
  have hsched_eq : ∀ m : ℕ, faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m = β_bare m := fun m ↦ by
    dsimp [δβ_sc]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    ring
  have hδ_decomp : ∀ m : ℕ, δβ_sc m =
      (Δ m - Δ_inf) + c₁ * (51 / 121 : ℝ) *
        (Real.log (x₀ / c₁ + (m : ℝ) * Real.log 2) -
          Real.log ((x₀ + Δ_inf) / c₁ + (m : ℝ) * Real.log 2)) := fun m ↦ by
    dsimp [δβ_sc, Δ, B₀, β_sc₀]
    unfold faithfulTwoLoopBetaSchedule
    ring
  obtain ⟨hβ_sc₀_ge, hδ_lo, hδ_zero⟩ :=
    upward_schedule_offset_tendsto_zero hc₁ hd_pos (hfl_4c.trans hx₀_ge) hΔ_quarter hΔ_inf_bd
      hΔ_tend hδ_decomp
  refine ⟨β_sc₀, δβ_sc, hβ_sc₀_ge, hδ_lo, hδ_zero,
    fun m ↦ by
      rw [hsched_eq m]
      have hnn : 0 ≤ (3 / 4 : ℝ) * (m : ℝ) * c₁ * Real.log 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hc₁.le) hd_pos.le
      linarith [hβ_growth m],
    fun m ↦ by rw [hsched_eq m, hiter_eq m]⟩

/-- **`IMCS2d` (`depthParam_twoLoop_ivt_shooting_exact_exit`):**
    General `m`-parameterized 2-loop IVT shooting theorem (accommodating depth-dependent transient
    `(c_rect, Φ_loc, K_long)` trajectories starting from bare Wilson at rung `m`): for every
    `H_exit` above threshold and every depth `m : ℕ`, produces `β_bare_m` within `(1 / 2) * c₁`
    of a fixed reference schedule hitting `G_m β_bare_m = H_exit` with zero terminal coupling
    spread (`G_N β_bare_N = H_exit = G_K β_bare_K`). -/
theorem depthParam_twoLoop_ivt_shooting_exact_exit
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (p : ℕ) (C_rem : ℝ)
    {β_floor : ℝ}
    (hfl : max 2 (max (2 * faithfulOneLoopSlope F)
      (faithfulOneLoopSlope F *
        (2 * polylogDriftEnvelopeConst F p C_rem / faithfulOneLoopSlope F) ^ 2)) ≤ β_floor)
    {H_exit : ℝ}
    (hH : faithfulTwoLoopTargetCenter F β_floor + (1 / 2 : ℝ) * faithfulOneLoopSlope F ≤ H_exit)
    (m : ℕ) (G_m : ℝ → ℝ)
    (hG_cont : ContinuousOn G_m
      (Set.Ici (faithfulTwoLoopBetaSchedule F β_floor (fun _ ↦ 0) m)))
    (hG_drift : ∀ {x : ℝ}, β_floor ≤ x →
      |G_m (faithfulTwoLoopBetaSchedule F x (fun _ ↦ 0) m) -
          faithfulTwoLoopTargetCenter F x| ≤
        polylogDriftEnvelopeConst F p C_rem / Real.sqrt (x / faithfulOneLoopSlope F)) :
    ∃ x_m : ℝ, β_floor ≤ x_m ∧
      G_m (faithfulTwoLoopBetaSchedule F x_m (fun _ ↦ 0) m) = H_exit ∧
      |faithfulTwoLoopTargetCenter F x_m - H_exit| ≤ (1 / 2 : ℝ) * faithfulOneLoopSlope F := by
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hfl_2c : 2 * c₁ ≤ β_floor :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hfl
  have hfl_cap : c₁ * (2 * polylogDriftEnvelopeConst F p C_rem / c₁) ^ 2 ≤ β_floor :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hfl
  have herr_le : ∀ {x : ℝ}, β_floor ≤ x →
      polylogDriftEnvelopeConst F p C_rem / Real.sqrt (x / c₁) ≤ (1 / 2 : ℝ) * c₁ := by
    intro x hx
    have hdiv : (2 * polylogDriftEnvelopeConst F p C_rem / c₁) ^ 2 ≤ x / c₁ :=
      (le_div_iff₀ hc₁).mpr (by linarith [hfl_cap, hx])
    have hM_nn : 0 ≤ 2 * polylogDriftEnvelopeConst F p C_rem / c₁ := by
      unfold polylogDriftEnvelopeConst; positivity
    have hsq := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_sq hM_nn] at hsq
    have hsx_pos : 0 < Real.sqrt (x / c₁) := Real.sqrt_pos.mpr
      (lt_of_lt_of_le zero_lt_two ((le_div_iff₀ hc₁).mpr (hfl_2c.trans hx)))
    rw [div_le_iff₀ hsx_pos]
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 2 : ℝ) * c₁)
    calc polylogDriftEnvelopeConst F p C_rem
        = ((1 / 2 : ℝ) * c₁) * (2 * polylogDriftEnvelopeConst F p C_rem / c₁) := by
            field_simp [hc₁.ne']
      _ ≤ ((1 / 2 : ℝ) * c₁) * Real.sqrt (x / c₁) := hm
      _ = (1 / 2 : ℝ) * c₁ * Real.sqrt (x / c₁) := by ring
  obtain ⟨x_lo, hx_lo_ge, hx_lo_eq⟩ := exists_faithfulBetaCross_for_target F hfl_2c
    (by linarith : faithfulTwoLoopTargetCenter F β_floor ≤ H_exit - (1 / 2 : ℝ) * c₁)
  obtain ⟨x_hi, hx_hi_ge, hx_hi_eq⟩ := exists_faithfulBetaCross_for_target F
    (hfl_2c.trans hx_lo_ge)
    (by linarith : faithfulTwoLoopTargetCenter F x_lo ≤ H_exit + (1 / 2 : ℝ) * c₁)
  let φ : ℝ → ℝ := fun x ↦ G_m (faithfulTwoLoopBetaSchedule F x (fun _ ↦ 0) m)
  have hsched_mono : ∀ {x y : ℝ}, β_floor ≤ x → x ≤ y →
      faithfulTwoLoopBetaSchedule F x (fun _ ↦ 0) m ≤
        faithfulTwoLoopBetaSchedule F y (fun _ ↦ 0) m := by
    intro x y hx hxy
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    obtain ⟨hd_lo, _⟩ := log_two_bounds_imcs
    have hux_pos : 0 < x / c₁ + (m : ℝ) * Real.log 2 := by
      have hx_pos : 0 < x := by linarith [hfl_2c, hx]
      have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg m) (lt_trans (by norm_num) hd_lo).le
      exact add_pos_of_pos_of_nonneg (div_pos hx_pos hc₁) hm_nn
    have hle_u : x / c₁ + (m : ℝ) * Real.log 2 ≤ y / c₁ + (m : ℝ) * Real.log 2 := by
      have h1 := div_le_div_of_nonneg_right hxy hc₁.le
      linarith
    have hlog_le := Real.log_le_log hux_pos hle_u
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c₁ * (51 / 121 : ℝ))
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc x_lo x_hi) := by
    have hB_cont : ContinuousOn (fun x ↦ faithfulTwoLoopBetaSchedule F x (fun _ ↦ 0) m)
        (Set.Icc x_lo x_hi) := by
      have hfun : (fun x ↦ faithfulTwoLoopBetaSchedule F x (fun _ ↦ 0) m) =
          fun x ↦ x + (m : ℝ) * (c₁ * Real.log 2) +
            c₁ * (51 / 121 : ℝ) * Real.log (x / c₁ + (m : ℝ) * Real.log 2) := by
        funext x; unfold faithfulTwoLoopBetaSchedule; simp [c₁]
      rw [hfun]
      refine (continuousOn_id.add continuousOn_const).add
        (continuousOn_const.mul (Real.continuousOn_log.comp
          ((continuousOn_id.div_const c₁).add continuousOn_const) fun x hx ↦ ?_))
      obtain ⟨hd_lo, _⟩ := log_two_bounds_imcs
      have hx_pos : 0 < x := by linarith [hfl_2c, hx_lo_ge, hx.1]
      have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg m) (lt_trans (by norm_num) hd_lo).le
      exact (add_pos_of_pos_of_nonneg (div_pos hx_pos hc₁) hm_nn).ne'
    exact hG_cont.comp hB_cont fun x hx ↦ hsched_mono le_rfl (hx_lo_ge.trans hx.1)
  have hφ_lo : φ x_lo ≤ H_exit := by
    have hd := (abs_le.mp (hG_drift hx_lo_ge)).2
    have he := herr_le hx_lo_ge
    dsimp [φ]; linarith [hx_lo_eq]
  have hφ_hi : H_exit ≤ φ x_hi := by
    have hd := (abs_le.mp (hG_drift (hx_lo_ge.trans hx_hi_ge))).1
    have he := herr_le (hx_lo_ge.trans hx_hi_ge)
    dsimp [φ]; linarith [hx_hi_eq]
  obtain ⟨x_m, hxm_mem, hxm_eq⟩ := intermediate_value_Icc hx_hi_ge hφ_cont ⟨hφ_lo, hφ_hi⟩
  have hxm_fl : β_floor ≤ x_m := hx_lo_ge.trans hxm_mem.1
  refine ⟨x_m, hxm_fl, hxm_eq, ?_⟩
  have hd := hG_drift hxm_fl
  change |φ x_m - faithfulTwoLoopTargetCenter F x_m| ≤ _ at hd
  rw [hxm_eq, abs_sub_comm] at hd
  exact hd.trans (herr_le hxm_fl)

/-! ## Section 3 (`IMCS3`): Volume-Free `2081` Site-Norm Contraction & Mandatory-Cover Descent -/

/-- Explicit coarse site-reblocking radius `2081` (`2080 + 1 = 5 * 416 + 1`) compensating the
    `16×` fine-versus-coarse site-density factor `|Site4D Nf| = 16 * |Site4D Nc|` so that
    `sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2)` contracts by `≤ 1 / 2` per dyadic step
    with **zero `16^s` and zero `M₀^4` volume factor**. -/
def sharpSiteReblockRadius : ℕ := 2081

private lemma card_site4D_double_eq_16_imcs
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
  have h1 : Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
    rw [← Fintype.card_congr (blockSiteEquiv hNf), Fintype.card_prod]
    have hb : Fintype.card (Fin 4 → Bool) = 16 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
    rw [hb, mul_comm]
  exact_mod_cast h1

private instance instNeZeroBoxHalfIMCS (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullIMCS (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroDyadicTorusSeqIMCS (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicTorusSeq N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicTorusSeq N₀ k μ) := instNeZeroDyadicTorusSeqIMCS N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicTorusSeq N₀ k μ))⟩

/-- **`IMCS3a` (`sharpSite_reblock_sitePolymerNorm_half_contract`):**
    At `sharpSiteReblockRadius = 2081` (`r₀ = 2080`), `reblockPolymerActivity` contracts
    `polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)` by `≤ 1 / 32` and therefore contracts
    the volume-normalized `sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2)` by `16 * (1 / 32) =
    1 / 2` across every doubled 4D torus `Nf = 2 * Nc`, completely eliminating `16^s` volume growth.
-/
theorem sharpSite_reblock_sitePolymerNorm_half_contract
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (K_old : Finset (Site4D Nf) → ℝ) :
    5 * Real.log 2 ≤ (2080 : ℝ) * (sharpNonTreeCTRate aBlockUV / 2) ∧
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D Nc)
        (reblockPolymerActivity hNf sharpSiteReblockRadius K_old) ≤
      (1 / 32 : ℝ) *
        polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D Nf) K_old ∧
    sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) Nc
        (reblockPolymerActivity hNf sharpSiteReblockRadius K_old) ≤
      (1 / 2 : ℝ) *
        sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) Nf K_old := by
  set κ := sharpNonTreeCTRate aBlockUV / 2
  have h416 := (sharpNonTree_reblock_banach_half_contract hNf K_old).1
  have h2080 : 5 * Real.log 2 ≤ (2080 : ℝ) * κ := by
    dsimp [κ]; linarith [h416]
  have hκ_nn : 0 ≤ κ := by
    have h := sharpNonTreeCTRate_aBlockUV_ge.1
    dsimp [κ]; linarith
  have hraw := (reblockPolymerActivity_banach_contract_general hNf hκ_nn 2080 K_old).1
  have hexp_32 : Real.exp (-(2080 : ℝ) * κ) ≤ 1 / 32 := by
    have hle : Real.exp (-(2080 : ℝ) * κ) ≤ Real.exp (-(5 * Real.log 2)) :=
      Real.exp_le_exp.mpr (by linarith [h2080])
    have heq : Real.exp (-(5 * Real.log 2)) = 1 / 32 := by
      have h1 : -(5 * Real.log 2) = (5 : ℕ) * (-Real.log 2) := by push_cast; ring
      rw [h1, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    exact hle.trans_eq heq
  have hrad : (2080 : ℕ) + 1 = sharpSiteReblockRadius := rfl
  rw [hrad] at hraw
  have hbanach_32 : polymerBanachNorm κ (torusSpan4D Nc)
      (reblockPolymerActivity hNf sharpSiteReblockRadius K_old) ≤
      (1 / 32 : ℝ) * polymerBanachNorm κ (torusSpan4D Nf) K_old :=
    hraw.trans (mul_le_mul_of_nonneg_right hexp_32
      (polymerBanachNorm_nonneg κ (torusSpan4D Nf) K_old))
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D Nc) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq := card_site4D_double_eq_16_imcs hNf
  have hsite : sitePolymerNorm κ Nc
      (reblockPolymerActivity hNf sharpSiteReblockRadius K_old) ≤
      (1 / 2 : ℝ) * sitePolymerNorm κ Nf K_old := by
    unfold sitePolymerNorm
    rw [hcard_eq]
    calc (1 / (Fintype.card (Site4D Nc) : ℝ)) *
          polymerBanachNorm κ (torusSpan4D Nc)
            (reblockPolymerActivity hNf sharpSiteReblockRadius K_old)
        ≤ (1 / (Fintype.card (Site4D Nc) : ℝ)) *
            ((1 / 32 : ℝ) * polymerBanachNorm κ (torusSpan4D Nf) K_old) :=
          mul_le_mul_of_nonneg_left hbanach_32 (by positivity)
      _ = (1 / 2 : ℝ) *
            ((1 / (16 * (Fintype.card (Site4D Nc) : ℝ))) *
              polymerBanachNorm κ (torusSpan4D Nf) K_old) := by
          field_simp [hcard_pos.ne']
          ring
  exact ⟨h2080, hbanach_32, hsite⟩

private lemma torusSpan4D_shift_eq_imcs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (Γ : Finset (Site4D N)) (v : Site4D N) :
    torusSpan4D N (Γ.image (· + v)) = torusSpan4D N Γ := by
  have hp_sh : ∀ x y : Site4D N, torusPairDist4D (x + v) (y + v) = torusPairDist4D x y := by
    intro x y
    unfold torusPairDist4D
    refine Finset.sup_congr rfl fun μ _ ↦ ?_
    let n := N μ
    let u₁ := x μ; let u₂ := y μ; let w := v μ
    have hdiff1 : ((u₁ + w) - (u₂ + w)) = u₁ - u₂ := by abel
    have hdiff2 : ((u₂ + w) - (u₁ + w)) = u₂ - u₁ := by abel
    have htd_eq : ∀ a b : ZMod n,
        torusTimeDist n a.val b.val = min (a - b).val (b - a).val := by
      intro a b
      have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
      by_cases hab : a = b
      · subst hab; unfold torusTimeDist; rw [Nat.dist_self, sub_self, ZMod.val_zero]; omega
      · have hba_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
        have hsum_n : (a - b).val + (b - a).val = n := by
          have hneg : b - a = -(a - b) := by abel
          have hpos : 0 < (a - b).val :=
            Nat.pos_of_ne_zero fun h ↦ hba_ne ((ZMod.val_eq_zero (a - b)).mp h)
          have hlt := ZMod.val_lt (a - b)
          rw [hneg, ZMod.neg_val' (a - b), Nat.mod_eq_of_lt (by omega)]
          omega
        by_cases hle : b.val ≤ a.val
        · have hv1 : (a - b).val = a.val - b.val := by
            have heq : ((a.val - b.val : ℕ) : ZMod n) = a - b := by
              rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← heq, ZMod.val_natCast_of_lt (by omega)]
          unfold torusTimeDist Nat.dist; omega
        · have hv2 : (b - a).val = b.val - a.val := by
            have heq : ((b.val - a.val : ℕ) : ZMod n) = b - a := by
              rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← heq, ZMod.val_natCast_of_lt (by omega)]
          unfold torusTimeDist Nat.dist; omega
    change torusTimeDist n (u₁ + w).val (u₂ + w).val = torusTimeDist n u₁.val u₂.val
    rw [htd_eq, htd_eq, hdiff1, hdiff2]
  unfold torusSpan4D
  apply le_antisymm
  · refine Finset.sup_le fun ⟨p1, p2⟩ hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp2
    rw [hp_sh x y]
    exact Finset.le_sup (f := fun q : Site4D N × Site4D N ↦ torusPairDist4D q.1 q.2)
      (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · refine Finset.sup_le fun ⟨x, y⟩ hq ↦ ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    rw [← hp_sh x y]
    exact Finset.le_sup (f := fun p : Site4D N × Site4D N ↦ torusPairDist4D p.1 p.2)
      (b := (x + v, y + v))
      (Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem (fun z ↦ z + v) hq1,
         Finset.mem_image_of_mem (fun z ↦ z + v) hq2⟩)

/-- **`IMCS3b` (`sitePolymerNorm_le_origin_pinned_banach`):**
    Welds `ISCC2e` (`kp_localRange_pinned_banach_le`) directly into `sitePolymerNorm`: for every
    shift-invariant polymer map `K : Finset (Site4D N) → ℝ` with `K ∅ = 0`, `sitePolymerNorm κ N K`
    is bounded by the `0`-pinned Banach sum `polymerBanachNorm κ (torusSpan4D N) (fun Γ ↦ if 0 ∈ Γ
    then K Γ else 0)` with **zero `|Site4D N|` volume factor**. -/
theorem sitePolymerNorm_le_origin_pinned_banach
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (κ : ℝ)
    (K : Finset (Site4D N) → ℝ)
    (hK0 : K ∅ = 0)
    (hshift : ∀ (v : Site4D N) (Γ : Finset (Site4D N)), |K (Γ.image (· + v))| = |K Γ|) :
    sitePolymerNorm κ N K ≤
      polymerBanachNorm κ (torusSpan4D N)
        (fun Γ ↦ if (0 : Site4D N) ∈ Γ then K Γ else 0) := by
  let w (Γ : Finset (Site4D N)) : ℝ := |K Γ| * Real.exp (κ * (torusSpan4D N Γ : ℝ))
  have hw_nn : ∀ Γ, 0 ≤ w Γ := fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hw0 : w ∅ = 0 := by dsimp [w]; rw [hK0, abs_zero, zero_mul]
  have hw_shift : ∀ (v : Site4D N) (Γ : Finset (Site4D N)),
      w (Γ.image (· + v)) = w Γ := fun v Γ ↦ by
    dsimp [w]; rw [hshift v Γ, torusSpan4D_shift_eq_imcs Γ v]
  have hterm_le : ∀ Γ : Finset (Site4D N), w Γ ≤ ∑ x : Site4D N, (if x ∈ Γ then w Γ else 0) := by
    intro Γ
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    by_cases hne : Γ = ∅
    · subst hne; simp [hw0]
    · have hcard : (1 : ℝ) ≤ (Γ.card : ℝ) :=
        Nat.one_le_cast.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc w Γ = 1 * w Γ := (one_mul _).symm
        _ ≤ (Γ.card : ℝ) * w Γ := mul_le_mul_of_nonneg_right hcard (hw_nn Γ)
  have hsum_le : polymerBanachNorm κ (torusSpan4D N) K ≤
      ∑ x : Site4D N, ∑ Γ : Finset (Site4D N), (if x ∈ Γ then w Γ else 0) := by
    rw [← Finset.sum_comm]
    exact Finset.sum_le_sum fun Γ _ ↦ hterm_le Γ
  let P0 : ℝ :=
    polymerBanachNorm κ (torusSpan4D N) (fun Γ ↦ if (0 : Site4D N) ∈ Γ then K Γ else 0)
  have hx_eq : ∀ x : Site4D N,
      (∑ Γ : Finset (Site4D N), (if x ∈ Γ then w Γ else 0)) = P0 := by
    intro x
    have hP0_eq : P0 = ∑ Γ : Finset (Site4D N), (if (0 : Site4D N) ∈ Γ then w Γ else 0) := by
      unfold P0 polymerBanachNorm
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      by_cases h0 : (0 : Site4D N) ∈ Γ <;> simp [h0, w]
    rw [hP0_eq]
    let eShift : Finset (Site4D N) ≃ Finset (Site4D N) :=
      { toFun := fun Γ ↦ Γ.image (· + (-x))
        invFun := fun Γ ↦ Γ.image (· + x)
        left_inv := fun Γ ↦ by
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
          · intro hy; exact ⟨y + (-x), ⟨y, hy, rfl⟩, by abel⟩
        right_inv := fun Γ ↦ by
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
          · intro hy; exact ⟨y + x, ⟨y, hy, rfl⟩, by abel⟩ }
    refine Fintype.sum_equiv eShift _ _ fun Γ ↦ ?_
    have hmem : (0 : Site4D N) ∈ eShift Γ ↔ x ∈ Γ := by
      change (0 : Site4D N) ∈ Γ.image (· + (-x)) ↔ x ∈ Γ
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hy0⟩
        have hyeq : y = x := by
          calc y = (y + (-x)) + x := by abel
            _ = 0 + x := by rw [hy0]
            _ = x := zero_add x
        rwa [← hyeq]
      · intro hx; exact ⟨x, hx, by abel⟩
    have hw_eq : w (eShift Γ) = w Γ := hw_shift (-x) Γ
    by_cases hxΓ : x ∈ Γ
    · simp only [hxΓ, hmem.mpr hxΓ, ↓reduceIte, hw_eq]
    · simp only [hxΓ, mt hmem.mp hxΓ, ↓reduceIte]
  simp_rw [hx_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold sitePolymerNorm
  calc (1 / (Fintype.card (Site4D N) : ℝ)) * polymerBanachNorm κ (torusSpan4D N) K
      ≤ (1 / (Fintype.card (Site4D N) : ℝ)) * ((Fintype.card (Site4D N) : ℝ) * P0) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = P0 := by field_simp [hcard_pos.ne']

/-- **`IMCS3c` (`MandatoryCoverWrappingExitTube` — `#168` Conclusion 1):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) `M₀⁴`-free
    wrapping-only general-amplitude exit predicate on `CoupledL1SchurTheory G r₀ M₀`: non-wrapping
    bad-cell + small-field covering clusters (`SPLR4`) enter `Φ_loc` (`|Φ_loc| ≤ B_Φ`), while
    `(E_lf_h, E_lf_f)` hold strictly torus-wrapping remainders (`≤ 1 / 5120`, `≤ 1 / 2560`). -/
structure MandatoryCoverWrappingExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (r₀ : ℕ) (β_hi C_rect B_Φ : ℝ) {M₀ : ℕ} [NeZero M₀]
    (T : CoupledL1SchurTheory G r₀ M₀) : Prop where
  hβ_bd : |T.β_eff| ≤ β_hi
  hrect_bd : |T.c_rect| ≤ C_rect
  hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ B_Φ
  hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560
  hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
    (1 / 5120 : ℝ) * (T.z_half * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
      (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
    (1 / 2560 : ℝ) * (T.z_half ^ 2 * dressedPartition4D G T.s_plaq T.β_eff T.c_rect
      (boxFull4D M₀) (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))

/-- **`IMCS3d` (`inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube`):**
    Bridges `ISCC3` (`InGeneralAmplitudeCoupledTube` at `(1 / 2560, 1 / 5120)`) to
    `MandatoryCoverWrappingExitTube`, proves `|theoryDefect - dressedSwapDefect4D| ≤ 1 / 160`
    directly from `MandatoryCoverWrappingExitTube`, and proves two-sided bare-Wilson admission vs
    `ColdClassHotWilsonGuard4D` hot bare-Wilson exclusion for every `F : FaithfulGaugeCarrier G d`.
-/
theorem inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) {β_lo β_hi C_rect B_Φ : ℝ}
    (hβ_lo : 0 ≤ β_lo) (hcr : 0 ≤ C_rect) (hBΦ : 0 ≤ B_Φ)
    (M₀ : ℕ) [NeZero M₀] :
    (∀ T : CoupledL1SchurTheory G r₀ M₀,
      InGeneralAmplitudeCoupledTube G r₀ β_lo β_hi C_rect B_Φ (1 / 2560) (1 / 5120) T →
      MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T) ∧
    (∀ T : CoupledL1SchurTheory G r₀ M₀,
      MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T →
      |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
          dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
            (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160) ∧
    (∀ {β : ℝ}, β_lo ≤ β → β ≤ β_hi →
      ∃ T : CoupledL1SchurTheory G r₀ M₀,
        T.sideTheory = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∧
        T.s_plaq = F.wilsonPlaq ∧
        MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T) ∧
    (∃ β_hot : ℝ, ∀ β : ℝ, β_hot < β → 0 ≤ β →
      ¬ ∃ T : CoupledL1SchurTheory G r₀ M₀,
          T.sideTheory = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∧
          T.s_plaq = F.wilsonPlaq ∧
          MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T) := by
  have hbridge : ∀ T : CoupledL1SchurTheory G r₀ M₀,
      InGeneralAmplitudeCoupledTube G r₀ β_lo β_hi C_rect B_Φ (1 / 2560) (1 / 5120) T →
      MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T := fun T ht ↦
    { hβ_bd := abs_le.mpr ⟨by linarith [hβ_lo, ht.hβ_lo, ht.hβ_hi], ht.hβ_hi⟩
      hrect_bd := ht.hrect_bd
      hΦ_bd := ht.hΦ_bd
      hRw_h_bd := ht.hRw_h_bd
      hRw_f_bd := fun V ↦ (ht.hRw_f_bd V).trans_eq (by norm_num)
      hElf_h_l1 := ht.hElf_h_l1
      hElf_f_l1 := ht.hElf_f_l1.trans_eq (by ring) }
  have hclose : ∀ T : CoupledL1SchurTheory G r₀ M₀,
      MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T →
      |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
          dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
            (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160 := by
    intro T ht
    have hosc_triv : Aperanton.Measure.OscBound T.Φ_loc (fun _ ↦ 2 * max B_Φ 0) := by
      intro j p g₁ g₂
      have h1 := ht.hΦ_bd (Function.update p j g₁)
      have h2 := ht.hΦ_bd (Function.update p j g₂)
      have hm1 : B_Φ ≤ max B_Φ 0 := le_max_left _ _
      exact (abs_sub _ _).trans (by linarith)
    have htube_gen : InGeneralAmplitudeCoupledTube G r₀ (-β_hi) β_hi C_rect (max B_Φ 0)
        (1 / 2560) (1 / 5120) T :=
      { hβ_lo := (abs_le.mp ht.hβ_bd).1
        hβ_hi := (abs_le.mp ht.hβ_bd).2
        hrect_bd := ht.hrect_bd
        hΦ_bd := fun p ↦ (ht.hΦ_bd p).trans (le_max_left _ _)
        hΦ_osc := hosc_triv
        hRw_h_bd := ht.hRw_h_bd
        hRw_f_bd := fun V ↦ (ht.hRw_f_bd V).trans_eq (by norm_num)
        hElf_h_l1 := ht.hElf_h_l1
        hElf_f_l1 := ht.hElf_f_l1.trans_eq (by ring) }
    have hd := generalAmplitudeTube_defect_close_to_dressed G
      (by norm_num : (0 : ℝ) ≤ 1 / 2560) (by norm_num : (0 : ℝ) ≤ 1 / 5120)
      (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 4) T htube_gen
    exact hd.1.trans hd.2
  have hguard := generalAmplitudeFaithfulBall_two_sided_wilson_guard G F r₀
    (β_lo := β_lo) (β_hi := β_hi) hβ_lo hcr hBΦ (η_wrap := 1 / 2560) (η_l1 := 1 / 5120)
    (by norm_num) (by norm_num) (by norm_num) M₀
  refine ⟨hbridge, hclose, fun {β} hlo hhi ↦ ?_, ?_⟩
  · obtain ⟨T, hS, hsp, htb⟩ := hguard.1 hlo hhi
    exact ⟨T, hS, hsp, hbridge T htb⟩
  · let b_max : ℝ := max β_hi 0
    let M_ceil : ℝ := 1 / 160 +
      32 * (M₀ : ℝ) ^ 4 * (6 * (d : ℝ) * b_max + 12 * (d : ℝ) * C_rect + B_Φ)
    let B_set : Set (GradedBridgeReduction4D.SideTheory G) :=
      {S | ∃ T : CoupledL1SchurTheory G r₀ M₀,
        T.sideTheory = S ∧ T.s_plaq = F.wilsonPlaq ∧
        MandatoryCoverWrappingExitTube G r₀ β_hi C_rect B_Φ T}
    refine faithful_exists_threshold_wilsonTheory_notMem_of_defect_le F
      (M := M₀) (C := M_ceil) (𝒜 := B_set) ?_
    rintro S ⟨T, rfl, hsT, ht⟩
    have hcl := hclose T ht
    have hd0 : dressedSwapDefect4D G F.wilsonPlaq 0 0 M₀
        (localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)))
        (localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ))) = 0 := by
      have hZ1 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
          dressedPartition4D G F.wilsonPlaq 0 0 N
            (localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ))) = 1 := by
        intro N _
        unfold dressedPartition4D dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D
          symanzikPolymerTilt localPatchAction4D
        simp
      unfold dressedSwapDefect4D
      rw [hZ1 (boxHalf4D M₀), hZ1 (boxFull4D M₀), Real.log_one]
      ring
    have hlip := dressedSwapDefect4D_lipschitz_in_params G F.continuous_wilsonPlaq
      (abs_charPlaq_le_dim G F.rep) T.β_eff T.c_rect 0 0 T.hΦ_cont continuous_const
      (Φ₂ := fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ))
      (δ_Φ := B_Φ) (fun p ↦ by rw [sub_zero]; exact ht.hΦ_bd p) M₀
    rw [hsT] at hcl
    rw [hd0, sub_zero, sub_zero, sub_zero] at hlip
    have hβ_le : |T.β_eff| ≤ b_max := ht.hβ_bd.trans (le_max_left _ _)
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hM4_nn : 0 ≤ 32 * (M₀ : ℝ) ^ 4 := by positivity
    have h6d_nn : (0 : ℝ) ≤ 6 * (d : ℝ) := by positivity
    have h12d_nn : (0 : ℝ) ≤ 12 * (d : ℝ) := by positivity
    have hmon : 32 * (M₀ : ℝ) ^ 4 * (6 * (d : ℝ) * |T.β_eff| + 12 * (d : ℝ) * |T.c_rect| + B_Φ) ≤
        32 * (M₀ : ℝ) ^ 4 * (6 * (d : ℝ) * b_max + 12 * (d : ℝ) * C_rect + B_Φ) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hβ_le h6d_nn)
            (mul_le_mul_of_nonneg_left ht.hrect_bd h12d_nn))
          (le_refl B_Φ))
        hM4_nn
    dsimp [M_ceil]
    linarith [(abs_le.mp hcl).2, (abs_le.mp hlip).2, hmon]

private lemma sitePolymerNorm_triangle_imcs
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (κ : ℝ) (K₁ K₂ : Finset (Site4D N) → ℝ) :
    sitePolymerNorm κ N (fun Γ ↦ K₁ Γ + K₂ Γ) ≤
      sitePolymerNorm κ N K₁ + sitePolymerNorm κ N K₂ := by
  unfold sitePolymerNorm
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (polymerBanachNorm_triangle κ (torusSpan4D N) K₁ K₂) (by positivity)

/-- **`IMCS3e` (`multiscale_mandatoryCover_from_bareWilson_descent`):**
    **4-Channel `m`-Step Downward Mandatory-Cover Descent from Bare Wilson**
    (zero continuity hypothesis on witness trajectories):
    Starting at bare Wilson at rung `m` (`β_rung m = faithfulTwoLoopBetaSchedule F β_cross 0 m`,
    `c_rect_rung m = 0`, `Φ_rung m = 0`, `K_long m = 0`, `E_rung m = 0`) and descending to `s = 0`:
    1. `β_rung 0` lands within `O(1 / √(β_cross / c₁))` (`≤ (1 / 2) * c₁`) of
       `faithfulTwoLoopTargetCenter F β_cross` with `(1 / 2) * B(β_cross, s) ≤ β_rung s`;
    2. `c_rect_rung` contracts by `1 / 4` per step to
       `|c_rect_rung 0| ≤ (8 / 3) * C_rect / β_cross`;
    3. `Φ_rung 0` accumulates summable `O((1 + |log β_s|)^p / β_s^2)` increments (`M₀`- and `m`-
       uniform) while `K_long 0` contracts in volume-free `sitePolymerNorm` at
       `sharpSiteReblockRadius = 2081` to `≤ 2 * δ_site_max`;
    4. `E_rung 0` pushes forward under `CSXD1b` (`stapledBlockKer_l1_pushforward_le`) + `ISCC1c`
       (`dyadic_wrapping_remainder_superexp_decay`) to `≤ |Site4D N₀| * C_wrap *
       exp(-κ_wrap * M₀ / 2) / (1 - exp(-2))` uniformly in `m : ℕ`. -/
theorem multiscale_mandatoryCover_from_bareWilson_descent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)]
    {r_exit m p : ℕ} {M₀ : ℕ}
    {β_cross C_rem C_rect_gen C_short δ_site_max C_wrap κ_wrap : ℝ}
    (hβc : max 2 (2 * faithfulOneLoopSlope F) ≤ β_cross)
    (hcap : polylogDriftEnvelopeConst F p C_rem /
      Real.sqrt (β_cross / faithfulOneLoopSlope F) ≤ (1 / 2 : ℝ) * faithfulOneLoopSlope F)
    (hδ_site : 0 ≤ δ_site_max)
    (hwrap_cond : 8 * Real.log 2 ≤ κ_wrap * (M₀ : ℝ))
    (β_rung c_rect_rung : ℕ → ℝ)
    (hβ_top : β_rung m = faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) m)
    (hβ_step : ∀ s < m,
      (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) (s + 1) ≤ β_rung (s + 1) →
      |β_rung s - (β_rung (s + 1) - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ 2 * Real.log 2) / β_rung (s + 1))| ≤
        max C_rem 0 * (1 + |Real.log (β_rung (s + 1))|) ^ p / (β_rung (s + 1)) ^ 2)
    (hcr_top : c_rect_rung m = 0)
    (hcr_step : ∀ s < m,
      |c_rect_rung s - (1 / 4 : ℝ) * c_rect_rung (s + 1)| ≤ max C_rect_gen 0 / β_rung (s + 1))
    (Φ_rung : ℕ → (PatchLinkIdx r_exit → G) → ℝ)
    (hΦ_top : Φ_rung m = 0)
    (hΦ_step : ∀ s < m, ∀ p_cfg : PatchLinkIdx r_exit → G,
      |Φ_rung s p_cfg - Φ_rung (s + 1) p_cfg| ≤
        max C_short 0 * (1 + |Real.log (β_rung (s + 1))|) ^ p / (β_rung (s + 1)) ^ 2)
    (K_long ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (hK_top : K_long m = 0)
    (hK_step : ∀ s < m, ∀ Γ : Finset (Site4D (dyadicTorusSeq N₀ s)),
      |K_long s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpSiteReblockRadius
        (K_long (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔK_site : ∀ s < m,
      sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2)
        (dyadicTorusSeq N₀ s) (ΔK s) ≤ δ_site_max)
    {s_plaq : G → ℝ} (hs_cont : Continuous s_plaq) (a_rung : ℕ → ℝ)
    (E_rung E_wrap : ∀ s : ℕ, (Link4D (dyadicTorusSeq N₀ s) → G) → ℝ)
    (hE_cont : ∀ s ≤ m, Continuous (E_rung s))
    (hE_top : E_rung m = 0)
    (hE_step : ∀ s < m, ∀ V : Link4D (dyadicTorusSeq N₀ s) → G,
      E_rung s V =
        (∫ U, stapledBlockKer G s_plaq (a_rung s) U V * E_rung (s + 1) U
          ∂(linkHaar4D G (dyadicTorusSeq N₀ (s + 1)))) + E_wrap s V)
    (hEw_l1 : ∀ s < m,
      ∫ V, |E_wrap s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
        (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) * max C_wrap 0 *
          Real.exp (-κ_wrap * ((2 : ℝ) ^ s * (M₀ : ℝ)))) :
    let c₁ := faithfulOneLoopSlope F
    (∀ s ≤ m, (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s ≤ β_rung s) ∧
    |β_rung 0 - faithfulTwoLoopTargetCenter F β_cross| ≤
      polylogDriftEnvelopeConst F p C_rem / Real.sqrt (β_cross / c₁) ∧
    (∀ s ≤ m, |c_rect_rung s| ≤ (8 / 3 : ℝ) * max C_rect_gen 0 / β_cross) ∧
    (∀ p_cfg : PatchLinkIdx r_exit → G,
      |Φ_rung 0 p_cfg| ≤
        ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
          Real.sqrt (β_cross / c₁)) ∧
    sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) N₀ (K_long 0) ≤ 2 * δ_site_max ∧
    ∫ V, |E_rung 0 V| ∂(linkHaar4D G N₀) ≤
      (Fintype.card (Site4D N₀) : ℝ) * max C_wrap 0 *
        Real.exp (-κ_wrap * (M₀ : ℝ) / 2) / (1 - Real.exp (-2)) := by
  intro c₁
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hβc_ge2 : 2 ≤ β_cross := (le_max_left _ _).trans hβc
  have hβc_slope : 2 * c₁ ≤ β_cross := (le_max_right _ _).trans hβc
  obtain ⟨hd_lo, _⟩ := log_two_bounds_imcs
  have hd_pos : 0 < Real.log 2 := lt_trans (by norm_num) hd_lo
  let u : ℕ → ℝ := fun n ↦ β_cross / c₁ + (n : ℝ) * Real.log 2
  let B : ℕ → ℝ := fun n ↦ faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) n
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hd_pos.le
    have h2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc_slope
    linarith
  have hB_ge : ∀ n : ℕ, max (c₁ * u n) β_cross ≤ B n := fun n ↦ by
    have hB_eq : B n = c₁ * u n + c₁ * (51 / 121 : ℝ) * Real.log (u n) := by
      dsimp [B, u]; unfold faithfulTwoLoopBetaSchedule; dsimp only; rw [add_zero]
      have h1 : β_cross + (n : ℝ) * (c₁ * Real.log 2) =
          c₁ * (β_cross / c₁ + (n : ℝ) * Real.log 2) := by field_simp [hc₁.ne']
      linarith
    have hln : 0 < Real.log (u n) := Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have hpos2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u n) := mul_nonneg (by positivity) hln.le
    have hcu_ge : β_cross ≤ c₁ * u n := by
      dsimp [u]
      have h1 : c₁ * (β_cross / c₁ + (n : ℝ) * Real.log 2) =
          β_cross + c₁ * ((n : ℝ) * Real.log 2) := by field_simp [hc₁.ne']
      have hnn : 0 ≤ c₁ * ((n : ℝ) * Real.log 2) :=
        mul_nonneg hc₁.le (mul_nonneg (Nat.cast_nonneg n) hd_pos.le)
      linarith
    rw [hB_eq]; exact max_le (by linarith) (by linarith)
  -- Channel 1 via `FTS3a` subbox shift + `IMCS2b` `faithfulTwoLoop_polylog_drift_telescope`:
  have hβ_drift_all : ∀ s ≤ m,
      |β_rung s - B s| ≤
        polylogDriftEnvelopeConst F p C_rem / Real.sqrt (β_cross / c₁) := by
    intro s hs_le
    let j := m - s
    let β_sh : ℝ := β_cross + (s : ℝ) * (c₁ * Real.log 2)
    have hsh_ge : β_cross ≤ β_sh := by
      dsimp [β_sh]
      linarith [mul_nonneg (Nat.cast_nonneg s) (mul_nonneg hc₁.le hd_pos.le)]
    have hsh_c : max 2 (2 * c₁) ≤ β_sh := hβc.trans hsh_ge
    have hM_nn : 0 ≤ polylogDriftEnvelopeConst F p C_rem := by
      unfold polylogDriftEnvelopeConst; positivity
    have hsh_cap : polylogDriftEnvelopeConst F p C_rem / Real.sqrt (β_sh / c₁) ≤
        (1 / 2 : ℝ) * c₁ := by
      refine (div_le_div_of_nonneg_left hM_nn
        (Real.sqrt_pos.mpr (div_pos (by linarith [hβc_ge2]) hc₁))
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsh_ge hc₁.le))).trans hcap
    have hB_shift : ∀ n : ℕ, B (n + s) =
        faithfulTwoLoopBetaSchedule F β_sh (fun _ ↦ 0) n := fun n ↦
      (faithfulTwoLoop_dyadic_subbox_shift_eq F 1 β_cross (fun _ ↦ 0) s n).2
    let βseq : ℕ → ℝ := fun k ↦ β_rung (m - k)
    have hseq0 : βseq 0 = faithfulTwoLoopBetaSchedule F β_sh (fun _ ↦ 0) j := by
      have hjs : j + s = m := by omega
      dsimp [βseq]; rw [hβ_top, ← hjs]; exact hB_shift j
    have hseq_step : ∀ k < j,
        (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F β_sh (fun _ ↦ 0) (j - k) ≤ βseq k →
        |βseq (k + 1) - (βseq k - c₁ * Real.log 2 -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / βseq k)| ≤
          max C_rem 0 * (1 + |Real.log (βseq k)|) ^ p / (βseq k) ^ 2 := by
      intro k hkj hlo
      let s' := m - (k + 1)
      have hs'_lt : s' < m := by omega
      have hmk : m - k = s' + 1 := by omega
      have hjk : (j - k) + s = s' + 1 := by omega
      rw [← hB_shift (j - k), hjk] at hlo
      dsimp [βseq] at hlo ⊢
      rw [hmk] at hlo ⊢
      exact hβ_step s' hs'_lt hlo
    have htel := faithfulTwoLoop_polylog_drift_telescope F p hsh_c hsh_cap j βseq hseq0 hseq_step
    have hmj : m - j = s := by omega
    have hcenter_eq : faithfulTwoLoopTargetCenter F β_sh = B s := by
      unfold faithfulTwoLoopTargetCenter
      rw [← hB_shift 0, zero_add]
    dsimp [βseq] at htel
    rw [hmj, hcenter_eq] at htel
    exact htel.trans (div_le_div_of_nonneg_left hM_nn
      (Real.sqrt_pos.mpr (div_pos (by linarith [hβc_ge2]) hc₁))
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsh_ge hc₁.le)))
  have hβ_half : ∀ s ≤ m, (1 / 2 : ℝ) * B s ≤ β_rung s := fun s hs_le ↦ by
    have herr := (hβ_drift_all s hs_le).trans hcap
    have hBs_ge2c : 2 * c₁ ≤ B s := by
      have h1 : c₁ * 2 ≤ c₁ * u s := mul_le_mul_of_nonneg_left (hu_ge2 s) hc₁.le
      linarith [(le_max_left _ _).trans (hB_ge s)]
    linarith [hBs_ge2c, (abs_le.mp herr).1]
  have hβ0_drift : |β_rung 0 - faithfulTwoLoopTargetCenter F β_cross| ≤
      polylogDriftEnvelopeConst F p C_rem / Real.sqrt (β_cross / c₁) :=
    hβ_drift_all 0 (Nat.zero_le m)
  -- Channel 2: `1 / 4` rectangle contraction from `c_rect_rung m = 0`:
  have hcr_all : ∀ s ≤ m, |c_rect_rung s| ≤ (8 / 3 : ℝ) * max C_rect_gen 0 / β_cross := by
    have hind : ∀ j ≤ m, |c_rect_rung (m - j)| ≤ (8 / 3 : ℝ) * max C_rect_gen 0 / β_cross := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [Nat.sub_zero, hcr_top, abs_zero]
        positivity
      | succ j ih =>
        intro hj1
        let s := m - (j + 1)
        have hs_lt : s < m := by omega
        have hmj : m - j = s + 1 := by omega
        have hprev := ih (Nat.le_of_succ_le hj1)
        rw [hmj] at hprev
        have hst := hcr_step s hs_lt
        have hβ_lo : (1 / 2 : ℝ) * β_cross ≤ β_rung (s + 1) := by
          have h1 := (le_max_right _ _).trans (hB_ge (s + 1))
          have h2 := hβ_half (s + 1) (by omega)
          linarith
        have hβc_pos : 0 < β_cross := by linarith
        have hinc : max C_rect_gen 0 / β_rung (s + 1) ≤ 2 * max C_rect_gen 0 / β_cross := by
          have h1 := div_le_div_of_nonneg_left (le_max_right C_rect_gen 0)
            (by positivity) hβ_lo
          refine h1.trans_eq ?_
          field_simp [hβc_pos.ne']
        have htri : |c_rect_rung s| ≤ (1 / 4 : ℝ) * |c_rect_rung (s + 1)| +
            |c_rect_rung s - (1 / 4 : ℝ) * c_rect_rung (s + 1)| := by
          have hid : c_rect_rung s =
              (1 / 4 : ℝ) * c_rect_rung (s + 1) +
                (c_rect_rung s - (1 / 4 : ℝ) * c_rect_rung (s + 1)) := by ring
          conv_lhs => rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        change |c_rect_rung s| ≤ (8 / 3 : ℝ) * max C_rect_gen 0 / β_cross
        have hcomb : (1 / 4 : ℝ) * ((8 / 3 : ℝ) * max C_rect_gen 0 / β_cross) +
            2 * max C_rect_gen 0 / β_cross =
            (8 / 3 : ℝ) * max C_rect_gen 0 / β_cross := by ring
        linarith [htri, hprev, hst, hinc, hcomb]
    intro s hs_le
    have h := hind (m - s) (Nat.sub_le m s)
    have hms : m - (m - s) = s := by omega
    rwa [hms] at h
  -- Channel 3a: Summable short-polymer patch accumulation from `Φ_rung m = 0`:
  have hΦ_bd : ∀ p_cfg : PatchLinkIdx r_exit → G,
      |Φ_rung 0 p_cfg| ≤
        ((16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)) /
          Real.sqrt (β_cross / c₁) := by
    intro p_cfg
    set M_sh := (16 * max C_short 0 * (2 * ((p + 1 : ℕ) : ℝ)) ^ p) / (c₁ * Real.sqrt c₁)
    have hMsh_nn : 0 ≤ M_sh := by dsimp [M_sh]; positivity
    have hind : ∀ j ≤ m,
        |Φ_rung (m - j) p_cfg| ≤
          M_sh * (1 / Real.sqrt (u (m - j)) - 1 / Real.sqrt (u m)) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [hΦ_top]
      | succ j ih =>
        intro hj1
        let s := m - (j + 1)
        have hs_lt : s < m := by omega
        have hmj : m - j = s + 1 := by omega
        have hprev := ih (Nat.le_of_succ_le hj1)
        rw [hmj] at hprev
        have hst := hΦ_step s hs_lt p_cfg
        have hβ_half_s := hβ_half (s + 1) (by omega)
        have hβ_ge1 : 1 ≤ β_rung (s + 1) := by
          have hB2 : 2 ≤ B (s + 1) := hβc_ge2.trans ((le_max_right _ _).trans (hB_ge (s + 1)))
          linarith
        have hus1_eq : u (s + 1) = u s + Real.log 2 := by dsimp [u]; push_cast; ring
        have hβ_cu : (1 / 2 : ℝ) * c₁ * (u s + Real.log 2) ≤ β_rung (s + 1) := by
          have h1 : (1 / 2 : ℝ) * (c₁ * u (s + 1)) ≤ β_rung (s + 1) :=
            (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hB_ge (s + 1)))
              (by norm_num)).trans hβ_half_s
          rw [hus1_eq] at h1; linarith
        have hpoly := (polylog_div_sq_le_inv_sqrt_diff p).2 hc₁ (hu_ge2 s) hβ_ge1 hβ_cu
        rw [← hus1_eq] at hpoly
        have hinc : max C_short 0 * (1 + |Real.log (β_rung (s + 1))|) ^ p / (β_rung (s + 1)) ^ 2 ≤
            M_sh * (1 / Real.sqrt (u s) - 1 / Real.sqrt (u (s + 1))) := by
          rw [mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left hpoly (le_max_right C_short 0)).trans_eq
            (by dsimp [M_sh]; ring)
        have htri : |Φ_rung s p_cfg| ≤
            |Φ_rung (s + 1) p_cfg| + |Φ_rung s p_cfg - Φ_rung (s + 1) p_cfg| := by
          have hid : Φ_rung s p_cfg =
              Φ_rung (s + 1) p_cfg + (Φ_rung s p_cfg - Φ_rung (s + 1) p_cfg) := by ring
          conv_lhs => rw [hid]
          exact abs_add_le _ _
        change |Φ_rung s p_cfg| ≤ M_sh * (1 / Real.sqrt (u s) - 1 / Real.sqrt (u m))
        linarith [htri, hprev, hst, hinc]
    have hm0 := hind m le_rfl
    simp only [Nat.sub_self] at hm0
    have hu0_eq : u 0 = β_cross / c₁ := by dsimp [u]; simp
    have hum_nn : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
    calc |Φ_rung 0 p_cfg|
        ≤ M_sh * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m)) := hm0
      _ ≤ M_sh * (1 / Real.sqrt (β_cross / c₁)) := by
          rw [hu0_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hMsh_nn
      _ = M_sh / Real.sqrt (β_cross / c₁) := mul_one_div _ _
  -- Channel 3b: Volume-free `sitePolymerNorm` contraction at `sharpSiteReblockRadius = 2081`:
  have hK_site0 : sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) N₀ (K_long 0) ≤
      2 * δ_site_max := by
    let κ := sharpNonTreeCTRate aBlockUV / 2
    have hind : ∀ j ≤ m,
        sitePolymerNorm κ (dyadicTorusSeq N₀ (m - j)) (K_long (m - j)) ≤ 2 * δ_site_max := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [Nat.sub_zero, hK_top]
        have h0 : sitePolymerNorm κ (dyadicTorusSeq N₀ m) 0 = 0 := by
          unfold sitePolymerNorm polymerBanachNorm; simp
        rw [h0]; linarith
      | succ j ih =>
        intro hj1
        let s := m - (j + 1)
        have hs_lt : s < m := by omega
        have hmj : m - j = s + 1 := by omega
        have hprev := ih (Nat.le_of_succ_le hj1)
        rw [hmj] at hprev
        let R_old := reblockPolymerActivity (Nc := dyadicTorusSeq N₀ s)
          (Nf := dyadicTorusSeq N₀ (s + 1)) (fun _ ↦ rfl) sharpSiteReblockRadius (K_long (s + 1))
        let D_s : Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ := fun Γ ↦ K_long s Γ - R_old Γ
        have hK_eq : K_long s = fun Γ ↦ R_old Γ + D_s Γ := by funext Γ; dsimp [D_s]; ring
        have htri := sitePolymerNorm_triangle_imcs κ R_old D_s
        rw [← hK_eq] at htri
        have hcon := (sharpSite_reblock_sitePolymerNorm_half_contract
          (Nc := dyadicTorusSeq N₀ s) (Nf := dyadicTorusSeq N₀ (s + 1))
          (fun _ ↦ rfl) (K_long (s + 1))).2.2
        have hD_le : sitePolymerNorm κ (dyadicTorusSeq N₀ s) D_s ≤
            sitePolymerNorm κ (dyadicTorusSeq N₀ s) (ΔK s) := by
          unfold sitePolymerNorm polymerBanachNorm
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Γ _ ↦ ?_) (by positivity)
          have hpt := hK_step s hs_lt Γ
          have hΔ_nn : 0 ≤ ΔK s Γ := (abs_nonneg _).trans hpt
          rw [abs_of_nonneg hΔ_nn]
          exact mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
        have hΔ_bd := hΔK_site s hs_lt
        change sitePolymerNorm κ (dyadicTorusSeq N₀ s) (K_long s) ≤ 2 * δ_site_max
        dsimp [κ, R_old] at htri hcon hD_le hΔ_bd hprev ⊢
        linarith
    have hm0 := hind m le_rfl
    generalize hk : m - m = k at hm0
    rw [Nat.sub_self] at hk
    subst hk
    exact hm0
  -- Channel 4: `CSXD1b` Markov `L¹` pushforward + `ISCC1c` super-exponential wrapping decay:
  have hE_l1_0 : ∫ V, |E_rung 0 V| ∂(linkHaar4D G N₀) ≤
      (Fintype.card (Site4D N₀) : ℝ) * max C_wrap 0 *
        Real.exp (-κ_wrap * (M₀ : ℝ) / 2) / (1 - Real.exp (-2)) := by
    let C_top : ℝ := (Fintype.card (Site4D N₀) : ℝ) * max C_wrap 0
    have hE_inc : ∀ s < m,
        ∫ V, |E_rung s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
          ∫ U, |E_rung (s + 1) U| ∂(linkHaar4D G (dyadicTorusSeq N₀ (s + 1))) +
            C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2 - 2 * (s : ℝ)) := by
      intro s hs_lt
      let P_s : (Link4D (dyadicTorusSeq N₀ s) → G) → ℝ := fun V ↦
        ∫ U, stapledBlockKer G s_plaq (a_rung s) U V * E_rung (s + 1) U
          ∂(linkHaar4D G (dyadicTorusSeq N₀ (s + 1)))
      have hmarkov := stapledBlockKer_l1_pushforward_le G hs_cont (a_rung s)
        (Nc := dyadicTorusSeq N₀ s) (Nf := dyadicTorusSeq N₀ (s + 1))
        (hE_cont (s + 1) (Nat.succ_le_of_lt hs_lt))
      have hPs_cont : Continuous P_s := hmarkov.1
      have hEw_s_cont : Continuous (E_wrap s) := by
        have heq : E_wrap s = fun V ↦ E_rung s V - P_s V := by
          funext V; linarith [hE_step s hs_lt V]
        rw [heq]; exact (hE_cont s hs_lt.le).sub hPs_cont
      have htri_int : ∫ V, |E_rung s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
          (∫ V, |P_s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s))) +
            ∫ V, |E_wrap s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) := by
        rw [← MeasureTheory.integral_add
          (integrable_continuous_linkHaar4D G hPs_cont.abs)
          (integrable_continuous_linkHaar4D G hEw_s_cont.abs)]
        refine MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G (hE_cont s hs_lt.le).abs)
          (integrable_continuous_linkHaar4D G (hPs_cont.abs.add hEw_s_cont.abs)) fun V ↦ ?_
        dsimp only
        rw [hE_step s hs_lt V]
        exact abs_add_le _ _
      have hwrap_decay := dyadic_wrapping_remainder_superexp_decay (N₀ := N₀)
        (le_max_right C_wrap 0) hwrap_cond s
      push_cast at hwrap_decay
      have hw_s := (hEw_l1 s hs_lt).trans hwrap_decay
      dsimp [C_top]
      linarith [htri_int, hmarkov.2.2, hw_s]
    let q : ℝ := Real.exp (-2)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1q_pos : 0 < 1 - q := by linarith
    have hgeom : ∀ j ≤ m,
        ∫ V, |E_rung (m - j) V| ∂(linkHaar4D G (dyadicTorusSeq N₀ (m - j))) ≤
          C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) *
            ∑ k ∈ Finset.range j, q ^ (m - j + k) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [Nat.sub_zero, hE_top]
      | succ j ih =>
        intro hj1
        let s := m - (j + 1)
        have hs_lt : s < m := by omega
        have hmj : m - j = s + 1 := by omega
        have hprev := ih (Nat.le_of_succ_le hj1)
        rw [hmj] at hprev
        have hinc := hE_inc s hs_lt
        have hexp_q : C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2 - 2 * (s : ℝ)) =
            C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * q ^ s := by
          have hexp_sp : Real.exp (-κ_wrap * (M₀ : ℝ) / 2 - 2 * (s : ℝ)) =
              Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * q ^ s := by
            dsimp [q]
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
          rw [hexp_sp]; dsimp [C_top]; ring
        have hsum_succ : q ^ s + ∑ k ∈ Finset.range j, q ^ (s + 1 + k) =
            ∑ k ∈ Finset.range (j + 1), q ^ (s + k) := by
          rw [Finset.sum_range_succ']
          simp only [add_zero]
          have heq_s : ∑ k ∈ Finset.range j, q ^ (s + 1 + k) =
              ∑ k ∈ Finset.range j, q ^ (s + (k + 1)) :=
            Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
          rw [heq_s]; ring
        change ∫ V, |E_rung s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s)) ≤
          C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * ∑ k ∈ Finset.range (j + 1), q ^ (s + k)
        calc ∫ V, |E_rung s V| ∂(linkHaar4D G (dyadicTorusSeq N₀ s))
            ≤ ∫ U, |E_rung (s + 1) U| ∂(linkHaar4D G (dyadicTorusSeq N₀ (s + 1))) +
                C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * q ^ s := by
              rwa [hexp_q] at hinc
          _ ≤ C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) *
                (∑ k ∈ Finset.range j, q ^ (s + 1 + k)) +
              C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * q ^ s := add_le_add hprev le_rfl
          _ = C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) *
                (q ^ s + ∑ k ∈ Finset.range j, q ^ (s + 1 + k)) := by ring
          _ = C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) *
                ∑ k ∈ Finset.range (j + 1), q ^ (s + k) := by rw [hsum_succ]
    have hm0 := hgeom m le_rfl
    generalize hk : m - m = k₀ at hm0
    rw [Nat.sub_self] at hk
    subst hk
    simp only [zero_add] at hm0
    have hsum_le : (∑ k ∈ Finset.range m, q ^ k) ≤ 1 / (1 - q) := by
      have hg := geom_sum_eq hq_lt1.ne m
      have hrew : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hg, hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le m]) h1q_pos.le
    calc ∫ V, |E_rung 0 V| ∂(linkHaar4D G N₀)
        ≤ C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * ∑ k ∈ Finset.range m, q ^ k := hm0
      _ ≤ C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hsum_le (by dsimp [C_top]; positivity)
      _ = C_top * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) / (1 - q) := mul_one_div _ _
  exact ⟨hβ_half, hβ0_drift, hcr_all, hΦ_bd, hK_site0, hE_l1_0⟩

/-! ## Section 4 (`IMCS4`): `r_exit = O(ln M₀)` Selection, Two-Depth Comparison, & Form-B Weld -/

private lemma logExit_knabe_and_lr_bounds
    {A_r K10 L_coef C_GM Γ_gap C_knabe C_LR b β_hi C_rect B_Φ x : ℝ}
    {r_exit m_patch : ℕ}
    (hAr_pos : 0 < A_r) (hLcoef_pos : 0 < L_coef)
    (hCGM : 0 ≤ C_GM) (hΓ : 0 < Γ_gap)
    (hb : 0 ≤ b) (hβ : 0 ≤ β_hi) (hcr : 0 ≤ C_rect) (hBΦ : 0 ≤ B_Φ)
    (hL_eq : L_coef = 4 + max 0 (Real.log (3 + (6 * b * β_hi + 12 * b * C_rect + B_Φ))))
    (hCkn_eq : C_knabe = 16 * C_GM * A_r ^ 10 * K10) (hCkn_nn : 0 ≤ C_knabe)
    (hCLR_eq : C_LR = 4000 * A_r ^ 9 * L_coef * K10) (hCLR_nn : 0 ≤ C_LR)
    (hx_ge1 : 1 ≤ x) (hpoly10 : (1 + |Real.log x|) ^ 10 ≤ K10 * Real.sqrt x)
    (hm_patch_eq : ((m_patch + 1 : ℕ) : ℝ) = x / 2)
    (hr_le_x : (r_exit : ℝ) ≤ x)
    (hr1_le_Ar : ((r_exit + 1 : ℕ) : ℝ) ≤ A_r * (1 + |Real.log x|))
    (hx_kn : (2 * C_knabe / Γ_gap) ^ 2 ≤ x)
    (hx_LR : (2 * C_LR / min 1 Γ_gap) ^ 2 ≤ x) :
    C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) /
        ((m_patch + 1 : ℕ) : ℝ) ^ 2 < Γ_gap ∧
    (∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
      let Δ_r := 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8
      let γ_GM := Γ_gap -
        C_GM * (r_exit : ℝ) ^ 2 * Δ_r / ((m_patch + 1 : ℕ) : ℝ) ^ 2
      500 * (r_exit : ℝ) * Δ_r *
        Real.log (Real.exp 1 +
          (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * x ^ 3) ≤ x ∧
      1000 * (r_exit : ℝ) * Δ_r *
        Real.log (Real.exp 1 +
          (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * x ^ 3) / x ≤ γ_GM) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hr_le_r1 : (r_exit : ℝ) ≤ ((r_exit + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hknabe_half :
      C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) /
        ((m_patch + 1 : ℕ) : ℝ) ^ 2 ≤ Γ_gap / 2 := by
    rw [hm_patch_eq]
    have hnum1 : C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) ≤
        4 * C_GM * ((r_exit + 1 : ℕ) : ℝ) ^ 10 := by
      have hp2 : (r_exit : ℝ) ^ 2 ≤ ((r_exit + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le_r1 2
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp2 hCGM)
        (by positivity : 0 ≤ 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8)
      exact hm.trans_eq (by ring)
    have hquot_sharp : C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) / (x / 2) ^ 2 ≤
        C_knabe / Real.sqrt x := by
      have hrew : C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) / (x / 2) ^ 2 =
          (4 * (C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8))) / x ^ 2 := by ring
      rw [hrew]
      have h16 : 4 * (C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8)) ≤
          C_knabe * Real.sqrt x := by
        have hp10 := pow_le_pow_left₀ (by positivity) hr1_le_Ar 10
        rw [mul_pow] at hp10
        have hm1 := mul_le_mul_of_nonneg_left hnum1 (by norm_num : (0 : ℝ) ≤ 4)
        have hm2 := mul_le_mul_of_nonneg_left hp10 (by positivity : 0 ≤ 16 * C_GM)
        have hc16 : 0 ≤ 16 * C_GM * A_r ^ 10 :=
          mul_nonneg (mul_nonneg (by norm_num) hCGM) (pow_nonneg hAr_pos.le 10)
        have hm3 := mul_le_mul_of_nonneg_left hpoly10 hc16
        calc 4 * (C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8))
            ≤ 4 * (4 * C_GM * ((r_exit + 1 : ℕ) : ℝ) ^ 10) := hm1
          _ = 16 * C_GM * ((r_exit + 1 : ℕ) : ℝ) ^ 10 := by ring
          _ ≤ 16 * C_GM * (A_r ^ 10 * (1 + |Real.log x|) ^ 10) := hm2
          _ = (16 * C_GM * A_r ^ 10) * (1 + |Real.log x|) ^ 10 := by ring
          _ ≤ (16 * C_GM * A_r ^ 10) * (K10 * Real.sqrt x) := hm3
          _ = C_knabe * Real.sqrt x := by rw [hCkn_eq]; ring
      have hx_le_sq : x ≤ x ^ 2 := le_self_pow₀ hx_ge1 two_ne_zero
      have hstep := (div_le_div_of_nonneg_right h16 (sq_nonneg x)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hCkn_nn (Real.sqrt_nonneg x)) hx_pos hx_le_sq)
      refine hstep.trans_eq ?_
      have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      conv_lhs => arg 2; rw [← Real.mul_self_sqrt hx_pos.le]
      field_simp [hsx]
    have hsq := Real.sqrt_le_sqrt hx_kn
    rw [Real.sqrt_sq (div_nonneg (mul_nonneg two_pos.le hCkn_nn) hΓ.le)] at hsq
    have hle_half : C_knabe / Real.sqrt x ≤ Γ_gap / 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)]
      have hm := mul_le_mul_of_nonneg_left hsq (half_pos hΓ).le
      calc C_knabe = (Γ_gap / 2) * (2 * C_knabe / Γ_gap) := by field_simp [hΓ.ne']
        _ ≤ (Γ_gap / 2) * Real.sqrt x := hm
    exact hquot_sharp.trans hle_half
  refine ⟨by linarith [hΓ, hknabe_half], fun {β_eff c_rect} hβ_le hcr_le ↦ ?_⟩
  dsimp only
  let Δ_r := 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8
  let γ_GM := Γ_gap - C_GM * (r_exit : ℝ) ^ 2 * Δ_r / ((m_patch + 1 : ℕ) : ℝ) ^ 2
  have hγ_ge_half : Γ_gap / 2 ≤ γ_GM := by dsimp [γ_GM, Δ_r]; linarith [hknabe_half]
  obtain ⟨C_act, hCact_eq, hCact_nn⟩ :
      ∃ C_act : ℝ, C_act = 6 * b * β_hi + 12 * b * C_rect + B_Φ ∧ 0 ≤ C_act :=
    ⟨_, rfl, by positivity⟩
  let u_act := Real.exp 1 + (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * x ^ 3
  have hu_pos : 0 < u_act := add_pos_of_pos_of_nonneg (Real.exp_pos 1) (by positivity)
  have hu_le_x4 : u_act ≤ (3 + C_act) * x ^ 4 := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hact_le : 6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ ≤ C_act := by
      rw [hCact_eq]
      have h1 := mul_le_mul_of_nonneg_left hβ_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hb)
      have h2 := mul_le_mul_of_nonneg_left hcr_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hb)
      linarith
    have hact_nn : 0 ≤ 6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ := by positivity
    have hm1 : (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) ≤ x * C_act :=
      mul_le_mul hr_le_x hact_le hact_nn hx_pos.le
    have hm2 : (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * x ^ 3 ≤
        C_act * x ^ 4 := by
      calc (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * x ^ 3
          ≤ (x * C_act) * x ^ 3 := mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = C_act * x ^ 4 := by ring
    have hx4_ge1 : 1 ≤ x ^ 4 := one_le_pow₀ hx_ge1
    have h3x4 : Real.exp 1 ≤ 3 * x ^ 4 :=
      he3.trans (le_mul_of_one_le_right (by norm_num) hx4_ge1)
    dsimp [u_act]
    linarith [h3x4, hm2]
  have hlog_u_le : Real.log u_act ≤ L_coef * (1 + |Real.log x|) := by
    have h1 := Real.log_le_log hu_pos hu_le_x4
    rw [Real.log_mul (by linarith) (pow_pos hx_pos 4).ne', Real.log_pow] at h1
    rw [abs_of_nonneg hlogx_nn]
    have hm : Real.log (3 + C_act) ≤ max 0 (Real.log (3 + C_act)) := le_max_right _ _
    have hm_nn : 0 ≤ max 0 (Real.log (3 + C_act)) := le_max_left _ _
    have hmul_nn : 0 ≤ max 0 (Real.log (3 + C_act)) * Real.log x := mul_nonneg hm_nn hlogx_nn
    have hL_c : L_coef = 4 + max 0 (Real.log (3 + C_act)) := by rwa [← hCact_eq] at hL_eq
    rw [hL_c]
    push_cast at h1
    linarith [h1, hm, hmul_nn, hlogx_nn]
  have hlog_u_nn : 0 ≤ Real.log u_act := by
    have hterm_nn : 0 ≤ (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * x ^ 3 := by
      positivity
    exact Real.log_nonneg (by dsimp [u_act]; linarith [Real.one_le_exp zero_le_one, hterm_nn])
  have hprod_LR : 1000 * (r_exit : ℝ) * Δ_r * Real.log u_act ≤ C_LR * Real.sqrt x := by
    have hrΔ : 1000 * (r_exit : ℝ) * Δ_r ≤ 4000 * ((r_exit + 1 : ℕ) : ℝ) ^ 9 := by
      dsimp [Δ_r]
      have hm := mul_le_mul_of_nonneg_right hr_le_r1
        (by positivity : 0 ≤ 4000 * ((r_exit + 1 : ℕ) : ℝ) ^ 8)
      have heq1 : (r_exit : ℝ) * (4000 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) =
          1000 * (r_exit : ℝ) * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) := by ring
      have heq2 : ((r_exit + 1 : ℕ) : ℝ) * (4000 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) =
          4000 * ((r_exit + 1 : ℕ) : ℝ) ^ 9 := by ring
      linarith [heq1, heq2]
    have hp9 := pow_le_pow_left₀ (by positivity) hr1_le_Ar 9
    rw [mul_pow] at hp9
    have hm1 := mul_le_mul hrΔ hlog_u_le hlog_u_nn (by positivity)
    have h1log_nn : 0 ≤ 1 + |Real.log x| := by positivity
    have hm2 : 4000 * ((r_exit + 1 : ℕ) : ℝ) ^ 9 * (L_coef * (1 + |Real.log x|)) ≤
        (4000 * A_r ^ 9 * L_coef) * (1 + |Real.log x|) ^ 10 := by
      have h9 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp9 (by norm_num : (0 : ℝ) ≤ 4000))
        (mul_nonneg hLcoef_pos.le h1log_nn)
      exact h9.trans_eq (by ring)
    have hc4000 : 0 ≤ 4000 * A_r ^ 9 * L_coef :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4000) (pow_nonneg hAr_pos.le 9)) hLcoef_pos.le
    have hm3 := mul_le_mul_of_nonneg_left hpoly10 hc4000
    exact (hm1.trans hm2).trans (hm3.trans_eq (by rw [hCLR_eq]; ring))
  have hmin_pos : 0 < min 1 Γ_gap := lt_min zero_lt_one hΓ
  have hsq_LR := Real.sqrt_le_sqrt hx_LR
  rw [Real.sqrt_sq (div_nonneg (mul_nonneg two_pos.le hCLR_nn) hmin_pos.le)] at hsq_LR
  have hCLR_le : C_LR * Real.sqrt x ≤ (min 1 Γ_gap / 2) * x := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq_LR (half_pos hmin_pos).le) (Real.sqrt_nonneg x)
    have h1 : (min 1 Γ_gap / 2) * (2 * C_LR / min 1 Γ_gap) * Real.sqrt x =
        C_LR * Real.sqrt x := by field_simp [hmin_pos.ne']
    have h2 : (min 1 Γ_gap / 2) * Real.sqrt x * Real.sqrt x = (min 1 Γ_gap / 2) * x := by
      rw [mul_assoc, Real.mul_self_sqrt hx_pos.le]
    linarith [hm, h1, h2]
  refine ⟨?_, ?_⟩
  · have h500 : 500 * (r_exit : ℝ) * Δ_r * Real.log u_act ≤
        1000 * (r_exit : ℝ) * Δ_r * Real.log u_act := by
      have : 0 ≤ (r_exit : ℝ) * Δ_r * Real.log u_act :=
        mul_nonneg (by dsimp [Δ_r]; positivity) hlog_u_nn
      linarith
    have hmin1 : min 1 Γ_gap / 2 ≤ 1 := by linarith [min_le_left 1 Γ_gap]
    have hx1 : (min 1 Γ_gap / 2) * x ≤ 1 * x := mul_le_mul_of_nonneg_right hmin1 hx_pos.le
    rw [one_mul] at hx1
    exact h500.trans (hprod_LR.trans (hCLR_le.trans hx1))
  · rw [div_le_iff₀ hx_pos]
    have hmin2 : min 1 Γ_gap / 2 ≤ γ_GM := by linarith [min_le_right 1 Γ_gap, hγ_ge_half]
    exact hprod_LR.trans (hCLR_le.trans (mul_le_mul_of_nonneg_right hmin2 hx_pos.le))

/-- **`IMCS4a` (`exists_logExitRadius_and_side_for_mandatoryCover`):**
    Unconditional joint parameter closure selecting `r_exit = O(ln M₀)` (`≥ sharpSiteReblockRadius
    = 2081`), `m_patch = M₀ / 2 - 1`, and `M₀ ≥ M_base` so that ALL FIVE exit conditions hold
    simultaneously without `M₀^4 * exp(-2081 κ_0)` blowup:
    1. `3 * r_exit + 1 ≤ M₀` (`SPLR4` unique cube containment);
    2. `16 * M₀^4 * (2 * δ_site) * exp(-κ_0 * (r_exit + 1)) ≤ 1 / 2560` (long-polymer tail);
    3. `16 * C_wrap * M₀^4 * exp(-κ_wrap * M₀ / 2) / (1 - exp(-2)) ≤ 1 / 5120` (wrapping `L¹`);
    4. `C_GM * r_exit^2 * (4 * (r_exit + 1)^8) / (m_patch + 1)^2 < Γ_gap` (tapered-Knabe margin);
    5. Both `CSXD3c` sublinear Lieb–Robinson inequalities on `M₀` with gap `γ_GM`. -/
theorem exists_logExitRadius_and_side_for_mandatoryCover
    {κ_0 κ_wrap δ_site C_wrap C_GM Γ_gap b β_hi C_rect B_Φ : ℝ}
    (hκ0 : 0 < κ_0) (hκw : 0 < κ_wrap)
    (hδ : 0 ≤ δ_site) (hCw : 0 ≤ C_wrap) (hCGM : 0 ≤ C_GM) (hΓ : 0 < Γ_gap)
    (hb : 0 ≤ b) (hβ : 0 ≤ β_hi) (hcr : 0 ≤ C_rect) (hBΦ : 0 ≤ B_Φ)
    (M_base : ℕ) :
    ∃ (r_exit m_patch M₀ : ℕ),
      M_base ≤ M₀ ∧
      sharpSiteReblockRadius ≤ r_exit ∧
      3 * r_exit + 1 ≤ M₀ ∧
      m_patch + 1 ≤ M₀ ∧
      16 * (M₀ : ℝ) ^ 4 * (2 * δ_site) * Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ)) ≤
        1 / 2560 ∧
      8 * Real.log 2 ≤ κ_wrap * (M₀ : ℝ) ∧
      16 * C_wrap * (M₀ : ℝ) ^ 4 * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) /
          (1 - Real.exp (-2)) ≤ 1 / 5120 ∧
      C_GM * (r_exit : ℝ) ^ 2 * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) /
          ((m_patch + 1 : ℕ) : ℝ) ^ 2 < Γ_gap ∧
      (∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        let Δ_r := 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8
        let γ_GM := Γ_gap -
          C_GM * (r_exit : ℝ) ^ 2 * Δ_r / ((m_patch + 1 : ℕ) : ℝ) ^ 2
        500 * (r_exit : ℝ) * Δ_r *
          Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) ≤
            (M₀ : ℝ) ∧
        1000 * (r_exit : ℝ) * Δ_r *
          Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) /
            (M₀ : ℝ) ≤ γ_GM) := by
  obtain ⟨C_tail, hCtail_eq, hCtail_nn⟩ :
      ∃ C_tail : ℝ, C_tail = Real.log (1 + 2560 * 32 * δ_site) ∧ 0 ≤ C_tail :=
    ⟨_, rfl, Real.log_nonneg (by linarith [hδ])⟩
  obtain ⟨A_r, hAr_eq, hAr_pos⟩ :
      ∃ A_r : ℝ, A_r = (sharpSiteReblockRadius : ℝ) + (4 + C_tail) / κ_0 + 2 ∧ 0 < A_r := by
    refine ⟨_, rfl, ?_⟩
    have hdiv_nn : 0 ≤ (4 + C_tail) / κ_0 := div_nonneg (by linarith [hCtail_nn]) hκ0.le
    have hs_nn : (0 : ℝ) ≤ (sharpSiteReblockRadius : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨L_coef, hL_eq, hLcoef_pos⟩ :
      ∃ L_coef : ℝ,
        L_coef = 4 + max 0 (Real.log (3 + (6 * b * β_hi + 12 * b * C_rect + B_Φ))) ∧
        0 < L_coef := ⟨_, rfl, by positivity⟩
  obtain ⟨K10, hK10_eq, hK10_pos⟩ :
      ∃ K10 : ℝ, K10 = (2 * ((10 + 1 : ℕ) : ℝ)) ^ 10 ∧ 0 < K10 := ⟨_, rfl, by positivity⟩
  obtain ⟨C_knabe, hCkn_eq, hCknabe_nn⟩ :
      ∃ C_knabe : ℝ, C_knabe = 16 * C_GM * A_r ^ 10 * K10 ∧ 0 ≤ C_knabe :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCGM)
      (pow_nonneg hAr_pos.le 10)) hK10_pos.le⟩
  obtain ⟨C_LR, hCLR_eq, hCLR_nn⟩ :
      ∃ C_LR : ℝ, C_LR = 4000 * A_r ^ 9 * L_coef * K10 ∧ 0 ≤ C_LR :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg hAr_pos.le 9)) hLcoef_pos.le) hK10_pos.le⟩
  have h1_sub_e2 : 0 < 1 - Real.exp (-2) := by
    have h : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨X_min, hX4, hXbase, hX8, hXAr, hXbig, hXkn, hXLR⟩ :
      ∃ X_min : ℝ,
        4 ≤ X_min ∧
        (M_base : ℝ) + 2 ≤ X_min ∧
        8 * Real.log 2 / κ_wrap ≤ X_min ∧
        (12 * A_r) ^ 2 ≤ X_min ∧
        (5120 * (16 * C_wrap + 1) * (10 / κ_wrap) ^ 5) / (1 - Real.exp (-2)) ≤ X_min ∧
        (2 * C_knabe / Γ_gap) ^ 2 + 1 ≤ X_min ∧
        (2 * C_LR / min 1 Γ_gap) ^ 2 + 1 ≤ X_min := by
    refine ⟨max 4
      (max ((M_base : ℝ) + 2)
        (max (8 * Real.log 2 / κ_wrap)
          (max ((12 * A_r) ^ 2)
            (max ((5120 * (16 * C_wrap + 1) * (10 / κ_wrap) ^ 5) / (1 - Real.exp (-2)))
              (max ((2 * C_knabe / Γ_gap) ^ 2 + 1)
                ((2 * C_LR / min 1 Γ_gap) ^ 2 + 1)))))),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (X_min / 2 + 1)
  have hk₀_pos : 1 ≤ k₀ := by
    have hk_r : (3 : ℝ) ≤ (k₀ : ℝ) := by linarith [hX4, hk₀]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k₀ : ℝ))
  let M₀ : ℕ := 2 * k₀
  let m_patch : ℕ := k₀ - 1
  let x : ℝ := (M₀ : ℝ)
  have hx_eq : x = 2 * (k₀ : ℝ) := by dsimp [x, M₀]; push_cast; ring
  have hx_ge : X_min ≤ x := by linarith [hk₀, hx_eq]
  have hx_ge4 : 4 ≤ x := hX4.trans hx_ge
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hm_patch_eq : ((m_patch + 1 : ℕ) : ℝ) = x / 2 := by
    have hm1 : m_patch + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
    rw [hm1, hx_eq]; ring
  have hM_base : M_base ≤ M₀ := by
    have h1 : (M_base : ℝ) + 2 ≤ x := hXbase.trans hx_ge
    exact_mod_cast (by linarith : (M_base : ℝ) ≤ (M₀ : ℝ))
  obtain ⟨r_exit, hr_ge_sharp, hceil_ge_r, hr1_le_Ar⟩ :
      ∃ r_exit : ℕ,
        sharpSiteReblockRadius ≤ r_exit ∧
        (4 * Real.log x + C_tail) / κ_0 ≤ ((r_exit + 1 : ℕ) : ℝ) ∧
        ((r_exit + 1 : ℕ) : ℝ) ≤ A_r * (1 + |Real.log x|) := by
    let u_ceil := (4 * Real.log x + C_tail) / κ_0
    let r_ex : ℕ := max sharpSiteReblockRadius (Nat.ceil u_ceil)
    refine ⟨r_ex, le_max_left _ _, ?_, ?_⟩
    · have h1 : u_ceil ≤ (Nat.ceil u_ceil : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil u_ceil : ℝ) ≤ (r_ex : ℝ) := by exact_mod_cast le_max_right _ _
      push_cast; linarith
    · rw [abs_of_nonneg hlogx_nn]
      have hu_nn : 0 ≤ u_ceil := div_nonneg (by linarith [hlogx_nn, hCtail_nn]) hκ0.le
      have hceil_le : (Nat.ceil u_ceil : ℝ) ≤ u_ceil + 1 := (Nat.ceil_lt_add_one hu_nn).le
      have hu_le : u_ceil ≤ ((4 + C_tail) / κ_0) * (1 + Real.log x) := by
        dsimp [u_ceil]
        rw [div_mul_eq_mul_div]
        have hmul_c : 0 ≤ C_tail * Real.log x := mul_nonneg hCtail_nn hlogx_nn
        exact div_le_div_of_nonneg_right (by linarith [hmul_c, hlogx_nn, hCtail_nn]) hκ0.le
      have hdiv_nn : 0 ≤ (4 + C_tail) / κ_0 := div_nonneg (by linarith [hCtail_nn]) hκ0.le
      have hs_nn : (0 : ℝ) ≤ (sharpSiteReblockRadius : ℝ) := Nat.cast_nonneg _
      have hAr_mul : A_r ≤ A_r * (1 + Real.log x) :=
        le_mul_of_one_le_right hAr_pos.le (by linarith [hlogx_nn])
      have hleft : (sharpSiteReblockRadius : ℝ) + 1 ≤ A_r * (1 + Real.log x) := by
        have h1 : (sharpSiteReblockRadius : ℝ) + 1 ≤ A_r := by
          rw [hAr_eq]; linarith [hdiv_nn]
        exact h1.trans hAr_mul
      have hright : (Nat.ceil u_ceil : ℝ) + 1 ≤ A_r * (1 + Real.log x) := by
        have h1 : ((4 + C_tail) / κ_0) * (1 + Real.log x) + 2 * (1 + Real.log x) ≤
            A_r * (1 + Real.log x) := by
          rw [hAr_eq]
          have hsm : 0 ≤ (sharpSiteReblockRadius : ℝ) * (1 + Real.log x) :=
            mul_nonneg hs_nn (by linarith [hlogx_nn])
          linarith
        linarith [hceil_le, hu_le, h1, hlogx_nn]
      rcases le_total sharpSiteReblockRadius (Nat.ceil u_ceil) with hle_m | hle_m
      · have hr_eq : r_ex = Nat.ceil u_ceil := max_eq_right hle_m
        rw [hr_eq]; push_cast; exact hright
      · have hr_eq : r_ex = sharpSiteReblockRadius := max_eq_left hle_m
        rw [hr_eq]; push_cast; exact hleft
  have h3r_le_M0 : 3 * r_exit + 1 ≤ M₀ := by
    have hpoly1 := (polylog_div_sq_le_inv_sqrt_diff 1).1 hx_ge1
    simp only [pow_one] at hpoly1
    have h1 : 3 * ((r_exit + 1 : ℕ) : ℝ) ≤ 12 * A_r * Real.sqrt x := by
      have hm1 := mul_le_mul_of_nonneg_left hr1_le_Ar (by norm_num : (0 : ℝ) ≤ 3)
      have hm2 := mul_le_mul_of_nonneg_left hpoly1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hAr_pos.le)
      push_cast at hm2
      linarith [hm1, hm2]
    have hx_Ar : (12 * A_r) ^ 2 ≤ x := hXAr.trans hx_ge
    have hsq := Real.sqrt_le_sqrt hx_Ar
    rw [Real.sqrt_sq (mul_nonneg (by norm_num) hAr_pos.le)] at hsq
    have h2 : 12 * A_r * Real.sqrt x ≤ x := by
      calc 12 * A_r * Real.sqrt x
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
    have hcast : ((3 * r_exit + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by
      have hle_nat : ((3 * r_exit + 1 : ℕ) : ℝ) ≤ 3 * ((r_exit + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact hle_nat.trans (h1.trans h2)
    exact_mod_cast hcast
  have hm_patch_le : m_patch + 1 ≤ M₀ := by
    have hm1 : m_patch + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
    dsimp [M₀]; omega
  -- Condition 2: Long-tail polymer bound (exact `x^4 * x^(-4) = 1` cancellation!):
  have hlong_tail :
      16 * x ^ 4 * (2 * δ_site) * Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ)) ≤ 1 / 2560 := by
    have hmul_κ : 4 * Real.log x + C_tail ≤ κ_0 * ((r_exit + 1 : ℕ) : ℝ) := by
      linarith [(div_le_iff₀ hκ0).mp hceil_ge_r]
    have hexp_le : Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ)) ≤
        (x ^ 4)⁻¹ * (1 + 2560 * 32 * δ_site)⁻¹ := by
      have h1 : Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ)) ≤
          Real.exp (-(4 * Real.log x + C_tail)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(4 * Real.log x + C_tail)) =
          (x ^ 4)⁻¹ * (1 + 2560 * 32 * δ_site)⁻¹ := by
        have h4 : -(4 * Real.log x + C_tail) = -((4 : ℕ) * Real.log x) + (-C_tail) := by
          push_cast; ring
        rw [h4, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx_pos,
          Real.exp_neg, hCtail_eq, Real.exp_log (by positivity : 0 < 1 + 2560 * 32 * δ_site)]
      exact h1.trans_eq h2
    calc 16 * x ^ 4 * (2 * δ_site) * Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ))
        ≤ 16 * x ^ 4 * (2 * δ_site) * ((x ^ 4)⁻¹ * (1 + 2560 * 32 * δ_site)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (32 * δ_site) / (1 + 2560 * 32 * δ_site) := by
          have hx4_ne : x ^ 4 ≠ 0 := (pow_pos hx_pos 4).ne'
          field_simp [hx4_ne]; ring
      _ ≤ 1 / 2560 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  -- Condition 3: Wrapping `8 * log 2 ≤ κ_wrap * x` and super-exponential `L¹` bound:
  have hwrap_8 : 8 * Real.log 2 ≤ κ_wrap * x := by
    linarith [(div_le_iff₀ hκw).mp (hX8.trans hx_ge)]
  have hwrap_l1 :
      16 * C_wrap * x ^ 4 * Real.exp (-κ_wrap * x / 2) / (1 - Real.exp (-2)) ≤ 1 / 5120 := by
    let t : ℝ := κ_wrap * x / 2
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hexp_t : (t / 5) ^ 5 ≤ Real.exp t := by
      have h1 : t / 5 ≤ Real.exp (t / 5) := by linarith [Real.add_one_le_exp (t / 5)]
      have hp := pow_le_pow_left₀ (by positivity) h1 5
      have heq : (Real.exp (t / 5)) ^ 5 = Real.exp t := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rwa [heq] at hp
    have hexp_neg_t : Real.exp (-t) ≤ ((10 / κ_wrap) ^ 5) / x ^ 5 := by
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (pow_pos (by positivity : 0 < t / 5) 5) hexp_t
      refine hinv.trans_eq ?_
      dsimp [t]
      field_simp [hκw.ne', hx_pos.ne']
      ring
    have hx4_exp : x ^ 4 * Real.exp (-κ_wrap * x / 2) ≤ ((10 / κ_wrap) ^ 5) / x := by
      have hneg_eq : -κ_wrap * x / 2 = -t := by dsimp [t]; ring
      rw [hneg_eq]
      calc x ^ 4 * Real.exp (-t)
          ≤ x ^ 4 * (((10 / κ_wrap) ^ 5) / x ^ 5) :=
            mul_le_mul_of_nonneg_left hexp_neg_t (by positivity)
        _ = ((10 / κ_wrap) ^ 5) / x := by field_simp [hx_pos.ne']
    have hx_big := hXbig.trans hx_ge
    rw [div_le_iff₀ h1_sub_e2]
    have hmul1 : 16 * C_wrap * (x ^ 4 * Real.exp (-κ_wrap * x / 2)) ≤
        (16 * C_wrap + 1) * (((10 / κ_wrap) ^ 5) / x) :=
      mul_le_mul (by linarith) hx4_exp (by positivity) (by positivity)
    have hmul2 : (16 * C_wrap + 1) * (((10 / κ_wrap) ^ 5) / x) ≤
        (1 / 5120 : ℝ) * (1 - Real.exp (-2)) := by
      rw [← mul_div_assoc, div_le_iff₀ hx_pos]
      have h2 := (div_le_iff₀ h1_sub_e2).mp hx_big
      linarith [h2]
    have hmul_assoc : 16 * C_wrap * x ^ 4 * Real.exp (-κ_wrap * x / 2) =
        16 * C_wrap * (x ^ 4 * Real.exp (-κ_wrap * x / 2)) := by ring
    linarith [hmul_assoc]
  have hpoly10 : (1 + |Real.log x|) ^ 10 ≤ K10 * Real.sqrt x := by
    rw [hK10_eq]; exact (polylog_div_sq_le_inv_sqrt_diff 10).1 hx_ge1
  have hr_le_x : (r_exit : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : r_exit ≤ M₀)
  obtain ⟨hkn_lt, hlr_all⟩ := logExit_knabe_and_lr_bounds hAr_pos hLcoef_pos hCGM hΓ
    hb hβ hcr hBΦ hL_eq hCkn_eq hCknabe_nn hCLR_eq hCLR_nn hx_ge1 hpoly10 hm_patch_eq hr_le_x
    hr1_le_Ar (by linarith [hXkn, hx_ge]) (by linarith [hXLR, hx_ge])
  exact ⟨r_exit, m_patch, M₀, hM_base, hr_ge_sharp, h3r_le_M0, hm_patch_le, hlong_tail,
    hwrap_8, hwrap_l1, hkn_lt, hlr_all⟩

/-- **`IMCS4b` (`twoDepth_exact_shot_swapDefect_diff_le`):**
    Combines exact 2-loop IVT shooting (`T_N.β_eff = H_exit = T_K.β_eff`, **zero** `|T_N.β_eff -
    T_K.β_eff|` coupling spread!) with `ISCC4b` (`twoDepth_matched_exit_swapDefect_diff_le`). -/
theorem twoDepth_exact_shot_swapDefect_diff_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ N K : ℕ} [NeZero M₀]
    {H_exit β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N : ℝ}
    {β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K δ_Φ : ℝ}
    (hwrap_N : 0 ≤ η_wrap_N) (hl1_N : 0 ≤ η_l1_N) (hl1_N_le : η_l1_N ≤ 1 / 4)
    (hwrap_K : 0 ≤ η_wrap_K) (hl1_K : 0 ≤ η_l1_K) (hl1_K_le : η_l1_K ≤ 1 / 4)
    (T_N T_K : CoupledL1SchurTheory G r₀ M₀)
    (hN_len : T_N.sharpnesses.length = N)
    (hK_len : T_K.sharpnesses.length = K)
    (hs_N : T_N.s_plaq = F.wilsonPlaq)
    (hs_K : T_K.s_plaq = F.wilsonPlaq)
    (hshot_N : T_N.β_eff = H_exit)
    (hshot_K : T_K.β_eff = H_exit)
    (htube_N : InGeneralAmplitudeCoupledTube G r₀ β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N T_N)
    (htube_K : InGeneralAmplitudeCoupledTube G r₀ β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K T_K)
    (hδΦ : ∀ p : PatchLinkIdx r₀ → G, |T_N.Φ_loc p - T_K.Φ_loc p| ≤ δ_Φ) :
    |swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) -
        swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀)| ≤
      (4 * η_wrap_N + 8 * η_l1_N) + (4 * η_wrap_K + 8 * η_l1_K) +
        32 * (M₀ : ℝ) ^ 4 * (12 * (d : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) := by
  have h := twoDepth_matched_exit_swapDefect_diff_le G F
    hwrap_N hl1_N hl1_N_le hwrap_K hl1_K hl1_K_le T_N T_K hN_len hK_len hs_N hs_K
    htube_N htube_K hδΦ
  rw [hshot_N, hshot_K, sub_self, abs_zero, mul_zero, zero_add] at h
  exact h

/-- **`IMCS4c` (`mandatoryCover_shooting_and_taperedKnabe_formB`):**
    End-to-end Layer-1 weld combining `MandatoryCoverWrappingExitTube` (general `B_Φ ≥ 0`,
    wrapping-only `η_l1`, `2 ≤ r₀`, e.g. `r₀ ≥ sharpSiteReblockRadius = 2081`) + `O(m⁻²)`
    tapered-Knabe Poincaré gap `γ_GM > 0` + `CSXD3c` (`dressedCutMid_lazyHeatBath_cold_of_gap`) +
    `CubicColdBoxEquivalence4D` along `faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc` (applicable to
    both `δβ_sc = 0` continuity-free witness descent and `IMCS2c` exact-shot `(β_sc₀, δβ_sc)`),
    discharging `swapDefect4D ≤ 1 / 80` and `cubicDefect ≤ 1 / 120` on `dyadicConfBase M₀ k` with
    **zero binder drift** against `Layer1UnbContract.formB_faithful`! -/
theorem mandatoryCover_shooting_and_taperedKnabe_formB
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {r₀ m_patch M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {β_hi C_rect B_Φ C_GM Γ_gap : ℝ}
    (hBΦ : 0 ≤ B_Φ)
    (hGM :
      C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / ((m_patch + 1 : ℕ) : ℝ) ^ 2 < Γ_gap)
    (hlen_M₀ : ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
          ((m_patch + 1 : ℕ) : ℝ) ^ 2)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ k : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc k)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ k : ℕ, (as k).length = k)
    (T_exit : ℕ → CoupledL1SchurTheory G_sc r₀ M₀)
    (hT_side : ∀ k : ℕ, (T_exit k).sideTheory =
      GradedBridgeReduction4D.blockAlong G_sc (continuous_charPlaq G_sc F_sc.rep) (as k)
        (GradedBridgeReduction4D.wilsonTheory G_sc (continuous_charPlaq G_sc F_sc.rep)
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)))
    (hT_splaq : ∀ k : ℕ, (T_exit k).s_plaq = F_sc.wilsonPlaq)
    (hT_tube : ∀ k : ℕ, MandatoryCoverWrappingExitTube G_sc r₀ β_hi C_rect B_Φ (T_exit k))
    (hpoinc_half : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
        Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
        (Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
            ((m_patch + 1 : ℕ) : ℝ) ^ 2) *
          gibbsVar (probHaar G_sc)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
              (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G_sc)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
              (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f)
    (hpoinc_full : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
        Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
        (Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) /
            ((m_patch + 1 : ℕ) : ℝ) ^ 2) *
          gibbsVar (probHaar G_sc)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
              (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G_sc)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
              (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u) f) :
    ∀ k : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) (dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) (8 * dyadicConfBase M₀ k) ≤ 1 / 120 := by
  let _ := hδ_sc_zero
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hsched_pos : ∀ k : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k := fun k ↦ by
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    let c₁ := faithfulOneLoopSlope F_sc
    have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
    have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hk_nn : 0 ≤ (k : ℝ) * (c₁ * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hc₁.le hd_pos.le)
    have hnum_ge : c₁ ≤ β_sc₀ + (k : ℝ) * (c₁ * Real.log 2) + δβ_sc k := by
      linarith [hβ_sc₀, hδ_sc_lo k, hk_nn]
    have hdiv_ge2 : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₀
    have hk_log_nn : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hd_pos.le
    have hln_nn : 0 ≤ Real.log (β_sc₀ / c₁ + (k : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith)
    have hterm2 : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
        Real.log (β_sc₀ / faithfulOneLoopSlope F_sc + (k : ℝ) * Real.log 2) :=
      mul_nonneg (by dsimp [c₁] at hc₁; positivity) hln_nn
    dsimp [c₁] at hc₁ hnum_ge
    linarith [hc₁, hnum_ge, hterm2]
  let γ_GM : ℝ :=
    Γ_gap - C_GM * (r₀ : ℝ) ^ 2 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / ((m_patch + 1 : ℕ) : ℝ) ^ 2
  have hγ_nn : 0 ≤ γ_GM := (sub_pos.mpr hGM).le
  have hclose_fn := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube G_sc F_sc r₀
    (β_lo := 0) (β_hi := β_hi) (C_rect := C_rect) (B_Φ := B_Φ) le_rfl
    (abs_nonneg (T_exit 0).c_rect |>.trans (hT_tube 0).hrect_bd) hBΦ M₀).2.1
  intro k
  let T := T_exit k
  have ht := hT_tube k
  have hclose := hclose_fn T ht
  have hs_conj : ∀ h x : G_sc, T.s_plaq (h * x * h⁻¹) = T.s_plaq x := by
    dsimp [T]; rw [hT_splaq k]
    exact fun h x ↦ charPlaq_conj G_sc F_sc.rep h x
  have hb_k : ∀ g : G_sc, |T.s_plaq g| ≤ (d_sc : ℝ) := by
    dsimp [T]; rw [hT_splaq k]
    exact fun g ↦ abs_charPlaq_le_dim G_sc F_sc.rep g
  obtain ⟨hlen_k, hgap_k⟩ := hlen_M₀ ht.hβ_bd ht.hrect_bd
  have hdressed :=
    dressedCutMid_lazyHeatBath_cold_of_gap (L := M₀) hr₀ T.hs_cont hs_conj hb_k
      T.β_eff T.c_rect T.hΦ_cont T.hΦ_gi ht.hΦ_bd hγ_nn hlen_k hgap_k
      (hpoinc_half k) (hpoinc_full k)
  have hdef_bar : GradedBridgeReduction4D.theoryDefect G_sc T.sideTheory M₀ ≤ 1 / 80 := by
    linarith [(abs_le.mp hclose).2, (abs_le.mp hdressed).2]
  have : NeZero (2 ^ (as k).length * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne M₀)⟩
  have hside_eq : 2 ^ (as k).length * M₀ = dyadicConfBase M₀ k := by rw [has_len k]; rfl
  let hs_cont := continuous_charPlaq G_sc F_sc.rep
  have hw_eq := GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc hs_cont (hsched_pos k).le
    (2 ^ (as k).length * M₀)
  have hb_eq := GradedBridgeReduction4D.theoryDefect_blockAlong G_sc hs_cont (as k)
    (GradedBridgeReduction4D.wilsonTheory G_sc hs_cont
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)) M₀
  have hsw_bar : swapDefect4D G_sc F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) (dyadicConfBase M₀ k) ≤ 1 / 80 := by
    change swapDefect4D G_sc (charPlaq G_sc F_sc.rep)
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) (dyadicConfBase M₀ k) ≤ 1 / 80
    rw [← hside_eq, ← hw_eq, ← hb_eq, ← hT_side k]
    exact hdef_bar
  have hcub_bar : cubicDefect G_sc F_sc.rep
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k) (8 * dyadicConfBase M₀ k) ≤ 1 / 120 :=
    (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep (hsched_pos k).le
      (TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀_pos k) hsw_bar).1
  exact ⟨hsw_bar, hcub_bar⟩

end

end Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
