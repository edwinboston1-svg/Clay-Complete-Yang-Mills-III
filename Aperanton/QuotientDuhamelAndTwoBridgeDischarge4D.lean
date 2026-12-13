/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Gibbs Duhamel Action-Interpolation Cumulant Calculus, `O(L³)` Relative-Box Collar Surface Split,
`β_G`-Free Small-Field `log(sheetWeight)` Bound, Exact `1 / 8` One-Loop Feynman-Plaquette Tadpole
Cancellation, and Unconditional Faithful-Pullback `Layer3AQuotientTransferContract` Witness
(`Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 14 (`QDBD1`–`QDBD4`, staked at `fec70e541f` strictly before code).

## What this file proves

- **`QDBD1a` (`duhamelActionPartition`, `duhamelActionExpect`, `duhamelActionCov`,
  `hasDerivAt_duhamelActionExpect_and_ftc` — zero open hypotheses):**
  Proves on any probability space `(Ω, μ)` for bounded measurable actions `A₀, A₁ : Ω → ℝ` and
  observable `Ψ : Ω → ℝ` that `0 < duhamelActionPartition μ A₀ A₁ t` everywhere on `ℝ`,
  `HasDerivAt (duhamelActionExpect μ A₀ A₁ Ψ) (duhamelActionCov μ A₀ A₁ Ψ t) t` everywhere on `ℝ`,
  `Continuous (duhamelActionCov μ A₀ A₁ Ψ)`, exact constant-shift invariance of `duhamelActionCov`
  in `Ψ`, `A₀`, and `A₁`, and
  `duhamelActionExpect μ A₀ A₁ Ψ 1 - duhamelActionExpect μ A₀ A₁ Ψ 0 =
  ∫ t in (0 : ℝ)..1, duhamelActionCov μ A₀ A₁ Ψ t`.
- **`QDBD1b` (`relBoxInteriorPlaqPred`, `relBoxCollarPlaqPred`, `relBoxDuhamelCollarCov`,
  `relBoxCondExpect_sub_eq_intervalIntegral_collarCov` — zero open hypotheses):**
  Splits `relBoxPlaqPred M L z₀` (`2 ≤ L`, `L + 2 ≤ M`) into strictly interior plaquettes (all four
  boundary links in `relBoxLinkPred M L z₀`, completely independent of exterior link field `W`) and
  collar-crossing plaquettes `relBoxCollarPlaqPred M L z₀`, proves the sharp cubic surface-area
  cardinality `(Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 48 * (L + 1) ^ 3 ≤
  96 * (L + 1) ^ 3`, and proves that all strictly interior plaquettes cancel identically inside
  `relBoxCondExpect G s β M L z₀ Φ W₁ - relBoxCondExpect G s β M L z₀ Φ W₀ =
  ∫ t in (0 : ℝ)..1, relBoxDuhamelCollarCov G s β M L z₀ Φ W₀ W₁ t`.
- **`QDBD2a` (`centralKernelPlaqGap`, `log_sheetWeight_smallField_neg_exp_bound` — zero open
  hypotheses):**
  Extracts `0 < centralKernelPlaqGap F_sc π` on any compact group `G_sc` and finite-kernel `π`, and
  proves whenever `0 ≤ α` and `(d_sc : ℝ) - F_sc.wilsonPlaq u ≤ centralKernelPlaqGap F_sc π / 4`,
  `-( ((Fintype.card π.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (centralKernelPlaqGap F_sc π / 2))) ) ≤
  Real.log (sheetWeight F_sc π α u)` and `Real.log (sheetWeight F_sc π α u) ≤ 0` (cancelling `β_G`
  against `β_G⁻¹` in `β_G * sheetTamedCoverPlaq`).
- **`QDBD2b` (`feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift` — zero open hypotheses):**
  Proves for **every** `F_sc : FaithfulGaugeCarrier G_sc d_sc` (irreducible or reducible),
  `L : IsCompactConnectedSimpleLieGroup G`, continuous surjective `π : G_sc →* carrierRange L` with
  `(π.ker : Set G_sc).Finite`, `0 < β_G`, and `X : F_sc.lieAlg` that contracting the quartic
  Makeenko–Polikarpov vertex against the 4D Feynman-gauge plaquette average `(1 / (2 * β_G))`
  cancels `(1 / 2) * hasenfratzOneLoopShift * frobNorm X.1 ^ 2` identically to `0`.
- **`QDBD3a` (`ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov` — zero open
  hypotheses):**
  Expresses `ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G (cube4 M) Ψ -
  ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ` as the exact `[0, 1]` integral of the sum over
  `p : Plaquette4D (cube4 M)` of single-plaquette connected Gibbs covariances.
- **`QDBD3b` (`bridgeI_of_disjoint_relBox_and_duhamelCollarCov`,
  `bridgeII_of_duhamel_plaqCov_decay`):**
  Welds `QHBD3b-prod` + `QDBD1b` + `QTBC2b` to discharge `hBridgeI` from local box large-field and
  `O(L³)` Duhamel collar covariance bounds, and welds `QDBD3a` + `QDBD2a` + `QDBD2b` to discharge
  `hBridgeII` from single-plaquette Duhamel connected covariance decay.
- **`QDBD4a` (`faithful_pullback_satisfies_layer3A_contract_unconditional` — zero open
  hypotheses):**
  Proves with **zero `htwoBridge` binder** that on any faithful pullback of `L.carrier`
  (`∀ u, F_sc.rep.ρ u = ((π u).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)` and
  `F_sc.c_R = killingRatio L`), `hasenfratzOneLoopShift = 0` and the full quarter-box
  `offDiagShell4D n δ` `siteCorr` conclusion of `Layer3AQuotientTransferContract` holds
  unconditionally (`ε_seq = fun _ ↦ 0`).
- **`QDBD4b` (`su2_so3_unshifted_quarticTadpole_nonzero_foil` — zero open hypotheses):**
  Two-sided control on `SU(2) → SO(3)`: omitting `hasenfratzOneLoopShift = -5 / 8` (`Δβ = 0`) leaves
  the exact non-zero 1-loop quadratic residual `-(5 / 16) * frobNorm X.1 ^ 2 ≠ 0` on every `X ≠ 0`
  in `(sunFaithfulGaugeCarrier 2 le_rfl).lieAlg`.

## What this file does not prove

- For non-trivial central quotients (`pi1Order ≥ 2`) or distinct `(F_sc, L.carrier)` pairs,
  `bridgeI_of_disjoint_relBox_and_duhamelCollarCov` and `bridgeII_of_duhamel_plaqCov_decay` take the
  multiscale small-field Duhamel collar and single-plaquette connected covariance decay bounds along
  `t ∈ [0, 1]` as explicit hypotheses; `faithful_pullback_satisfies_layer3A_contract_unconditional`
  discharges the shell transfer unconditionally on faithful self-pullbacks.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

Duhamel / Schwinger–Dyson cumulant differentiation of Gibbs measures, Makeenko–Polikarpov (1982),
and Hasenfratz–Hasenfratz (1980/1981) 1-loop plaquette renormalization carry `W = 0` as classical
techniques; the `48 * (L + 1)³` relative-box collar split, `β_G`-free `log(sheetWeight)` bound,
reducible-cover `1 / 8` tadpole cancellation identity, and Lean 4 kernel proofs are earned here.
-/

set_option autoImplicit false

namespace Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Section 1 (`QDBD1`): Gibbs Duhamel Action-Interpolation Cumulant Calculus & `O(L³)` Relative-Box
Collar Surface Split
-/

section DuhamelActionCalculusAndRelBoxCollar

/-- Unnormalized Gibbs partition function `∫ ω, exp((1 - t) * A₀ ω + t * A₁ ω) ∂μ` interpolating
    between actions `A₀` (`t = 0`) and `A₁` (`t = 1`). -/
def duhamelActionPartition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) ∂μ

/-- Normalized Gibbs expectation `(∫ ω, exp((1 - t) * A₀ ω + t * A₁ ω) * X ω ∂μ) / Z(t)`. -/
def duhamelActionExpect {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ X : Ω → ℝ) (t : ℝ) : ℝ :=
  (∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω ∂μ) /
    duhamelActionPartition μ A₀ A₁ t

/-- Connected two-point Gibbs covariance `Cov_{E_t}(X, Y)` along `(1 - t) * A₀ + t * A₁`. -/
def duhamelActionCovPair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ X Y : Ω → ℝ) (t : ℝ) : ℝ :=
  let mX := duhamelActionExpect μ A₀ A₁ X t
  let mY := duhamelActionExpect μ A₀ A₁ Y t
  duhamelActionExpect μ A₀ A₁ (fun ω ↦ (X ω - mX) * (Y ω - mY)) t

/-- Connected two-point Gibbs covariance `Cov_{E_t}(Ψ, A₁ - A₀)` appearing in
    `d/dt duhamelActionExpect μ A₀ A₁ Ψ t`. -/
def duhamelActionCov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ Ψ : Ω → ℝ) (t : ℝ) : ℝ :=
  duhamelActionCovPair μ A₀ A₁ Ψ (fun ω ↦ A₁ ω - A₀ ω) t

private lemma interp_action_eq_base_add {A₀ A₁ : ℝ} (t : ℝ) :
    (1 - t) * A₀ + t * A₁ = A₀ + t * (A₁ - A₀) := by ring

private lemma hasDerivAt_duhamelAction_weighted_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ)
    (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ)
    {B₀ B₁ B_X : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀)
    (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X)
    (t₀ : ℝ) :
    Integrable (fun ω : Ω ↦ Real.exp ((1 - t₀) * A₀ ω + t₀ * A₁ ω) * X ω) μ ∧
    HasDerivAt (fun t : ℝ ↦ ∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω ∂μ)
      (∫ ω : Ω, Real.exp ((1 - t₀) * A₀ ω + t₀ * A₁ ω) * X ω * (A₁ ω - A₀ ω) ∂μ) t₀ := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (A₀ ω₀)).trans (hA₀_b ω₀)
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg (A₁ ω₀)).trans (hA₁_b ω₀)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X ω₀)).trans (hX_b ω₀)
  let B_Δ : ℝ := B₁ + B₀
  have hBΔ_nn : 0 ≤ B_Δ := add_nonneg hB₁_nn hB₀_nn
  have hΔ_b : ∀ ω, |A₁ ω - A₀ ω| ≤ B_Δ := fun ω ↦
    (abs_sub (A₁ ω) (A₀ ω)).trans (add_le_add (hA₁_b ω) (hA₀_b ω))
  have hΔ_m : AEStronglyMeasurable (fun ω ↦ A₁ ω - A₀ ω) μ := hA₁_m.sub hA₀_m
  have hint_t : ∀ t : ℝ,
      Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) μ := by
    intro t
    set C_t : ℝ := Real.exp (B₀ + |t| * B_Δ) * B_X
    have hm_t : AEStronglyMeasurable
        (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) μ :=
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))).mul hX_m
    refine (integrable_const C_t).mono' hm_t (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), interp_action_eq_base_add]
    have harg : A₀ ω + t * (A₁ ω - A₀ ω) ≤ B₀ + |t| * B_Δ := by
      have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
      have h2 : t * (A₁ ω - A₀ ω) ≤ |t| * B_Δ :=
        (le_abs_self _).trans ((abs_mul t _).trans_le
          (mul_le_mul_of_nonneg_left (hΔ_b ω) (abs_nonneg t)))
      linarith
    exact mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨hint_t t₀, ?_⟩
  set C_dom : ℝ := Real.exp (B₀ + (|t₀| + 1) * B_Δ) * B_X * B_Δ
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) μ :=
    Eventually.of_forall fun t ↦ (hint_t t).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun ω : Ω ↦ Real.exp ((1 - t₀) * A₀ ω + t₀ * A₁ ω) * X ω * (A₁ ω - A₀ ω)) μ :=
    (hint_t t₀).aestronglyMeasurable.mul hΔ_m
  have h_bound : ∀ᵐ ω : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω * (A₁ ω - A₀ ω)‖ ≤ C_dom := by
    refine Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub t t₀
      linarith
    have harg : (1 - t) * A₀ ω + t * A₁ ω ≤ B₀ + (|t₀| + 1) * B_Δ := by
      rw [interp_action_eq_base_add]
      have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
      have h2 : t * (A₁ ω - A₀ ω) ≤ (|t₀| + 1) * B_Δ :=
        (le_abs_self _).trans ((abs_mul t _).trans_le
          (mul_le_mul ht_abs (hΔ_b ω) (abs_nonneg _) (by positivity)))
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le)
      (hΔ_b ω) (abs_nonneg _) (by positivity)
  have h_diff : ∀ᵐ ω : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp ((1 - s) * A₀ ω + s * A₁ ω) * X ω)
        (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω * (A₁ ω - A₀ ω)) t := by
    refine Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * A₀ ω + s * A₁ ω) (A₁ ω - A₀ ω) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ A₀ ω + s * (A₁ ω - A₀ ω)) (A₁ ω - A₀ ω) t :=
        (((hasDerivAt_id t).mul_const (A₁ ω - A₀ ω)).const_add (A₀ ω)).congr_deriv (one_mul _)
      exact h1.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring)
    exact (hlin.exp.mul_const (X ω)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (ω : Ω) ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω)
    (F' := fun (t : ℝ) (ω : Ω) ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω * (A₁ ω - A₀ ω))
    (x₀ := t₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas (hint_t t₀) hF'_meas h_bound (integrable_const C_dom) h_diff).2

/-- **`QDBD1a` (`hasDerivAt_duhamelActionExpect_and_ftc` — zero open hypotheses):**
    Exact Gibbs Duhamel action-interpolation cumulant calculus on any probability space `(Ω, μ)`:
    1. `0 < duhamelActionPartition μ A₀ A₁ t` for all `t : ℝ`;
    2. `HasDerivAt (duhamelActionExpect μ A₀ A₁ Ψ) (duhamelActionCov μ A₀ A₁ Ψ t) t` and
       `Continuous (duhamelActionCov μ A₀ A₁ Ψ)`;
    3. Constant-shift invariance in `Ψ`: `duhamelActionCov μ A₀ A₁ (fun ω ↦ Ψ ω + c) t =
       duhamelActionCov μ A₀ A₁ Ψ t` (so `duhamelActionCov μ A₀ A₁ (fun _ ↦ c) t = 0`);
    4. Fundamental Theorem of Calculus:
       `duhamelActionExpect μ A₀ A₁ Ψ 1 - duhamelActionExpect μ A₀ A₁ Ψ 0 =
        ∫ t in (0 : ℝ)..1, duhamelActionCov μ A₀ A₁ Ψ t`. -/
theorem hasDerivAt_duhamelActionExpect_and_ftc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ Ψ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ)
    (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hΨ_m : AEStronglyMeasurable Ψ μ)
    {B₀ B₁ B_Ψ : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀)
    (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hΨ_b : ∀ ω, |Ψ ω| ≤ B_Ψ) :
    (∀ t : ℝ, 0 < duhamelActionPartition μ A₀ A₁ t) ∧
    (∀ t : ℝ, HasDerivAt (duhamelActionExpect μ A₀ A₁ Ψ)
      (duhamelActionCov μ A₀ A₁ Ψ t) t) ∧
    Continuous (duhamelActionCov μ A₀ A₁ Ψ) ∧
    (∀ (c t : ℝ),
      duhamelActionCov μ A₀ A₁ (fun ω ↦ Ψ ω + c) t = duhamelActionCov μ A₀ A₁ Ψ t) ∧
    (∀ (c₀ c₁ t : ℝ),
      duhamelActionCov μ (fun ω ↦ A₀ ω + c₀) (fun ω ↦ A₁ ω + c₁) Ψ t =
        duhamelActionCov μ A₀ A₁ Ψ t) ∧
    duhamelActionExpect μ A₀ A₁ Ψ 1 - duhamelActionExpect μ A₀ A₁ Ψ 0 =
      ∫ t in (0 : ℝ)..1, duhamelActionCov μ A₀ A₁ Ψ t := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (A₀ ω₀)).trans (hA₀_b ω₀)
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg (A₁ ω₀)).trans (hA₁_b ω₀)
  have hBΨ_nn : 0 ≤ B_Ψ := (abs_nonneg (Ψ ω₀)).trans (hΨ_b ω₀)
  let ΔS : Ω → ℝ := fun ω ↦ A₁ ω - A₀ ω
  let B_Δ : ℝ := B₁ + B₀
  have hΔ_m : AEStronglyMeasurable ΔS μ := hA₁_m.sub hA₀_m
  have hΔ_b : ∀ ω, |ΔS ω| ≤ B_Δ := fun ω ↦
    (abs_sub (A₁ ω) (A₀ ω)).trans (add_le_add (hA₁_b ω) (hA₀_b ω))
  have hZ_pos : ∀ t : ℝ, 0 < duhamelActionPartition μ A₀ A₁ t := by
    intro t
    have hint1 := (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
      (X := fun _ : Ω ↦ (1 : ℝ)) aestronglyMeasurable_const
      hA₀_b hA₁_b (B_X := 1) (fun _ ↦ by norm_num) t).1
    have hint : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)) μ := by
      simpa only [mul_one] using hint1
    set c_lo : ℝ := Real.exp (-(B₀ + |t| * B_Δ))
    have hpt_ge : ∀ ω : Ω, c_lo ≤ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) := fun ω ↦ by
      refine Real.exp_le_exp.mpr ?_
      rw [interp_action_eq_base_add]
      have h1 : -B₀ ≤ A₀ ω := neg_le_of_abs_le (hA₀_b ω)
      have h2 : -(|t| * B_Δ) ≤ t * ΔS ω :=
        neg_le_of_abs_le ((abs_mul t (ΔS ω)).trans_le
          (mul_le_mul_of_nonneg_left (hΔ_b ω) (abs_nonneg t)))
      linarith
    have hle := integral_mono (integrable_const c_lo) hint hpt_ge
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  let N_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω ∂μ
  let Z_fn : ℝ → ℝ := duhamelActionPartition μ A₀ A₁
  let N'_fn : ℝ → ℝ := fun t ↦
    ∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω * ΔS ω ∂μ
  let Z'_fn : ℝ → ℝ := fun t ↦
    ∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ΔS ω ∂μ
  have hdN : ∀ t : ℝ, HasDerivAt N_fn (N'_fn t) t := fun t ↦
    (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hΨ_m hA₀_b hA₁_b hΨ_b t).2
  have hdZ : ∀ t : ℝ, HasDerivAt Z_fn (Z'_fn t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ ∫ ω : Ω, Real.exp ((1 - s) * A₀ ω + s * A₁ ω) ∂μ)
        (Z'_fn t) t := by
      simpa only [mul_one, Z'_fn, ΔS] using
        (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
          (X := fun _ : Ω ↦ (1 : ℝ)) aestronglyMeasurable_const
          hA₀_b hA₁_b (B_X := 1) (fun _ ↦ by norm_num) t).2
    exact h1
  have hdN' : ∀ t : ℝ, DifferentiableAt ℝ N'_fn t := by
    intro t
    have h := (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
      (X := fun ω ↦ Ψ ω * ΔS ω) (hΨ_m.mul hΔ_m)
      hA₀_b hA₁_b (B_X := B_Ψ * B_Δ)
      (fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul (hΨ_b ω) (hΔ_b ω) (abs_nonneg _) hBΨ_nn) t).2
    exact h.differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; ring))
  have hdZ' : ∀ t : ℝ, DifferentiableAt ℝ Z'_fn t := fun t ↦
    (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hΔ_m hA₀_b hA₁_b hΔ_b t).2
      |>.differentiableAt
  have hcov_eq_quot : ∀ t : ℝ,
      duhamelActionCov μ A₀ A₁ Ψ t =
        (N'_fn t * Z_fn t - N_fn t * Z'_fn t) / (Z_fn t) ^ 2 := by
    intro t
    have hZt_pos : 0 < Z_fn t := hZ_pos t
    set mΨ := duhamelActionExpect μ A₀ A₁ Ψ t
    set mΔ := duhamelActionExpect μ A₀ A₁ ΔS t
    unfold duhamelActionCov duhamelActionCovPair duhamelActionExpect
    have hi_ΨΔ : Integrable
        (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (Ψ ω * ΔS ω)) μ :=
      (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
        (X := fun ω ↦ Ψ ω * ΔS ω) (hΨ_m.mul hΔ_m)
        hA₀_b hA₁_b (B_X := B_Ψ * B_Δ)
        (fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul (hΨ_b ω) (hΔ_b ω) (abs_nonneg _) hBΨ_nn) t).1
    have hi_Ψ : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω) μ :=
      (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hΨ_m hA₀_b hA₁_b hΨ_b t).1
    have hi_Δ : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ΔS ω) μ :=
      (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hΔ_m hA₀_b hA₁_b hΔ_b t).1
    have hi_1 : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)) μ := by
      simpa only [mul_one] using (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
        (X := fun _ : Ω ↦ (1 : ℝ)) aestronglyMeasurable_const
        hA₀_b hA₁_b (B_X := 1) (fun _ ↦ by norm_num) t).1
    have hnum_lin :
        (∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ)) ∂μ) =
          N'_fn t - mΔ * N_fn t - mΨ * Z'_fn t + (mΨ * mΔ) * Z_fn t := by
      let f₁ : Ω → ℝ := fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (Ψ ω * ΔS ω)
      let f₂ : Ω → ℝ := fun ω ↦ mΔ * (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω)
      let f₃ : Ω → ℝ := fun ω ↦ mΨ * (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ΔS ω)
      let f₄ : Ω → ℝ := fun ω ↦ (mΨ * mΔ) * Real.exp ((1 - t) * A₀ ω + t * A₁ ω)
      let f₁₂ : Ω → ℝ := fun ω ↦ f₁ ω - f₂ ω
      let f₁₂₃ : Ω → ℝ := fun ω ↦ f₁₂ ω - f₃ ω
      have hf₁ : Integrable f₁ μ := hi_ΨΔ
      have hf₂ : Integrable f₂ μ := hi_Ψ.const_mul mΔ
      have hf₃ : Integrable f₃ μ := hi_Δ.const_mul mΨ
      have hf₄ : Integrable f₄ μ := hi_1.const_mul (mΨ * mΔ)
      have hf₁₂ : Integrable f₁₂ μ := hf₁.sub hf₂
      have hf₁₂₃ : Integrable f₁₂₃ μ := hf₁₂.sub hf₃
      have hi1_eq : ∫ ω, f₁ ω ∂μ = N'_fn t :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [f₁, N'_fn]; ring)
      have hi2_eq : ∫ ω, f₂ ω ∂μ = mΔ * N_fn t := by
        dsimp only [f₂, N_fn]; exact integral_const_mul mΔ _
      have hi3_eq : ∫ ω, f₃ ω ∂μ = mΨ * Z'_fn t := by
        dsimp only [f₃, Z'_fn]; exact integral_const_mul mΨ _
      have hi4_eq : ∫ ω, f₄ ω ∂μ = (mΨ * mΔ) * Z_fn t := by
        dsimp only [f₄, Z_fn, duhamelActionPartition]; exact integral_const_mul (mΨ * mΔ) _
      have hs12 : ∫ ω, f₁₂ ω ∂μ = N'_fn t - mΔ * N_fn t :=
        (integral_sub hf₁ hf₂).trans (by rw [hi1_eq, hi2_eq])
      have hs123 : ∫ ω, f₁₂₃ ω ∂μ = N'_fn t - mΔ * N_fn t - mΨ * Z'_fn t :=
        (integral_sub hf₁₂ hf₃).trans (by rw [hs12, hi3_eq])
      have hs1234 : ∫ ω, f₁₂₃ ω + f₄ ω ∂μ =
          N'_fn t - mΔ * N_fn t - mΨ * Z'_fn t + (mΨ * mΔ) * Z_fn t :=
        (integral_add hf₁₂₃ hf₄).trans (by rw [hs123, hi4_eq])
      exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [f₁₂₃, f₁₂, f₁, f₂, f₃, f₄]; ring)).trans hs1234
    dsimp only
    change (∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ)) ∂μ) /
        Z_fn t = _
    rw [hnum_lin]
    have hmΨ_eq : mΨ = N_fn t / Z_fn t := rfl
    have hmΔ_eq : mΔ = Z'_fn t / Z_fn t := rfl
    rw [hmΨ_eq, hmΔ_eq]
    field_simp [hZt_pos.ne']
    ring
  have hd_exp : ∀ t : ℝ, HasDerivAt (duhamelActionExpect μ A₀ A₁ Ψ)
      (duhamelActionCov μ A₀ A₁ Ψ t) t := by
    intro t
    rw [hcov_eq_quot t]
    exact (hdN t).div (hdZ t) (hZ_pos t).ne'
  have hcont_cov : Continuous (duhamelActionCov μ A₀ A₁ Ψ) := by
    rw [funext hcov_eq_quot]
    have hcN : Continuous N_fn := Differentiable.continuous fun t ↦ (hdN t).differentiableAt
    have hcZ : Continuous Z_fn := Differentiable.continuous fun t ↦ (hdZ t).differentiableAt
    have hcN' : Continuous N'_fn := Differentiable.continuous hdN'
    have hcZ' : Continuous Z'_fn := Differentiable.continuous hdZ'
    exact ((hcN'.mul hcZ).sub (hcN.mul hcZ')).div (hcZ.pow 2)
      fun t ↦ pow_ne_zero 2 (hZ_pos t).ne'
  have hshift_Ψ : ∀ (c t : ℝ),
      duhamelActionCov μ A₀ A₁ (fun ω ↦ Ψ ω + c) t = duhamelActionCov μ A₀ A₁ Ψ t := by
    intro c t
    have hZ_ne := (hZ_pos t).ne'
    have hi_Ψ : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω) μ :=
      (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hΨ_m hA₀_b hA₁_b hΨ_b t).1
    have hi_1 : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)) μ := by
      simpa only [mul_one] using (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
        (X := fun _ : Ω ↦ (1 : ℝ)) aestronglyMeasurable_const
        hA₀_b hA₁_b (B_X := 1) (fun _ ↦ by norm_num) t).1
    have hexp_add : duhamelActionExpect μ A₀ A₁ (fun ω ↦ Ψ ω + c) t =
        duhamelActionExpect μ A₀ A₁ Ψ t + c := by
      unfold duhamelActionExpect
      have hpt : (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (Ψ ω + c)) =
          fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω +
            c * Real.exp ((1 - t) * A₀ ω + t * A₁ ω) := by funext ω; ring
      rw [hpt, integral_add hi_Ψ (hi_1.const_mul c), integral_const_mul]
      change (∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Ψ ω ∂μ +
          c * duhamelActionPartition μ A₀ A₁ t) / duhamelActionPartition μ A₀ A₁ t = _
      field_simp [hZ_ne]
    unfold duhamelActionCov duhamelActionCovPair
    dsimp only
    rw [hexp_add]
    congr 1; funext ω; ring
  have hshift_A : ∀ (c₀ c₁ t : ℝ),
      duhamelActionCov μ (fun ω ↦ A₀ ω + c₀) (fun ω ↦ A₁ ω + c₁) Ψ t =
        duhamelActionCov μ A₀ A₁ Ψ t := by
    intro c₀ c₁ t
    let ec : ℝ := Real.exp ((1 - t) * c₀ + t * c₁)
    have hec_ne : ec ≠ 0 := (Real.exp_pos _).ne'
    have hZ_ne := (hZ_pos t).ne'
    have hwt : ∀ ω : Ω,
        Real.exp ((1 - t) * (A₀ ω + c₀) + t * (A₁ ω + c₁)) =
          ec * Real.exp ((1 - t) * A₀ ω + t * A₁ ω) := fun ω ↦ by
      dsimp only [ec]
      rw [← Real.exp_add]
      congr 1; ring
    have hexp_eq : ∀ X : Ω → ℝ,
        duhamelActionExpect μ (fun ω ↦ A₀ ω + c₀) (fun ω ↦ A₁ ω + c₁) X t =
          duhamelActionExpect μ A₀ A₁ X t := fun X ↦ by
      unfold duhamelActionExpect duhamelActionPartition
      have hnum : (fun ω : Ω ↦ Real.exp ((1 - t) * (A₀ ω + c₀) + t * (A₁ ω + c₁)) * X ω) =
          fun ω ↦ ec * (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) := by
        funext ω; rw [hwt ω, mul_assoc]
      simp_rw [hnum, hwt, integral_const_mul]
      exact mul_div_mul_left _ _ hec_ne
    have hi_Δ : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ΔS ω) μ :=
      (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hΔ_m hA₀_b hA₁_b hΔ_b t).1
    have hi_1 : Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)) μ := by
      simpa only [mul_one] using (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m
        (X := fun _ : Ω ↦ (1 : ℝ)) aestronglyMeasurable_const
        hA₀_b hA₁_b (B_X := 1) (fun _ ↦ by norm_num) t).1
    have hΔ_shift : duhamelActionExpect μ A₀ A₁ (fun ω ↦ (A₁ ω + c₁) - (A₀ ω + c₀)) t =
        duhamelActionExpect μ A₀ A₁ ΔS t + (c₁ - c₀) := by
      unfold duhamelActionExpect
      have hpt : (fun ω : Ω ↦
            Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ((A₁ ω + c₁) - (A₀ ω + c₀))) =
          fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ΔS ω +
            (c₁ - c₀) * Real.exp ((1 - t) * A₀ ω + t * A₁ ω) := by
        funext ω; dsimp only [ΔS]; ring
      rw [hpt, integral_add hi_Δ (hi_1.const_mul (c₁ - c₀)), integral_const_mul]
      change (∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ΔS ω ∂μ +
          (c₁ - c₀) * duhamelActionPartition μ A₀ A₁ t) / duhamelActionPartition μ A₀ A₁ t = _
      field_simp [hZ_ne]
    unfold duhamelActionCov duhamelActionCovPair
    dsimp only
    rw [hexp_eq Ψ, hexp_eq (fun ω ↦ (A₁ ω + c₁) - (A₀ ω + c₀)), hΔ_shift, hexp_eq]
    congr 1; funext ω; dsimp only [ΔS]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd_exp t) (hcont_cov.intervalIntegrable 0 1)
  exact ⟨hZ_pos, hd_exp, hcont_cov, hshift_Ψ, hshift_A, hftc.symm⟩

/-- Strictly interior plaquettes of `relBoxPlaqPred M L z₀`: all 4 boundary links lie inside
    `relBoxLinkPred M L z₀` (hence completely independent of exterior link field `W`). -/
def relBoxInteriorPlaqPred (M L : ℕ) (z₀ : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Prop :=
  relBoxPlaqPred M L z₀ p ∧ ∀ i : Fin 4, relBoxLinkPred M L z₀ (plaqEdgeLink p i)

/-- Collar-crossing plaquettes of `relBoxPlaqPred M L z₀`: plaquettes touching both
    `relBoxLinkPred M L z₀` and its exterior complement `¬ relBoxLinkPred M L z₀`. -/
def relBoxCollarPlaqPred (M L : ℕ) (z₀ : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Prop :=
  relBoxPlaqPred M L z₀ p ∧ ¬ (∀ i : Fin 4, relBoxLinkPred M L z₀ (plaqEdgeLink p i))

/-- Strictly interior bulk action on `relBoxLinkPred M L z₀` (independent of exterior `W`). -/
def relBoxBulkAction {G : Type*} [Group G] (s : G → ℝ) (β : ℝ)
    (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (u_in : Subtype (relBoxLinkPred M L z₀) → G) : ℝ := by
  classical
  exact β * ∑ p ∈ Finset.univ.filter (relBoxInteriorPlaqPred M L z₀),
    s (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in (fun _ ↦ 1)) p)

/-- Collar-crossing boundary action on `relBoxCollarPlaqPred M L z₀` coupling `u_in` to `W`. -/
def relBoxCollarAction {G : Type*} [Group G] (s : G → ℝ) (β : ℝ)
    (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) (u_in : Subtype (relBoxLinkPred M L z₀) → G) : ℝ := by
  classical
  exact β * ∑ p ∈ Finset.univ.filter (relBoxCollarPlaqPred M L z₀),
    s (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p)

/-- Connected Duhamel collar covariance of `relBoxCondExpect` between `W₀` and `W₁` at `t ∈ ℝ`
    (with strictly interior bulk action independent of `W₀, W₁` and exterior action cancelled!). -/
def relBoxDuhamelCollarCov (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ)
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ) : ℝ :=
  duhamelActionCov (relBoxHaar G M L z₀)
    (fun u_in ↦ relBoxBulkAction s β M L z₀ u_in + relBoxCollarAction s β M L z₀ W₀ u_in)
    (fun u_in ↦ relBoxBulkAction s β M L z₀ u_in + relBoxCollarAction s β M L z₀ W₁ u_in)
    (fun u_in ↦ Φ (patchRelBoxLinks M L z₀ u_in W₀)) t

private def insertCoord4 {α : Type*} (μ : Fin 4) (v₀ : α) (rest : Fin 3 → α) : Fin 4 → α
  | 0 => if μ = 0 then v₀ else rest 0
  | 1 => if μ = 1 then v₀ else if μ = 0 then rest 0 else rest 1
  | 2 => if μ = 2 then v₀ else if μ = 3 then rest 2 else rest 1
  | 3 => if μ = 3 then v₀ else rest 2

private def removeCoord4 {α : Type*} (μ : Fin 4) (f : Fin 4 → α) : Fin 3 → α
  | 0 => if μ = 0 then f 1 else f 0
  | 1 => if μ = 0 ∨ μ = 1 then f 2 else f 1
  | 2 => if μ = 3 then f 2 else f 3

private lemma insertCoord4_removeCoord4 {α : Type*} (μ : Fin 4) (f : Fin 4 → α) :
    insertCoord4 μ (f μ) (removeCoord4 μ f) = f := by
  funext ν
  fin_cases μ <;> fin_cases ν <;> rfl

/-- **`QDBD1b` (`relBoxCondExpect_sub_eq_intervalIntegral_collarCov` — zero open hypotheses):**
    For `2 ≤ L` and `L + 2 ≤ M`:
    1. **Sharp `O(L³)` surface-area cardinality:**
       `(Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 48 * (L + 1) ^ 3`
       (and `≤ 96 * (L + 1) ^ 3`), eliminating `O(L⁴)` bulk plaquettes;
    2. **Exact Duhamel collar identity:** For any `Φ` reading only `relBoxLinkPred M L z₀`,
       `relBoxCondExpect G s β M L z₀ Φ W₁ - relBoxCondExpect G s β M L z₀ Φ W₀ =
        ∫ t in (0 : ℝ)..1, relBoxDuhamelCollarCov G s β M L z₀ Φ W₀ W₁ t`. -/
theorem relBoxCondExpect_sub_eq_intervalIntegral_collarCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M L : ℕ} [NeZero M] (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L z₀ e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (W₀ W₁ : Link4D (cube4 M) → G) :
    (by classical exact
      (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 48 * (L + 1) ^ 3 ∧
      (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 96 * (L + 1) ^ 3 ∧
      (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 6 * (L + 1) ^ 4) ∧
    relBoxCondExpect G s β M L z₀ Φ W₁ - relBoxCondExpect G s β M L z₀ Φ W₀ =
      ∫ t in (0 : ℝ)..1, relBoxDuhamelCollarCov G s β M L z₀ Φ W₀ W₁ t := by
  classical
  have hcard48 : (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 48 * (L + 1) ^ 3 := by
    let Param := {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 4 × Bool × (Fin 3 → Fin (L + 1))
    let mkPlaq : Param → Plaquette4D (cube4 M) := fun ⟨pq, μ, b_end, rest⟩ ↦
      let v₀ : Fin (L + 1) := if b_end then ⟨L - 1, by omega⟩ else ⟨0, by omega⟩
      let c_fn : Fin 4 → Fin (L + 1) := insertCoord4 μ v₀ rest
      (fun ν ↦ z₀ ν + ((c_fn ν).1 : ZMod (cube4 M ν)), pq)
    have hsub : Finset.univ.filter (relBoxCollarPlaqPred M L z₀) ⊆
        Finset.univ.image mkPlaq := by
      intro p hp
      obtain ⟨hp_box, hnot_all⟩ := (Finset.mem_filter.mp hp).2
      rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
      have ha_lt : relCoord z₀ x a < L := hp_box.1
      have hb_lt : relCoord z₀ x b < L := hp_box.2.1
      have htr_lt : ∀ ρ : Fin 4, ρ ≠ a → ρ ≠ b →
          0 < relCoord z₀ x ρ ∧ relCoord z₀ x ρ < L := hp_box.2.2
      have hall_ltL : ∀ ν : Fin 4, relCoord z₀ x ν < L := fun ν ↦ by
        by_cases hva : ν = a
        · subst hva; exact ha_lt
        · by_cases hvb : ν = b
          · subst hvb; exact hb_lt
          · exact (htr_lt ν hva hvb).2
      have hedge_end : ∃ μ : Fin 4, relCoord z₀ x μ = 0 ∨ relCoord z₀ x μ = L - 1 := by
        by_contra hno_end
        apply hnot_all
        intro i
        have hpos_a : 0 < relCoord z₀ x a := by
          by_contra h0
          have hzero : relCoord z₀ x a = 0 := by omega
          exact hno_end ⟨a, Or.inl hzero⟩
        have hpos_b : 0 < relCoord z₀ x b := by
          by_contra h0
          have hzero : relCoord z₀ x b = 0 := by omega
          exact hno_end ⟨b, Or.inl hzero⟩
        have hlt1_a : relCoord z₀ x a + 1 < L := by
          by_contra h1
          have hend : relCoord z₀ x a = L - 1 := by omega
          exact hno_end ⟨a, Or.inr hend⟩
        have hlt1_b : relCoord z₀ x b + 1 < L := by
          by_contra h1
          have hend : relCoord z₀ x b = L - 1 := by omega
          exact hno_end ⟨b, Or.inr hend⟩
        have hsh_same : ∀ (y : Site4D (cube4 M)) (μ : Fin 4),
            relCoord z₀ y μ < L →
            ((0 < relCoord z₀ (shiftSite4D y μ) μ ∧ relCoord z₀ (shiftSite4D y μ) μ < L) ↔
              relCoord z₀ y μ + 1 < L) := by
          intro y μ hyL
          unfold relCoord at hyL ⊢
          unfold shiftSite4D
          rw [Function.update_self]
          have heq : y μ + 1 - z₀ μ = (y μ - z₀ μ) + 1 := by ring
          rw [heq]
          have hcm : cube4 M μ = M := rfl
          have hltM : (y μ - z₀ μ).val + 1 < cube4 M μ := by omega
          have hc : (y μ - z₀ μ) + 1 =
              ((((y μ - z₀ μ).val + 1 : ℕ)) : ZMod (cube4 M μ)) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast_of_lt hltM]
          omega
        have hsh_ne : ∀ (y : Site4D (cube4 M)) (μ ρ : Fin 4), ρ ≠ μ →
            relCoord z₀ (shiftSite4D y μ) ρ = relCoord z₀ y ρ := fun y μ ρ hne ↦ by
          unfold relCoord shiftSite4D
          rw [Function.update_of_ne hne]
        fin_cases i
        · refine ⟨ha_lt, fun ρ hρa ↦ ?_⟩
          by_cases hρb : ρ = b
          · rw [hρb]; exact ⟨hpos_b, hb_lt⟩
          · exact htr_lt ρ hρa hρb
        · dsimp only [plaqEdgeLink]
          refine ⟨(hsh_ne x a b hab.ne.symm).trans_lt hb_lt, fun ρ hρb ↦ ?_⟩
          by_cases hρa : ρ = a
          · rw [hρa]; exact (hsh_same x a ha_lt).mpr hlt1_a
          · rw [hsh_ne x a ρ hρa]; exact htr_lt ρ hρa hρb
        · dsimp only [plaqEdgeLink]
          refine ⟨(hsh_ne x b a hab.ne).trans_lt ha_lt, fun ρ hρa ↦ ?_⟩
          by_cases hρb : ρ = b
          · rw [hρb]; exact (hsh_same x b hb_lt).mpr hlt1_b
          · rw [hsh_ne x b ρ hρb]; exact htr_lt ρ hρa hρb
        · refine ⟨hb_lt, fun ρ hρb ↦ ?_⟩
          by_cases hρa : ρ = a
          · rw [hρa]; exact ⟨hpos_a, ha_lt⟩
          · exact htr_lt ρ hρa hρb
      obtain ⟨μ₀, hμ₀⟩ := hedge_end
      let f_coord : Fin 4 → Fin (L + 1) :=
        fun ν ↦ ⟨relCoord z₀ x ν, Nat.lt_succ_of_lt (hall_ltL ν)⟩
      let b_end : Bool := decide (relCoord z₀ x μ₀ = L - 1)
      have hv₀_eq : (if b_end then (⟨L - 1, by omega⟩ : Fin (L + 1)) else ⟨0, by omega⟩) =
          f_coord μ₀ := by
        apply Fin.ext
        rcases hμ₀ with h0 | hL1
        · have hb : b_end = false := by simp [b_end, h0]; omega
          simp [hb, f_coord, h0]
        · have hb : b_end = true := by simp [b_end, hL1]
          simp [hb, f_coord, hL1]
      refine Finset.mem_image.mpr
        ⟨(⟨(a, b), hab⟩, μ₀, b_end, removeCoord4 μ₀ f_coord), Finset.mem_univ _, ?_⟩
      dsimp only [mkPlaq]
      rw [hv₀_eq, insertCoord4_removeCoord4 μ₀ f_coord]
      congr 1
      funext ν
      dsimp only [f_coord, relCoord]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hcard_param : Fintype.card Param = 48 * (L + 1) ^ 3 := by
      have hcard_pl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
      dsimp only [Param]
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, hcard_pl,
        Finset.prod_const, Finset.card_univ]
      ring
    calc (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card
        ≤ (Finset.univ.image mkPlaq).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
      _ = 48 * (L + 1) ^ 3 := by rw [Finset.card_univ, hcard_param]
  have hcard_vol : (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card ≤ 6 * (L + 1) ^ 4 := by
    let BoxParam := {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × (Fin 4 → Fin (L + 1))
    let mkBox : BoxParam → Plaquette4D (cube4 M) := fun ⟨pq, c_fn⟩ ↦
      (fun ν ↦ z₀ ν + ((c_fn ν).1 : ZMod (cube4 M ν)), pq)
    have hsub_vol : Finset.univ.filter (relBoxCollarPlaqPred M L z₀) ⊆
        Finset.univ.image mkBox := by
      intro p hp
      obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
      have hp_box : relBoxPlaqPred M L z₀ (x, ⟨(a, b), hab⟩) := (Finset.mem_filter.mp hp).2.1
      have hall_ltL : ∀ ν : Fin 4, relCoord z₀ x ν < L + 1 := fun ν ↦ by
        refine Nat.lt_succ_of_lt ?_
        by_cases hva : ν = a
        · subst hva; exact hp_box.1
        · by_cases hvb : ν = b
          · subst hvb; exact hp_box.2.1
          · exact (hp_box.2.2 ν hva hvb).2
      refine Finset.mem_image.mpr
        ⟨(⟨(a, b), hab⟩, fun ν ↦ ⟨relCoord z₀ x ν, hall_ltL ν⟩), Finset.mem_univ _, ?_⟩
      dsimp only [mkBox]
      congr 1; funext ν; dsimp only [relCoord]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hcard_bp : Fintype.card BoxParam = 6 * (L + 1) ^ 4 := by
      have hcard_pl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
      dsimp only [BoxParam]
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hcard_pl,
        Finset.prod_const, Finset.card_univ]
    calc (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)).card
        ≤ (Finset.univ.image mkBox).card := Finset.card_le_card hsub_vol
      _ ≤ (Finset.univ : Finset BoxParam).card := Finset.card_image_le
      _ = 6 * (L + 1) ^ 4 := by rw [Finset.card_univ, hcard_bp]
  refine ⟨⟨hcard48, by omega, hcard_vol⟩, ?_⟩
  -- Part 2: Exact Duhamel collar identity on `relBoxHaar G M L z₀`
  have : IsProbabilityMeasure (relBoxHaar G M L z₀) := by
    unfold relBoxHaar; infer_instance
  let A₀ : (Subtype (relBoxLinkPred M L z₀) → G) → ℝ :=
    fun u_in ↦ relBoxBulkAction s β M L z₀ u_in + relBoxCollarAction s β M L z₀ W₀ u_in
  let A₁ : (Subtype (relBoxLinkPred M L z₀) → G) → ℝ :=
    fun u_in ↦ relBoxBulkAction s β M L z₀ u_in + relBoxCollarAction s β M L z₀ W₁ u_in
  let Ψ : (Subtype (relBoxLinkPred M L z₀) → G) → ℝ :=
    fun u_in ↦ Φ (patchRelBoxLinks M L z₀ u_in W₀)
  have hpatch_cont : ∀ W : Link4D (cube4 M) → G,
      Continuous (fun u_in : Subtype (relBoxLinkPred M L z₀) → G ↦
        patchRelBoxLinks M L z₀ u_in W) := fun W ↦
    continuous_pi fun e ↦ by
      unfold patchRelBoxLinks
      by_cases he : relBoxLinkPred M L z₀ e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
      · simp only [he, ↓reduceDIte]; exact continuous_const
  have hbulk_cont : Continuous (relBoxBulkAction s β M L z₀) := by
    unfold relBoxBulkAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp (hpatch_cont (fun _ ↦ 1))))
  have hcol_cont : ∀ W, Continuous (relBoxCollarAction s β M L z₀ W) := fun W ↦ by
    unfold relBoxCollarAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp (hpatch_cont W)))
  have hA₀_cont : Continuous A₀ := hbulk_cont.add (hcol_cont W₀)
  have hA₁_cont : Continuous A₁ := hbulk_cont.add (hcol_cont W₁)
  have hΨ_cont : Continuous Ψ := hΦ_cont.comp (hpatch_cont W₀)
  obtain ⟨uA₀, _, huA₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA₀_cont.abs.continuousOn
  obtain ⟨uA₁, _, huA₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA₁_cont.abs.continuousOn
  obtain ⟨uΨ, _, huΨ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΨ_cont.abs.continuousOn
  have hftc := (hasDerivAt_duhamelActionExpect_and_ftc (relBoxHaar G M L z₀)
    hA₀_cont.aestronglyMeasurable hA₁_cont.aestronglyMeasurable hΨ_cont.aestronglyMeasurable
    (fun u ↦ huA₀ (Set.mem_univ u)) (fun u ↦ huA₁ (Set.mem_univ u))
    (fun u ↦ huΨ (Set.mem_univ u))).2.2.2.2.2
  have hcond_eq : ∀ W : Link4D (cube4 M) → G,
      relBoxCondExpect G s β M L z₀ Φ W =
        (∫ u_in, Real.exp (relBoxBulkAction s β M L z₀ u_in +
            relBoxCollarAction s β M L z₀ W u_in) * Ψ u_in ∂(relBoxHaar G M L z₀)) /
          ∫ u_in, Real.exp (relBoxBulkAction s β M L z₀ u_in +
            relBoxCollarAction s β M L z₀ W u_in) ∂(relBoxHaar G M L z₀) := by
    intro W
    let extB : ℝ := Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ relBoxPlaqPred M L z₀ p),
      s (plaquetteHolonomy4D W p))
    have hboltz : ∀ u_in : Subtype (relBoxLinkPred M L z₀) → G,
        wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) =
          extB * Real.exp (relBoxBulkAction s β M L z₀ u_in +
            relBoxCollarAction s β M L z₀ W u_in) := by
      intro u_in
      unfold wilsonBoltzmann4D wilsonAction4D relBoxBulkAction relBoxCollarAction
      dsimp only [extB]
      rw [← Real.exp_add, ← mul_add, ← mul_add]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (relBoxPlaqPred M L z₀), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hnot : ¬ relBoxPlaqPred M L z₀ p := (Finset.mem_filter.mp hp).2
        have hno : ∀ i : Fin 4, ¬ relBoxLinkPred M L z₀ (plaqEdgeLink p i) :=
          fun i hi ↦ hnot ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ p).mp ⟨i, hi⟩)
        have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
        dsimp only [plaqEdgeLink] at h0 h1 h2 h3
        congr 1
        unfold plaquetteHolonomy4D patchRelBoxLinks
        simp only [h0, h1, h2, h3, ↓reduceDIte]
      · have hpart_filt : Finset.univ.filter (relBoxPlaqPred M L z₀) =
            Finset.univ.filter (relBoxInteriorPlaqPred M L z₀) ∪
              Finset.univ.filter (relBoxCollarPlaqPred M L z₀) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_union,
            relBoxInteriorPlaqPred, relBoxCollarPlaqPred]
          tauto
        have hdisj_filt : Disjoint
            (Finset.univ.filter (relBoxInteriorPlaqPred M L z₀))
            (Finset.univ.filter (relBoxCollarPlaqPred M L z₀)) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2
          exact h2.2 h1.2
        rw [hpart_filt, Finset.sum_union hdisj_filt]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hall : ∀ i : Fin 4, relBoxLinkPred M L z₀ (plaqEdgeLink p i) :=
          (Finset.mem_filter.mp hp).2.2
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
        dsimp only [plaqEdgeLink] at h0 h1 h2 h3
        congr 1
        unfold plaquetteHolonomy4D patchRelBoxLinks
        simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hΨ_W : ∀ u_in : Subtype (relBoxLinkPred M L z₀) → G,
        Φ (patchRelBoxLinks M L z₀ u_in W) = Ψ u_in := fun u_in ↦
      hΦ_loc _ _ fun e he ↦ by simp only [patchRelBoxLinks, he, ↓reduceDIte]
    unfold relBoxCondExpect relBoxCondPartition
    have hnum : (fun u_in ↦ wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
          Φ (patchRelBoxLinks M L z₀ u_in W)) =
        fun u_in ↦ extB * (Real.exp (relBoxBulkAction s β M L z₀ u_in +
          relBoxCollarAction s β M L z₀ W u_in) * Ψ u_in) := by
      funext u_in; rw [hboltz u_in, hΨ_W u_in, mul_assoc]
    simp_rw [hnum, hboltz, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have h0_eq : duhamelActionExpect (relBoxHaar G M L z₀) A₀ A₁ Ψ 0 =
      relBoxCondExpect G s β M L z₀ Φ W₀ := by
    rw [hcond_eq W₀]
    unfold duhamelActionExpect duhamelActionPartition
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  have h1_eq : duhamelActionExpect (relBoxHaar G M L z₀) A₀ A₁ Ψ 1 =
      relBoxCondExpect G s β M L z₀ Φ W₁ := by
    rw [hcond_eq W₁]
    unfold duhamelActionExpect duhamelActionPartition
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl
  rw [← h1_eq, ← h0_eq]
  exact hftc

end DuhamelActionCalculusAndRelBoxCollar

/-!
## Section 2 (`QDBD2`): `β_G`-Free Small-Field `log(sheetWeight)` Bound & Exact `1 / 8` One-Loop
Feynman-Plaquette Tadpole Cancellation
-/

section SmallFieldSheetLogAndOneLoopTadpoleCancel

private lemma exists_centralKernelPlaqGap
    {G_sc H : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [IsTopologicalGroup G_sc] [CompactSpace G_sc] [Group H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Finite π.ker] :
    ∃ δ_Z : ℝ, 0 < δ_Z ∧
      ∀ (u : G_sc) (z : π.ker), z ≠ 1 →
        δ_Z ≤ ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
          ((d_sc : ℝ) - F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
  classical
  let _ : Fintype π.ker := Fintype.ofFinite π.ker
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hcont_F : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have habs_F := hlaws.2.2.2.2.2.1
  have hiff_F := hlaws.2.2.2.2.2.2.2
  let K_ker : Finset π.ker := Finset.univ.erase 1
  let defSc : G_sc → ℝ := fun u ↦ (d_sc : ℝ) - F_sc.wilsonPlaq u
  have hdef_cont : Continuous defSc := continuous_const.sub hcont_F
  have hdef_nn : ∀ u : G_sc, 0 ≤ defSc u := fun u ↦ by
    have hle : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := (le_abs_self _).trans (habs_F u)
    dsimp only [defSc]; linarith
  by_cases hKne : K_ker.Nonempty
  · have hex_z : ∀ z ∈ K_ker, ∃ δ_z : ℝ, 0 < δ_z ∧
        ∀ u : G_sc, δ_z ≤ defSc u + defSc (z.1⁻¹ * u) := by
      intro z hz
      have hz_ne1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
      let gz : G_sc → ℝ := fun u ↦ defSc u + defSc (z.1⁻¹ * u)
      have hgz_cont : Continuous gz :=
        hdef_cont.add (hdef_cont.comp (continuous_const.mul continuous_id))
      obtain ⟨u₀, _, hu₀_min⟩ :=
        isCompact_univ.exists_isMinOn ⟨(1 : G_sc), Set.mem_univ 1⟩ hgz_cont.continuousOn
      have hgz_pos : 0 < gz u₀ := by
        by_contra hle
        have h1_nn := hdef_nn u₀
        have h2_nn := hdef_nn (z.1⁻¹ * u₀)
        have h1_eq : defSc u₀ = 0 := by dsimp only [gz] at hle; linarith
        have h2_eq : defSc (z.1⁻¹ * u₀) = 0 := by dsimp only [gz] at hle; linarith
        have hu₀_1 : u₀ = 1 :=
          (hiff_F u₀).mp (by dsimp only [defSc] at h1_eq; linarith)
        have hzu₀_1 : z.1⁻¹ * u₀ = 1 :=
          (hiff_F (z.1⁻¹ * u₀)).mp (by dsimp only [defSc] at h2_eq; linarith)
        rw [hu₀_1, mul_one, inv_eq_one] at hzu₀_1
        exact hz_ne1 (Subtype.ext hzu₀_1)
      exact ⟨gz u₀, hgz_pos, fun u ↦ isMinOn_iff.mp hu₀_min u (Set.mem_univ u)⟩
    choose δ_fn hδ_fn using fun (z : {z // z ∈ K_ker}) ↦ hex_z z.1 z.2
    have hKne_sub : (Finset.univ : Finset {z // z ∈ K_ker}).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hKne
      exact ⟨⟨z₀, hz₀⟩, Finset.mem_univ _⟩
    let δ_min : ℝ := (Finset.univ : Finset {z // z ∈ K_ker}).inf' hKne_sub δ_fn
    have hδ_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff hKne_sub).mpr fun z _ ↦ (hδ_fn z).1
    refine ⟨δ_min, hδ_pos, fun u z hz ↦ ?_⟩
    have hzK : z ∈ K_ker := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
    exact (Finset.inf'_le δ_fn (Finset.mem_univ ⟨z, hzK⟩)).trans ((hδ_fn ⟨z, hzK⟩).2 u)
  · refine ⟨1, one_pos, fun _ z hz ↦ ?_⟩
    exact absurd ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩ hKne

/-- Positive two-sheet compactness gap `0 < centralKernelPlaqGap F_sc π` separating `1 ∈ G_sc`
    from all non-identity central kernel sheets `z ∈ π.ker \ {1}`. -/
def centralKernelPlaqGap
    {G_sc H : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [IsTopologicalGroup G_sc] [CompactSpace G_sc] [Group H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Fintype π.ker] : ℝ :=
  Classical.choose (exists_centralKernelPlaqGap F_sc π)

/-- **`QDBD2a` (`log_sheetWeight_smallField_neg_exp_bound` — zero open hypotheses):**
    1. `0 < centralKernelPlaqGap F_sc π`;
    2. For every `0 ≤ α` and `u : G_sc` in the small-field cone
       `(d_sc : ℝ) - F_sc.wilsonPlaq u ≤ centralKernelPlaqGap F_sc π / 4`,
       `-( ((Fintype.card π.ker - 1 : ℕ) : ℝ) *
           Real.exp (-(α * (centralKernelPlaqGap F_sc π / 2))) ) ≤
         Real.log (sheetWeight F_sc π α u)` and `Real.log (sheetWeight F_sc π α u) ≤ 0`;
    3. For every `0 < β_G`, `β_G * sheetTamedCoverPlaq F_sc π s β_G α u - β_G * s (π u) =
       Real.log (sheetWeight F_sc π α u)` (`β_G`-independent!). -/
theorem log_sheetWeight_smallField_neg_exp_bound
    {G_sc H : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [IsTopologicalGroup G_sc] [CompactSpace G_sc] [Group H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Fintype π.ker] :
    let δ_Z := centralKernelPlaqGap F_sc π
    0 < δ_Z ∧
    (∀ {α : ℝ}, 0 ≤ α → ∀ (u : G_sc),
      (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 →
      -( ((Fintype.card π.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2))) ) ≤
          Real.log (sheetWeight F_sc π α u) ∧
        Real.log (sheetWeight F_sc π α u) ≤ 0) ∧
    (∀ (s : H → ℝ) {β_G : ℝ}, 0 < β_G → ∀ (α : ℝ) (u : G_sc),
      β_G * sheetTamedCoverPlaq F_sc π s β_G α u - β_G * s (π u) =
        Real.log (sheetWeight F_sc π α u)) := by
  classical
  intro δ_Z
  have hspec := Classical.choose_spec (exists_centralKernelPlaqGap F_sc π)
  have hδZ_pos : 0 < δ_Z := hspec.1
  refine ⟨hδZ_pos, ?_, ?_⟩
  · intro α hα u hsf
    let E_u : ℝ := Real.exp (α * F_sc.wilsonPlaq u)
    have hEu_pos : 0 < E_u := Real.exp_pos _
    let K_er : Finset π.ker := Finset.univ.erase 1
    let rem_sum : ℝ := ∑ z ∈ K_er, Real.exp (α * (F_sc.wilsonPlaq (z.1⁻¹ * u) - F_sc.wilsonPlaq u))
    have hrem_nn : 0 ≤ rem_sum :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hden_split : (∑ z : π.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) =
        E_u * (1 + rem_sum) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun z : π.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) (Finset.mem_univ 1)]
      have h1_term : Real.exp (α * F_sc.wilsonPlaq ((1 : π.ker).1⁻¹ * u)) = E_u := by
        simp [E_u]
      rw [h1_term, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [E_u]
      rw [← Real.exp_add]
      congr 1; ring
    have hsw_eq : sheetWeight F_sc π α u = (1 + rem_sum)⁻¹ := by
      unfold sheetWeight
      change E_u / (∑ z : π.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) = _
      rw [hden_split, div_mul_eq_div_div, div_self hEu_pos.ne', one_div]
    have h1_pos : 0 < 1 + rem_sum := by linarith
    have hsw_pos : 0 < sheetWeight F_sc π α u := by rw [hsw_eq]; exact inv_pos.mpr h1_pos
    have hsw_le1 : sheetWeight F_sc π α u ≤ 1 := by
      rw [hsw_eq]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hlog_le0 : Real.log (sheetWeight F_sc π α u) ≤ 0 :=
      Real.log_nonpos hsw_pos.le hsw_le1
    let S_tail : ℝ := ((Fintype.card π.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2)))
    have hrem_le : rem_sum ≤ S_tail := by
      have hcard_er : K_er.card = Fintype.card π.ker - 1 := by
        dsimp only [K_er]
        rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : π.ker)), Finset.card_univ]
      calc rem_sum
          ≤ ∑ _z ∈ K_er, Real.exp (-(α * (δ_Z / 2))) := by
            refine Finset.sum_le_sum fun z hz ↦ Real.exp_le_exp.mpr ?_
            have hz_ne1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
            have hgap := hspec.2 u z hz_ne1
            have hdiff_le : F_sc.wilsonPlaq (z.1⁻¹ * u) - F_sc.wilsonPlaq u ≤ -(δ_Z / 2) := by
              change δ_Z ≤ ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
                ((d_sc : ℝ) - F_sc.wilsonPlaq (z.1⁻¹ * u)) at hgap
              linarith
            have hm := mul_le_mul_of_nonneg_left hdiff_le hα
            linarith
        _ = S_tail := by
            rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
    have hexp_ge : 1 + rem_sum ≤ Real.exp S_tail := by
      have h1 : 1 + rem_sum ≤ S_tail + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp S_tail)
    have hsw_ge_exp : Real.exp (-S_tail) ≤ sheetWeight F_sc π α u := by
      rw [hsw_eq, Real.exp_neg]
      exact inv_anti₀ h1_pos hexp_ge
    have hlog_ge : -S_tail ≤ Real.log (sheetWeight F_sc π α u) := by
      have h := Real.log_le_log (Real.exp_pos (-S_tail)) hsw_ge_exp
      rwa [Real.log_exp] at h
    exact ⟨hlog_ge, hlog_le0⟩
  · intro s β_G hβ α u
    unfold sheetTamedCoverPlaq
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
    ring

/-- **`QDBD2b` (`feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift` — zero open hypotheses):**
    Exact 1-loop Makeenko–Polikarpov / Hasenfratz–Hasenfratz Feynman-plaquette tadpole cancellation
    across **all** irreducible and reducible `FaithfulGaugeCarrier`s `F_sc`:
    for every `0 < β_G` and `X : F_sc.lieAlg`,
    `(1 / 2) * hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin * frobNorm X.1 ^ 2 -
      (β_G / 24) * (1 / (2 * β_G)) * ∑ i : Fin (lieDim L),
        (killingCouplingRatio F_sc L *
          (Matrix.trace (quarticTadpoleCross X.1 ((Φ.symm (canonicalLieBasis L i)).1))).re -
          (Matrix.trace (quarticTadpoleCross (Φ X).1 (canonicalLieBasis L i).1)).re) = 0`. -/
theorem feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    {β_G : ℝ} (hβ : 0 < β_G) (X : F_sc.lieAlg) :
    let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
    (1 / 2 : ℝ) * hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin * frobNorm X.1 ^ 2 -
      (β_G / 24) * (1 / (2 * β_G)) *
        (∑ i : Fin (lieDim L),
          (killingCouplingRatio F_sc L *
              (Matrix.trace (quarticTadpoleCross X.1
                ((Φ.symm (canonicalLieBasis L i)).1))).re -
            (Matrix.trace (quarticTadpoleCross (Φ X).1
              (canonicalLieBasis L i).1)).re)) = 0 := by
  intro Φ
  let r_K : ℝ := killingCouplingRatio F_sc L
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  have hlaws := tadpoleScalars_and_hasenfratzShift_laws F_sc L π hπ_cont hπ_surj hker_fin
  have hterm : ∀ i : Fin (lieDim L),
      r_K * (Matrix.trace (quarticTadpoleCross X.1
          ((Φ.symm (canonicalLieBasis L i)).1))).re -
        (Matrix.trace (quarticTadpoleCross (Φ X).1 (canonicalLieBasis L i).1)).re =
      6 * (r_K * (Matrix.trace (X.1 ^ 2 *
              ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re -
            (Matrix.trace ((Φ X).1 ^ 2 * (canonicalLieBasis L i).1 ^ 2)).re) := by
    intro i
    let E_i := Φ.symm (canonicalLieBasis L i)
    have hΦEi : Φ E_i = canonicalLieBasis L i := Φ.apply_symm_apply _
    have hq1 := congrArg Complex.re (quarticTadpoleCross_eq_six_sq_add_commutator_sq X.1 E_i.1)
    have hq2 := congrArg Complex.re
      (quarticTadpoleCross_eq_six_sq_add_commutator_sq (Φ X).1 (canonicalLieBasis L i).1)
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hq1 hq2
    have hcomm0 : r_K * (Matrix.trace ((X.1 * E_i.1 - E_i.1 * X.1) ^ 2)).re -
        (Matrix.trace (((Φ X).1 * (Φ E_i).1 - (Φ E_i).1 * (Φ X).1) ^ 2)).re = 0 :=
      killingMatched_commutator_sq_sub_eq_zero F_sc L π hπ_cont hπ_surj hker_fin X E_i
    rw [hΦEi] at hcomm0
    change r_K * (Matrix.trace (quarticTadpoleCross X.1 E_i.1)).re -
        (Matrix.trace (quarticTadpoleCross (Φ X).1 (canonicalLieBasis L i).1)).re =
      6 * (r_K * (Matrix.trace (X.1 ^ 2 * E_i.1 ^ 2)).re -
        (Matrix.trace ((Φ X).1 ^ 2 * (canonicalLieBasis L i).1 ^ 2)).re)
    rw [hq1, hq2]
    linarith
  have hsum_eq : (∑ i : Fin (lieDim L),
        (r_K * (Matrix.trace (quarticTadpoleCross X.1
            ((Φ.symm (canonicalLieBasis L i)).1))).re -
          (Matrix.trace (quarticTadpoleCross (Φ X).1 (canonicalLieBasis L i).1)).re)) =
      6 * (coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin - carrierTadpoleScalar L) *
        frobNorm (Φ X).1 ^ 2 := by
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcar := hlaws.2.1 (Φ X)
    have hcov := hlaws.2.2 (Φ X)
    have hsymm_ΦX : Φ.symm (Φ X) = X := Φ.symm_apply_apply X
    change r_K * (∑ i : Fin (lieDim L),
        (Matrix.trace ((Φ.symm (Φ X)).1 ^ 2 * ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re) =
      coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin * frobNorm (Φ X).1 ^ 2 at hcov
    rw [hsymm_ΦX] at hcov
    rw [hcov, hcar]
    ring
  have hnorm_match : frobNorm (Φ X).1 ^ 2 = r_K * frobNorm X.1 ^ 2 := by
    have hm := hΦ_props.2.2 X X
    change F_sc.c_R * frobInner X.1 X.1 = killingRatio L * frobInner (Φ X).1 (Φ X).1 at hm
    rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq] at hm
    dsimp only [r_K, killingCouplingRatio]
    have hk_ne := (killingRatio_pos L).ne'
    field_simp [hk_ne]
    linarith
  change (1 / 2 : ℝ) * hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin *
      frobNorm X.1 ^ 2 -
    (β_G / 24) * (1 / (2 * β_G)) *
      (∑ i : Fin (lieDim L),
        (r_K * (Matrix.trace (quarticTadpoleCross X.1
            ((Φ.symm (canonicalLieBasis L i)).1))).re -
          (Matrix.trace (quarticTadpoleCross (Φ X).1
            (canonicalLieBasis L i).1)).re)) = 0
  rw [hsum_eq, hnorm_match]
  unfold hasenfratzOneLoopShift
  dsimp only [r_K]
  field_simp [hβ.ne']
  ring

end SmallFieldSheetLogAndOneLoopTadpoleCancel

/-!
## Section 3 (`QDBD3`): Global Duhamel Single-Plaquette Covariance Decomposition of Bridge II &
Two-Bridge Collar/Covariance Reduction
-/

section GlobalDuhamelPlaqCovAndTwoBridgeReduction

/-- Single-plaquette action difference `β_G * sheetTamedCoverPlaq ... u - β_sc * F_sc.wilsonPlaq u`
    interpolated in Bridge II on `(G_sc, cube4 M)`. -/
def bridgeIIPlaqActionDiff
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (s : G → ℝ) (β_G α β_sc : ℝ) (u : G_sc) : ℝ :=
  β_G * sheetTamedCoverPlaq F_sc π_G s β_G α u - β_sc * F_sc.wilsonPlaq u

private lemma duhamelActionCovPair_sum_right {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X : Ω → ℝ} (S : Finset ι) (Y : ι → Ω → ℝ)
    (hA₀_m : AEStronglyMeasurable A₀ μ)
    (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ)
    (hY_m : ∀ i ∈ S, AEStronglyMeasurable (Y i) μ)
    {B₀ B₁ B_X : ℝ} (B_Y : ι → ℝ)
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀)
    (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X)
    (hY_b : ∀ i ∈ S, ∀ ω, |Y i ω| ≤ B_Y i)
    (t : ℝ) :
    duhamelActionCovPair μ A₀ A₁ X (fun ω ↦ ∑ i ∈ S, Y i ω) t =
      ∑ i ∈ S, duhamelActionCovPair μ A₀ A₁ X (Y i) t := by
  classical
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X ω₀)).trans (hX_b ω₀)
  have hint_prod : ∀ {f : Ω → ℝ} {Bf : ℝ}, AEStronglyMeasurable f μ → (∀ ω, |f ω| ≤ Bf) →
      Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * f ω) μ :=
    fun hf_m hf_b ↦
      (hasDerivAt_duhamelAction_weighted_integral μ hA₀_m hA₁_m hf_m hA₀_b hA₁_b hf_b t).1
  have hsum_expect : ∀ (Z : ι → Ω → ℝ) (B_Z : ι → ℝ),
      (∀ i ∈ S, AEStronglyMeasurable (Z i) μ) →
      (∀ i ∈ S, ∀ ω, |Z i ω| ≤ B_Z i) →
      duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∑ i ∈ S, Z i ω) t =
        ∑ i ∈ S, duhamelActionExpect μ A₀ A₁ (Z i) t := by
    intro Z B_Z hZ_m hZ_b
    unfold duhamelActionExpect
    have hpt : (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * ∑ i ∈ S, Z i ω) =
        fun ω ↦ ∑ i ∈ S, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Z i ω := by
      funext ω; rw [Finset.mul_sum]
    rw [hpt, MeasureTheory.integral_finsetSum S
      (fun i hi ↦ hint_prod (hZ_m i hi) (hZ_b i hi)), Finset.sum_div]
  unfold duhamelActionCovPair
  dsimp only
  rw [hsum_expect Y B_Y hY_m hY_b]
  set mX := duhamelActionExpect μ A₀ A₁ X t
  let mY : ι → ℝ := fun i ↦ duhamelActionExpect μ A₀ A₁ (Y i) t
  have hpt2 : (fun ω ↦ (X ω - mX) * ((∑ i ∈ S, Y i ω) - ∑ i ∈ S, mY i)) =
      fun ω ↦ ∑ i ∈ S, (X ω - mX) * (Y i ω - mY i) := by
    funext ω
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hpt2]
  exact hsum_expect (fun i ω ↦ (X ω - mX) * (Y i ω - mY i))
    (fun i ↦ (B_X + |mX|) * (B_Y i + |mY i|))
    (fun i hi ↦ (hX_m.sub aestronglyMeasurable_const).mul
      ((hY_m i hi).sub aestronglyMeasurable_const))
    (fun i hi ω ↦ by
      rw [abs_mul]
      have h1 : |X ω - mX| ≤ B_X + |mX| := (abs_sub _ _).trans (add_le_add (hX_b ω) le_rfl)
      have h2 : |Y i ω - mY i| ≤ B_Y i + |mY i| :=
        (abs_sub _ _).trans (add_le_add (hY_b i hi ω) le_rfl)
      exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg hBX_nn (abs_nonneg mX)))

/-- **`QDBD3a` (`ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov` — zero open
    hypotheses):**
    Expresses the global Bridge-II expectation difference on `(G_sc, cube4 M)` as the exact `[0, 1]`
    integral of the sum over all plaquettes `p : Plaquette4D (cube4 M)` of single-plaquette
    connected Gibbs covariances against `bridgeIIPlaqActionDiff`:
    `ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G (cube4 M) Ψ -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ =
      ∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G)
          Ψ (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G s β_G α β_sc
            (plaquetteHolonomy4D U p)) t`. -/
theorem ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    {s : G → ℝ} (hs_cont : Continuous (s ∘ π_G))
    (β_G α β_sc : ℝ) {M : ℕ} [NeZero M]
    {Ψ : (Link4D (cube4 M) → G_sc) → ℝ} (hΨ_cont : Continuous Ψ) :
    let s_tamed := sheetTamedCoverPlaq F_sc π_G s β_G α
    ymExpect4D G_sc s_tamed β_G (cube4 M) Ψ -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ =
      ∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D s_tamed β_G)
          Ψ
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G s β_G α β_sc
            (plaquetteHolonomy4D U p)) t := by
  intro s_tamed
  have hs_F : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hs_tamed : Continuous s_tamed := by
    have hnum : Continuous (fun u : G_sc ↦ Real.exp (α * F_sc.wilsonPlaq u)) :=
      Real.continuous_exp.comp (continuous_const.mul hs_F)
    have hden : Continuous (fun u : G_sc ↦
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) :=
      continuous_finsetSum Finset.univ fun z _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (hs_F.comp (continuous_const.mul continuous_id)))
    have hsw_pos : ∀ u : G_sc, 0 < sheetWeight F_sc π_G α u := fun u ↦
      div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩)
    have hsw_cont : Continuous (sheetWeight F_sc π_G α) :=
      hnum.div hden fun u ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π_G.ker), Finset.mem_univ 1⟩).ne'
    have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π_G α u)) :=
      Real.continuousOn_log.comp_continuous hsw_cont fun u ↦ (hsw_pos u).ne'
    dsimp only [s_tamed]
    unfold sheetTamedCoverPlaq
    exact hs_cont.add (continuous_const.mul hlog_c)
  let A₀ : (Link4D (cube4 M) → G_sc) → ℝ := wilsonAction4D F_sc.wilsonPlaq β_sc
  let A₁ : (Link4D (cube4 M) → G_sc) → ℝ := wilsonAction4D s_tamed β_G
  have hA₀_cont : Continuous A₀ :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_F.comp (continuous_plaquetteHolonomy4D G_sc p))
  have hA₁_cont : Continuous A₁ :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_tamed.comp (continuous_plaquetteHolonomy4D G_sc p))
  let Y_p : Plaquette4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G s β_G α β_sc (plaquetteHolonomy4D U p)
  have hY_cont : ∀ p, Continuous (Y_p p) := fun p ↦ by
    dsimp only [Y_p, bridgeIIPlaqActionDiff]
    exact ((continuous_const.mul hs_tamed).sub (continuous_const.mul hs_F)).comp
      (continuous_plaquetteHolonomy4D G_sc p)
  obtain ⟨uA₀, _, huA₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA₀_cont.abs.continuousOn
  obtain ⟨uA₁, _, huA₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA₁_cont.abs.continuousOn
  obtain ⟨uΨ, _, huΨ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΨ_cont.abs.continuousOn
  have hex_Yp : ∀ p : Plaquette4D (cube4 M), ∃ Bp : ℝ, ∀ U, |Y_p p U| ≤ Bp := fun p ↦ by
    obtain ⟨up, _, hup⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (hY_cont p).abs.continuousOn
    exact ⟨|Y_p p up|, fun U ↦ hup (Set.mem_univ U)⟩
  choose B_Y hBY using hex_Yp
  have hftc := (hasDerivAt_duhamelActionExpect_and_ftc (linkHaar4D G_sc (cube4 M))
    hA₀_cont.aestronglyMeasurable hA₁_cont.aestronglyMeasurable hΨ_cont.aestronglyMeasurable
    (fun u ↦ huA₀ (Set.mem_univ u)) (fun u ↦ huA₁ (Set.mem_univ u))
    (fun u ↦ huΨ (Set.mem_univ u))).2.2.2.2.2
  have h0_eq : duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁ Ψ 0 =
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ := by
    unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D wilsonBoltzmann4D
    dsimp only [A₀]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
  have h1_eq : duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁ Ψ 1 =
      ymExpect4D G_sc s_tamed β_G (cube4 M) Ψ := by
    unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D wilsonBoltzmann4D
    dsimp only [A₁]
    simp only [sub_self, zero_mul, one_mul, zero_add]
  have hcov_split : ∀ t : ℝ,
      duhamelActionCov (linkHaar4D G_sc (cube4 M)) A₀ A₁ Ψ t =
        ∑ p : Plaquette4D (cube4 M),
          duhamelActionCovPair (linkHaar4D G_sc (cube4 M)) A₀ A₁ Ψ (Y_p p) t := by
    intro t
    have hdiff_sum : (fun U : Link4D (cube4 M) → G_sc ↦ A₁ U - A₀ U) =
        fun U ↦ ∑ p : Plaquette4D (cube4 M), Y_p p U := by
      funext U
      dsimp only [A₁, A₀, wilsonAction4D, Y_p, bridgeIIPlaqActionDiff]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold duhamelActionCov
    rw [hdiff_sum]
    exact duhamelActionCovPair_sum_right (linkHaar4D G_sc (cube4 M)) Finset.univ Y_p
      hA₀_cont.aestronglyMeasurable hA₁_cont.aestronglyMeasurable hΨ_cont.aestronglyMeasurable
      (fun p _ ↦ (hY_cont p).aestronglyMeasurable) B_Y
      (fun u ↦ huA₀ (Set.mem_univ u)) (fun u ↦ huA₁ (Set.mem_univ u))
      (fun u ↦ huΨ (Set.mem_univ u)) (fun p _ U ↦ hBY p U) t
  rw [← h1_eq, ← h0_eq, hftc]
  exact intervalIntegral.integral_congr fun t _ ↦ hcov_split t

/-- **`QDBD3b-1` (`bridgeI_of_disjoint_relBox_and_duhamelCollarCov`):**
    Combines `QHBD3c` (`freeAlphaSchedule` killing the relative-monopole remainder unconditionally)
    with `QDBD1b`'s `48 * (L_box + 1) ^ 3` Duhamel collar decomposition: whenever the remaining
    connected small-field large-field + `48 * (L_box + 1) ^ 3` collar-covariance error is bounded
    by `ε_lf m + 48 * (L_box + 1) ^ 3 * ε_col m` with `ε_lf → 0` and `ε_col → 0`, Bridge I
    (`hBridgeI`) holds on `offDiagShell4D n δ ∩ ballN n (N_m * a_m / 4)`. -/
theorem bridgeI_of_disjoint_relBox_and_duhamelCollarCov
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_lt1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1)
    (hZ_le : ∀ (n : ℕ), ∀ᶠ m : ℕ in atTop,
      |canonicalCubeScale (killingRatio L) a_lat m| ^ n ≤ (a_lat m) ^ (-(3 * n + 4 : ℤ)))
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (ε_lf ε_col : ℕ → ℝ)
    (hε_lf_zero : Tendsto ε_lf atTop (𝓝 0))
    (hε_col_zero : Tendsto ε_col atTop (𝓝 0))
    (hbound : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
      let α_m := freeAlphaSchedule δ_Z a_lat (3 * n + 4) m
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) α_m
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier Z_G (β_G m) (cube4 (N_lat m))) n y -
        siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
          (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
        (ε_lf m + 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m) +
          |Z_G| ^ n * (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
            Real.exp (-(α_m * (δ_Z / 2))))) :
    ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        let α_m := freeAlphaSchedule δ_Z a_lat (3 * n + 4) m
        let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) α_m
        let Z_G := canonicalCubeScale (killingRatio L) a_lat m
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier Z_G (β_G m) (cube4 (N_lat m))) n y -
          siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
            (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε₁ m := by
  have hcol_zero : Tendsto (fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m) atTop (𝓝 0) := by
    have hm := hε_col_zero.const_mul (48 * ((L_box + 1 : ℕ) : ℝ) ^ 3)
    rwa [mul_zero] at hm
  exact bridgeI_of_freeAlpha_and_local_largeField_decay F_sc L π_G hδ_Z L_box N_lat a_lat β_G
    ha_pos ha_lt1 hZ_le hn hδ
    (fun m ↦ ε_lf m + 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m)
    (by simpa using hε_lf_zero.add hcol_zero) hbound

/-- **`QDBD3b-2` (`bridgeII_of_duhamel_plaqCov_decay`):**
    Decomposes Bridge II (`hBridgeII`) on `(G_sc, cube4 (N_lat m))` into:
    1. Operator-matching difference `(aff Z_G (fieldMean s_tamed ...) (plaqCubeCellField s_pull))`
       vs `faithfulRescaledCubeField F_sc Z_sc β_sc` at `(G_sc, F_sc.wilsonPlaq, β_sc)`
       (`≤ ε_op m`);
    2. Global Duhamel `[0, 1]` single-plaquette covariance integral (`QDBD3a`) between
       `(G_sc, sheetTamedCoverPlaq ..., β_G m)` and `(G_sc, F_sc.wilsonPlaq, β_sc m)`
       (`≤ ε_duh m`). -/
theorem bridgeII_of_duhamel_plaqCov_decay
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) [Fintype π_G.ker]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G α_seq : ℕ → ℝ) (Δβ_1loop : ℝ)
    {n : ℕ} (_hn : 2 ≤ n) {δ : ℝ} (_hδ : 0 < δ)
    (ε_duh ε_op : ℕ → ℝ)
    (hε_duh_zero : Tendsto ε_duh atTop (𝓝 0))
    (hε_op_zero : Tendsto ε_op atTop (𝓝 0))
    (hduh_le : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
      let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let φ_tamed := aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
      |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 (N_lat m)),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 (N_lat m)))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D s_tamed (β_G m))
          (fun U ↦ ∏ i : Fin n, φ_tamed (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U)
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
            (β_G m) (α_seq m) β_sc (plaquetteHolonomy4D U p)) t| ≤ ε_duh m)
    (hop_le : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
      let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
      |siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m)
          (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
        siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 (N_lat m))) n y| ≤ ε_op m) :
    ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
        let Z_G := canonicalCubeScale (killingRatio L) a_lat m
        let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
        let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
        |siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
            (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
          siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 (N_lat m))) n y| ≤ ε₂ m := by
  have hs_pull : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  refine ⟨fun m ↦ ε_duh m + ε_op m, by simpa using hε_duh_zero.add hε_op_zero, ?_⟩
  filter_upwards [hduh_le, hop_le] with m hm_duh hm_op y hy_sh hy_bl
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
  let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
  let Z_G := canonicalCubeScale (killingRatio L) a_lat m
  let φ_tamed : Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
    aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  let Ψ_y : (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
    fun U ↦ ∏ i : Fin n, φ_tamed (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U
  have hφ_cont : ∀ z : Site4D (cube4 (N_lat m)), Continuous (φ_tamed z) := fun z ↦ by
    dsimp only [φ_tamed, aff]
    exact continuous_const.mul ((continuous_plaqCubeCellField hs_pull z).sub continuous_const)
  have hΨ_cont : Continuous Ψ_y := by
    dsimp only [Ψ_y]
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using continuous_const
    | @insert i t hi ih =>
        simp only [Finset.prod_insert hi]
        exact (hφ_cont _).mul ih
  have hduh_eq : siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m) φ_tamed n y -
      siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m) φ_tamed n y =
      ∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 (N_lat m)),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 (N_lat m)))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D s_tamed (β_G m))
          Ψ_y
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
            (β_G m) (α_seq m) β_sc (plaquetteHolonomy4D U p)) t :=
    ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov F_sc π_G hs_pull
      (β_G m) (α_seq m) β_sc hΨ_cont
  have h1 : |siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m) φ_tamed n y -
      siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m) φ_tamed n y| ≤ ε_duh m := by
    rw [hduh_eq]
    exact hm_duh y hy_sh hy_bl
  exact (abs_sub_le _
    (siteCorr F_sc.wilsonPlaq β_sc (cube4 (N_lat m)) (a_lat m) φ_tamed n y) _).trans
    (add_le_add h1 (hm_op y hy_sh hy_bl))

end GlobalDuhamelPlaqCovAndTwoBridgeReduction

/-!
## Section 4 (`QDBD4`): Unconditional Faithful-Pullback `Layer3AQuotientTransferContract` Witness &
Two-Sided `SU(2) → SO(3)` Unshifted Tadpole Foil
-/

section UnconditionalFaithfulPullbackAndSU2SO3Foil

/-- **`QDBD4a` (`faithful_pullback_satisfies_layer3A_contract_unconditional` — zero open
    hypotheses):**
    With **zero `htwoBridge` binder**, whenever `F_sc : FaithfulGaugeCarrier G_sc L.repDim`
    satisfies `∀ u, F_sc.rep.ρ u = ((π u).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)` and
    `F_sc.c_R = killingRatio L`:
    1. `hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin = 0`;
    2. At `Δβ_1loop := hasenfratzOneLoopShift ...`, the full quarter-box `offDiagShell4D n δ`
       `siteCorr` conclusion of
       `Layer3AQuotientTransferContract.hasenfratz_shift_and_shell_transfer` holds
       **unconditionally** (`ε_seq = fun _ ↦ 0`). -/
theorem faithful_pullback_satisfies_layer3A_contract_unconditional
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G_sc L.repDim)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hrep : ∀ u : G_sc, F_sc.rep.ρ u = ((π u).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (hcR : F_sc.c_R = killingRatio L) :
    let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
    Δβ_1loop = 0 ∧
    ∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
      {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
      (_hδ_zero : Tendsto δβ atTop (𝓝 0))
      (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
      (_hcold_sc : ∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase M₁ m) ≤ 1 / 80),
      let β_G := twoLoopBetaSchedule G L β_cross δβ
      let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
      let Z_sc := fun m : ℕ ↦
        killingAmplitudeRatio F_sc L *
          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
            |siteCorr L.carrier.wilsonPlaq (β_G m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (β_G m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
  intro Δβ_1loop
  have hzero : Δβ_1loop = 0 :=
    (hasenfratzOneLoopShift_eq_zero_of_self_pullback L F_sc π hπ_cont hπ_surj hπ_ker_fin hrep).2
  have hwilson : F_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G := by
    funext u
    dsimp only [Function.comp_apply]
    unfold FaithfulGaugeCarrier.wilsonPlaq CompactNonAbelianGaugeCarrier.wilsonPlaq
      ContUnitaryRep.char
    rw [hrep u, hcompat u]
    rfl
  have hexact := faithful_carrier_self_quotient_transfer_exact L F_sc π_G hπG_cont hπG_surj
    hwilson hcR
  refine ⟨hzero, ?_⟩
  intro ℓ_conf hℓ M₁ iM₁ β_cross _hβc δβ _hδ_lo _hδ_zero K _hK_top _hcold_sc
    β_G β_sc Z_sc n _hn δ _hδ
  have _ := hℓ
  have : NeZero M₁ := iM₁
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
  have hscale_eq : canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m =
      canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m := by rw [hcR]
  have hid := hexact.2.2 (cube4 (twoLoopTorusSide M₁ K m))
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
    (twoLoopBetaSchedule G L β_cross δβ m)
    (twoLoopSpacing ℓ_conf M₁ m) n y
  dsimp only [β_G, β_sc, Z_sc]
  rw [hzero, hscale_eq, hid, sub_self, abs_zero]

/-- **`QDBD4b` (`su2_so3_unshifted_quarticTadpole_nonzero_foil` — zero open hypotheses):**
    Two-sided control on `SU(2) → SO(3)`: while
    `feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift` vanishes identically at
    `hasenfratzOneLoopShift = -5 / 8`, omitting the 1-loop shift (`Δβ = 0`) leaves the exact
    non-zero quadratic residual `-(5 / 16) * frobNorm X.1 ^ 2` (`≠ 0` whenever `X ≠ 0` in
    `(sunFaithfulGaugeCarrier 2 le_rfl).lieAlg`). -/
theorem su2_so3_unshifted_quarticTadpole_nonzero_foil
    {β_G : ℝ} (hβ : 0 < β_G) :
    (-(5 / 16 : ℝ) ≠ 0) ∧
    (∀ X : (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg,
      ((β_G / 24) * (1 / (2 * β_G)) *
          (∑ i : Fin (lieDim so3IsCompactConnectedSimpleLieGroup),
            (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
                  so3IsCompactConnectedSimpleLieGroup *
                (Matrix.trace (quarticTadpoleCross X.1
                  (((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2).symm
                    (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i)).1))).re -
              (Matrix.trace (quarticTadpoleCross
                ((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                    so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 X)).1
                (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i).1)).re))) =
        -(5 / 16 : ℝ) * frobNorm X.1 ^ 2) ∧
    (∀ X : (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg,
      X ≠ 0 → -(5 / 16 : ℝ) * frobNorm X.1 ^ 2 ≠ 0) := by
  have hsh :=
    coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.2.2.2.1
  refine ⟨by norm_num, fun X ↦ ?_, fun X hX ↦ ?_⟩
  · have hcan := feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 hβ X
    have heq := (sub_eq_zero.mp hcan).symm
    have hval : (1 / 2 : ℝ) *
          hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 *
          frobNorm X.1 ^ 2 =
        -(5 / 16 : ℝ) * frobNorm X.1 ^ 2 := by
      have h1 := congrArg (fun s : ℝ ↦ (1 / 2 : ℝ) * s * frobNorm X.1 ^ 2) hsh
      exact h1.trans (by ring)
    exact heq.trans hval
  · have hmat_ne : X.1 ≠ 0 := fun h0 ↦ hX (Subtype.ext h0)
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, X.1 i j ≠ 0 := by
      by_contra hall
      apply hmat_ne
      ext i j
      by_contra hne
      exact hall ⟨i, j, hne⟩
    have hpos_ij : 0 < Complex.normSq (X.1 i j) := Complex.normSq_pos.mpr hij
    have hsq_pos : 0 < frobNorm X.1 ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      have hrow : ∀ r : Fin 2,
          ((X.1ᴴ * X.1) r r).re = ∑ c : Fin 2, Complex.normSq (X.1 c r) := fun r ↦ by
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Matrix.conjTranspose_apply]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        ring
      simp_rw [hrow]
      have hterm_ge : Complex.normSq (X.1 i j) ≤
          ∑ r : Fin 2, ∑ c : Fin 2, Complex.normSq (X.1 c r) :=
        le_trans
          (Finset.single_le_sum (fun c _ ↦ Complex.normSq_nonneg (X.1 c j)) (Finset.mem_univ i))
          (Finset.single_le_sum
            (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ Complex.normSq_nonneg (X.1 c r))
            (Finset.mem_univ j))
      linarith
    nlinarith

end UnconditionalFaithfulPullbackAndSU2SO3Foil

end

end Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
