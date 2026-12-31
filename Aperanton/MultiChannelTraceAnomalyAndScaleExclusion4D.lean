/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FurtherLawsOfTheLatticeStressFieldWithTheSignOfItsDiagonalChanged4D
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
import Aperanton.LatticeStressSliceAndWard4D

/-!
# Stage-5 Layer-3B Trace-Anomaly Obstruction, Arbitrary-Dimension UV/IR CFT & Scale-Invariance
Exclusion, Centered Lattice Stress Identities, Vacuum-Edge Noether Discharge, and `T ↦ 2T`
Scaling Falsifier (`Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 27 (`MCTA1`–`MCTA4`).

## Summary of Sections

1. **Section 1 (`MCTA1`):**
   - `af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling` (`MCTA1a`): refutes EVERY non-zero
     UV CFT asymptotic power law `r^(2 Δ_φ) F r → A ≠ 0` and EVERY exact power law
     `A r^(-2 Δ_φ)` across all `Δ_φ : ℝ` against `r^8 (log(1/r))^2 F r → c_AF > 0`, paired with
     the `twoPointRadialAF` sharpness witness attaining `A = 0` at `Δ_φ = 4`.
   - `trace_anomaly_obstruction_and_spectral_positivity` (`MCTA1b`): exact trace-trace spectral
     norm identity `‖Θ(f)‖^2 = c_anom^2 ‖ch_0pp f‖^2`, strict spectral positivity, and
     unconditional obstruction to exact conformal tracelessness `T^μ_μ = 0` whenever `c_anom ≠ 0`.
2. **Section 2 (`MCTA2`):**
   - `mass_gap_refutes_ir_scale_invariance_and_power_law_tail` (`MCTA2a`): excludes every IR
     power-law lower bound `A r^(-2 Δ_φ)` (`A > 0`, `∀ Δ_φ : ℝ`) and every exact IR scale
     homogeneity from `|F r| ≤ C exp(-Δ r)` (`Δ > 0`), with the sharp `Δ = 0` constant foil
     `F ≡ 1`.
   - `osSemigroup_and_tube_massGap_refute_ir_scale_invariance` (`MCTA2b`): discharges the IR
     scale-invariance exclusion on `OSHasMassGap D Δ` (`osSemigroup D t ψ`), on forward-tube
     semigroups along every timelike ray `y ∈ ForwardCone4D`, and proves Pythagorean
     vacuum-subtracted OPE positivity `‖v - ⟪Ω, v⟫ • Ω‖^2 = ‖v‖^2 - |⟪Ω, v⟫|^2 ≥ 0`.
3. **Section 3 (`MCTA3`):**
   - `mcFullyCenteredRenormTower_stress_trace_div_and_aniso_response` (`MCTA3a`): exact pointwise
     diagonal trace `∑_μ T_{μμ}^{ren} = Z_trace_mix * φ_0pp`, exact torus-sum divergence vanishing
     `∑_x latRenormSymDivStress = 0`, and exact `SW2` anisotropic Wilson expectation covariance
     response on `cube4 (N_lat m)`.
   - `local_noether_vacuum_edges_discharged` (`MCTA3b`): unconditionally discharges BOTH vacuum
     boundary edges (`s = 0` and `r = 0`) of `hLocal_noether`, reducing `hLocal_noether` strictly
     to the excited-to-excited sector `1 ≤ r ∧ 1 ≤ s`.
   - `stress_double_scaling_preserves_homog_ward_refutes_noether` (`MCTA3c`): exact inhomogeneous
     `T_{μν} ↦ κ T_{μν}` (`κ ≠ 1`, e.g. `κ = 2`) scaling falsifier proving why homogeneous Ward
     conservation `∂^μ T_{μν} = 0` alone never determines the multiplicative normalization of
     `T_{μν}`.
4. **Section 4 (`MCTA4`):**
   - `clayComplete_excludes_cft_ir_scale_and_maxwell_u1` (`MCTA4a`): master UV/IR CFT, conformal
     tracelessness, IR scale-invariance, Gaussian Wick, and `4D U(1)` Maxwell exclusion theorem on
     every `Q : ClayCompleteYangMills4D G L`.
   - `layer3B_clayComplete_of_goodEvent_cover_and_excited_noether` (`MCTA4b`): upgrades `MCGS4a`
     via `MCTA3b` so `hLocal_noether` is required ONLY on `1 ≤ r ∧ 1 ≤ s`, returning both
     `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G F_faith`, and all `MCTA4a`
     exclusions.

## What this file does not prove

* `MCTA1`, `MCTA2`, `MCTA3`, and `MCTA4a` hold with zero open lattice-dynamics hypotheses (for
  `MCTA4a`, conditional on an inhabitant `Q : ClayCompleteYangMills4D G L`). `MCTA4b` discharges
  the `r = 0` and `s = 0` vacuum edges of `hLocal_noether` unconditionally while keeping the
  excited-to-excited `1 ≤ r ∧ 1 ≤ s` Noether normalization (`Z_2pp_diag` inhomogeneous
  normalization, proven non-derivable from homogeneous `∂^μ T_{μν} = 0` by `MCTA3c`) and all
  upstream Layer-1/2/3A/3B dynamics hypotheses of `MCGS4a` explicit.
* Neither `MCTA1`–`MCTA4` nor any theorem in this file proves that a scale-invariant fixed point
  cannot occur in the bare lattice continuum limit without first possessing either the `JW-2` UV
  asymptotic-freedom limit, a non-zero trace anomaly, or a positive mass gap `Δ > 0`.
* Changed 2026-11-28 (section 9C of the Clay-synthesis stake page). Before this date the
  excited-channel hypothesis `hSpec_witnesses_excited` of `MCTA4b` was asked of every
  mixed system over the limit. That form is refuted by a degenerate system, so the hypotheses
  of `MCTA4b` could not all hold. It is now asked only of a mixed family that is a limit of
  the lattice channel functionals along `ν₀ ∘ μ` (`IsQuotientMixedLatticeLimitAlong`). No
  hypothesis is proved by this change.
* Changed 2026-11-28 (sections 9H and 9I of the Clay-synthesis stake page). The tower of
  `MCTA4b` is `mcMixCenteredRenormTower4D`, which keeps the curvature mixing of the base tower
  (before: `mcFullyCenteredRenormTower4D`, which sets it to zero), and `MCTA4b` takes the index
  symmetries of that mixing (`hMix_symm`); the private theorem it ends with takes `hMix_symm`
  in place of `hMix_zero`. Each is at least as general as before. No hypothesis is proved by
  this change.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagBoostCurves
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

noncomputable section

/-!
## Section 1 (`MCTA1`): UV Asymptotic-Freedom vs. Arbitrary-Dimension CFT Power-Law Exclusion
& Quantum Trace-Anomaly Spectral Positivity
-/

section UVExclusionAndTraceAnomaly

private lemma pow_div_pow_le_exp_of_nonneg (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    (x / (k : ℝ)) ^ k ≤ Real.exp x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (k : ℝ))]
  have h2 := pow_le_pow_left₀ (div_nonneg hx hk_pos.le) h1 k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ x hk_pos.ne'] at h2
  exact h2

private lemma exp_neg_nat_succ_tendsto_zero :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ ↦ Real.exp_pos _⟩
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin

private lemma tendsto_twoPointRadialAF_scaled {c_AF : ℝ} :
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
  have hinv_top : Tendsto (fun r : ℝ ↦ (1 / r : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hlog_sq_top : Tendsto (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlog_top
  have hinv_sq : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_sq_top
  have hden : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹ + 1)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 + 1)) :=
    hinv_sq.add tendsto_const_nhds
  rw [zero_add] at hden
  have hrat : Tendsto (fun r : ℝ ↦ c_AF / (((Real.log (1 / r)) ^ 2)⁻¹ + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hrat
  refine hrat.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlog_sq_top.eventually_gt_atTop 0] with r hr hls
  unfold twoPointRadialAF
  have hr8 : r ^ 8 ≠ 0 := (pow_pos hr 8).ne'
  have hlne : (Real.log (1 / r)) ^ 2 ≠ 0 := hls.ne'
  have hden_eq : ((Real.log (1 / r)) ^ 2)⁻¹ + 1 =
      (1 + (Real.log (1 / r)) ^ 2) / (Real.log (1 / r)) ^ 2 := by
    rw [add_div, div_self hlne, one_div ((Real.log (1 / r)) ^ 2)]
  calc c_AF / (((Real.log (1 / r)) ^ 2)⁻¹ + 1)
      = c_AF * (Real.log (1 / r)) ^ 2 / (1 + (Real.log (1 / r)) ^ 2) := by
          rw [hden_eq, div_div_eq_mul_div]
    _ = (r ^ 8 * (c_AF * (Real.log (1 / r)) ^ 2)) /
          (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2)) := by
          rw [mul_div_mul_left _ _ hr8]
    _ = r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (c_AF / (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2))) := by
          rw [← mul_div_assoc]
          congr 1
          ring

private lemma tendsto_twoPointRadialAF_dim4_zero (c_AF : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ (2 * (4 : ℝ)) * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hinv_top : Tendsto (fun r : ℝ ↦ (1 / r : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hden_top : Tendsto (fun r : ℝ ↦ 1 + (Real.log (1 / r)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_atTop_add_const_left _ 1
      ((Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlog_top)
  have hlim : Tendsto (fun r : ℝ ↦ c_AF * (1 + (Real.log (1 / r)) ^ 2)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_top)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  unfold twoPointRadialAF
  have h8 : r ^ (2 * (4 : ℝ)) = r ^ (8 : ℕ) := by
    have heq : (2 : ℝ) * (4 : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
    rw [heq, Real.rpow_natCast]
  rw [h8]
  have hr_ne : r ≠ 0 := hr.ne'
  have hr8 : r ^ 8 ≠ 0 := (pow_pos hr 8).ne'
  have h1p : 1 + (Real.log (1 / r)) ^ 2 ≠ 0 := by positivity
  field_simp [hr_ne, hr8, h1p]

/-- **`MCTA1a` (`af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling` — zero open hypotheses):**
    Any radial 2-point function `F` satisfying the 4D asymptotic-freedom UV limit
    `r^8 (log(1/r))^2 F r → c_AF > 0` as `r → 0⁺` unconditionally refutes:
    1. EVERY non-zero UV CFT asymptotic power law `r^(2 Δ_φ) F r → A ≠ 0` across ALL real scaling
       dimensions `Δ_φ : ℝ` (not only `Δ_φ = 4`);
    2. EVERY exact CFT / free-field power law `F r = A r^(-2 Δ_φ)` for all `r > 0` (including
       `A = 0`).
    Moreover, `twoPointRadialAF c_AF` satisfies the UV limit AND attains `A = 0` at `Δ_φ = 4`,
    certifying that `A ≠ 0` in part (1) is mathematically sharp. -/
theorem af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling
    (F : ℝ → ℝ) {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hAF : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * F r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)) :
    (∀ (Δ_φ A : ℝ), A ≠ 0 →
      ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * F r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
    (∀ (Δ_φ A : ℝ), ¬ ∀ r : ℝ, 0 < r → F r = A * r ^ (-(2 * Δ_φ))) ∧
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) ∧
    Tendsto (fun r : ℝ ↦ r ^ (2 * (4 : ℝ)) * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hno_cft : ∀ (Δ_φ A : ℝ), A ≠ 0 →
      ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * F r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A) := by
    intro Δ_φ A hAne hlim
    let seq : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) + 1))
    have hseq_tend := exp_neg_nat_succ_tendsto_zero
    have hAF_seq := hAF.comp hseq_tend
    have hlim_seq := hlim.comp hseq_tend
    have hlog_seq : ∀ n : ℕ, Real.log (1 / seq n) = (n : ℝ) + 1 := fun n ↦ by
      dsimp [seq]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hpow8_seq : ∀ n : ℕ, (seq n) ^ 8 = Real.exp (-8 * ((n : ℝ) + 1)) := fun n ↦ by
      dsimp [seq]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hrpow_seq : ∀ n : ℕ, (seq n) ^ (2 * Δ_φ) = Real.exp (-(2 * Δ_φ) * ((n : ℝ) + 1)) :=
      fun n ↦ by
        dsimp [seq]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; ring
    have hfactor : ∀ n : ℕ,
        (seq n) ^ (2 * Δ_φ) * F (seq n) =
          (Real.exp ((8 - 2 * Δ_φ) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2) *
            ((seq n) ^ 8 * (Real.log (1 / seq n)) ^ 2 * F (seq n)) := fun n ↦ by
      rw [hrpow_seq, hpow8_seq, hlog_seq]
      have hn_ne : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hexp_mul :
          Real.exp ((8 - 2 * Δ_φ) * ((n : ℝ) + 1)) * Real.exp (-8 * ((n : ℝ) + 1)) =
            Real.exp (-(2 * Δ_φ) * ((n : ℝ) + 1)) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc Real.exp (-(2 * Δ_φ) * ((n : ℝ) + 1)) * F (seq n)
          = (Real.exp ((8 - 2 * Δ_φ) * ((n : ℝ) + 1)) * Real.exp (-8 * ((n : ℝ) + 1))) *
              F (seq n) := by rw [hexp_mul]
        _ = (Real.exp ((8 - 2 * Δ_φ) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2) *
              (Real.exp (-8 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 * F (seq n)) := by
            field_simp [hn_ne]
    rcases lt_trichotomy Δ_φ 4 with hlt | rfl | hgt
    · -- `Δ_φ < 4`: `exp((8 - 2 Δ_φ)(n+1)) / (n+1)^2 → +∞`, contradicting `→ A`
      let δ : ℝ := 8 - 2 * Δ_φ
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hratio_top : Tendsto (fun n : ℕ ↦ Real.exp (δ * ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2)
          atTop atTop := by
        have hlin_top : Tendsto (fun n : ℕ ↦ (δ ^ 3 / 27) * ((n : ℝ) + 1)) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine tendsto_atTop_mono (fun n ↦ ?_) hlin_top
        have hnn : 0 ≤ δ * ((n : ℝ) + 1) := by positivity
        have hexp_ge := pow_div_pow_le_exp_of_nonneg 3 (by decide) hnn
        have hn_pos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
        rw [le_div_iff₀ hn_pos]
        calc (δ ^ 3 / 27) * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2
            = (δ * ((n : ℝ) + 1) / ((3 : ℕ) : ℝ)) ^ 3 := by norm_num; ring
          _ ≤ Real.exp (δ * ((n : ℝ) + 1)) := hexp_ge
      have hprod_top : Tendsto (fun n : ℕ ↦ (seq n) ^ (2 * Δ_φ) * F (seq n)) atTop atTop := by
        have hm := hratio_top.atTop_mul_pos hc_AF hAF_seq
        exact hm.congr fun n ↦ (hfactor n).symm
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hprod_top (A + 1))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_seq.eventually (Iio_mem_nhds (lt_add_one A)))
      have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
      dsimp only [Function.comp_def] at h2
      linarith
    · -- `Δ_φ = 4`: `r^8 F r = (r^8 (log(1/r))^2 F r) / (log(1/r))^2 → c_AF * 0 = 0 ≠ A`
      have hinv2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hzero : Tendsto (fun n : ℕ ↦ (seq n) ^ (2 * (4 : ℝ)) * F (seq n)) atTop (𝓝 0) := by
        have hm := hinv2.mul hAF_seq
        rw [zero_mul] at hm
        refine hm.congr fun n ↦ ?_
        rw [hfactor n]
        have he0 : Real.exp ((8 - 2 * (4 : ℝ)) * ((n : ℝ) + 1)) = 1 := by
          have h0 : (8 - 2 * (4 : ℝ)) * ((n : ℝ) + 1) = 0 := by ring
          rw [h0, Real.exp_zero]
        rw [he0, one_div]
        rfl
      exact hAne (tendsto_nhds_unique hlim_seq hzero)
    · -- `Δ_φ > 4`: `exp((8 - 2 Δ_φ)(n+1)) / (n+1)^2 → 0`, giving `A = 0`
      let δ : ℝ := 2 * Δ_φ - 8
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(δ * ((n : ℝ) + 1)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop hδ (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hinv2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hzero : Tendsto (fun n : ℕ ↦ (seq n) ^ (2 * Δ_φ) * F (seq n)) atTop (𝓝 0) := by
        have hm := (hexp0.mul hinv2).mul hAF_seq
        rw [mul_zero, zero_mul] at hm
        refine hm.congr fun n ↦ ?_
        rw [hfactor n]
        have harg : (8 - 2 * Δ_φ) * ((n : ℝ) + 1) = -(δ * ((n : ℝ) + 1)) := by dsimp [δ]; ring
        rw [harg, div_eq_mul_inv]
        rfl
      exact hAne (tendsto_nhds_unique hlim_seq hzero)
  have hno_exact : ∀ (Δ_φ A : ℝ), ¬ ∀ r : ℝ, 0 < r → F r = A * r ^ (-(2 * Δ_φ)) := by
    intro Δ_φ A hexact
    by_cases hA : A = 0
    · have hzero : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * F r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [hexact r hr, hA, zero_mul, mul_zero]
      have hc0 : c_AF = 0 := tendsto_nhds_unique hAF hzero
      linarith
    · refine hno_cft Δ_φ A hA ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hexact r hr]
      have hmul : r ^ (2 * Δ_φ) * (A * r ^ (-(2 * Δ_φ))) =
          A * (r ^ (2 * Δ_φ) * r ^ (-(2 * Δ_φ))) := by ring
      rw [hmul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  exact ⟨hno_cft, hno_exact, tendsto_twoPointRadialAF_scaled,
    tendsto_twoPointRadialAF_dim4_zero c_AF⟩

/-- **`MCTA1b` (`trace_anomaly_obstruction_and_spectral_positivity` — zero open hypotheses):**
    In any complex Hilbert space `H`, if the Minkowski trace of a stress-tensor state map
    `Θ(f) := ∑_μ η^{μμ} • ch_st μ μ f` satisfies `Θ(f) = c_anom • ch_0pp f`, then:
    1. `⟪Θ(f), Θ(g)⟫_ℂ = c_anom^2 * ⟪ch_0pp f, ch_0pp g⟫_ℂ` and
       `‖Θ(f)‖^2 = c_anom^2 * ‖ch_0pp f‖^2`;
    2. Whenever `c_anom ≠ 0` and `ch_0pp` is non-zero at some `f`, `0 < ‖Θ(f)‖^2` (strict
       trace-trace spectral positivity) and exact conformal tracelessness `∀ f, Θ(f) = 0` is
       unconditionally refuted. -/
theorem trace_anomaly_obstruction_and_spectral_positivity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c_anom : ℝ) (hc_ne : c_anom ≠ 0)
    (ch_st : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (ch_0pp : SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hTrace : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) =
        (c_anom : ℂ) • ch_0pp f)
    (h0pp_nz : ∃ f : SchwartzMap Spacetime4 ℂ, ch_0pp f ≠ 0) :
    (∀ f g : SchwartzMap Spacetime4 ℂ,
      ⟪∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f,
        ∑ ν : Fin 4, (minkowskiMetricSign ν : ℂ) • ch_st ν ν g⟫_ℂ =
        ((c_anom ^ 2 : ℝ) : ℂ) * ⟪ch_0pp f, ch_0pp g⟫_ℂ) ∧
    (∀ f : SchwartzMap Spacetime4 ℂ,
      ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f‖ ^ 2 =
        c_anom ^ 2 * ‖ch_0pp f‖ ^ 2) ∧
    (∃ f : SchwartzMap Spacetime4 ℂ,
      0 < ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f‖ ^ 2) ∧
    ¬ (∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) = 0) := by
  have hinn : ∀ f g : SchwartzMap Spacetime4 ℂ,
      ⟪∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f,
        ∑ ν : Fin 4, (minkowskiMetricSign ν : ℂ) • ch_st ν ν g⟫_ℂ =
        ((c_anom ^ 2 : ℝ) : ℂ) * ⟪ch_0pp f, ch_0pp g⟫_ℂ := fun f g ↦ by
    rw [hTrace f, hTrace g, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring
  have hnorm : ∀ f : SchwartzMap Spacetime4 ℂ,
      ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f‖ ^ 2 =
        c_anom ^ 2 * ‖ch_0pp f‖ ^ 2 := fun f ↦ by
    rw [hTrace f, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  obtain ⟨f₀, hf₀⟩ := h0pp_nz
  have hpos : 0 < ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f₀‖ ^ 2 := by
    rw [hnorm f₀]
    exact mul_pos (sq_pos_of_ne_zero hc_ne) (sq_pos_of_pos (norm_pos_iff.mpr hf₀))
  refine ⟨hinn, hnorm, ⟨f₀, hpos⟩, fun hall ↦ ?_⟩
  rw [hall f₀, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hpos
  exact lt_irrefl 0 hpos

end UVExclusionAndTraceAnomaly

/-!
## Section 2 (`MCTA2`): IR Scale-Invariance & Power-Law Tail Exclusion by Mass Gap,
`osSemigroup` / `U_tube` Contraction, & Pythagorean Vacuum-Subtracted OPE Positivity
-/

section IRScaleExclusionAndMassGap

private lemma tendsto_rpow_mul_exp_neg_zero {Δ : ℝ} (hΔ : 0 < Δ) (α : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ α * Real.exp (-Δ * r)) atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil (max 0 α) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_gt : α + 1 ≤ (k : ℝ) := by
    have h1 : α ≤ (Nat.ceil (max 0 α) : ℝ) := (le_max_right 0 α).trans (Nat.le_ceil _)
    dsimp [k]; push_cast; linarith
  let B : ℝ := ((k : ℝ) / Δ) ^ k
  have hB_nn : 0 ≤ B := by positivity
  have hdom : Tendsto (fun r : ℝ ↦ B / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := B)).mul tendsto_inv_atTop_zero
  refine squeeze_zero'
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr α) (Real.exp_pos _).le) ?_ hdom
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
    have hexp_ge := pow_div_pow_le_exp_of_nonneg k hk_pos (mul_nonneg hΔ.le hr0.le)
    have hinv_exp : Real.exp (-Δ * r) ≤ B * r ^ (-(k : ℤ)) := by
      have hpos_l : 0 < (Δ * r / (k : ℝ)) ^ k := by positivity
      have hle_inv : (Real.exp (Δ * r))⁻¹ ≤ ((Δ * r / (k : ℝ)) ^ k)⁻¹ :=
        inv_anti₀ hpos_l hexp_ge
      rw [← Real.exp_neg, ← neg_mul] at hle_inv
      refine hle_inv.trans_eq ?_
      dsimp [B]
      rw [_root_.zpow_neg, zpow_natCast, div_pow, inv_div, mul_pow, div_pow, div_eq_mul_inv]
      ring
    have hr_le : r ^ α * r ^ (-(k : ℤ)) ≤ r⁻¹ := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hr0]
      have hexp_le : α + ((-(k : ℤ) : ℤ) : ℝ) ≤ (-1 : ℝ) := by push_cast; linarith
      exact (Real.rpow_le_rpow_of_exponent_le hr1 hexp_le).trans_eq (Real.rpow_neg_one r)
    calc r ^ α * Real.exp (-Δ * r)
        ≤ r ^ α * (B * r ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left hinv_exp (Real.rpow_nonneg hr0.le α)
      _ = B * (r ^ α * r ^ (-(k : ℤ))) := by ring
      _ ≤ B * r⁻¹ := mul_le_mul_of_nonneg_left hr_le hB_nn
      _ = B / r := (div_eq_mul_inv B r).symm

/-- **`MCTA2a` (`mass_gap_refutes_ir_scale_invariance_and_power_law_tail` — zero open
    hypotheses):**
    Any function `F : ℝ → ℝ` obeying an exponential IR mass-gap upper bound
    `∀ r ≥ r₀, |F r| ≤ C * exp(-Δ * r)` with strict gap `0 < Δ` and `0 ≤ C` unconditionally
    excludes:
    1. EVERY IR power-law lower bound `A * r ^ (-(2 * Δ_φ)) ≤ |F r|` (`0 < A`, `∀ Δ_φ : ℝ`);
    2. EVERY exact IR scale homogeneity `F (lam * r) = lam ^ (-(2 * Δ_φ)) * F r` whenever
       `∃ r₁ > 0, F r₁ ≠ 0`.
    Moreover, at `Δ = 0` the constant function `F ≡ 1` satisfies all hypotheses except `0 < Δ`
    and IS exactly scale-invariant at `Δ_φ = 0`, certifying sharpness of `0 < Δ`. -/
theorem mass_gap_refutes_ir_scale_invariance_and_power_law_tail
    (F : ℝ → ℝ) {r₀ C Δ : ℝ} (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hExp : ∀ r : ℝ, r₀ ≤ r → |F r| ≤ C * Real.exp (-Δ * r)) :
    (∀ (Δ_φ A : ℝ), 0 < A →
      ¬ (∀ᶠ r : ℝ in atTop, A * r ^ (-(2 * Δ_φ)) ≤ |F r|)) ∧
    ((∃ r₁ : ℝ, 0 < r₁ ∧ F r₁ ≠ 0) →
      ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (r : ℝ), 0 < r →
        F (lam * r) = lam ^ (-(2 * Δ_φ)) * F r) ∧
    ((∀ r : ℝ, |(1 : ℝ)| ≤ 1 * Real.exp (-(0 : ℝ) * r)) ∧
      ∀ (lam r : ℝ), 0 < lam → 0 < r →
        (1 : ℝ) = lam ^ (-(2 * (0 : ℝ))) * (1 : ℝ)) := by
  have hno_tail : ∀ (Δ_φ A : ℝ), 0 < A →
      ¬ (∀ᶠ r : ℝ in atTop, A * r ^ (-(2 * Δ_φ)) ≤ |F r|) := by
    intro Δ_φ A hA htail
    have hupper : Tendsto (fun r : ℝ ↦ C * (r ^ (2 * Δ_φ) * Real.exp (-Δ * r))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_zero hΔ (2 * Δ_φ)).const_mul C
    have hev_le : ∀ᶠ r : ℝ in atTop, A ≤ C * (r ^ (2 * Δ_φ) * Real.exp (-Δ * r)) := by
      filter_upwards [htail, Filter.eventually_ge_atTop (max r₀ 1)] with r hr_lb hr_ge
      have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_trans (le_max_right r₀ 1) hr_ge)
      have hr_r0 : r₀ ≤ r := le_trans (le_max_left r₀ 1) hr_ge
      have hpow_pos : 0 < r ^ (2 * Δ_φ) := Real.rpow_pos_of_pos hr0 _
      have h1 : A = (A * r ^ (-(2 * Δ_φ))) * r ^ (2 * Δ_φ) := by
        rw [mul_assoc, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, mul_one]
      calc A = (A * r ^ (-(2 * Δ_φ))) * r ^ (2 * Δ_φ) := h1
        _ ≤ |F r| * r ^ (2 * Δ_φ) := mul_le_mul_of_nonneg_right hr_lb hpow_pos.le
        _ ≤ (C * Real.exp (-Δ * r)) * r ^ (2 * Δ_φ) :=
          mul_le_mul_of_nonneg_right (hExp r hr_r0) hpow_pos.le
        _ = C * (r ^ (2 * Δ_φ) * Real.exp (-Δ * r)) := by ring
    have hA_le0 : A ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hupper hev_le
    have hC0 : (0 : ℝ) ≤ C * 0 := mul_nonneg hC le_rfl
    rw [mul_zero] at hC0
    exact not_le_of_gt hA (hA_le0.trans hC0)
  have hno_hom : (∃ r₁ : ℝ, 0 < r₁ ∧ F r₁ ≠ 0) →
      ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (r : ℝ), 0 < r →
        F (lam * r) = lam ^ (-(2 * Δ_φ)) * F r := by
    rintro ⟨r₁, hr₁, hFr₁⟩ ⟨Δ_φ, hhom⟩
    let A : ℝ := |F r₁| * r₁ ^ (2 * Δ_φ)
    have hA : 0 < A := mul_pos (abs_pos.mpr hFr₁) (Real.rpow_pos_of_pos hr₁ _)
    refine hno_tail Δ_φ A hA ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have hlam : 0 < r / r₁ := div_pos hr hr₁
    have hEq := hhom (r / r₁) hlam r₁ hr₁
    rw [div_mul_cancel₀ r hr₁.ne'] at hEq
    rw [hEq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam _),
      Real.div_rpow hr.le hr₁.le, div_eq_mul_inv, ← Real.rpow_neg hr₁.le, neg_neg]
    dsimp [A]
    linarith
  refine ⟨hno_tail, hno_hom, ⟨fun r ↦ by simp, fun lam r hlam _ ↦ by simp⟩⟩

/-- **`MCTA2b` (`osSemigroup_and_tube_massGap_refute_ir_scale_invariance` — zero open
    hypotheses):**
    1. On any `OSData E` with `OSHasMassGap D Δ` and any vacuum-orthogonal `ψ : OSHilbert D`,
       both `t ↦ ‖osSemigroup D t ψ‖` and `t ↦ ⟪ψ, osSemigroup D t ψ⟫` exclude every IR
       power-law lower bound and every exact IR scale homogeneity;
    2. On any complex Hilbert space `H` with unit vacuum `Ω`, proves the Pythagorean
       vacuum-subtracted identity `‖v - ⟪Ω, v⟫ • Ω‖^2 = ‖v‖^2 - ‖⟪Ω, v⟫‖^2 ≥ 0` (vanishing iff
       `v = ⟪Ω, v⟫ • Ω`);
    3. On any forward-tube semigroup `U_tube` with `‖U_tube 0 y ψ‖ ≤ exp(-Δ properTime4D y) ‖ψ‖`
       (`0 < Δ`), along every forward-timelike ray `y ∈ ForwardCone4D`, both
       `t ↦ ‖U_tube 0 (t • y) ψ‖` and `t ↦ ‖⟪φ, U_tube 0 (t • y) ψ⟫_ℂ‖` exclude every IR
       power-law lower bound and exact IR scale homogeneity. -/
theorem osSemigroup_and_tube_massGap_refute_ir_scale_invariance
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : OSData E) {Δ_os : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ_os)
    (ψ_os : OSHilbert D)
    (hψ_orth : ⟪osVacuum D, ψ_os⟫_ℝ = 0)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (hΩ : ‖Ω‖ = 1) (v φ ψ : H)
    (U_tube : Spacetime4 → Spacetime4 → (H →L[ℂ] H))
    {Δ_t : ℝ} (hΔ_t : 0 < Δ_t)
    (hTube_gap : ∀ y : Spacetime4, y ∈ ClosedForwardCone4D →
      ‖U_tube 0 y ψ‖ ≤ Real.exp (-Δ_t * properTime4D y) * ‖ψ‖)
    {y : Spacetime4} (hy : y ∈ ForwardCone4D) :
    -- 1. OS semigroup mass-gap IR exclusion
    ((∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖osSemigroup D t ψ_os‖|)) ∧
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop,
          A * t ^ (-(2 * Δ_φ)) ≤ |⟪ψ_os, osSemigroup D t ψ_os⟫_ℝ|))) ∧
    -- 2. Pythagorean vacuum-subtracted channel positivity
    (‖v - ⟪Ω, v⟫_ℂ • Ω‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 ∧
      0 ≤ ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 ∧
      (‖v - ⟪Ω, v⟫_ℂ • Ω‖ ^ 2 = 0 ↔ v = ⟪Ω, v⟫_ℂ • Ω)) ∧
    -- 3. Forward-tube ray IR exclusion
    ((∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖U_tube 0 (t • y) ψ‖|)) ∧
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖⟪φ, U_tube 0 (t • y) ψ⟫_ℂ‖|)) ∧
      ((∃ t₁ : ℝ, 0 < t₁ ∧ ‖U_tube 0 (t₁ • y) ψ‖ ≠ 0) →
        ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (t : ℝ), 0 < t →
          ‖U_tube 0 ((lam * t) • y) ψ‖ = lam ^ (-(2 * Δ_φ)) * ‖U_tube 0 (t • y) ψ‖)) := by
  have hΔ_os : 0 < Δ_os := hgap.1
  have hos_norm : ∀ t : ℝ, 0 ≤ t →
      |‖osSemigroup D t ψ_os‖| ≤ ‖ψ_os‖ * Real.exp (-Δ_os * t) := fun t ht ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    have h1 := (hgap.2.1 ht ψ_os hψ_orth).1
    linarith
  have hos_inner : ∀ t : ℝ, 0 ≤ t →
      |⟪ψ_os, osSemigroup D t ψ_os⟫_ℝ| ≤
        ‖ψ_os‖ ^ 2 * Real.exp (-Δ_os * t) := fun t ht ↦ by
    have hcs : |⟪ψ_os, osSemigroup D t ψ_os⟫_ℝ| ≤
        ‖ψ_os‖ * ‖osSemigroup D t ψ_os‖ := abs_real_inner_le_norm _ _
    have h1 := (hgap.2.1 ht ψ_os hψ_orth).1
    calc |⟪ψ_os, osSemigroup D t ψ_os⟫_ℝ|
        ≤ ‖ψ_os‖ * ‖osSemigroup D t ψ_os‖ := hcs
      _ ≤ ‖ψ_os‖ * (Real.exp (-Δ_os * t) * ‖ψ_os‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖ψ_os‖ ^ 2 * Real.exp (-Δ_os * t) := by ring
  have hpyth : ‖v - ⟪Ω, v⟫_ℂ • Ω‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 := by
    have hΩ_sq : ⟪Ω, Ω⟫_ℂ = 1 := by
      refine Complex.ext ?_ ?_
      · have hre : RCLike.re ⟪Ω, Ω⟫_ℂ = ‖Ω‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Ω
        change (⟪Ω, Ω⟫_ℂ).re = 1
        rw [show (⟪Ω, Ω⟫_ℂ).re = RCLike.re ⟪Ω, Ω⟫_ℂ from rfl, hre, hΩ, one_pow]
      · rw [Complex.one_im]
        exact inner_self_im (𝕜 := ℂ) Ω
    have hv_sq : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · have hre : RCLike.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
        rw [Complex.ofReal_re]
        exact hre
      · rw [Complex.ofReal_im]
        exact inner_self_im (𝕜 := ℂ) v
    have h1 : ⟪v - ⟪Ω, v⟫_ℂ • Ω, v - ⟪Ω, v⟫_ℂ • Ω⟫_ℂ =
        ((‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, hΩ_sq, mul_one, hv_sq, ← inner_conj_symm v Ω]
      have hmc : ⟪Ω, v⟫_ℂ * (starRingEnd ℂ) ⟪Ω, v⟫_ℂ = ((‖⟪Ω, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sub, ← hmc]
      ring
    have h2 := congrArg Complex.re h1
    have hre : RCLike.re ⟪v - ⟪Ω, v⟫_ℂ • Ω, v - ⟪Ω, v⟫_ℂ • Ω⟫_ℂ =
        ‖v - ⟪Ω, v⟫_ℂ • Ω‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [Complex.ofReal_re] at h2
    exact hre.symm.trans h2
  have hpyth_nn : 0 ≤ ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 := by
    rw [← hpyth]; exact sq_nonneg _
  have hpyth_iff : ‖v - ⟪Ω, v⟫_ℂ • Ω‖ ^ 2 = 0 ↔ v = ⟪Ω, v⟫_ℂ • Ω := by
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  have hy_cl : y ∈ ClosedForwardCone4D := ⟨hy.1.le, hy.2.le⟩
  have hpt_pos : 0 < properTime4D y := Real.sqrt_pos.mpr hy.2
  have hΔy_pos : 0 < Δ_t * properTime4D y := mul_pos hΔ_t hpt_pos
  have hsmul_cl : ∀ t : ℝ, 0 ≤ t → t • y ∈ ClosedForwardCone4D := fun t ht ↦ by
    refine ⟨mul_nonneg ht hy_cl.1, ?_⟩
    have hsq : minkowskiSq4 (t • y) = t ^ 2 * minkowskiSq4 y := by
      rw [minkowskiSq4, minkowskiSq4]; dsimp; ring
    rw [hsq]; exact mul_nonneg (sq_nonneg t) hy_cl.2
  have htube_exp : ∀ t : ℝ, 0 ≤ t →
      |‖U_tube 0 (t • y) ψ‖| ≤ ‖ψ‖ * Real.exp (-(Δ_t * properTime4D y) * t) := fun t ht ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    have h1 := hTube_gap (t • y) (hsmul_cl t ht)
    rw [properTime4D_smul ht hy_cl] at h1
    have harg : -Δ_t * (t * properTime4D y) = -(Δ_t * properTime4D y) * t := by ring
    rw [harg] at h1
    linarith
  have htube_mat : ∀ t : ℝ, 0 ≤ t →
      |‖⟪φ, U_tube 0 (t • y) ψ⟫_ℂ‖| ≤
        (‖φ‖ * ‖ψ‖) * Real.exp (-(Δ_t * properTime4D y) * t) := fun t ht ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    have hcs : ‖⟪φ, U_tube 0 (t • y) ψ⟫_ℂ‖ ≤ ‖φ‖ * ‖U_tube 0 (t • y) ψ‖ := norm_inner_le_norm _ _
    have h1 := htube_exp t ht
    rw [abs_of_nonneg (norm_nonneg _)] at h1
    calc ‖⟪φ, U_tube 0 (t • y) ψ⟫_ℂ‖
        ≤ ‖φ‖ * ‖U_tube 0 (t • y) ψ‖ := hcs
      _ ≤ ‖φ‖ * (‖ψ‖ * Real.exp (-(Δ_t * properTime4D y) * t)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖φ‖ * ‖ψ‖) * Real.exp (-(Δ_t * properTime4D y) * t) := by ring
  have hm_os1 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
    (fun t ↦ ‖osSemigroup D t ψ_os‖) hΔ_os (norm_nonneg _) hos_norm
  have hm_os2 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
    (fun t ↦ ⟪ψ_os, osSemigroup D t ψ_os⟫_ℝ) hΔ_os (sq_nonneg _) hos_inner
  have hm_t1 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
    (fun t ↦ ‖U_tube 0 (t • y) ψ‖) hΔy_pos (norm_nonneg _) htube_exp
  have hm_t2 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
    (fun t ↦ ‖⟪φ, U_tube 0 (t • y) ψ⟫_ℂ‖) hΔy_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    htube_mat
  exact ⟨⟨hm_os1.1, hm_os2.1⟩, ⟨hpyth, hpyth_nn, hpyth_iff⟩, ⟨hm_t1.1, hm_t2.1, hm_t1.2.1⟩⟩

end IRScaleExclusionAndMassGap

/-!
## Section 3 (`MCTA3`): Centered Lattice Stress-Tensor Identities, Unconditional Vacuum-Edge
Noether Discharge, and Inhomogeneous `T ↦ κ T` Scaling Falsifier
-/

section LatticeStressAndNoetherReduction

/-- **`MCTA3a` (`mcFullyCenteredRenormTower_stress_trace_div_and_aniso_response` — zero open
    lattice-dynamics hypotheses):**
    On `P_ctr := mcFullyCenteredRenormTower4D C N_lat β_lat base` for any compact non-Abelian
    gauge carrier `C`, auxiliary representation `R_aux`, torus side sequence `N_lat`, coupling
    sequence `β_lat`, continuous scalar observable `φ_0pp`, and continuous probe observable `O`:
    1. Exact pointwise diagonal trace `∑_μ T_{μμ}^{ren}(x, U) = Z_trace_mix m * φ_0pp m x U`;
    2. Exact torus-sum vanishing `∑_x latRenormSymDivStress ... x U = 0` at every rung `m`,
       spacing `a`, direction `ν`, and configuration `U`;
    3. Exact `SW2` anisotropic Wilson expectation covariance response on `cube4 (N_lat m)`,
       linking `P_ctr.Z_2pp_diag m * ∂_ξ ⟨O⟩_{β+ξ, β-ξ}|_{ξ=0}` directly to MINUS
       `2 * C.wilsonPlaq 1` times the trace-subtracted renormalized `T_{00}^{ren}` expectation
       covariance. -/
theorem mcFullyCenteredRenormTower_stress_trace_div_and_aniso_response
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (m : ℕ) (β a : ℝ)
    {O : (Link4D (cube4 (N_lat m)) → G) → ℝ} (hO : Continuous O) :
    let P_ctr := mcFullyCenteredRenormTower4D C N_lat β_lat base
    (∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
        (embedTag4D (.stress2pp μ μ)) m x U) =
        P_ctr.Z_trace_mix m * φ_0pp m x U) ∧
    (∀ (ν : Fin 4) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ x : Site4D (cube4 (N_lat m)),
        latRenormSymDivStress C R_aux N_lat φ_0pp P_ctr a m ν x U) = 0) ∧
    HasDerivAt
      (fun ξ : ℝ ↦ P_ctr.Z_2pp_diag m *
        anisoWilsonExpect4D G C.wilsonPlaq (β + ξ) (β - ξ) (cube4 (N_lat m)) O)
      (-(2 * C.wilsonPlaq 1 *
        (ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
          (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
              (embedTag4D (.stress2pp 0 0)) m x U) * O U) -
         (1 / 4 : ℝ) * P_ctr.Z_trace_mix m *
           ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
             (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)), φ_0pp m x U) * O U))))
      0 := by
  intro P_ctr
  have hc0 : P_ctr.c_trace_sub m = 0 := rfl
  have htr : ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
        (embedTag4D (.stress2pp μ μ)) m x U) = P_ctr.Z_trace_mix m * φ_0pp m x U :=
    fun x U ↦ lattice_stress_trace_eq_scalar C R_aux N_lat φ_0pp P_ctr m hc0 x U
  have hdiv : ∀ (ν : Fin 4) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ x : Site4D (cube4 (N_lat m)),
        latRenormSymDivStress C R_aux N_lat φ_0pp P_ctr a m ν x U) = 0 := by
    intro ν U
    unfold latRenormSymDivStress
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hμ0 : ∀ μ : Fin 4,
        (∑ x : Site4D (cube4 (N_lat m)),
          (latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp μ ν)) m
              (x + Pi.single μ 1) U -
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp μ ν)) m
              (x - Pi.single μ 1) U)) = 0 := by
      intro μ
      rw [Finset.sum_sub_distrib]
      have hfwd : (∑ x : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp μ ν)) m
              (x + Pi.single μ 1) U) =
          ∑ x : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp μ ν)) m x U :=
        Finset.sum_nbij' (fun x ↦ x + Pi.single μ 1) (fun y ↦ y - Pi.single μ 1)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun x _ ↦ add_sub_cancel_right x _) (fun y _ ↦ sub_add_cancel y _) (fun _ _ ↦ rfl)
      have hbwd : (∑ x : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp μ ν)) m
              (x - Pi.single μ 1) U) =
          ∑ x : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp μ ν)) m x U :=
        Finset.sum_nbij' (fun x ↦ x - Pi.single μ 1) (fun y ↦ y + Pi.single μ 1)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun x _ ↦ sub_add_cancel x _) (fun y _ ↦ add_sub_cancel_right y _) (fun _ _ ↦ rfl)
      rw [hfwd, hbwd, sub_self]
    rw [Finset.sum_eq_zero fun μ _ ↦ hμ0 μ, mul_zero]
  have hsw2 := ((hasDerivAt_anisoWilsonExpect4D_cube4_stressCov00 G C β (N_lat m) hO).2).const_mul
    (P_ctr.Z_2pp_diag m)
  have hsplit_fn : (fun U : Link4D (cube4 (N_lat m)) → G ↦
      (∑ x : Site4D (cube4 (N_lat m)),
        latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp 0 0)) m x U) * O U) =
      fun U ↦ P_ctr.Z_2pp_diag m *
          ((∑ x : Site4D (cube4 (N_lat m)), plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) * O U) +
        ((1 / 4 : ℝ) * P_ctr.Z_trace_mix m) *
          ((∑ x : Site4D (cube4 (N_lat m)), φ_0pp m x U) * O U) := by
    funext U
    have hpt : ∀ x : Site4D (cube4 (N_lat m)),
        latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (embedTag4D (.stress2pp 0 0)) m x U =
          P_ctr.Z_2pp_diag m * plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U +
          ((1 / 4 : ℝ) * P_ctr.Z_trace_mix m) * φ_0pp m x U := fun x ↦ by
      change P_ctr.Z_2pp_diag m * plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U +
          (1 / 4 : ℝ) * (P_ctr.Z_trace_mix m * φ_0pp m x U - P_ctr.c_trace_sub m) = _
      rw [hc0, sub_zero]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hc1 : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
      P_ctr.Z_2pp_diag m *
        ((∑ x : Site4D (cube4 (N_lat m)), plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) * O U)) :=
    continuous_const.mul ((continuous_finsetSum _ fun x _ ↦
      continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq 0 0 x).mul hO)
  have hc2 : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
      ((1 / 4 : ℝ) * P_ctr.Z_trace_mix m) *
        ((∑ x : Site4D (cube4 (N_lat m)), φ_0pp m x U) * O U)) :=
    continuous_const.mul ((continuous_finsetSum _ fun x _ ↦ hφ_cont m x).mul hO)
  have hexp_eq : ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
        (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)),
          latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
            (embedTag4D (.stress2pp 0 0)) m x U) * O U) =
      P_ctr.Z_2pp_diag m * ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
        (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)),
          plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) * O U) +
      ((1 / 4 : ℝ) * P_ctr.Z_trace_mix m) * ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
        (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)), φ_0pp m x U) * O U) := by
    rw [hsplit_fn,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β
        (cube4 (N_lat m)) hc1 hc2,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  have hderiv_eq : P_ctr.Z_2pp_diag m * -(2 * C.wilsonPlaq 1 *
        ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
          (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)),
            plaqStressTensorFieldCov C.wilsonPlaq 0 0 x U) * O U)) =
      -(2 * C.wilsonPlaq 1 *
        (ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
          (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)),
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
              (embedTag4D (.stress2pp 0 0)) m x U) * O U) -
         (1 / 4 : ℝ) * P_ctr.Z_trace_mix m *
           ymExpect4D G C.wilsonPlaq β (cube4 (N_lat m))
             (fun U ↦ (∑ x : Site4D (cube4 (N_lat m)), φ_0pp m x U) * O U))) := by
    rw [hexp_eq]; ring
  rw [hderiv_eq] at hsw2
  exact ⟨htr, hdiv, hsw2⟩

private lemma schwartzConj4_canonicalSpatialCutoffSeq (R_idx : ℕ) :
    schwartzConj4 (canonicalSpatialCutoffSeq R_idx) = canonicalSpatialCutoffSeq R_idx := by
  ext v
  rw [schwartzConj4_apply]
  change (starRingEnd ℂ) (canonicalSpatialCutoffSeq R_idx v) = canonicalSpatialCutoffSeq R_idx v
  have hreal : canonicalSpatialCutoffSeq R_idx v =
      ((canonicalTimeCutoff (v 0) *
        Real.smoothTransition (((R_idx : ℝ) + 2) ^ 2 -
          ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)) : ℝ) : ℂ) := rfl
  rw [hreal, Complex.conj_ofReal]

private lemma mixedState_prodCpt_mem_S_cpt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (r : ℕ) (αs : Fin r → jw1.ChannelIdx) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (f : Fin r → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) :
    jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf) ∈ S_cpt jw1 :=
  Submodule.subset_span ⟨r, αs, schwartzProdOfCpt r R₀ f hR₀ hf, ⟨R₀, hR₀, f, hf, rfl⟩, rfl⟩

/-- **`MCTA3b` (`local_noether_vacuum_edges_discharged` — zero open lattice-dynamics hypotheses):**
    Purely from `jw1 : MultiChannelCurvatureFieldSystem4D G L core`, `hSchw1_zero`,
    `hStress_conserved_state`, and `hQuantum_trace_anomaly`:
    1. `schwartzConj4 (canonicalSpatialCutoffSeq R_idx) = canonicalSpatialCutoffSeq R_idx`;
    2. Both the right vacuum edge (`s = 0`) AND the left vacuum edge (`r = 0`) of `hLocal_noether`
       hold unconditionally with limit `0 = ⟪φ_g, P_borchers jw1 ν ψ_g⟫_ℂ`;
    3. Any excited-to-excited Noether hypothesis restricted strictly to `1 ≤ r ∧ 1 ≤ s` lifts
       automatically to full `hLocal_noether` across all `r, s : ℕ`. -/
theorem local_noether_vacuum_edges_discharged
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0)
    (hStress_conserved_state : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt
        (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          jw1.channelState (jw1.embedTag (.stress2pp μ ν))
            (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
        0 0)
    {c_trace_anom : ℝ}
    (hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f) :
    (∀ R_idx : ℕ,
      schwartzConj4 (canonicalSpatialCutoffSeq R_idx) = canonicalSpatialCutoffSeq R_idx) ∧
    (∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin 0 → jw1.ChannelIdx)
      {R₀ : ℝ} (hR₀ : 0 < R₀)
      (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin 0 → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (hg : ∀ k : Fin 0, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (ν : Fin 4),
      let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
      let ψ_g := jw1.mixedState 0 βs (schwartzProdOfCpt 0 R₀ g hR₀ hg)
      ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩⟫_ℂ = 0 ∧
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩⟫_ℂ)
        atTop (𝓝 0)) ∧
    (∀ (s : ℕ) (αs : Fin 0 → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      {R₀ : ℝ} (hR₀ : 0 < R₀)
      (f : Fin 0 → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin 0, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (ν : Fin 4),
      let φ_g := jw1.mixedState 0 αs (schwartzProdOfCpt 0 R₀ f hR₀ hf)
      let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
      ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ = 0 ∧
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
        atTop (𝓝 0)) ∧
    ((∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
        ∀ (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
          {R₀ : ℝ} (hR₀ : 0 < R₀)
          (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
          (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (ν : Fin 4),
          let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
          let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
          Tendsto (fun R_idx : ℕ ↦
            ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
              ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
            atTop (𝓝 ⟪φ_g, P_borchers jw1 ν
              ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)) →
      ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν : Fin 4),
        let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
          atTop (𝓝 ⟪φ_g, P_borchers jw1 ν
            ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)) := by
  have hright : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin 0 → jw1.ChannelIdx)
      {R₀ : ℝ} (hR₀ : 0 < R₀)
      (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin 0 → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (hg : ∀ k : Fin 0, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (ν : Fin 4),
      let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
      let ψ_g := jw1.mixedState 0 βs (schwartzProdOfCpt 0 R₀ g hR₀ hg)
      ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩⟫_ℂ = 0 ∧
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩⟫_ℂ)
        atTop (𝓝 0) := by
    intro r αs βs R₀ hR₀ f g hf hg ν
    dsimp only
    let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
    let ψ_g := jw1.mixedState 0 βs (schwartzProdOfCpt 0 R₀ g hR₀ hg)
    have hψ_eq : ψ_g = jw1.Ω_full := by
      dsimp only [ψ_g]
      rw [jw1.hMixedState_zero]
      simp [schwartzProdOfCpt_apply]
    have hψ_sub : (⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩ : D_borchers jw1) =
        ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ := Subtype.ext hψ_eq
    have hp0 : ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩⟫_ℂ = 0 := by
      have hd := hasDerivAt_inner_U_full_borchers jw1 φ_g ν
        ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩
      have hconst : (fun t : ℝ ↦ ⟪φ_g, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ_g⟫_ℂ) =
          fun _ ↦ ⟪φ_g, jw1.Ω_full⟫_ℂ := by
        funext t; rw [hψ_eq, jw1.hU_full_vacuum]
      rw [hconst] at hd
      have hI0 := hd.unique (hasDerivAt_const 0 _)
      exact (mul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero
    have hlim0 : Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers jw1 0 βs _⟩⟫_ℂ)
        atTop (𝓝 0) := by
      have hkrs := tendsto_cpt_inner_stress_canonicalCutoff_zero jw1 hSchw1_zero
        hStress_conserved_state hQuantum_trace_anomaly
        (mixedState_prodCpt_mem_S_cpt jw1 r αs hR₀ f hf) ν
      refine hkrs.congr fun R_idx ↦ ?_
      rw [hψ_sub, stressBorchersOp_vacuum]
    exact ⟨hp0, hlim0⟩
  have hleft : ∀ (s : ℕ) (αs : Fin 0 → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      {R₀ : ℝ} (hR₀ : 0 < R₀)
      (f : Fin 0 → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin 0, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (ν : Fin 4),
      let φ_g := jw1.mixedState 0 αs (schwartzProdOfCpt 0 R₀ f hR₀ hf)
      let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
      ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ = 0 ∧
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
        atTop (𝓝 0) := by
    intro s αs βs R₀ hR₀ f g hf hg ν
    dsimp only
    let φ_g := jw1.mixedState 0 αs (schwartzProdOfCpt 0 R₀ f hR₀ hf)
    let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
    have hφ_eq : φ_g = jw1.Ω_full := by
      dsimp only [φ_g]
      rw [jw1.hMixedState_zero]
      simp [schwartzProdOfCpt_apply]
    have hp0 : ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ = 0 := by
      have hd := hasDerivAt_inner_U_full_borchers jw1 φ_g ν
        ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩
      have hconst : (fun t : ℝ ↦ ⟪φ_g, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ_g⟫_ℂ) =
          fun _ ↦ ⟪jw1.Ω_full, ψ_g⟫_ℂ := by
        funext t
        rw [hφ_eq]
        calc ⟪jw1.Ω_full, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ_g⟫_ℂ
            = ⟪jw1.U_full ⟨t • basisVec4 ν, 1⟩ jw1.Ω_full,
                jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ_g⟫_ℂ := by rw [jw1.hU_full_vacuum]
          _ = ⟪jw1.Ω_full, ψ_g⟫_ℂ := jw1.hU_full_unitary ⟨t • basisVec4 ν, 1⟩ jw1.Ω_full ψ_g
      rw [hconst] at hd
      have hI0 := hd.unique (hasDerivAt_const 0 _)
      exact (mul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero
    have hlim0 : Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
        atTop (𝓝 0) := by
      have hkrs := tendsto_cpt_inner_stress_canonicalCutoff_zero jw1 hSchw1_zero
        hStress_conserved_state hQuantum_trace_anomaly
        (mixedState_prodCpt_mem_S_cpt jw1 s βs hR₀ g hg) ν
      have hconj : Tendsto (fun R_idx : ℕ ↦
          (starRingEnd ℂ) ⟪ψ_g, jw1.channelState (jw1.embedTag (.stress2pp 0 ν))
            (canonicalSpatialCutoffSeq R_idx)⟫_ℂ)
          atTop (𝓝 ((starRingEnd ℂ) 0)) :=
        (Complex.continuous_conj.tendsto 0).comp hkrs
      rw [map_zero] at hconj
      refine hconj.congr fun R_idx ↦ ?_
      have hφ_sub : (⟨φ_g, mixedState_mem_D_borchers jw1 0 αs _⟩ : D_borchers jw1) =
          ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ := Subtype.ext hφ_eq
      have hadj : ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ =
          ⟪stressBorchersOp jw1 0 ν (schwartzConj4 (canonicalSpatialCutoffSeq R_idx))
            ⟨φ_g, mixedState_mem_D_borchers jw1 0 αs _⟩, ψ_g⟫_ℂ :=
        stressBorchersOp_adjoint jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨φ_g, mixedState_mem_D_borchers jw1 0 αs _⟩ ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩
      rw [schwartzConj4_canonicalSpatialCutoffSeq, hφ_sub, stressBorchersOp_vacuum] at hadj
      rw [hadj, inner_conj_symm]
    exact ⟨hp0, hlim0⟩
  refine ⟨schwartzConj4_canonicalSpatialCutoffSeq, hright, hleft, ?_⟩
  intro hexc r s αs βs R₀ hR₀ f g hf hg ν
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨hp0, hlim0⟩ := hleft s αs βs hR₀ f g hf hg ν
    simpa only [hp0] using hlim0
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain ⟨hp0, hlim0⟩ := hright r αs βs hR₀ f g hf hg ν
      simpa only [hp0] using hlim0
    · exact hexc r s hr hs αs βs hR₀ f g hf hg ν

/-- **`MCTA3c` (`stress_double_scaling_preserves_homog_ward_refutes_noether` — zero open
    hypotheses):**
    Rescaling a conserved stress-energy tensor by any real factor `κ ≠ 1` (concretely `κ = 2`,
    `κ ≠ 0`) preserves ALL homogeneous stress-tensor axioms — index symmetry `T_{μν} = T_{νμ}`,
    distributional conservation `∂^μ T_{μν} = 0`, and non-zero quantum trace anomaly
    `(κ * c_anom) • ch_0pp` — while multiplying every plateau charge limit `q_val ↦ κ * q_val`.
    Consequently, whenever `p_val ≠ 0`, the scaled tensor `(κ : ℂ) • T_{μν}` CANNOT converge to
    `p_val`, proving why homogeneous Ward conservation `∂^μ T_{μν} = 0` alone never fixes the
    multiplicative normalization constant of `T_{μν}`. -/
theorem stress_double_scaling_preserves_homog_ward_refutes_noether
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (κ c_anom : ℝ) (hκ_ne0 : κ ≠ 0) (hκ_ne1 : κ ≠ 1) (hc_ne : c_anom ≠ 0)
    (ch_st : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (ch_0pp : SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hSymm : ∀ μ ν : Fin 4, ch_st μ ν = ch_st ν μ)
    (hCons : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        ch_st μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0)
    (hTrace : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) = (c_anom : ℂ) • ch_0pp f)
    (q_seq : ℕ → ℂ) (p_val : ℂ) (hp_ne : p_val ≠ 0)
    (hNoether : Tendsto q_seq atTop (𝓝 p_val)) :
    let ch_scaled : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ →L[ℂ] H :=
      fun μ ν ↦ (κ : ℂ) • ch_st μ ν
    (∀ μ ν : Fin 4, ch_scaled μ ν = ch_scaled ν μ) ∧
    (∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        ch_scaled μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0) ∧
    (κ * c_anom ≠ 0 ∧ ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_scaled μ μ f) =
        ((κ * c_anom : ℝ) : ℂ) • ch_0pp f) ∧
    Tendsto (fun n : ℕ ↦ (κ : ℂ) * q_seq n) atTop (𝓝 ((κ : ℂ) * p_val)) ∧
    ¬ Tendsto (fun n : ℕ ↦ (κ : ℂ) * q_seq n) atTop (𝓝 p_val) := by
  intro ch_scaled
  have hsymm' : ∀ μ ν : Fin 4, ch_scaled μ ν = ch_scaled ν μ := fun μ ν ↦ by
    dsimp only [ch_scaled]; rw [hSymm μ ν]
  have hcons' : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        ch_scaled μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0 := by
    intro ν f
    have hd := (hCons ν f).const_smul (κ : ℂ)
    rw [smul_zero] at hd
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [ch_scaled, Pi.smul_apply]
    simp only [_root_.smul_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (smul_comm _ _ _).symm
  have htr' : κ * c_anom ≠ 0 ∧ ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_scaled μ μ f) =
        ((κ * c_anom : ℝ) : ℂ) • ch_0pp f := by
    refine ⟨mul_ne_zero hκ_ne0 hc_ne, fun f ↦ ?_⟩
    dsimp only [ch_scaled]
    have hpull : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ((κ : ℂ) • ch_st μ μ f)) =
        (κ : ℂ) • ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ smul_comm _ _ _
    change (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ((κ : ℂ) • ch_st μ μ f)) = _
    rw [hpull, hTrace f, smul_smul, Complex.ofReal_mul]
  have hlim_κ : Tendsto (fun n : ℕ ↦ (κ : ℂ) * q_seq n) atTop (𝓝 ((κ : ℂ) * p_val)) :=
    hNoether.const_mul (κ : ℂ)
  have hnot : ¬ Tendsto (fun n : ℕ ↦ (κ : ℂ) * q_seq n) atTop (𝓝 p_val) := by
    intro hbad
    have heq : (κ : ℂ) * p_val = p_val := tendsto_nhds_unique hlim_κ hbad
    have hsub : ((κ : ℂ) - 1) * p_val = 0 := by rw [sub_mul, one_mul, heq, sub_self]
    have hκ1 : (κ : ℂ) - 1 ≠ 0 := by
      intro h0
      have hκc : (κ : ℂ) = ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; exact sub_eq_zero.mp h0
      exact hκ_ne1 (Complex.ofReal_injective hκc)
    exact hp_ne ((mul_eq_zero.mp hsub).resolve_left hκ1)
  exact ⟨hsymm', hcons', htr', hlim_κ, hnot⟩

end LatticeStressAndNoetherReduction

/-!
## Section 4 (`MCTA4`): Master CFT / IR-Scale / Free-Maxwell Exclusion on
`ClayCompleteYangMills4D` and Excited-Only-Noether Weld with `MCGS4a`
-/

section MasterScaleExclusionAndWeld

/-- **`MCTA4a` (`clayComplete_excludes_cft_ir_scale_and_maxwell_u1`):**
    Unconditionally proves for every compact connected simple `(G, L)` and every
    `Q : ClayCompleteYangMills4D G L` all five structural exclusions separating non-Abelian 4D
    Yang–Mills from arbitrary-dimension CFTs, scale-invariant fixed points, Gaussian Wick theories,
    and free `4D U(1)` Maxwell theory:
    1. UV arbitrary-dimension CFT / power-law exclusion (`∀ Δ_φ A, A ≠ 0 → ...` and no exact
       `A r^(-2 Δ_φ)`);
    2. Vacuum-orthogonal non-zero trace-anomaly vector `Θ(f)` with `0 < ‖Θ(f)‖^2` and refutation
       of exact conformal tracelessness `T^μ_μ = 0`;
    3. IR scale-invariance and power-law tail exclusion on `Q.U_tube` (`Q.Δ > 0`) along every
       forward-timelike ray `y ∈ ForwardCone4D` for every vacuum-orthogonal `ψ ∈ Q.H`;
    4. IR scale-invariance and power-law tail exclusion on `Q.jw1_local_poly.U_tube_full`
       (`Q.jw1_local_poly.Δ_full > 0`) along every forward-timelike ray `y ∈ ForwardCone4D` for
       every vacuum-orthogonal `ψ_f ∈ Q.jw1_local_poly.H_full`;
    5. Non-Gaussian 4-point Ursell cumulant (`ursellCumulant4 Q.schwinger ≠ 0`), strictly positive
       one-loop beta coefficient `0 < TraceAmplitude.betaZero L.quotientDatum.root`, and strictly
       positive dynamically transmuted scale `0 < Q.jw2_asymptotic_freedom.Λ_YM`. -/
theorem clayComplete_excludes_cft_ir_scale_and_maxwell_u1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) :
    -- 1. UV arbitrary-dimension CFT / power-law exclusion
    ((∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (∀ (Δ_φ A : ℝ),
        ¬ ∀ r : ℝ, 0 < r → Q.jw2_asymptotic_freedom.twoPointRadial r = A * r ^ (-(2 * Δ_φ)))) ∧
    -- 2. Trace-anomaly spectral positivity & refutation of T^μ_μ = 0
    ((∃ f : SchwartzMap Spacetime4 ℂ,
        ⟪Q.jw1_local_poly.Ω_full,
          ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f⟫_ℂ = 0 ∧
        0 < ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f‖ ^ 2) ∧
      ¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) ∧
    -- 3. Core forward-tube IR scale-invariance & power-law exclusion
    (∀ (φ ψ : Q.H), ⟪Q.Ω, ψ⟫_ℂ = 0 → ∀ {y : Spacetime4}, y ∈ ForwardCone4D →
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖Q.U_tube 0 (t • y) ψ‖|)) ∧
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖⟪φ, Q.U_tube 0 (t • y) ψ⟫_ℂ‖|)) ∧
      ((∃ t₁ : ℝ, 0 < t₁ ∧ ‖Q.U_tube 0 (t₁ • y) ψ‖ ≠ 0) →
        ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (t : ℝ), 0 < t →
          ‖Q.U_tube 0 ((lam * t) • y) ψ‖ = lam ^ (-(2 * Δ_φ)) * ‖Q.U_tube 0 (t • y) ψ‖)) ∧
    -- 4. Full multi-channel forward-tube IR scale-invariance & power-law exclusion
    (∀ (ψ : Q.jw1_local_poly.H_full), ⟪Q.jw1_local_poly.Ω_full, ψ⟫_ℂ = 0 →
      ∀ {y : Spacetime4}, y ∈ ForwardCone4D →
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop,
          A * t ^ (-(2 * Δ_φ)) ≤ |‖Q.jw1_local_poly.U_tube_full 0 (t • y) ψ‖|)) ∧
      ((∃ t₁ : ℝ, 0 < t₁ ∧ ‖Q.jw1_local_poly.U_tube_full 0 (t₁ • y) ψ‖ ≠ 0) →
        ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (t : ℝ), 0 < t →
          ‖Q.jw1_local_poly.U_tube_full 0 ((lam * t) • y) ψ‖ =
            lam ^ (-(2 * Δ_φ)) * ‖Q.jw1_local_poly.U_tube_full 0 (t • y) ψ‖)) ∧
    -- 5. Non-Gaussian Ursell cumulant & non-Abelian dimensional transmutation
    ((∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 Q.schwinger T_u ≠ 0) ∧
      0 < TraceAmplitude.betaZero L.quotientDatum.root ∧
      0 < Q.jw2_asymptotic_freedom.Λ_YM) := by
  have huv := af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling
    Q.jw2_asymptotic_freedom.twoPointRadial Q.jw2_asymptotic_freedom.hc_AF_pos
    Q.jw2_asymptotic_freedom.hShortDistance_af_limit
  obtain ⟨_, _, f₀, _, horth₀, hne₀⟩ := Q.jw1_local_poly.hExcited_scalar0pp
  have htr := trace_anomaly_obstruction_and_spectral_positivity
    Q.jw3_stress_tensor.c_trace_anom Q.jw3_stress_tensor.hc_trace_anom_ne_zero
    (fun μ ν ↦ Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ ν)))
    (Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag .scalar0pp))
    Q.jw3_stress_tensor.hQuantum_trace_anomaly ⟨f₀, hne₀⟩
  have htr_f₀ :
      ⟪Q.jw1_local_poly.Ω_full,
        ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f₀⟫_ℂ = 0 ∧
      0 < ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f₀‖ ^ 2 := by
    refine ⟨?_, ?_⟩
    · rw [Q.jw3_stress_tensor.hQuantum_trace_anomaly f₀, inner_smul_right, horth₀, mul_zero]
    · rw [htr.2.1 f₀]
      exact mul_pos (sq_pos_of_ne_zero Q.jw3_stress_tensor.hc_trace_anom_ne_zero)
        (sq_pos_of_pos (norm_pos_iff.mpr hne₀))
  have hcore_ir : ∀ (φ ψ : Q.H), ⟪Q.Ω, ψ⟫_ℂ = 0 → ∀ {y : Spacetime4}, y ∈ ForwardCone4D →
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖Q.U_tube 0 (t • y) ψ‖|)) ∧
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop, A * t ^ (-(2 * Δ_φ)) ≤ |‖⟪φ, Q.U_tube 0 (t • y) ψ⟫_ℂ‖|)) ∧
      ((∃ t₁ : ℝ, 0 < t₁ ∧ ‖Q.U_tube 0 (t₁ • y) ψ‖ ≠ 0) →
        ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (t : ℝ), 0 < t →
          ‖Q.U_tube 0 ((lam * t) • y) ψ‖ = lam ^ (-(2 * Δ_φ)) * ‖Q.U_tube 0 (t • y) ψ‖) := by
    intro φ ψ hψ y hy
    have hy_cl : y ∈ ClosedForwardCone4D := ⟨hy.1.le, hy.2.le⟩
    have hpt_pos : 0 < properTime4D y := Real.sqrt_pos.mpr hy.2
    have hΔy : 0 < Q.Δ * properTime4D y := mul_pos Q.hΔ_pos hpt_pos
    have hsmul_cl : ∀ t : ℝ, 0 ≤ t → t • y ∈ ClosedForwardCone4D := fun t ht ↦ by
      refine ⟨mul_nonneg ht hy_cl.1, ?_⟩
      have hsq : minkowskiSq4 (t • y) = t ^ 2 * minkowskiSq4 y := by
        rw [minkowskiSq4, minkowskiSq4]; dsimp; ring
      rw [hsq]; exact mul_nonneg (sq_nonneg t) hy_cl.2
    have h1 : ∀ t : ℝ, 0 ≤ t →
        |‖Q.U_tube 0 (t • y) ψ‖| ≤ ‖ψ‖ * Real.exp (-(Q.Δ * properTime4D y) * t) := fun t ht ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      have hg := Q.hTube_massGap ψ 0 (t • y) hψ (hsmul_cl t ht)
      rw [properTime4D_smul ht hy_cl] at hg
      have harg : -Q.Δ * (t * properTime4D y) = -(Q.Δ * properTime4D y) * t := by ring
      rw [harg] at hg
      linarith
    have h2 : ∀ t : ℝ, 0 ≤ t →
        |‖⟪φ, Q.U_tube 0 (t • y) ψ⟫_ℂ‖| ≤
          (‖φ‖ * ‖ψ‖) * Real.exp (-(Q.Δ * properTime4D y) * t) := fun t ht ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      have hcs : ‖⟪φ, Q.U_tube 0 (t • y) ψ⟫_ℂ‖ ≤ ‖φ‖ * ‖Q.U_tube 0 (t • y) ψ‖ :=
        @norm_inner_le_norm ℂ _ _ _ _ φ (Q.U_tube 0 (t • y) ψ)
      have hb := h1 t ht
      rw [abs_of_nonneg (norm_nonneg _)] at hb
      calc ‖⟪φ, Q.U_tube 0 (t • y) ψ⟫_ℂ‖
          ≤ ‖φ‖ * ‖Q.U_tube 0 (t • y) ψ‖ := hcs
        _ ≤ ‖φ‖ * (‖ψ‖ * Real.exp (-(Q.Δ * properTime4D y) * t)) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = (‖φ‖ * ‖ψ‖) * Real.exp (-(Q.Δ * properTime4D y) * t) := by ring
    have m1 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
      (fun t ↦ ‖Q.U_tube 0 (t • y) ψ‖) hΔy (norm_nonneg _) h1
    have m2 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
      (fun t ↦ ‖⟪φ, Q.U_tube 0 (t • y) ψ⟫_ℂ‖) hΔy
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h2
    exact ⟨m1.1, m2.1, m1.2.1⟩
  have hfull_ir : ∀ (ψ : Q.jw1_local_poly.H_full), ⟪Q.jw1_local_poly.Ω_full, ψ⟫_ℂ = 0 →
      ∀ {y : Spacetime4}, y ∈ ForwardCone4D →
      (∀ (Δ_φ A : ℝ), 0 < A →
        ¬ (∀ᶠ t : ℝ in atTop,
          A * t ^ (-(2 * Δ_φ)) ≤ |‖Q.jw1_local_poly.U_tube_full 0 (t • y) ψ‖|)) ∧
      ((∃ t₁ : ℝ, 0 < t₁ ∧ ‖Q.jw1_local_poly.U_tube_full 0 (t₁ • y) ψ‖ ≠ 0) →
        ¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (t : ℝ), 0 < t →
          ‖Q.jw1_local_poly.U_tube_full 0 ((lam * t) • y) ψ‖ =
            lam ^ (-(2 * Δ_φ)) * ‖Q.jw1_local_poly.U_tube_full 0 (t • y) ψ‖) := by
    intro ψ hψ y hy
    have hy_cl : y ∈ ClosedForwardCone4D := ⟨hy.1.le, hy.2.le⟩
    have hpt_pos : 0 < properTime4D y := Real.sqrt_pos.mpr hy.2
    have hΔy : 0 < Q.jw1_local_poly.Δ_full * properTime4D y :=
      mul_pos Q.jw1_local_poly.hΔ_full_pos hpt_pos
    have hsmul_cl : ∀ t : ℝ, 0 ≤ t → t • y ∈ ClosedForwardCone4D := fun t ht ↦ by
      refine ⟨mul_nonneg ht hy_cl.1, ?_⟩
      have hsq : minkowskiSq4 (t • y) = t ^ 2 * minkowskiSq4 y := by
        rw [minkowskiSq4, minkowskiSq4]; dsimp; ring
      rw [hsq]; exact mul_nonneg (sq_nonneg t) hy_cl.2
    have h1 : ∀ t : ℝ, 0 ≤ t →
        |‖Q.jw1_local_poly.U_tube_full 0 (t • y) ψ‖| ≤
          ‖ψ‖ * Real.exp (-(Q.jw1_local_poly.Δ_full * properTime4D y) * t) := fun t ht ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      have hg := Q.jw1_local_poly.hTube_full_massGap ψ 0 (t • y) hψ (hsmul_cl t ht)
      rw [properTime4D_smul ht hy_cl] at hg
      have harg : -Q.jw1_local_poly.Δ_full * (t * properTime4D y) =
          -(Q.jw1_local_poly.Δ_full * properTime4D y) * t := by ring
      rw [harg] at hg
      linarith
    have m1 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
      (fun t ↦ ‖Q.jw1_local_poly.U_tube_full 0 (t • y) ψ‖) hΔy (norm_nonneg _) h1
    exact ⟨m1.1, m1.2.1⟩
  exact ⟨⟨huv.1, huv.2.1⟩, ⟨⟨f₀, htr_f₀⟩, htr.2.2.2⟩, hcore_ir, hfull_ir,
    ⟨Q.hUrsell4_ne_zero, TraceAmplitude.betaZero_pos L.quotientDatum.root L.quotientDatum.hvalid,
      Q.jw2_asymptotic_freedom.hΛ_YM_pos⟩⟩

private theorem layer3B_clayComplete_of_subSymm_and_excited_noether
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        haveI : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ k : ℕ, renorm.c_trace_sub k = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.Z_curvQuad j i k l k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad i j l k k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad k l i j k_idx = renorm.Z_curvQuad i j k l k_idx)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      renorm.curvQuadMix j i k l m b a c d' = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix i j l k m a b d' c = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix k l i j m c d' a b = renorm.curvQuadMix i j k l m a b c d')
    (hTr_zero : ∀ i j k l k_idx, renorm.c_curvQuad_trace i j k l k_idx = 0)
    (hSub_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.c_curvQuad_sub j i k l k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub i j l k k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub k l i j k_idx = renorm.c_curvQuad_sub i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        haveI : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ twoLoopTorusSide M₀ K (ν j))
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
              (twoLoopBetaSchedule G L β_cross δβ (ν j))
              (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        haveI : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₀ K (ν k) : ℝ) *
              twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) y| ≤
            M_shell n αs δ)
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (hExcited_curvQuad_weyl :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (hExcited_pseudoscalar0mp :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hLocal_noether_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
        ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
          {R₀ : ℝ} (hR₀ : 0 < R₀)
          (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
          (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (ν_dir : Fin 4),
          let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
          let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
          Tendsto (fun R_idx : ℕ ↦
            ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
            atTop
            (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
              (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
                (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G)
              (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ twoLoopTorusSide_pos hM₀ K (ν k)
  have : ∀ k : ℕ, NeZero (N_sub k) := fun k ↦ ⟨(hN_pos k).ne'⟩
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ (twoLoopSpacing_properties hℓ hM₀).1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₀).2.2.2.comp hν.tendsto_atTop
  have hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2.comp hν.tendsto_atTop
  have hβ_pos : ∀ k : ℕ, 0 < β_sub k :=
    fun k ↦ (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 (ν k)
  have hβ_top : Tendsto β_sub atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2.comp hν.tendsto_atTop
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun k x g U ↦ by
      unfold φ_sub rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun k x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hΛ_pos := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hTwoLoop := (twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν).1
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_af := shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hTwoLoop hLat_af
  let wickPhase_inr := canonicalWickPhaseInr θ_sign
  have hWick_norm := canonicalWickPhaseInr_norm θ_sign
  let tubeFn := mcSystemTubeKernel sys hTimeRefl
  have hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
  have hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
  have hScalar := mcSystemTubeKernel_scalar_eq sys hTimeRefl hC₀ hlaws ho4 hreal
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hLoc := mc_boundaryDist_locality sys hHolo hPoly hBridge
  obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys hHolo hBridge
  have hpos_W := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    wickPhase_inr S_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  have hCurv := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_symm hTr_zero hSub_symm wickPhase_inr hWick_norm
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm wickPhase_inr S_mix hLat_mix hSO3_sp tubeFn hHolo hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_mix tubeFn
    hHolo hPoly hBridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm wickPhase_inr hWick_norm
    S_mix hLat_mix M_shell hM_shell tubeFn hHolo hPoly hScalar hBridge hLoc hPseudo hStress
    hCurv_so4 hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    sys.hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm wickPhase_inr S_mix hLat_mix tubeFn hHolo hPoly hBridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hAnom.1 hAnom.2
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hCons_state : ∀ (ν_dir : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        pair.1.channelState (pair.1.embedTag (.stress2pp μ ν_dir))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0 :=
    (stressMatrixElem_and_state_conserved_of_borchers pair.1
      (stressBorchersOp_conserved_of_wightman pair.1 hW_div)).1
  have hNoether_pair := (local_noether_vacuum_edges_discharged pair.1 hSchw1_core hCons_state
    hAnom.2).2.2.2 (fun r s hr hs αs βs _ hR₀ f g hf hg ν_dir ↦ by
      dsimp only
      simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
      exact hLocal_noether_excited r s hr hs αs βs hR₀ f g hf hg ν_dir)
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder pair.1 pair.2 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom.2 hStress00_nonzero hNoether_pair
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := pair.1) (jw2 := jw2_af)
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := pair.1
      jw2_asymptotic_freedom := jw2_af
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := pair.2 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  exact ⟨⟨Q⟩,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm.Z_auxLoop
       hZ_faithfulLoop_pos := renorm.hZ_auxLoop_pos
       faithfulLoopMix := renorm.auxLoopMix
       c_faithfulLoop := renorm.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩⟩

private lemma toBasis_schwinger_of_lat_eq_mcta
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N'_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N'_lat k)]
    (a'_lat β'_G : ℕ → ℝ)
    (φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ)
    (hφ'_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (z : Site4D (cube4 (N'_lat k))),
      Continuous (φ'_G β k z))
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_eq : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k_slot : Fin n)
    (F_s : OffDiagSchwartzSubmodule n) :
    S_mix n αs F_s =
      ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          S_mix n (Function.update αs k_slot (basisChan u)) F_s := by
  have hRHS_lim : Tendsto (fun k : ℕ ↦
      ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1)
      atTop
      (𝓝 (∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          S_mix n (Function.update αs k_slot (basisChan u)) F_s)) :=
    tendsto_finsetSum _ fun u _ ↦ (hLat_mix n (Function.update αs k_slot (basisChan u))
      F_s).const_mul _
  refine tendsto_nhds_unique (hLat_mix n αs F_s) (hRHS_lim.congr fun k ↦ ?_)
  rw [latticeMixedSchwinger_apply_siteCorr]
  simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
  rw [← integral_finsetSum _ fun u _ ↦ by
    have hm : AEStronglyMeasurable (fun x : SpacetimeN n ↦
        ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)) volume :=
      (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
        _).aestronglyMeasurable
    exact ((F_s.1.integrable.bdd_mul
      (c := latticeMixedSiteCorrBound L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) n _) hm
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm
  have hpull_F : (∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) :
              ℂ))) =
      F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull_F]
  congr 1
  refine Eq.symm ?_
  have hcorr_lin : latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (a'_lat k) n (fun i ↦ φ'_G (αs i) k) x =
      ∑ u ∈ (toBasis (αs k_slot)).support,
        toBasis (αs k_slot) u *
          latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hfn_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦
        ∏ i : Fin n, φ'_G (αs i) k
          (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
        fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support,
          toBasis (αs k_slot) u *
            ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
              (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U := by
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
        hToBasis_eq k (αs k_slot), Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
        Function.update_self, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfn_sum]
    have hexp_sum : ∀ s_set : Finset (Σ s : SectorIdx, Fin (secDim s)),
        ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
          (fun U ↦ ∑ u ∈ s_set, toBasis (αs k_slot) u *
            ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
              (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
        ∑ u ∈ s_set, toBasis (αs k_slot) u *
          ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
              (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) := by
      intro s_set
      induction s_set using Finset.cons_induction with
      | empty =>
          simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G
            L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) 0
      | cons u₀ t_set hu₀ ih =>
          have hc_head : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
              toBasis (αs k_slot) u₀ *
                ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u₀) i) k
                  (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
            continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ'_cont _ k _)
          have hc_tail : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
              ∑ u ∈ t_set, toBasis (αs k_slot) u *
                ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                  (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
            continuous_finsetSum _ fun u _ ↦
              continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ'_cont _ k _)
          simp_rw [Finset.sum_cons]
          rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G
              L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) hc_head hc_tail,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
    exact hexp_sum _
  rw [hcorr_lin, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (Complex.ofReal_mul _ _).symm

private lemma so3_scalar_pseudo_of_tensor_sys_mcta
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2) :
    S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
      (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
    S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s := by
  let us : Fin 2 → Σ s : sys.SectorIdx, Fin (sys.secDim s) :=
    ![⟨sys.secScalar, sys.idxScalar⟩, ⟨sys.secPseudo, sys.idxPseudo⟩]
  have hus_chan : (fun k : Fin 2 ↦ sys.basisChan (us k)) =
      ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := by
    funext k; fin_cases k
    · exact sys.hBasis_scalar
    · exact sys.hBasis_pseudo
  have hblk_eq : (⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
      blockSO3Orthogonal R := Subtype.ext rfl
  have hcov : S_mix 2 (fun k ↦ sys.basisChan (us k))
        (offDiagO4N 2 ⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ F_s) =
      ∑ js : (∀ i : Fin 2, Fin (sys.secDim (us i).1)),
        ((∏ i : Fin 2, sys.D_so4 (us i).1 (so4BlockSO3 R) (js i) (us i).2 : ℝ) : ℂ) *
          S_mix 2 (fun i ↦ sys.basisChan ⟨(us i).1, js i⟩) F_s :=
    sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
  rw [hus_chan, hblk_eq] at hcov
  rw [hcov]
  let js₀ : ∀ i : Fin 2, Fin (sys.secDim (us i).1) := fun i ↦ (us i).2
  have huniq : ∀ js : (∀ i : Fin 2, Fin (sys.secDim (us i).1)), js = js₀ := by
    intro js; funext i; fin_cases i
    · exact sys.hSecScalar_dim (js 0)
    · exact sys.hSecPseudo_dim (js 1)
  rw [Finset.sum_eq_single js₀
    (fun js _ hne ↦ (hne (huniq js)).elim)
    (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
  have hprod1 : (∏ k : Fin 2, sys.D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
    rw [Fin.prod_univ_two]
    change sys.D_so4 sys.secScalar (so4BlockSO3 R) sys.idxScalar sys.idxScalar *
      sys.D_so4 sys.secPseudo (so4BlockSO3 R) sys.idxPseudo sys.idxPseudo = 1
    rw [sys.hD_scalar, sys.hD_pseudo, mul_one]
  rw [hprod1, Complex.ofReal_one, one_mul, hus_chan]

private lemma euclid_ward_of_lat_symDiv_mcta
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (N'_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N'_lat k)]
    (a'_lat β'_G β'_sc : ℕ → ℝ)
    (ha'_pos : ∀ k : ℕ, 0 < a'_lat k)
    (ha'_zero : Tendsto a'_lat atTop (𝓝 0))
    (hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop)
    (φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ)
    (hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x))
    (renorm' : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
        |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) y| ≤
          M_shell n αs δ)
    (hward' : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0))
    (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
    (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)) :
    (∑ μ_dir : Fin 4,
      S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
        (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 := by
  have hw_iff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
    (G_sc := G_sc) L.carrier F_faith.rep F_sc.wilsonPlaq N'_lat a'_lat β'_G β'_sc
    ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix M_shell hM_shell
    m_ord ξ₀ i₀ ν_dir G_s).2.1
  have hsum0 := hw_iff.mp (hward' m_ord ξ₀ i₀ ν_dir G_s)
  refine Eq.trans ?_ hsum0
  refine Finset.sum_congr rfl fun μ_dir _ ↦ congrArg _ ?_
  apply Subtype.ext; ext x
  change (schwartzDirDerivCLM (slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir)) G_s.1) x =
    (schwartzDirDerivCLM (Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir))
      G_s.1) x
  have hv_eq : slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir) =
      Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir) := by
    funext j; by_cases hj : j = i₀ <;> simp [slotBasisVec, hj]
  rw [hv_eq]

/-- **`MCTA4b` (`layer3B_clayComplete_of_goodEvent_cover_and_excited_noether`):**
    Upgrades `MCGS4a` (`layer3B_clayComplete_of_goodEvent_cover_uv_ward_and_ope`) via `MCTA3b` so
    that the Noether normalization hypothesis is required ONLY on the excited-to-excited sector
    `1 ≤ r ∧ 1 ≤ s` (the vacuum edges `r = 0` and `s = 0` are discharged unconditionally inside
    the proof), delivering `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G
    F_faith`, and all `MCTA4a` UV/IR CFT, trace-anomaly, and `4D U(1)` Maxwell exclusions. -/
theorem layer3B_clayComplete_of_goodEvent_cover_and_excited_noether
    {E_ope : OPERemainderExponent4D}
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        haveI : NeZero (twoLoopTorusSide M₁ K (ν₀ k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν₀ k)).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (β_sc : ℕ → ℝ) (r_loc_sc : FullChannelIdx4D → ℕ) (r_max_sc : ℕ → ℕ)
    (hr_le_max : ∀ (α : FullChannelIdx4D) (m : ℕ), r_loc_sc α ≤ r_max_sc m)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (c_amp C_dip B_ψ : FullChannelIdx4D → ℝ)
    (hCdip : ∀ α : FullChannelIdx4D, 0 ≤ C_dip α)
    (hBψ : ∀ α : FullChannelIdx4D, 0 ≤ B_ψ α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_loc_sc α) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m z U| ≤ B_ψ α)
    (G_good : ∀ m : ℕ, ℝ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → MeasurableSet (G_good m δ))
    {C_lf : ℝ} (hClf : 0 ≤ C_lf)
    (hlf_mc : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
      haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))
    (hcov_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        ∀ r : ℕ, R_m ≤ r → r < 2 * R_m →
          ∀ W₀ ∈ G_good m δ, ∀ W₁ ∈ G_good m δ,
            ∀ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                |mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W₀ W₁ p t| ≤
                  C_dip α / ((r : ℝ) + 2) ^ (3 + fullChanDim4D α))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                  (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K)
                    (fun j ↦ rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                      (twoLoopBetaSchedule G L β_cross δβ j)
                      (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
                latticeMixedSiteCorr
                  (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                    (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                  β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
                ε_loc₁ m +
                  |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                    (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                      Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                        (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (hθ_dichot : ∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1)
    (hdiff_refl :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m)) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
          atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (hSecScalar_dim : ∀ i : Fin (secDim secScalar), i = idxScalar)
    (hBasis_scalar : basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp)
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (hSecPseudo_dim : ∀ i : Fin (secDim secPseudo), i = idxPseudo)
    (hBasis_pseudo : basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp)
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (hBasis_stress : ∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (hBasis_curv : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_basis : ∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta : ∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_lat_eq :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
          ∑ u ∈ (toBasis α).support,
            toBasis α u *
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hD_one : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0)
    (hD_mul : ∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j)
    (hD_cont : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j))
    (hD_scalar : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1)
    (hD_pseudo : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1)
    (hD_rot01_theta : ∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i)
    (hD_so3_theta : ∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (hM_holo_rot01 : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i))
    (hM_scalar : ∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1)
    (hM_pseudo : ∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1)
    (hM_stress : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q)
    (hM_curv : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q)
    (hM_embedSO4 : ∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ))
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (fullChanDim4D (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (fullChanDim4D (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0))
    (hward_G :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
          atTop (𝓝 0))
    {R_0mp t_0mp v_0mp : ℝ} (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp) (hv_0mp : 0 < v_0mp)
    (f_0mp : SchwartzMap Spacetime4 ℂ)
    (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
    (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0)
    (hrefl_0mp : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D .pseudoscalar0mp) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D .pseudoscalar0mp)))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
      v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re)
    {R_st t_st v_st : ℝ} (hR_st : 0 < R_st) (ht_st : 0 < t_st) (hv_st : 0 < v_st)
    (f_st : SchwartzMap Spacetime4 ℂ)
    (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
    (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0)
    (hrefl_st : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.stress2pp 0 1)) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
      v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    (q_norm : ℕ)
    (hSpec_witnesses_excited :
      ∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩;
         IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix) →
      ∀ (sys : MCTensorSO4System S S_mix θ_sign)
        (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
        let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
          (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
          (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
        let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
        let ch := mcGNSChannelState W_sys hpos_sys
        let Ω_f := mcGNSVacuum W_sys hpos_sys
        let ms := mcGNSState W_sys hpos_sys
        (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
          ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
            ch (embedTag4D (.curvQuad i j k l)) f ≠
              c₀ • ch (embedTag4D .scalar0pp) f +
                c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                  c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∀ f : SchwartzMap Spacetime4 ℂ,
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
            ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
            ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
            (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
        (∀ D : ℕ,
          ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
            (f : Fin D → SchwartzMap Spacetime4 ℂ),
            (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
            (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
            (∀ i : Fin D,
              D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
            (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
        (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
          ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
            {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hsite_ope_sc :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m_idx).ne'⟩
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (fullChanDim4D α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a = .scalar0pp ∧ b = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
                (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
                  (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G)
                (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a b
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope m_idx|) :
    ∃ Q : ClayCompleteYangMills4D G L,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    goodEvent_cover_to_quotient_schwinger_and_shell_growth F_sc π_G L F_faith hℓ hβc hδ_lo
      hδ_zero K hK_top hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_AF
      hLat_af_ν₀ P_ctr β_sc r_loc_sc r_max_sc hr_le_max hr_sc_zero hκ c_amp C_dip B_ψ hCdip hBψ
      ψ_sc hψ_cont hψ_shift hψ_loc hψ_bdd G_good hG_meas hClf hlf_mc hcov_good hδ_Z L_box q_ord
      C_mon φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq hdiff_refl hrefl_sc_asymp hΔ_full_pos
      hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k
  let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a'_lat k)⁻¹ ^ (fullChanDim4D α)) (β_sc (ν k)) (cube4 (N'_lat k))
      (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = latticeChannelObs4D L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
        P_ctr α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_G_laws := fun β k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k
  have hToBasis_eq' : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U := by
    intro k α z U
    rw [hobs_eq_ν α k]
    simp_rw [hobs_eq_ν _ k]
    exact hToBasis_lat_eq (ν k) α z U
  have hToBasis_schwinger := toBasis_schwinger_of_lat_eq_mcta L N'_lat a'_lat β'_G φ'_G
    (fun β k ↦ (hφ_G_laws β k).2.2.2) S_mix hLat_mix SectorIdx secDim basisChan toBasis
    hToBasis_eq'
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 fullChanDim4D hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4
    (fun n us R F ↦ (hrot_sc n us R F).comp hν.tendsto_atTop)
  have hSO3_sp := so3_scalar_pseudo_of_tensor_sys_mcta sys
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k := fun k ↦ (twoLoopSpacing_properties hℓ hM₁).1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₁).2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hward_ν : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s
    refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    congr 2; funext j
    by_cases hj : j = i₀
    · subst hj; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne hj]; exact (hobs_eq_ν (ξ₀ j) k).symm
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 :=
    fun m_ord ξ₀ i₀ ν_dir G_s _ ↦
      euclid_ward_of_lat_symDiv_mcta F_sc L F_faith N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k))
        ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _ hM_shell_ν hward_ν
        m_ord ξ₀ i₀ ν_dir G_s
  have hφ0_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)) x) = 0 := by
    intro m x
    unfold rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) L.carrier.wilsonPlaq (β_G m)
      (plaqCubeCellField L.carrier.wilsonPlaq) (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hexp0_all := (mcMixCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_lat β_G base_renorm
    (fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)))
    (fun m x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    hφ0_mean0).1
  have hmean0_tag : ∀ t : CurvatureChannelTag4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G (embedTag4D t) k 0)) atTop (𝓝 0) := fun t ↦
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hexp0_all t (ν k) 0).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp)
    (hmean0_tag .pseudoscalar0mp) hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos
    (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1))
    (hmean0_tag (.stress2pp 0 1)) hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos
    (hν.tendsto_atTop.eventually hrefl_st)).2
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope (fun a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow ↦ by
      obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
        hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
      exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩)
  obtain ⟨hExc_weyl, hPoly_exc, hLoop_up, hLoop_lo, hDim_unb, hLoc_noether_exc⟩ :=
    hSpec_witnesses_excited μ hμ S_mix hLat_mix sys hTimeRefl
  obtain ⟨⟨Q⟩, hQF⟩ := layer3B_clayComplete_of_subSymm_and_excited_noether
    L F_faith hℓ hβc hδ_lo hδ_zero K hK_top hν hC₀ S hlaws
    (fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop) ho4 hEuclid hgap
    hUrs hc_AF
    (fun ε hε ↦ by
      obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
      exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
        hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩)
    renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix _ hM_shell_ν hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm hLoop_up hLoop_lo hDim_unb
    hLoc_noether_exc r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound _ hOPE_rem
  have hexcl := clayComplete_excludes_cft_ir_scale_and_maxwell_u1 Q
  exact ⟨Q, hQF, hexcl.1.1, hexcl.2.1.2⟩

end MasterScaleExclusionAndWeld

end

end Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
