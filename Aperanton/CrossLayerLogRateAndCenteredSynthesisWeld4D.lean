/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.UVCurvedCollarAndLatticeAF4D
import Aperanton.CoupledSchurExitAndDressedHeatBath4D
import Aperanton.CutSlabHeatBathCrossover4D
import Aperanton.UnboundedColdCouplings4D

/-!
# Cross-Layer Logarithmic-Rate `hrot` / `SO(4)` Restoration, `G_good` Collar Oscillation,
# Tapered Typical-Boundary / Barta / First-Crossing Helpers, and Centered `274`-Tag Layer-3B Weld
# (`Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D`)

Serves `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
Section 4 (`CLLC1`–`CLLC5`, staked strictly before code at `3731c42e6c`).

## Attribution (`W = 0`)

- Classical Bakry–Cattiaux–Guillin Lyapunov–Poincaré escape drift, Barta Dirichlet eigenvalue
  comparison, Knabe local-gap frame averaging, Hasenfratz–Hasenfratz 1-loop coupling shift,
  small-field vs large-field conditional-expectation splitting, and Osterwalder–Schrader /
  Wightman GNS reconstruction carry classical credit `W = 0`.
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide`, no direct `Mathlib.*`
  import, single `set_option autoImplicit false`, and zero linter suppressions.

## What this file holds

1. **Section 1 (`CLLC1` & Exit Threshold — Logarithmic-Rate `hrot` & `MCLU3c` `SO(4, ℝ)` Bridges):**
   - `tendsto_one_add_abs_log_spacing_neg_rpow_zero`: proves `(1 + |log a_m|)^(-α) → 0` along
     `twoLoopSpacing ℓ_conf M₀` for all `0 < ℓ_conf`, `[NeZero M₀]`, and `0 < α`.
   - `faithful_rescaled_hrot_of_tendsto_o4HaarIso` & `faithful_rescaled_hrot_of_log_rate`:
     retires the over-strict `O(a_m²)` premise in `USAA3c-1` (`faithful_rescaled_hrot_of_schedule`),
     proving `hrot` from `Tendsto ‖latticeSchwinger ... - o4HaarIsoSchwinger ...‖ atTop (𝓝 0)` and
     in particular from any logarithmic decay `≤ C_F * (1 + |log a_m|)^(-α)` (`0 < α`, matching
     `USCW2`'s `α = 7 / 11` 1-loop Weyl contraction).
   - `multichannel_so4_covariance_of_log_rate`: certifies `MCLU3c` discharges `MCTensorSO4System`
     `SO(4, ℝ)` covariance under logarithmic-rate cover defect along any `StrictMono ν`.
   - `exists_exitSide_of_taperedTypicalBoundary_rate`: computes the explicit coarse exit threshold
     `M_min ≥ m + 1` where a positive `Tapered Theorem TB` rate `γ_TB > 0` clears `CSXD3c`'s
     logarithmic ceiling.
2. **Section 2 (`CLLC2` — Measurable `G_good` Collar Oscillation Bridges):**
   - `abs_ballCondExpect_le_raw`, `abs_annulusCondCentred_le_of_goodEvent`,
     `faithful_hann_uv_and_hoffB_of_goodEvent_collar_osc`,
     `mcGoodEvent_hann_and_shell_of_subexp_mgf`, and `mcGoodEvent_hann_and_shell_of_collar_osc`:
     retire uniform `Set.univ` Duhamel collar assumptions, proving both scalar `hann_uv`/`hoffB`
     and multi-channel `hann_sc`/`hM_shell_sc` from measurable small-field `G_good` collar
     oscillation paired with exponential `G_goodᶜ` large-field tails.
3. **Section 3 (`CLLC3` — `Lemma E`, `Tapered Lemma K`, `Tapered Theorem TB`, Barta Dirichlet
   Lower Bound, Radius-`r` Block-Projector `Lemma E`, & Continuity-Free First-Crossing Helpers):**
   - `cllcFluctAt`, `cllc_gibbs_single_escape_drift_le`, `cllc_gibbs_escape_drift_poincare`,
     `cllc_gibbs_rare_bad_set_prob_le_of_drift`, `cllc_gibbs_sum_bad_fluct_le_of_drift`,
     `cllc_tapered_frame_averaged_operatorSq`, and `cllc_tapered_typical_boundary_operatorSq` on
     infinite-dimensional `L²(G^S, Measure.gibbs μ W)` (`0` translation-invariance hypothesis).
   - `block_projector_escape_drift_le` and `barta_block_dirichlet_ge_of_supported` (`Reading Log
     §57.3`: `θ_blk * E_W[h²] ≤ ∑_j E_W[(h - E_blk j h)²]` for `h` supported in `R`).
   - `first_crossing_from_top_of_bounded_step`, `first_crossing_scale_halving_from_bare`, and
     `unboundedCold_of_scaleHalving_firstCrossing_and_exitCold` (`Reading Log §54.8(1)`).
4. **Section 4 (`CLLC4` — Pointwise-Lattice & `mcFullyCenteredRenormTower4D` Layer-3B Weld):**
   - `curvQuad_channelState_symmetries_of_pointwise_lattice` and
     `layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope`: retire `hSub_zero :
     renorm.c_curvQuad_sub = 0` from `MCLU5b`/`MCG4`, welding `MCUV4a`'s vacuum-subtracted
     `mcFullyCenteredRenormTower4D` (`ymExpect4D = 0` across all `274` primary tags) directly into
     `ClayCompleteYangMills4D G L` and `ClayCompleteFaithfulYangMills4D G F_faith`.
5. **Section 5 (`CLLC5` — `killingAmplitudeRatio`, `cAFCube`, Hasenfratz Schedule, & Quotient AF):**
   - `killingAmplitudeRatio_and_cAFCube_laws`, `hasenfratz_quotientSchedule_of_faithfulFormB`, and
     `quotient_offDiag_hLat_af_general_cover`.

## What this file does not prove

- Every conditional bridge in Sections 1–5 takes its bare curved-Wilson dynamical estimates —
  single-step nonlinear polymer/Mayer descent budgets and crossover `[β_floor, β_target]`
  `dressedCutMidBoltzmann4D` Poincaré bounds
  (`unboundedCold_of_scaleHalving_firstCrossing_and_exitCold`),
  small-field `G_good` collar oscillation and `G_goodᶜ` tails
  (`faithful_hann_uv_and_hoffB_of_goodEvent_collar_osc`,
  `mcGoodEvent_hann_and_shell_of_collar_osc`), curved 2-loop Weyl anisotropy decay (`hiso_log`),
  off-diagonal `4 * δ ≤ r` lattice AF (`hLat_af_sc`), quotient two-point shell matching
  (`hsite_diff_2`), and multi-channel continuum/Ward/Noether/excitation/OPE hypotheses — as
  explicit hypotheses by name; none of those bare curved-Wilson estimates is proved unconditionally
  here.
- Per `Reading Log §57.3` and `§59.6`, `barta_block_dirichlet_ge_of_supported` constrains
  admissible bad sets `R_b` (`θ_blk ≤ λ_D(R_b)`) and does not establish the good-set patch gap or
  escape drift on 4D Yang–Mills.
- **`(UNB)` is not proved and nothing in this file shortens it. `CLAY_STATEMENT_4D` remains `OPEN`.
  The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

noncomputable section CLLC1

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.CutSlabHeatBathCrossover4D

/-! ## Section 1: Logarithmic-Rate `hrot` & `MCLU3c` `SO(4, ℝ)` Compatibility (`#181` §3.1, §4) -/

/-- Along `twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / M₀) * 2⁻ᵐ`, `1 + |log a_m| → +∞` and hence
    `(1 + |log a_m|)^(-α) → 0` for every `0 < α` (`Reading Log §56.2 G11`). -/
theorem tendsto_one_add_abs_log_spacing_neg_rpow_zero
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
      atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀
  have ha_nhds : Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
      (Eventually.of_forall ha_pos)
  have hlog_bot : Tendsto (fun m : ℕ ↦ Real.log (twoLoopSpacing ℓ_conf M₀ m)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha_nhds
  have habs_top : Tendsto (fun m : ℕ ↦ |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) atTop atTop :=
    tendsto_abs_atBot_atTop.comp hlog_bot
  have hone_top :
      Tendsto (fun m : ℕ ↦ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 habs_top
  exact (tendsto_rpow_neg_atTop hα).comp hone_top

/-- **Rate-Free `USAA3c` Upgrade (`faithful_rescaled_hrot_of_tendsto_o4HaarIso`):**
    Proves `Layer2ScalarUVContract`'s `hrot` (`rot01Orthogonal (3/5) (4/5)`) from pure convergence
    `Tendsto ‖latticeSchwinger ... - o4HaarIsoSchwinger ...‖ atTop (𝓝 0)` for `2 ≤ k`, with
    **zero `O(a_m²)` power-law rate assumption**. -/
theorem faithful_rescaled_hrot_of_tendsto_o4HaarIso
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hiso_zero : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖)
        atTop (𝓝 0)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  intro k F_s
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
        (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0 F_s).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      have h₁ := hiso_zero hk2 (offDiagO4N (k₂ + 2) R₃₅ F_s)
      have h₂ := hiso_zero hk2 F_s
      have hsum_zero : Tendsto (fun m : ℕ ↦
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1 -
            o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1‖ +
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1 -
            o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1‖) atTop (𝓝 0) := by
        simpa only [add_zero] using h₁.add h₂
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_zero)
      exact (o4HaarIsoSchwinger_invariant_and_defect_le F.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2

/-- **Logarithmic-Rate `hrot` Bridge (`faithful_rescaled_hrot_of_log_rate` — `#181` §3.1):**
    Directly discharges `hrot` when `‖latticeSchwinger ... - o4HaarIsoSchwinger ...‖` decays only as
    a power of `1 / log(1 / a_m)`, i.e. `≤ C_F * (1 + |Real.log a_m|) ^ (-α)` with `0 < α`. -/
theorem faithful_rescaled_hrot_of_log_rate
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hiso_log : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * (1 + |Real.log a_m|) ^ (-α)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  refine faithful_rescaled_hrot_of_tendsto_o4HaarIso F ℓ_conf β_sc K fun {k} hk F_s ↦ ?_
  obtain ⟨C_F, α, hα, hev⟩ := hiso_log hk F_s
  have hlog0 := tendsto_one_add_abs_log_spacing_neg_rpow_zero hℓ (M₀ := M₀) hα
  have hmul0 :
      Tendsto (fun m : ℕ ↦ C_F * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hlog0.const_mul C_F
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hmul0

/-- **Multi-Channel `SO(4, ℝ)` Logarithmic-Rate Bridge
    (`multichannel_so4_covariance_of_log_rate`):**
    Verifies in the Lean kernel that `MCLU3c`
    (`multichannel_so4_schwinger_covariance_from_cover_defect`)
    accepts logarithmic-rate `hso4_sc_defect` (`≤ C_F * (1 + |Real.log a_k|) ^ (-α)`, `0 < α`)
    along any subsequence `ν : ℕ → ℕ` (`StrictMono ν`) of `twoLoopSpacing ℓ_conf M₀`. -/
theorem multichannel_so4_covariance_of_log_rate
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G_sc) → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_sub k)) (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun i ↦ φ_G (αs i) k) F.1) atTop (𝓝 (S_mix n αs F)))
    (hmixed_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_sub k)) (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun i ↦ φ_G (αs i) k) F.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k)) (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hso4_log : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ k : ℕ in atTop,
        ‖latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k)) (twoLoopSpacing ℓ_conf M₀ (ν k)) n
              (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k))
                  (twoLoopSpacing ℓ_conf M₀ (ν k)) n
                  (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1‖ ≤
          C_F * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ (ν k))|) ^ (-α)) :
    ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S_mix n (fun i ↦ basisChan (us i)) (offDiagO4N n ⟨R.1, R.2.1⟩ F) =
        ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            S_mix n (fun i ↦ basisChan ⟨(us i).1, js i⟩) F := by
  refine multichannel_so4_schwinger_covariance_from_cover_defect
    s_G s_sc N_sub (fun k ↦ twoLoopSpacing ℓ_conf M₀ (ν k)) β_G β_sc φ_G φ_sc
    S_mix hLat_mix hmixed_diff secDim basisChan D_so4 fun n us R F ↦ ?_
  obtain ⟨C_F, α, hα, hev⟩ := hso4_log n us R F
  have hlog0 := (tendsto_one_add_abs_log_spacing_neg_rpow_zero hℓ (M₀ := M₀) hα).comp
    hν.tendsto_atTop
  have hmul0 : Tendsto
      (fun k : ℕ ↦ C_F * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ (ν k))|) ^ (-α))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using hlog0.const_mul C_F
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hmul0)

/-! ## Section 2: `Tapered Theorem TB` → `CSXD3c` / `EPFC4` Exit-Side Threshold (`#181` §4) -/

/-- **Exit-Side Threshold for `Tapered Theorem TB`
    (`exists_exitSide_of_taperedTypicalBoundary_rate`):**
    Whenever the `Tapered Theorem TB` rate
    `γ_TB := (c_tap * γ_bar * (1 - 2 * (2 * D_int + v) / (θ + v)) - ε_tap * D_int) /
               (1 + 2 * c_tap * γ_bar / (θ + v))`
    is strictly positive (`hTB_pos : ε_tap * D_int < c_tap * γ_bar * (1 - 2 * (2 * D_int + v) /
    (θ + v))` with `0 < c_tap`, `0 ≤ γ_bar`, `0 < θ`, `0 ≤ v`), there exists an explicit coarse side
    `M_min ≥ m + 1` such that every `M₀ ≥ M_min` satisfies both `CSXD3c` logarithmic bounds with
    Poincaré constant `γ_TB`. -/
theorem exists_exitSide_of_taperedTypicalBoundary_rate
    (d_sc r₀ m D_int : ℕ) (hr₀ : 1 ≤ r₀)
    {β_hi C_rect B_Φ c_tap γ_bar ε_tap θ v : ℝ}
    (hβ_hi : 0 ≤ β_hi) (hC_rect : 0 ≤ C_rect) (hBΦ : 0 ≤ B_Φ)
    (hc_tap : 0 < c_tap) (hγ_nn : 0 ≤ γ_bar) (hθ : 0 < θ) (hv : 0 ≤ v)
    (hTB_gap :
      ε_tap * (D_int : ℝ) <
        c_tap * γ_bar * (1 - 2 * (2 * (D_int : ℝ) + v) / (θ + v))) :
    let γ_TB : ℝ :=
      (c_tap * γ_bar * (1 - 2 * (2 * (D_int : ℝ) + v) / (θ + v)) - ε_tap * (D_int : ℝ)) /
        (1 + 2 * c_tap * γ_bar / (θ + v))
    0 < γ_TB ∧
    ∃ M_min : ℕ, m + 1 ≤ M_min ∧
      ∀ ⦃M₀ : ℕ⦄, M_min ≤ M₀ →
      ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ_TB := by
  intro γ_TB
  have hθv_pos : 0 < θ + v := by linarith
  have hden_pos : 0 < 1 + 2 * c_tap * γ_bar / (θ + v) := by positivity
  have hγ_pos : 0 < γ_TB := div_pos (sub_pos.mpr hTB_gap) hden_pos
  refine ⟨hγ_pos, ?_⟩
  set Δ_r₀ : ℝ := 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
  have hΔ_pos : 0 < Δ_r₀ := by dsimp [Δ_r₀]; positivity
  set b : ℝ := (d_sc : ℝ)
  have hb_nn : 0 ≤ b := Nat.cast_nonneg d_sc
  set C_top : ℝ := (r₀ : ℝ) * (6 * b * β_hi + 12 * b * C_rect + B_Φ)
  have hC_top_nn : 0 ≤ C_top := by dsimp [C_top]; positivity
  set A : ℝ := 3 + C_top
  have hA_ge3 : 3 ≤ A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  set B : ℝ := max (500 * (r₀ : ℝ) * Δ_r₀) (1000 * (r₀ : ℝ) * Δ_r₀ / γ_TB)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set S : ℝ := 6 * B * A
  have hS_pos : 0 < S := by dsimp [S]; positivity
  obtain ⟨M_min, hM_min⟩ :=
    exists_nat_ge (max ((m + 1 : ℕ) : ℝ) (6 * B * max 0 (Real.log S)))
  refine ⟨M_min, ?_, fun {M₀} hM₀ {β_eff c_rect} hβ_le hcr_le ↦ ?_⟩
  · exact_mod_cast (le_max_left _ _).trans hM_min
  · have hm1_le : m + 1 ≤ M₀ := le_trans (by exact_mod_cast (le_max_left _ _).trans hM_min) hM₀
    have hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (by omega : 0 < M₀))
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
    have hM₀_large : 6 * B * max 0 (Real.log S) ≤ (M₀ : ℝ) :=
      ((le_max_right _ _).trans hM_min).trans (Nat.cast_le.mpr hM₀)
    set u_act : ℝ :=
      Real.exp 1 + (r₀ : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3
    have hu_pos : 0 < u_act := add_pos_of_pos_of_nonneg (Real.exp_pos 1) (by positivity)
    have hu_ge_e : Real.exp 1 ≤ u_act := le_add_of_nonneg_right (by positivity)
    have hlog_ge1 : 1 ≤ Real.log u_act := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hu_ge_e
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hcoef_le : (r₀ : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) ≤ C_top := by
      have hlin_c : 6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ ≤
          6 * b * β_hi + 12 * b * C_rect + B_Φ := by
        have h6b : 0 ≤ 6 * b := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hb_nn
        have h12b : 0 ≤ 12 * b := mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hb_nn
        have h1 := mul_le_mul_of_nonneg_left hβ_le h6b
        have h2 := mul_le_mul_of_nonneg_left hcr_le h12b
        linarith
      exact mul_le_mul_of_nonneg_left hlin_c hr₀_pos.le
    have hM3_ge1 : 1 ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM₀_ge1
    have hu_le_cub : u_act ≤ (A * (M₀ : ℝ)) ^ 3 := by
      have h1 : u_act ≤ A * (M₀ : ℝ) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_right hcoef_le (by positivity : 0 ≤ (M₀ : ℝ) ^ 3)
        have he_le : Real.exp 1 ≤ 3 * (M₀ : ℝ) ^ 3 := by linarith
        calc u_act
            ≤ 3 * (M₀ : ℝ) ^ 3 + C_top * (M₀ : ℝ) ^ 3 := add_le_add he_le hm
          _ = A * (M₀ : ℝ) ^ 3 := by dsimp [A]; ring
      have hA2 : 1 ≤ A ^ 2 := by
        have hA1 : 1 ≤ A := by linarith
        exact one_le_pow₀ hA1
      have hA3 : A ≤ A ^ 3 := by
        calc A = A * 1 := (mul_one A).symm
          _ ≤ A * A ^ 2 := mul_le_mul_of_nonneg_left hA2 hA_pos.le
          _ = A ^ 3 := by ring
      calc u_act ≤ A * (M₀ : ℝ) ^ 3 := h1
        _ ≤ A ^ 3 * (M₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hA3 (by positivity)
        _ = (A * (M₀ : ℝ)) ^ 3 := (mul_pow A (M₀ : ℝ) 3).symm
    have hAM_pos : 0 < A * (M₀ : ℝ) := mul_pos hA_pos hM₀_pos
    have hlog_cub : Real.log u_act ≤ 3 * Real.log (A * (M₀ : ℝ)) := by
      calc Real.log u_act ≤ Real.log ((A * (M₀ : ℝ)) ^ 3) := Real.log_le_log hu_pos hu_le_cub
        _ = 3 * Real.log (A * (M₀ : ℝ)) := by rw [Real.log_pow]; norm_num
    have hdiv_eq : A * (M₀ : ℝ) / S = (M₀ : ℝ) / (6 * B) := by
      dsimp [S]; field_simp [hA_pos.ne', hB_pos.ne']
    have hlog_AM : Real.log (A * (M₀ : ℝ)) ≤ (M₀ : ℝ) / (6 * B) + max 0 (Real.log S) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hAM_pos hS_pos)
      rw [Real.log_div hAM_pos.ne' hS_pos.ne', hdiv_eq] at hsub
      linarith [le_max_right (0 : ℝ) (Real.log S)]
    have hB_log : B * Real.log u_act ≤ (M₀ : ℝ) := by
      set mS : ℝ := max 0 (Real.log S)
      have h3log : 3 * Real.log (A * (M₀ : ℝ)) ≤ 3 * ((M₀ : ℝ) / (6 * B) + mS) :=
        mul_le_mul_of_nonneg_left hlog_AM (by norm_num)
      calc B * Real.log u_act
          ≤ B * (3 * Real.log (A * (M₀ : ℝ))) := mul_le_mul_of_nonneg_left hlog_cub hB_pos.le
        _ ≤ B * (3 * ((M₀ : ℝ) / (6 * B) + mS)) := mul_le_mul_of_nonneg_left h3log hB_pos.le
        _ = (M₀ : ℝ) / 2 + (6 * B * mS) / 2 := by field_simp [hB_pos.ne']; ring
        _ ≤ (M₀ : ℝ) / 2 + (M₀ : ℝ) / 2 := by linarith
        _ = (M₀ : ℝ) := add_halves _
    have hlog_nn : 0 ≤ Real.log u_act := by linarith
    have hb1 : 500 * (r₀ : ℝ) * Δ_r₀ ≤ B := le_max_left _ _
    have hb2 : 1000 * (r₀ : ℝ) * Δ_r₀ / γ_TB ≤ B := le_max_right _ _
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hb1 hlog_nn).trans hB_log
    · rw [div_le_iff₀ hM₀_pos]
      have h2 := (mul_le_mul_of_nonneg_right hb2 hlog_nn).trans hB_log
      have h3 := mul_le_mul_of_nonneg_left h2 hγ_pos.le
      have hcancel : γ_TB * (1000 * (r₀ : ℝ) * Δ_r₀ / γ_TB * Real.log u_act) =
          1000 * (r₀ : ℝ) * Δ_r₀ * Real.log u_act := by
        field_simp [hγ_pos.ne']
      linarith

end CLLC1

noncomputable section CLLC2

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LorentzForwardTube4D (pow_mul_exp_neg_le)
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D

/-- Raw sup-norm bound `|ballCondExpect G s β M r z Φ W| ≤ B_raw` whenever `∀ U, |Φ U| ≤ B_raw`. -/
theorem abs_ballCondExpect_le_raw
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ)
    {B_raw : ℝ} (hB_le : ∀ U, |Φ U| ≤ B_raw)
    (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M r z Φ W| ≤ B_raw :=
  abs_ballCondExpect_le G hs β M r z hΦ_cont hB_le W

/-- **`G_good`-Conditioned `annulusCondCentred` Bound (`abs_annulusCondCentred_le_of_goodEvent`):**
    Zero-open-hypothesis upgrade of `USAA3a`:
    1. Globally on all `W`, `|annulusCondCentred G s β M R ψ z W| ≤ 2 * B_raw`;
    2. For `W ∈ G_good`, if `|ballCondExpect G s β M r z (ψ z) W₁ - ballCondExpect ... W₀| ≤ ε_good`
       for **only `W₀, W₁ ∈ G_good`** across `r ∈ [R, 2 * R)`, then
       `|annulusCondCentred G s β M R ψ z W| ≤
         ε_good + 2 * B_raw * ymExpect4D G s β (cube4 M) (G_goodᶜ.indicator 1)`. -/
theorem abs_annulusCondCentred_le_of_goodEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ x, Continuous (ψ x))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    {B_raw : ℝ} (hB_nn : 0 ≤ B_raw) (hB_le : ∀ U, |ψ z U| ≤ B_raw) :
    (∀ W : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R ψ z W| ≤ 2 * B_raw) ∧
    (∀ (G_good : Set (Link4D (cube4 M) → G)), MeasurableSet G_good →
      ∀ {ε_good : ℝ}, 0 ≤ ε_good →
        (∀ r : ℕ, R ≤ r → r < 2 * R →
          ∀ W₀ ∈ G_good, ∀ W₁ ∈ G_good,
            |ballCondExpect G s β M r z (ψ z) W₁ -
              ballCondExpect G s β M r z (ψ z) W₀| ≤ ε_good) →
        ∀ W ∈ G_good,
          |annulusCondCentred G s β M R ψ z W| ≤
            ε_good + 2 * B_raw *
              ymExpect4D G s β (cube4 M) (Set.indicator G_goodᶜ fun _ ↦ (1 : ℝ))) := by
  have hmean_z : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ z) :=
    (mean_site (G := G) β hψ_shift z).symm
  have hmean_le : |fieldMean s β (cube4 M) ψ| ≤ B_raw := by
    rw [hmean_z]
    have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
    have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ U, wilsonBoltzmann4D s β U * ψ z U ∂(linkHaar4D G (cube4 M))|
        ≤ ∫ U, ‖wilsonBoltzmann4D s β U * ψ z U‖ ∂(linkHaar4D G (cube4 M)) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ U, wilsonBoltzmann4D s β U * B_raw ∂(linkHaar4D G (cube4 M)) := by
          refine integral_mono
            ((hB_cont.mul (hψ_cont z)).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun U ↦ ?_
          have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left (hB_le U) hw_pos.le
      _ = B_raw * wilsonPartition4D G s β (cube4 M) := by
          rw [integral_mul_const, mul_comm]; rfl
  have hglob : ∀ W : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R ψ z W| ≤ 2 * B_raw := fun W ↦ by
    rcases Nat.eq_zero_or_pos R with rfl | hR_pos
    · unfold annulusCondCentred; simp; linarith
    · have hR_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
      unfold annulusCondCentred
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_r), one_div, inv_mul_le_iff₀ hR_r]
      calc |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) z (ψ z) W -
              fieldMean s β (cube4 M) ψ)|
          ≤ ∑ j : Fin R, |ballCondExpect G s β M (R + j.1) z (ψ z) W -
              fieldMean s β (cube4 M) ψ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin R, (2 * B_raw) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hb := abs_ballCondExpect_le_raw G hs β M (R + j.1) z (hψ_cont z) hB_le W
            calc |ballCondExpect G s β M (R + j.1) z (ψ z) W - fieldMean s β (cube4 M) ψ|
                ≤ |ballCondExpect G s β M (R + j.1) z (ψ z) W| +
                    |fieldMean s β (cube4 M) ψ| := abs_sub _ _
              _ ≤ B_raw + B_raw := add_le_add hb hmean_le
              _ = 2 * B_raw := by ring
        _ = (R : ℝ) * (2 * B_raw) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hglob, fun G_good hG_meas {ε_good} hε_nn hgood W hW ↦ ?_⟩
  set P_bad := ymExpect4D G s β (cube4 M) (Set.indicator G_goodᶜ fun _ ↦ (1 : ℝ))
  have hP_nn : 0 ≤ P_bad := by
    unfold P_bad ymExpect4D
    exact div_nonneg (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U))
      (wilsonPartition4D_pos G hs β (cube4 M)).le
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · unfold annulusCondCentred
    simp only [CharP.cast_eq_zero, div_zero, zero_mul, abs_zero]
    positivity
  · have hR_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
    have hrad_good : ∀ j : Fin R,
        |ballCondExpect G s β M (R + j.1) z (ψ z) W - fieldMean s β (cube4 M) ψ| ≤
          ε_good + 2 * B_raw * P_bad := fun j ↦ by
      set r' := R + j.1
      have hr_ge : R ≤ r' := Nat.le_add_right R j.1
      have hr_lt : r' < 2 * R := by have := j.2; omega
      have htower : ymExpect4D G s β (cube4 M) (ψ z) =
          ymExpect4D G s β (cube4 M) (ballCondExpect G s β M r' z (ψ z)) := by
        have hm := ymExpect4D_mul_ballCondExpect_eq G hs β (r := r') z
          (G_ext := fun _ ↦ (1 : ℝ)) continuous_const (hψ_cont z) (fun _ _ _ ↦ rfl)
        simpa only [one_mul] using hm
      rw [hmean_z, htower]
      set C_W := ballCondExpect G s β M r' z (ψ z) W
      set E_r := ballCondExpect G s β M r' z (ψ z)
      have hE_cont := (continuous_ballCondExpect G hs β M r' z (hψ_cont z)).2
      have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
      have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
      set μ := linkHaar4D G (cube4 M)
      have hint_B : Integrable (wilsonBoltzmann4D s β) μ :=
        hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint1 : Integrable (fun W' ↦ wilsonBoltzmann4D s β W' * C_W) μ := hint_B.mul_const C_W
      have hint2 : Integrable (fun W' ↦ wilsonBoltzmann4D s β W' * E_r W') μ :=
        (hB_cont.mul hE_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hrewrite : C_W - ymExpect4D G s β (cube4 M) E_r =
          (∫ W', wilsonBoltzmann4D s β W' * (C_W - E_r W') ∂μ) /
            wilsonPartition4D G s β (cube4 M) := by
        unfold ymExpect4D
        have hsub_pt : (fun W' ↦ wilsonBoltzmann4D s β W' * (C_W - E_r W')) =
            fun W' ↦ wilsonBoltzmann4D s β W' * C_W - wilsonBoltzmann4D s β W' * E_r W' :=
          funext fun _ ↦ by ring
        rw [hsub_pt, integral_sub hint1 hint2, integral_mul_const]
        have hZ_def : (∫ a, wilsonBoltzmann4D s β a ∂μ) =
            wilsonPartition4D G s β (cube4 M) := rfl
        have hE_def : (∫ a, wilsonBoltzmann4D s β a * E_r a ∂linkHaar4D G (cube4 M)) =
            ∫ a, wilsonBoltzmann4D s β a * E_r a ∂μ := rfl
        rw [hZ_def, hE_def]
        field_simp [hZ_pos.ne']
      rw [hrewrite, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      have hint_ind : Integrable
          (fun W' ↦ wilsonBoltzmann4D s β W' * Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) W') μ := by
        have heq_ind : (fun W' ↦ wilsonBoltzmann4D s β W' *
              Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) W') =
            Set.indicator G_goodᶜ (wilsonBoltzmann4D s β) := by
          funext W'; by_cases h : W' ∈ G_good <;> simp [h]
        rw [heq_ind]
        exact hint_B.indicator hG_meas.compl
      have hint_maj : Integrable
          (fun W' ↦ wilsonBoltzmann4D s β W' * ε_good +
            2 * B_raw * (wilsonBoltzmann4D s β W' *
              Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) W')) μ :=
        (hint_B.mul_const ε_good).add (hint_ind.const_mul (2 * B_raw))
      have hf_cont : Continuous (fun W' ↦ wilsonBoltzmann4D s β W' * (C_W - E_r W')) :=
        hB_cont.mul (continuous_const.sub hE_cont)
      calc |∫ W', wilsonBoltzmann4D s β W' * (C_W - E_r W') ∂μ|
          ≤ ∫ W', ‖wilsonBoltzmann4D s β W' * (C_W - E_r W')‖ ∂μ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ W', (wilsonBoltzmann4D s β W' * ε_good +
              2 * B_raw * (wilsonBoltzmann4D s β W' *
                Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ)) W')) ∂μ := by
            refine integral_mono
              (hf_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              hint_maj fun W' ↦ ?_
            dsimp only
            have hw_pos : 0 < wilsonBoltzmann4D s β W' := Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
            by_cases hW' : W' ∈ G_good
            · have hnc : W' ∉ G_goodᶜ := fun hc ↦ hc hW'
              rw [Set.indicator_of_notMem hnc, mul_zero, mul_zero, add_zero]
              exact mul_le_mul_of_nonneg_left (hgood r' hr_ge hr_lt W' hW' W hW) hw_pos.le
            · have hc : W' ∈ G_goodᶜ := hW'
              rw [Set.indicator_of_mem hc, mul_one]
              have hb1 := abs_ballCondExpect_le_raw G hs β M r' z (hψ_cont z) hB_le W
              have hb2 := abs_ballCondExpect_le_raw G hs β M r' z (hψ_cont z) hB_le W'
              have hdiff : |C_W - E_r W'| ≤ 2 * B_raw := by
                calc |C_W - E_r W'| ≤ |C_W| + |E_r W'| := abs_sub _ _
                  _ ≤ B_raw + B_raw := add_le_add hb1 hb2
                  _ = 2 * B_raw := by ring
              have hm := mul_le_mul_of_nonneg_left hdiff hw_pos.le
              nlinarith
        _ = (ε_good + 2 * B_raw * P_bad) * wilsonPartition4D G s β (cube4 M) := by
            rw [integral_add (hint_B.mul_const ε_good) (hint_ind.const_mul (2 * B_raw)),
              integral_mul_const, integral_const_mul]
            have hZ_def : (∫ a, wilsonBoltzmann4D s β a ∂μ) =
                wilsonPartition4D G s β (cube4 M) := rfl
            rw [hZ_def]
            dsimp only [P_bad, ymExpect4D, μ]
            field_simp [hZ_pos.ne']
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_r), one_div, inv_mul_le_iff₀ hR_r]
    calc |∑ j : Fin R, (ballCondExpect G s β M (R + j.1) z (ψ z) W -
            fieldMean s β (cube4 M) ψ)|
        ≤ ∑ j : Fin R, |ballCondExpect G s β M (R + j.1) z (ψ z) W -
            fieldMean s β (cube4 M) ψ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin R, (ε_good + 2 * B_raw * P_bad) :=
          Finset.sum_le_sum fun j _ ↦ hrad_good j
      _ = (R : ℝ) * (ε_good + 2 * B_raw * P_bad) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Scalar Rescue (`#172` Item 2 — `faithful_hann_uv_and_hoffB_of_goodEvent_collar_osc`):**
    Replaces the refuted `Set.univ` hypothesis of `UCDC2` by `G_good`-restricted collar
    oscillation `≤ F_sc.c_R * C_osc * R⁻⁴` + `G_goodᶜ` tail `≤ C_lf * exp(-(kappaBanachUV * R))`
    (matching `UCCL3b` directly!), proving both `Layer2ScalarUVContract` `(2A.1)` `hann_uv` and
    quarter-box `hoffB` on `(G_sc, F_sc)`. -/
theorem faithful_hann_uv_and_hoffB_of_goodEvent_collar_osc
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_osc C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_osc : 0 ≤ C_osc) (hC_lf : 0 ≤ C_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hosc_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ r : ℕ, R ≤ r → r < 2 * R →
        ∀ W₀ ∈ G_good m R, ∀ W₁ ∈ G_good m R,
          |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r 0
              (plaqCubeCellField F_sc.wilsonPlaq 0) W₁ -
            ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r 0
              (plaqCubeCellField F_sc.wilsonPlaq 0) W₀| ≤
            F_sc.c_R * C_osc * ((R : ℝ)⁻¹) ^ 4)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    ∃ C_ann : ℝ, 1 ≤ C_ann ∧
      (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
            (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
              C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
      (let C₀_F := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
       1 ≤ C₀_F ∧
       ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
         ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
           y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
           |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
             (twoLoopSpacing ℓ_conf M₁ m)
             (faithfulRescaledCubeField F_sc
               (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
               (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
             C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have habs_s : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ F_sc.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G_sc F_sc.rep g| ≤ charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep g
  have hB_plaq : ∀ {M : ℕ} [NeZero M] (U : Link4D (cube4 M) → G_sc),
      |plaqCubeCellField F_sc.wilsonPlaq 0 U| ≤ 1 :=
    fun U ↦ abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0 U
  set K_tail : ℝ := C_lf * ((4 : ℝ) / kappaBanachUV) ^ 4
  have hK_nn : 0 ≤ K_tail := by dsimp [K_tail]; positivity
  set C_ann₀ : ℝ := max 1 (C_osc + 2 * K_tail / F_sc.c_R)
  have hC₀_ge1 : 1 ≤ C_ann₀ := le_max_left 1 _
  have he1 : 1 ≤ Real.exp 1 := (by norm_num : (1 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
  have hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
    have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    filter_upwards [hosc_good, hlf] with m hm_osc hm_lf R hR1 hRa
    set M_m := twoLoopTorusSide M₁ K m
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hann_good := (abs_annulusCondCentred_le_of_goodEvent G_sc hs_cont (β_sc m) M_m R 0
      (plaqCubeCellField F_sc.wilsonPlaq)
      (fun z ↦ continuous_plaqCubeCellField hs_cont z)
      (fun x v W ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x v W)
      zero_le_one hB_plaq).2 (G_good m R) (hG_meas m R)
      (by positivity : 0 ≤ F_sc.c_R * C_osc * ((R : ℝ)⁻¹) ^ 4) (hm_osc R hR1 hRa)
    have hpt_le : ∀ U : Link4D (cube4 M_m) → G_sc,
        Set.indicator (G_good m R) (fun W ↦
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U ≤ Real.exp 1 := fun U ↦ by
      by_cases hU : U ∈ G_good m R
      · simp only [Set.indicator_of_mem hU]
        apply Real.exp_le_exp.mpr
        have h1 := hann_good U hU
        have hlf_R := hm_lf R hR1 hRa
        have hpow_exp : (R : ℝ) ^ 4 * Real.exp (-(kappaBanachUV * (R : ℝ))) ≤
            ((4 : ℝ) / kappaBanachUV) ^ 4 := by
          simpa only [neg_mul, Nat.cast_ofNat] using
            pow_mul_exp_neg_le hκ_pos (Nat.cast_nonneg R) 4
        have hR4_ann : (R : ℝ) ^ 4 *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤
            F_sc.c_R * C_osc + 2 * K_tail := by
          have hm1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hR_pos.le 4)
          have hR_can : (R : ℝ) ^ 4 * (F_sc.c_R * C_osc * ((R : ℝ)⁻¹) ^ 4) =
              F_sc.c_R * C_osc := by
            rw [inv_pow]
            field_simp [hR_pos.ne']
          have hm_lf4 : (R : ℝ) ^ 4 *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (Set.indicator (G_good m R)ᶜ fun _ ↦ (1 : ℝ)) ≤ K_tail := by
            calc (R : ℝ) ^ 4 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                    (Set.indicator (G_good m R)ᶜ fun _ ↦ (1 : ℝ))
                ≤ (R : ℝ) ^ 4 * (C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hlf_R (pow_nonneg hR_pos.le 4)
              _ = C_lf * ((R : ℝ) ^ 4 * Real.exp (-(kappaBanachUV * (R : ℝ)))) := by ring
              _ ≤ C_lf * ((4 : ℝ) / kappaBanachUV) ^ 4 :=
                  mul_le_mul_of_nonneg_left hpow_exp hC_lf
          linarith
        have hden_pos : 0 < F_sc.c_R * C_ann₀ := mul_pos hcR (by linarith)
        have hle_den : F_sc.c_R * C_osc + 2 * K_tail ≤ F_sc.c_R * C_ann₀ := by
          have hmax : C_osc + 2 * K_tail / F_sc.c_R ≤ C_ann₀ := le_max_right 1 _
          have hm := mul_le_mul_of_nonneg_left hmax hcR.le
          have hdist : F_sc.c_R * (C_osc + 2 * K_tail / F_sc.c_R) =
              F_sc.c_R * C_osc + 2 * K_tail := by
            field_simp [hcR.ne']
          linarith
        calc ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
                (plaqCubeCellField F_sc.wilsonPlaq) 0 U|
            = (F_sc.c_R * C_ann₀)⁻¹ *
                ((R : ℝ) ^ 4 * |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
                  (plaqCubeCellField F_sc.wilsonPlaq) 0 U|) := by ring
          _ ≤ (F_sc.c_R * C_ann₀)⁻¹ * (F_sc.c_R * C_ann₀) :=
              mul_le_mul_of_nonneg_left (hR4_ann.trans hle_den) (inv_nonneg.mpr hden_pos.le)
          _ = 1 := inv_mul_cancel₀ hden_pos.ne'
      · simp only [Set.indicator_of_notMem hU]
        exact (Real.exp_pos 1).le
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
    have hX_cont := continuous_annulusCondCentred G_sc hs_cont (β_sc m) (M := M_m) (R := R)
      (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0
    have hf_int : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
        Set.indicator (G_good m R) (fun W ↦
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U) (linkHaar4D G_sc (cube4 M_m)) := by
      have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator (G_good m R) (fun W ↦
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
                  (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U) =
          Set.indicator (G_good m R) (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
                (plaqCubeCellField F_sc.wilsonPlaq) 0 U|)) := by
        funext U; by_cases hU : U ∈ G_good m R <;> simp [hU]
      rw [heq]
      exact ((hB_cont.mul (Real.continuous_exp.comp
        (continuous_const.mul hX_cont.abs))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hG_meas m R)
    have hc_int : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp 1)
        (linkHaar4D G_sc (cube4 M_m)) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [div_le_iff₀ hZ_pos]
    calc ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator (G_good m R) (fun W ↦
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
                  (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U
            ∂(linkHaar4D G_sc (cube4 M_m))
        ≤ ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp 1
            ∂(linkHaar4D G_sc (cube4 M_m)) :=
          integral_mono hf_int hc_int fun U ↦
            mul_le_mul_of_nonneg_left (hpt_le U) (Real.exp_pos _).le
      _ = Real.exp 1 * wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) := by
          rw [integral_mul_const, mul_comm]; rfl
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have _ : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hann := hann_uv_of_subexp_mgf_and_largeField_event G_sc hs_cont habs_s hs1_pos
    (twoLoopTorusSide M₁ K) hcR hC₀_ge1 he1 (twoLoopSpacing ℓ_conf M₁) β_sc G_good hG_meas
    hmgf hlf
  have hoff := faithful_hoffB_of_subexp_annulus_and_largeField F_sc hℓ hC₀_ge1 he1
    huv_pos huv_le1 hK_top β_sc G_good hG_meas hmgf hlf
  exact ⟨Real.exp 1 * C_ann₀, hann.1, hann.2, hoff.1, hoff.2.2⟩

/-- **Multi-Channel Sub-Exponential MGF + `G_good` Large-Field Tail → `MCLU2a`
    (`mcGoodEvent_hann_and_shell_of_subexp_mgf`):**
    Discharges `hann_sc` of `MCLU2a` (plus quarter-box `hM_shell_sc` and factored `(E0')` `hShell`)
    across all `FullChannelIdx4D` from `G_good`-restricted Laplace MGF bounds (matching `UCCL1`
    Hanson–Wright `≤ 10 / 3`) and `G_goodᶜ` exponential tail `≤ C_lf α * exp(-(γ_lf * R_m))` for
    any `0 < γ_lf` (routing `κ := γ_lf / 2 > 0` into `MCLU2a`). -/
theorem mcGoodEvent_hann_and_shell_of_subexp_mgf
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf M_mgf : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (c_amp c_mgf B_raw C_lf : FullChannelIdx4D → ℝ)
    (hc_mgf : ∀ α : FullChannelIdx4D, 1 ≤ c_mgf α)
    (hB_nn : ∀ α : FullChannelIdx4D, 0 ≤ B_raw α)
    (hClf_nn : ∀ α : FullChannelIdx4D, 0 ≤ C_lf α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (G_good : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (α : FullChannelIdx4D) (m R : ℕ), MeasurableSet (G_good α m R))
    (hmgf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (Set.indicator (G_good α m R_m) (fun U ↦
            Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ (fullChanDim4D α)) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                (ψ_sc α m) 0 U|))) ≤ M_mgf)
    (hlf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (Set.indicator (G_good α m R_m)ᶜ fun _ ↦ (1 : ℝ)) ≤
          C_lf α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    let c_loc : FullChannelIdx4D → ℝ := fun α ↦ M_mgf * c_mgf α
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
        δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ) ∧
    (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤
            (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
              ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  intro c_loc A_chan C_chan M_shell_sc
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  set κ : ℝ := γ_lf / 2
  have hκ_pos : 0 < κ := half_pos hγ_lf
  have hc_loc_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ c_loc α :=
    fun α ↦ one_le_mul_of_one_le_of_one_le hM_mgf (hc_mgf α)
  have hc_loc_pos : ∀ α : FullChannelIdx4D, 0 < c_loc α :=
    fun α ↦ lt_of_lt_of_le zero_lt_one (hc_loc_ge1 α)
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hev_Rm_ge1 : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, 1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
    intro δ hδ
    have hpos : 0 < δ / 16 := by linarith
    have h1 : Tendsto (fun m : ℕ ↦ (δ / 16) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop hpos
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ha_props.2.2.2 (Eventually.of_forall fun m ↦ ha_props.1 m)))
    have h2 : Tendsto (fun m : ℕ ↦ δ / (16 * twoLoopSpacing ℓ_conf M₁ m)) atTop atTop :=
      h1.congr fun m ↦ by rw [← div_eq_mul_inv, div_div]
    filter_upwards [h2.eventually (eventually_ge_atTop ((1 : ℕ) : ℝ))] with m hm
    exact Nat.le_floor hm
  have hann_sc : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ, ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (c_loc (αs i) * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D (αs i)))⁻¹ ^ n *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R_m (ψ_sc (αs i) m) 0 U| ^ n) ≤
          (Nat.factorial n : ℝ) + C_span * Real.exp (-(κ * (R_m : ℝ))) := by
    intro n hn1 αs δ hδ
    let C_span_i : Fin n → ℝ := fun i ↦
      (2 * B_raw (αs i)) ^ n * C_lf (αs i) *
        (((n * fullChanDim4D (αs i) : ℕ) : ℝ) / κ) ^ (n * fullChanDim4D (αs i))
    have hC_i_nn : ∀ i : Fin n, 0 ≤ C_span_i i := fun i ↦
      mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (hB_nn (αs i))) n)
        (hClf_nn (αs i))) (pow_nonneg (by positivity) _)
    refine ⟨∑ j : Fin n, C_span_i j, ?_⟩
    have hev_all : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
        (let M_m := twoLoopTorusSide M₁ K m
         let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
         ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
           (Set.indicator (G_good (αs i) m R_m) (fun U ↦
             Real.exp (((c_mgf (αs i))⁻¹ * (R_m : ℝ) ^ (fullChanDim4D (αs i))) *
               |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                 (ψ_sc (αs i) m) 0 U|))) ≤ M_mgf ∧
         ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
           (Set.indicator (G_good (αs i) m R_m)ᶜ fun _ ↦ (1 : ℝ)) ≤
           C_lf (αs i) * Real.exp (-(γ_lf * (R_m : ℝ)))) :=
      Filter.eventually_all.mpr fun i ↦ (hmgf (αs i) hδ).and (hlf (αs i) hδ)
    filter_upwards [hev_Rm_ge1 hδ, hev_all] with m hRm1 hm_all i
    dsimp only
    set M_m := twoLoopTorusSide M₁ K m
    set R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    obtain ⟨hm_mgf, hm_lf⟩ := hm_all i
    set α := αs i
    set d := fullChanDim4D α
    set E := G_good α m R_m
    have hE : MeasurableSet E := hG_meas α m R_m
    have hRm_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr hRm1
    set X := annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0
    have hX_cont : Continuous X :=
      continuous_annulusCondCentred G_sc hs_cont (β_sc m) (hψ_cont α m) 0
    have hX_glob : ∀ U, |X U| ≤ 2 * B_raw α :=
      (abs_annulusCondCentred_le_of_goodEvent G_sc hs_cont (β_sc m) M_m R_m 0
        (ψ_sc α m) (hψ_cont α m) (hψ_shift α m) (hB_nn α) (hψ_bdd α m)).1
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
    set μ := linkHaar4D G_sc (cube4 M_m)
    set f_mom := fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * |X U| ^ n
    have hf_mom_int : Integrable f_mom μ :=
      (hB_cont.mul (hX_cont.abs.pow n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun U ↦ |X U| ^ n) =
        (∫ U, Set.indicator E f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) +
        (∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) := by
      unfold ymExpect4D
      rw [← add_div]
      congr 1
      change (∫ U, f_mom U ∂μ) = (∫ U, Set.indicator E f_mom U ∂μ) +
        (∫ U, Set.indicator Eᶜ f_mom U ∂μ)
      have hsum_pt : f_mom = fun U ↦ Set.indicator E f_mom U + Set.indicator Eᶜ f_mom U :=
        funext fun U ↦ (congrFun (Set.indicator_self_add_compl E f_mom) U).symm
      conv_lhs => rw [hsum_pt]
      exact integral_add (hf_mom_int.indicator hE) (hf_mom_int.indicator hE.compl)
    set scale_inv := (c_loc α * ((R_m : ℝ)⁻¹) ^ d)⁻¹
    change scale_inv ^ n *
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun U ↦ |X U| ^ n) ≤
      (Nat.factorial n : ℝ) + (∑ j : Fin n, C_span_i j) * Real.exp (-(κ * (R_m : ℝ)))
    rw [hsplit, mul_add]
    have hscale_pos : 0 < scale_inv := inv_pos.mpr (mul_pos (hc_loc_pos α) (by positivity))
    -- Good-event part `≤ n!`
    have hgood_part : scale_inv ^ n *
        ((∫ U, Set.indicator E f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) ≤
        (Nat.factorial n : ℝ) := by
      set lam : ℝ := (c_mgf α)⁻¹ * (R_m : ℝ) ^ d
      have hcmgf_pos : 0 < c_mgf α := lt_of_lt_of_le zero_lt_one (hc_mgf α)
      have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr hcmgf_pos) (pow_pos hRm_pos d)
      have hscale_eq : scale_inv = M_mgf⁻¹ * lam := by
        dsimp only [scale_inv, c_loc, lam]
        have hM_ne : M_mgf ≠ 0 := (lt_of_lt_of_le zero_lt_one hM_mgf).ne'
        have hc_ne : c_mgf α ≠ 0 := hcmgf_pos.ne'
        have hR_ne : (R_m : ℝ) ^ d ≠ 0 := (pow_pos hRm_pos d).ne'
        rw [inv_pow]
        field_simp [hM_ne, hc_ne, hR_ne]
      set f_exp := fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp (lam * |X U|)
      have hf_exp_int : Integrable f_exp μ :=
        (hB_cont.mul (Real.continuous_exp.comp
          (continuous_const.mul hX_cont.abs))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hpt_good : ∀ U, lam ^ n * Set.indicator E f_mom U ≤
          (Nat.factorial n : ℝ) * Set.indicator E f_exp U := fun U ↦ by
        by_cases hU : U ∈ E
        · simp only [Set.indicator_of_mem hU, f_mom, f_exp]
          have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
          have hexp_ge := Real.pow_div_factorial_le_exp (lam * |X U|) (by positivity) n
          have hpow_le : (lam * |X U|) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp (lam * |X U|) :=
            ((div_le_iff₀ hfac_pos).mp hexp_ge).trans_eq (mul_comm _ _)
          have hlhs : lam ^ n * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * |X U| ^ n) =
              wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * (lam * |X U|) ^ n := by
            rw [mul_pow]; ring
          rw [hlhs]
          calc wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * (lam * |X U|) ^ n
              ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  ((Nat.factorial n : ℝ) * Real.exp (lam * |X U|)) :=
                mul_le_mul_of_nonneg_left hpow_le hw_pos.le
            _ = (Nat.factorial n : ℝ) *
                  (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp (lam * |X U|)) := by
                ring
        · simp [hU]
      have hint_mono := integral_mono ((hf_mom_int.indicator hE).const_mul (lam ^ n))
        ((hf_exp_int.indicator hE).const_mul (Nat.factorial n : ℝ)) hpt_good
      rw [integral_const_mul, integral_const_mul] at hint_mono
      have hind_eq : (∫ U, Set.indicator E f_exp U ∂μ) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator E fun W ↦ Real.exp (lam * |X W|)) := by
        unfold ymExpect4D
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
        by_cases hU : U ∈ E <;> simp [f_exp, hU]
      have hdiv_le := div_le_div_of_nonneg_right hint_mono hZ_pos.le
      have hlam_bound : lam ^ n *
          ((∫ U, Set.indicator E f_mom U ∂μ) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) ≤
          (Nat.factorial n : ℝ) * M_mgf := by
        have h1 : (lam ^ n * ∫ U, Set.indicator E f_mom U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
            lam ^ n * ((∫ U, Set.indicator E f_mom U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) :=
          mul_div_assoc _ _ _
        have h2 : ((Nat.factorial n : ℝ) * ∫ U, Set.indicator E f_exp U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
            (Nat.factorial n : ℝ) *
              ((∫ U, Set.indicator E f_exp U ∂μ) /
                wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) :=
          mul_div_assoc _ _ _
        rw [h1, h2, hind_eq] at hdiv_le
        exact hdiv_le.trans (mul_le_mul_of_nonneg_left hm_mgf hfac_pos.le)
      have hM_pow : M_mgf ≤ M_mgf ^ n := by
        simpa only [pow_one] using pow_le_pow_right₀ hM_mgf hn1
      have hM_inv_mul : M_mgf⁻¹ ^ n * M_mgf ≤ 1 := by
        rw [inv_pow]
        have hpos_Mn : 0 < M_mgf ^ n := pow_pos (lt_of_lt_of_le zero_lt_one hM_mgf) n
        exact (inv_mul_le_iff₀ hpos_Mn).mpr (by linarith [hM_pow])
      rw [hscale_eq, mul_pow, mul_assoc]
      calc M_mgf⁻¹ ^ n *
            (lam ^ n * ((∫ U, Set.indicator E f_mom U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)))
          ≤ M_mgf⁻¹ ^ n * ((Nat.factorial n : ℝ) * M_mgf) :=
            mul_le_mul_of_nonneg_left hlam_bound (by positivity)
        _ = (Nat.factorial n : ℝ) * (M_mgf⁻¹ ^ n * M_mgf) := by ring
        _ ≤ (Nat.factorial n : ℝ) * 1 := mul_le_mul_of_nonneg_left hM_inv_mul hfac_pos.le
        _ = (Nat.factorial n : ℝ) := mul_one _
    -- Bad-event part `≤ C_span * exp(-(κ * R_m))`
    have hbad_part : scale_inv ^ n *
        ((∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)) ≤
        (∑ j : Fin n, C_span_i j) * Real.exp (-(κ * (R_m : ℝ))) := by
      have hf_ind_int : Integrable
          (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) μ := by
        have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) =
            Set.indicator Eᶜ (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)) := by
          funext U; by_cases hU : U ∈ E <;> simp [hU]
        rw [heq]; exact (hB_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hE.compl
      have hpt_bad : ∀ U, Set.indicator Eᶜ f_mom U ≤
          (2 * B_raw α) ^ n *
            (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) := fun U ↦ by
        by_cases hU : U ∈ E
        · simp [hU]
        · simp only [Set.mem_compl_iff, hU, not_false_eq_true, Set.indicator_of_mem, f_mom,
            mul_one]
          have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
          have hp := pow_le_pow_left₀ (abs_nonneg _) (hX_glob U) n
          calc wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * |X U| ^ n
              ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * (2 * B_raw α) ^ n :=
                mul_le_mul_of_nonneg_left hp hw_pos.le
            _ = (2 * B_raw α) ^ n * wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := by ring
      have hint_bad := integral_mono (hf_mom_int.indicator hE.compl)
        (hf_ind_int.const_mul ((2 * B_raw α) ^ n)) hpt_bad
      rw [integral_const_mul] at hint_bad
      have hdiv_bad := div_le_div_of_nonneg_right hint_bad hZ_pos.le
      have hbad_ym : (∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) ≤
          (2 * B_raw α) ^ n * C_lf α * Real.exp (-(γ_lf * (R_m : ℝ))) := by
        have hrew : ((2 * B_raw α) ^ n * ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U ∂μ) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
            (2 * B_raw α) ^ n * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (Set.indicator Eᶜ fun _ ↦ (1 : ℝ)) := mul_div_assoc _ _ _
        rw [hrew] at hdiv_bad
        exact hdiv_bad.trans ((mul_le_mul_of_nonneg_left hm_lf
          (pow_nonneg (mul_nonneg zero_le_two (hB_nn α)) n)).trans_eq (by ring))
      have hscale_le : scale_inv ^ n ≤ (R_m : ℝ) ^ (n * d) := by
        have h1 : scale_inv ≤ (R_m : ℝ) ^ d := by
          dsimp only [scale_inv]
          rw [inv_pow, mul_inv_rev, inv_inv]
          have hcinv_le1 : (c_loc α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hc_loc_ge1 α)
          calc (R_m : ℝ) ^ d * (c_loc α)⁻¹
              ≤ (R_m : ℝ) ^ d * 1 := mul_le_mul_of_nonneg_left hcinv_le1 (by positivity)
            _ = (R_m : ℝ) ^ d := mul_one _
        calc scale_inv ^ n ≤ ((R_m : ℝ) ^ d) ^ n := pow_le_pow_left₀ hscale_pos.le h1 n
          _ = (R_m : ℝ) ^ (n * d) := by rw [← pow_mul, mul_comm]
      have hexp_split : Real.exp (-(γ_lf * (R_m : ℝ))) =
          Real.exp (-κ * (R_m : ℝ)) * Real.exp (-(κ * (R_m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp [κ]; ring
      have hpow_exp : (R_m : ℝ) ^ (n * d) * Real.exp (-κ * (R_m : ℝ)) ≤
          (((n * d : ℕ) : ℝ) / κ) ^ (n * d) :=
        pow_mul_exp_neg_le hκ_pos (Nat.cast_nonneg R_m) (n * d)
      have hci_le_sum : C_span_i i ≤ ∑ j : Fin n, C_span_i j :=
        Finset.single_le_sum (fun j _ ↦ hC_i_nn j) (Finset.mem_univ i)
      calc scale_inv ^ n *
            ((∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m))
          ≤ (R_m : ℝ) ^ (n * d) *
              ((2 * B_raw α) ^ n * C_lf α * Real.exp (-(γ_lf * (R_m : ℝ)))) :=
            mul_le_mul hscale_le hbad_ym
              (div_nonneg (integral_nonneg fun U ↦ Set.indicator_nonneg
                (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) n)) U)
                hZ_pos.le)
              (by positivity)
        _ = (2 * B_raw α) ^ n * C_lf α *
              ((R_m : ℝ) ^ (n * d) * Real.exp (-κ * (R_m : ℝ))) *
              Real.exp (-(κ * (R_m : ℝ))) := by rw [hexp_split]; ring
        _ ≤ (2 * B_raw α) ^ n * C_lf α *
              ((((n * d : ℕ) : ℝ) / κ) ^ (n * d)) * Real.exp (-(κ * (R_m : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_exp
                (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (hB_nn α)) n) (hClf_nn α)))
              (Real.exp_pos _).le
        _ = C_span_i i * Real.exp (-(κ * (R_m : ℝ))) := rfl
        _ ≤ (∑ j : Fin n, C_span_i j) * Real.exp (-(κ * (R_m : ℝ))) :=
            mul_le_mul_of_nonneg_right hci_le_sum (Real.exp_pos _).le
    exact add_le_add hgood_part hbad_part
  have hmclu := cover_multichannel_annulus_linear_factorial_and_e0prime F_sc hℓ K hK_top
    β_sc r_max hr_zero hκ_pos c_amp c_loc hc_loc_pos ψ_sc hψ_cont hψ_shift hψ_loc hann_sc
  exact ⟨hmclu.2.1, hmclu.2.2.1, hmclu.2.2.2⟩

/-- **Multi-Channel Rescue (`#172` Item 2 — `mcGoodEvent_hann_and_shell_of_collar_osc`):**
    Replaces the refuted `Set.univ` hypothesis of `MCUV1b` by `G_good`-restricted collar
    oscillation `≤ c_osc α * R_m^(-fullChanDim4D α)` (discharged on `W₀, W₁ ∈ G_good` via `MCUV1a`
    with `c_osc α = 768 * C_dip α`) + `G_goodᶜ` tail `≤ C_lf α * exp(-(γ_lf * R_m))` (`0 < γ_lf`,
    matching `UCCL3b` at `γ_lf = kappaBanachUV`), proving `MCLU2a` `hM_shell_sc` and factored
    `(E0')` `hShell` with zero `Set.univ` hypothesis. -/
theorem mcGoodEvent_hann_and_shell_of_collar_osc
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (c_amp c_osc B_raw C_lf : FullChannelIdx4D → ℝ)
    (hc_osc : ∀ α : FullChannelIdx4D, 0 ≤ c_osc α)
    (hB_nn : ∀ α : FullChannelIdx4D, 0 ≤ B_raw α)
    (hClf_nn : ∀ α : FullChannelIdx4D, 0 ≤ C_lf α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (G_good : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (α : FullChannelIdx4D) (m R : ℕ), MeasurableSet (G_good α m R))
    (hosc_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ r : ℕ, R_m ≤ r → r < 2 * R_m →
          ∀ W₀ ∈ G_good α m R_m, ∀ W₁ ∈ G_good α m R_m,
            |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0 (ψ_sc α m 0) W₁ -
              ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0 (ψ_sc α m 0) W₀| ≤
              c_osc α * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D α))
    (hlf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (Set.indicator (G_good α m R_m)ᶜ fun _ ↦ (1 : ℝ)) ≤
          C_lf α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    ∃ (c_loc : FullChannelIdx4D → ℝ),
      let A_chan : FullChannelIdx4D → ℝ := fun α ↦
        max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
      let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
      let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
        (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
          δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1
      (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
            M_shell_sc n αs δ) ∧
      (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F = F.1 0) →
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F‖ ≤
              max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
        ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F‖ ≤
              (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
                (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
                ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  let c_mgf : FullChannelIdx4D → ℝ := fun α ↦
    max 1 (c_osc α + 2 * B_raw α * C_lf α *
      (((fullChanDim4D α : ℕ) : ℝ) / γ_lf) ^ (fullChanDim4D α))
  have hc_mgf : ∀ α : FullChannelIdx4D, 1 ≤ c_mgf α := fun _ ↦ le_max_left 1 _
  have he1 : 1 ≤ Real.exp 1 := (by norm_num : (1 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hev_Rm_ge1 : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, 1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
    intro δ hδ
    have hpos : 0 < δ / 16 := by linarith
    have h1 : Tendsto (fun m : ℕ ↦ (δ / 16) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop hpos
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ha_props.2.2.2 (Eventually.of_forall fun m ↦ ha_props.1 m)))
    have h2 : Tendsto (fun m : ℕ ↦ δ / (16 * twoLoopSpacing ℓ_conf M₁ m)) atTop atTop :=
      h1.congr fun m ↦ by rw [← div_eq_mul_inv, div_div]
    filter_upwards [h2.eventually (eventually_ge_atTop ((1 : ℕ) : ℝ))] with m hm
    exact Nat.le_floor hm
  have hmgf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (Set.indicator (G_good α m R_m) (fun U ↦
            Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ (fullChanDim4D α)) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                (ψ_sc α m) 0 U|))) ≤ Real.exp 1 := by
    intro α δ hδ
    filter_upwards [hev_Rm_ge1 hδ, hosc_good α hδ, hlf α hδ] with m hRm1 hm_osc hm_lf
    set M_m := twoLoopTorusSide M₁ K m
    set R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have hRm_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr hRm1
    set d := fullChanDim4D α
    have hann_good := (abs_annulusCondCentred_le_of_goodEvent G_sc hs_cont (β_sc m) M_m R_m 0
      (ψ_sc α m) (hψ_cont α m) (hψ_shift α m) (hB_nn α) (hψ_bdd α m)).2
      (G_good α m R_m) (hG_meas α m R_m)
      (mul_nonneg (hc_osc α) (by positivity)) hm_osc
    have hpt_le : ∀ U : Link4D (cube4 M_m) → G_sc,
        Set.indicator (G_good α m R_m) (fun W ↦
          Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ d) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
              (ψ_sc α m) 0 W|)) U ≤ Real.exp 1 := fun U ↦ by
      by_cases hU : U ∈ G_good α m R_m
      · simp only [Set.indicator_of_mem hU]
        apply Real.exp_le_exp.mpr
        have h1 := hann_good U hU
        have hpow_exp : (R_m : ℝ) ^ d * Real.exp (-(γ_lf * (R_m : ℝ))) ≤
            (((d : ℕ) : ℝ) / γ_lf) ^ d := by
          simpa only [neg_mul] using pow_mul_exp_neg_le hγ_lf (Nat.cast_nonneg R_m) d
        have hRd_ann : (R_m : ℝ) ^ d *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
            c_mgf α := by
          have hm1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hRm_pos.le d)
          have hR_can : (R_m : ℝ) ^ d * (c_osc α * ((R_m : ℝ)⁻¹) ^ d) = c_osc α := by
            rw [inv_pow]
            field_simp [(pow_pos hRm_pos d).ne']
          have hm_lfd : (R_m : ℝ) ^ d *
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (Set.indicator (G_good α m R_m)ᶜ fun _ ↦ (1 : ℝ)) ≤
              C_lf α * (((d : ℕ) : ℝ) / γ_lf) ^ d := by
            calc (R_m : ℝ) ^ d * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                    (Set.indicator (G_good α m R_m)ᶜ fun _ ↦ (1 : ℝ))
                ≤ (R_m : ℝ) ^ d * (C_lf α * Real.exp (-(γ_lf * (R_m : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hm_lf (pow_nonneg hRm_pos.le d)
              _ = C_lf α * ((R_m : ℝ) ^ d * Real.exp (-(γ_lf * (R_m : ℝ)))) := by ring
              _ ≤ C_lf α * (((d : ℕ) : ℝ) / γ_lf) ^ d :=
                  mul_le_mul_of_nonneg_left hpow_exp (hClf_nn α)
          have hm2 := mul_le_mul_of_nonneg_left hm_lfd (mul_nonneg zero_le_two (hB_nn α))
          have hmax : c_osc α + 2 * B_raw α * C_lf α * (((d : ℕ) : ℝ) / γ_lf) ^ d ≤ c_mgf α :=
            le_max_right 1 _
          linarith
        have hcm_pos : 0 < c_mgf α := lt_of_lt_of_le zero_lt_one (hc_mgf α)
        calc ((c_mgf α)⁻¹ * (R_m : ℝ) ^ d) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|
            = (c_mgf α)⁻¹ *
                ((R_m : ℝ) ^ d *
                  |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) := by
              ring
          _ ≤ (c_mgf α)⁻¹ * c_mgf α :=
              mul_le_mul_of_nonneg_left hRd_ann (inv_nonneg.mpr hcm_pos.le)
          _ = 1 := inv_mul_cancel₀ hcm_pos.ne'
      · simp only [Set.indicator_of_notMem hU]
        exact (Real.exp_pos 1).le
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
    have hX_cont := continuous_annulusCondCentred G_sc hs_cont (β_sc m)
      (M := M_m) (R := R_m) (hψ_cont α m) 0
    have hf_int : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
        Set.indicator (G_good α m R_m) (fun W ↦
          Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ d) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
              (ψ_sc α m) 0 W|)) U) (linkHaar4D G_sc (cube4 M_m)) := by
      have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator (G_good α m R_m) (fun W ↦
              Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ d) *
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc α m) 0 W|)) U) =
          Set.indicator (G_good α m R_m) (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ d) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                (ψ_sc α m) 0 U|)) := by
        funext U; by_cases hU : U ∈ G_good α m R_m <;> simp [hU]
      rw [heq]
      exact ((hB_cont.mul (Real.continuous_exp.comp
        (continuous_const.mul hX_cont.abs))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hG_meas α m R_m)
    have hc_int : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp 1)
        (linkHaar4D G_sc (cube4 M_m)) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [div_le_iff₀ hZ_pos]
    calc ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator (G_good α m R_m) (fun W ↦
              Real.exp (((c_mgf α)⁻¹ * (R_m : ℝ) ^ d) *
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc α m) 0 W|)) U
            ∂(linkHaar4D G_sc (cube4 M_m))
        ≤ ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp 1
            ∂(linkHaar4D G_sc (cube4 M_m)) :=
          integral_mono hf_int hc_int fun U ↦
            mul_le_mul_of_nonneg_left (hpt_le U) (Real.exp_pos _).le
      _ = Real.exp 1 * wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) := by
          rw [integral_mul_const, mul_comm]; rfl
  exact ⟨fun α ↦ Real.exp 1 * c_mgf α,
    mcGoodEvent_hann_and_shell_of_subexp_mgf F_sc hℓ hγ_lf he1 K hK_top β_sc r_max hr_zero
      c_amp c_mgf B_raw C_lf hc_mgf hB_nn hClf_nn ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc
      G_good hG_meas hmgf hlf⟩

end CLLC2

noncomputable section CLLC3a

open MeasureTheory Finset
open Aperanton Aperanton.CutSlabHeatBathCrossover4D

/-- Single-link heat-bath fluctuation `(I - E_s) f`. -/
def cllcFluctAt {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (W : (S → G) → ℝ) (s : S) (f : (S → G) → ℝ) (ω : S → G) : ℝ :=
  f ω - Measure.condExp μ W s f ω

private lemma obs_const_tb {S G : Type*} [MeasurableSpace G] (c : ℝ) :
    Measure.Obs (fun _ : S → G ↦ c) |c| :=
  ⟨measurable_const, fun _ ↦ le_rfl⟩

private lemma obs_fluctAt {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (cllcFluctAt μ W s f) (Kf + Kf) := by
  let _ : Fintype S := Fintype.ofFinite S
  exact obs_sub hf (Measure.condExp_obs (μ := μ) hW s hf)

private lemma obs_indicator_tb {S G : Type*} [Finite S] [MeasurableSpace G] [Nonempty G]
    {R : Set (S → G)} (hR : MeasurableSet R)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (Set.indicator R f) Kf := by
  have hK_nn : 0 ≤ Kf := (abs_nonneg _).trans (hf.bd (Classical.arbitrary (S → G)))
  refine ⟨hf.meas.indicator hR, fun ω ↦ ?_⟩
  by_cases hω : ω ∈ R
  · rw [Set.indicator_of_mem hω]; exact hf.bd ω
  · rw [Set.indicator_of_notMem hω, abs_zero]; exact hK_nn

private lemma obs_div_pos_tb {S G : Type*} [Finite S] [MeasurableSpace G] [Nonempty G]
    {f V : (S → G) → ℝ} {Kf KV v_lo : ℝ}
    (hf : Measure.Obs f Kf) (hV : Measure.Obs V KV)
    (hv_lo : 0 < v_lo) (hV_ge : ∀ ω, v_lo ≤ V ω) :
    Measure.Obs (fun ω ↦ f ω / V ω) (Kf / v_lo) := by
  have hK_nn : 0 ≤ Kf := (abs_nonneg _).trans (hf.bd (Classical.arbitrary (S → G)))
  refine ⟨hf.meas.div hV.meas, fun ω ↦ ?_⟩
  have hV_pos : 0 < V ω := lt_of_lt_of_le hv_lo (hV_ge ω)
  rw [abs_div, abs_of_pos hV_pos]
  exact div_le_div₀ hK_nn (hf.bd ω) hv_lo (hV_ge ω)

private lemma gibbs_mono_tb {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (hle : ∀ ω, f ω ≤ g ω) :
    Measure.gibbs μ W f ≤ Measure.gibbs μ W g := by
  let _ : DecidableEq S := Classical.decEq S
  have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hg hf) (fun ω ↦ sub_nonneg.mpr (hle ω))
  rw [Measure.gibbs_sub (μ := μ) hW hg hf] at hnn
  linarith

private lemma condExp_eq_self_of_inv {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ}
    (hinv : ∀ ω x, f (Function.update ω s x) = f ω) (ω : S → G) :
    Measure.condExp μ W s f ω = f ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  have hpt : (fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x)) =
      fun x ↦ Measure.cond μ W s ω x * f ω := funext fun x ↦ by rw [hinv ω x]
  rw [hpt, MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

private lemma condExp_update_inv {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (W : (S → G) → ℝ) (s : S) (f : (S → G) → ℝ)
    (ω : S → G) (x : G) :
    Measure.condExp μ W s f (Function.update ω s x) = Measure.condExp μ W s f ω := by
  unfold Measure.condExp
  refine congrArg (fun fn : G → ℝ ↦ ∫ y, fn y ∂μ) (funext fun y ↦ ?_)
  have hc : Measure.cond μ W s (Function.update ω s x) = Measure.cond μ W s ω := by
    funext g'; simp only [Measure.cond, Measure.zsite, Function.update_idem]
  rw [hc]; simp only [Function.update_idem]

/-! ## Section 1: `Lemma E` & Rare-Set Corollary (`§56.9 (4)`) -/

/-- Single-link conditional Cauchy–Schwarz `(E_s g)² ≤ (E_s V) * E_s(g² / V)` and `Lemma E`
    term `E_W[((V - E_s V) / V) * g²] ≤ E_W[(g - E_s g)²]`. -/
theorem cllc_gibbs_single_escape_drift_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (s : S)
    {V : (S → G) → ℝ} {KV v_lo : ℝ}
    (hV : Measure.Obs V KV) (hv_lo : 0 < v_lo) (hV_ge : ∀ ω, v_lo ≤ V ω)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s V ω / V ω) * (g ω) ^ 2) ≤
      Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2) := by
  have hg2 : Measure.Obs (fun ω ↦ (g ω) ^ 2) (Kg * Kg) := obs_sq hg
  have hquot : Measure.Obs (fun ω ↦ (g ω) ^ 2 / V ω) ((Kg * Kg) / v_lo) :=
    obs_div_pos_tb hg2 hV hv_lo hV_ge
  have hEV_obs := Measure.condExp_obs (μ := μ) hW s hV
  have hEg_obs := Measure.condExp_obs (μ := μ) hW s hg
  have hEq_obs := Measure.condExp_obs (μ := μ) hW s hquot
  have hcs_pt : ∀ ω : S → G,
      (Measure.condExp μ W s g ω) ^ 2 ≤
        Measure.condExp μ W s V ω *
          Measure.condExp μ W s (fun ω' ↦ (g ω') ^ 2 / V ω') ω := by
    intro ω
    have hEV_ge : v_lo ≤ Measure.condExp μ W s V ω := by
      unfold Measure.condExp
      have hint_V : Integrable (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) μ :=
        (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
          (hV.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hV.bd _)
      have hint_lo : Integrable (fun x ↦ Measure.cond μ W s ω x * v_lo) μ :=
        (Measure.cond_integrable (μ := μ) hW s ω).mul_const v_lo
      have hlo_eq : ∫ x, Measure.cond μ W s ω x * v_lo ∂μ = v_lo := by
        rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
      rw [← hlo_eq]
      exact MeasureTheory.integral_mono hint_lo hint_V fun x ↦
        mul_le_mul_of_nonneg_left (hV_ge _) (Measure.cond_nonneg (μ := μ) hW s ω x)
    have hEV_pos : 0 < Measure.condExp μ W s V ω := lt_of_lt_of_le hv_lo hEV_ge
    set t : ℝ := Measure.condExp μ W s g ω / Measure.condExp μ W s V ω
    have hint_V : Integrable
        (fun x ↦ Measure.cond μ W s ω x * (t ^ 2 * V (Function.update ω s x))) μ := by
      have h := (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hV.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hV.bd _)
      exact (h.const_mul (t ^ 2)).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; ring)
    have hint_g : Integrable
        (fun x ↦ Measure.cond μ W s ω x * ((-2 * t) * g (Function.update ω s x))) μ := by
      have h := (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
      exact (h.const_mul (-2 * t)).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; ring)
    have hint_q : Integrable
        (fun x ↦ Measure.cond μ W s ω x * ((g (Function.update ω s x)) ^ 2 /
          V (Function.update ω s x))) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hquot.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hquot.bd _)
    let f1 : G → ℝ := fun x ↦ Measure.cond μ W s ω x * (t ^ 2 * V (Function.update ω s x))
    let f2 : G → ℝ := fun x ↦ Measure.cond μ W s ω x * ((-2 * t) * g (Function.update ω s x))
    let f3 : G → ℝ := fun x ↦ Measure.cond μ W s ω x *
      ((g (Function.update ω s x)) ^ 2 / V (Function.update ω s x))
    have hint_12 : Integrable (fun x ↦ f1 x + f2 x) μ := hint_V.add hint_g
    have hnn : 0 ≤ ∫ x, (f1 x + f2 x) + f3 x ∂μ := by
      refine MeasureTheory.integral_nonneg fun x ↦ ?_
      dsimp only [f1, f2, f3]
      set c_w := Measure.cond μ W s ω x
      set a := V (Function.update ω s x)
      set b := g (Function.update ω s x)
      have hc_nn : 0 ≤ c_w := Measure.cond_nonneg (μ := μ) hW s ω x
      have ha_pos : 0 < a := lt_of_lt_of_le hv_lo (hV_ge _)
      have hsq : (c_w * (t ^ 2 * a) + c_w * ((-2 * t) * b)) + c_w * (b ^ 2 / a) =
          c_w * ((t * a - b) ^ 2 / a) := by
        field_simp [ha_pos.ne']; ring
      rw [hsq]
      exact mul_nonneg hc_nn (div_nonneg (sq_nonneg _) ha_pos.le)
    rw [MeasureTheory.integral_add hint_12 hint_q,
      MeasureTheory.integral_add hint_V hint_g] at hnn
    have hIV : (∫ x, Measure.cond μ W s ω x * (t ^ 2 * V (Function.update ω s x)) ∂μ) =
        t ^ 2 * Measure.condExp μ W s V ω := by
      unfold Measure.condExp
      have hp : (fun x ↦ Measure.cond μ W s ω x * (t ^ 2 * V (Function.update ω s x))) =
          fun x ↦ t ^ 2 * (Measure.cond μ W s ω x * V (Function.update ω s x)) :=
        funext fun _ ↦ by ring
      rw [hp, MeasureTheory.integral_const_mul]
    have hIg : (∫ x, Measure.cond μ W s ω x * ((-2 * t) * g (Function.update ω s x)) ∂μ) =
        (-2 * t) * Measure.condExp μ W s g ω := by
      unfold Measure.condExp
      have hp : (fun x ↦ Measure.cond μ W s ω x * ((-2 * t) * g (Function.update ω s x))) =
          fun x ↦ (-2 * t) * (Measure.cond μ W s ω x * g (Function.update ω s x)) :=
        funext fun _ ↦ by ring
      rw [hp, MeasureTheory.integral_const_mul]
    have hIq : (∫ x, Measure.cond μ W s ω x * ((g (Function.update ω s x)) ^ 2 /
          V (Function.update ω s x)) ∂μ) =
        Measure.condExp μ W s (fun ω' ↦ (g ω') ^ 2 / V ω') ω := rfl
    rw [hIV, hIg, hIq] at hnn
    have hquad : t ^ 2 * Measure.condExp μ W s V ω + (-2 * t) * Measure.condExp μ W s g ω =
        -((Measure.condExp μ W s g ω) ^ 2 / Measure.condExp μ W s V ω) := by
      dsimp [t]; field_simp [hEV_pos.ne']; ring
    rw [hquad] at hnn
    have hdiv_le : (Measure.condExp μ W s g ω) ^ 2 / Measure.condExp μ W s V ω ≤
        Measure.condExp μ W s (fun ω' ↦ (g ω') ^ 2 / V ω') ω := by linarith
    exact ((div_le_iff₀ hEV_pos).mp hdiv_le).trans_eq (mul_comm _ _)
  have hcs_gibbs : Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s g ω) ^ 2) ≤
      Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s V ω * ((g ω) ^ 2 / V ω)) := by
    have hmono := gibbs_mono_tb μ hW
      (obs_sq hEg_obs) (obs_mul hEV_obs hEq_obs) hcs_pt
    exact hmono.trans_eq (gibbs_condExp_mul_eq μ hW s hV hquot).1.symm
  have hproj_id : Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ (g ω) ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s g ω) ^ 2) := by
    have hexp : (fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2) =
        fun ω ↦ ((g ω) ^ 2 + (-2) * (Measure.condExp μ W s g ω * g ω)) +
          (Measure.condExp μ W s g ω) ^ 2 := funext fun ω ↦ by unfold cllcFluctAt; ring
    rw [hexp,
      gibbs_add hW (obs_add hg2 (obs_smul (-2) (obs_mul hEg_obs hg))) (obs_sq hEg_obs),
      gibbs_add hW hg2 (obs_smul (-2) (obs_mul hEg_obs hg)),
      gibbs_smul (-2) W _, (gibbs_condExp_mul_eq μ hW s hg hg).1]
    simp_rw [← sq]
    ring
  have hlhs_eq : Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s V ω / V ω) * (g ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ (g ω) ^ 2) -
        Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s V ω * ((g ω) ^ 2 / V ω)) := by
    have hpt : (fun ω ↦ (cllcFluctAt μ W s V ω / V ω) * (g ω) ^ 2) =
        fun ω ↦ (g ω) ^ 2 - Measure.condExp μ W s V ω * ((g ω) ^ 2 / V ω) := by
      funext ω
      have hV_ne : V ω ≠ 0 := (lt_of_lt_of_le hv_lo (hV_ge ω)).ne'
      unfold cllcFluctAt
      field_simp [hV_ne]
    rw [hpt, Measure.gibbs_sub (μ := μ) hW hg2 (obs_mul hEV_obs hquot)]
  linarith

/-- **`Lemma E` (`cllc_gibbs_escape_drift_poincare` — `Reading Log §56.6`):**
    For every bounded positive weight `V` (`0 < v_lo ≤ V ω ≤ KV`) and bounded `g`,
    `E_W[((∑_s (V - E_s V)) / V) * g²] ≤ heatBathDirichlet μ W g`. -/
theorem cllc_gibbs_escape_drift_poincare
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    {V : (S → G) → ℝ} {KV v_lo : ℝ}
    (hV : Measure.Obs V KV) (hv_lo : 0 < v_lo) (hV_ge : ∀ ω, v_lo ≤ V ω)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ ((∑ s : S, cllcFluctAt μ W s V ω) / V ω) * (g ω) ^ 2) ≤
      heatBathDirichlet μ W g := by
  have hg2 : Measure.Obs (fun ω ↦ (g ω) ^ 2) (Kg * Kg) := obs_sq hg
  have hpt : (fun ω ↦ ((∑ s : S, cllcFluctAt μ W s V ω) / V ω) * (g ω) ^ 2) =
      fun ω ↦ ∑ s : S, (cllcFluctAt μ W s V ω / V ω) * (g ω) ^ 2 := by
    funext ω; rw [Finset.sum_div, Finset.sum_mul]
  rw [hpt, gibbs_finset_sum Finset.univ hW fun s _ ↦
    obs_mul (obs_div_pos_tb (obs_fluctAt μ hW s hV) hV hv_lo hV_ge) hg2]
  unfold heatBathDirichlet
  exact Finset.sum_le_sum fun s _ ↦ cllc_gibbs_single_escape_drift_le μ hW s hV hv_lo hV_ge hg

/-- **Rare-Set Drift Probability Bound (`cllc_gibbs_rare_bad_set_prob_le_of_drift` — `§56.9 (4)`):**
    Evaluating `Lemma E` at `g = 1` (`heatBathDirichlet μ W 1 = 0`) shows that any measurable bad
    set `R` left with drift `(∑_s P_s V) / V ≥ θ > 0` on `R` and `≥ -v` everywhere (`0 ≤ v`)
    necessarily satisfies `E_W[1_R] ≤ v / (θ + v)`. -/
theorem cllc_gibbs_rare_bad_set_prob_le_of_drift
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    {V : (S → G) → ℝ} {KV v_lo θ v : ℝ}
    (hV : Measure.Obs V KV) (hv_lo : 0 < v_lo) (hV_ge : ∀ ω, v_lo ≤ V ω)
    (hθ : 0 < θ) (hv : 0 ≤ v)
    {R : Set (S → G)} (hR : MeasurableSet R)
    (hdrift_R : ∀ ω ∈ R, θ ≤ (∑ s : S, cllcFluctAt μ W s V ω) / V ω)
    (hdrift_all : ∀ ω : S → G, -v ≤ (∑ s : S, cllcFluctAt μ W s V ω) / V ω) :
    Measure.gibbs μ W (Set.indicator R fun _ ↦ (1 : ℝ)) ≤ v / (θ + v) := by
  have hE1 :=
    cllc_gibbs_escape_drift_poincare μ hW hV hv_lo hV_ge (obs_const_tb (S := S) (G := G) 1)
  have hD1 : heatBathDirichlet μ W (fun _ ↦ (1 : ℝ)) = 0 := by
    unfold heatBathDirichlet
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hc : (fun ω : S → G ↦ ((1 : ℝ) - Measure.condExp μ W s (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
        fun _ ↦ 0 := by
      funext ω
      rw [condExp_eq_self_of_inv μ hW s (fun _ _ ↦ rfl) ω, sub_self, zero_pow two_ne_zero]
    rw [hc, gibbs_const μ hW 0]
  rw [hD1] at hE1
  have hind_obs : Measure.Obs (Set.indicator R fun _ : S → G ↦ (1 : ℝ)) |(1 : ℝ)| :=
    obs_indicator_tb hR (obs_const_tb 1)
  have hlow_pt : ∀ ω : S → G,
      (θ + v) * Set.indicator R (fun _ ↦ (1 : ℝ)) ω - v ≤
        ((∑ s : S, cllcFluctAt μ W s V ω) / V ω) * (1 : ℝ) ^ 2 := fun ω ↦ by
    rw [one_pow, mul_one]
    by_cases hω : ω ∈ R
    · rw [Set.indicator_of_mem hω, mul_one]; linarith [hdrift_R ω hω]
    · rw [Set.indicator_of_notMem hω, mul_zero, zero_sub]; exact hdrift_all ω
  have hlow_gibbs := gibbs_mono_tb μ hW
    (obs_sub (obs_smul (θ + v) hind_obs) (obs_const_tb v))
    (obs_mul (obs_div_pos_tb
      (obs_finset_sum Finset.univ fun s _ ↦ obs_fluctAt μ hW s hV) hV hv_lo hV_ge)
      (obs_sq (obs_const_tb 1)))
    hlow_pt
  rw [Measure.gibbs_sub (μ := μ) hW (obs_smul (θ + v) hind_obs) (obs_const_tb v),
    gibbs_smul (θ + v) W _, gibbs_const μ hW v] at hlow_gibbs
  have hθv_pos : 0 < θ + v := by linarith
  exact (le_div_iff₀ hθv_pos).mpr (by linarith)

/-! ## Section 2: `Theorem TB` Bad-Set Sum Bound (`∑_b P_b H P_b ≤ H² + 2 D_int H`) -/

private lemma gibbs_fluctAt_self_adj
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ cllcFluctAt μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * cllcFluctAt μ W s g ω) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcg := Measure.condExp_obs (μ := μ) hW s hg
  have hl : (fun ω ↦ cllcFluctAt μ W s f ω * g ω) =
      fun ω ↦ f ω * g ω - Measure.condExp μ W s f ω * g ω :=
        funext fun _ ↦ by unfold cllcFluctAt; ring
  have hr : (fun ω ↦ f ω * cllcFluctAt μ W s g ω) =
      fun ω ↦ f ω * g ω - f ω * Measure.condExp μ W s g ω :=
        funext fun _ ↦ by unfold cllcFluctAt; ring
  rw [hl, hr,
    Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hcf hg),
    Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hf hcg),
    (gibbs_condExp_mul_eq μ hW s hf hg).2]

private lemma fluctAt_idem
    {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    cllcFluctAt μ W s (cllcFluctAt μ W s f) = cllcFluctAt μ W s f := by
  let _ : Fintype S := Fintype.ofFinite S
  funext ω
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hsub : Measure.condExp μ W s (fun ω' ↦ f ω' - Measure.condExp μ W s f ω') ω =
      Measure.condExp μ W s f ω -
        Measure.condExp μ W s (Measure.condExp μ W s f) ω := by
    have hint1 : Integrable (fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hf.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
    have hint2 : Integrable
        (fun x ↦ Measure.cond μ W s ω x *
          Measure.condExp μ W s f (Function.update ω s x)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hcf.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hcf.bd _)
    change (∫ x, Measure.cond μ W s ω x *
        (f (Function.update ω s x) - Measure.condExp μ W s f (Function.update ω s x)) ∂μ) =
      (∫ x, Measure.cond μ W s ω x * f (Function.update ω s x) ∂μ) -
        (∫ x, Measure.cond μ W s ω x * Measure.condExp μ W s f (Function.update ω s x) ∂μ)
    have hpt : (fun x ↦ Measure.cond μ W s ω x *
          (f (Function.update ω s x) - Measure.condExp μ W s f (Function.update ω s x))) =
        fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x) -
          Measure.cond μ W s ω x * Measure.condExp μ W s f (Function.update ω s x) :=
      funext fun _ ↦ by ring
    rw [hpt, MeasureTheory.integral_sub hint1 hint2]
  have hidem := condExp_eq_self_of_inv μ hW s (condExp_update_inv μ W s f) ω
  unfold cllcFluctAt
  rw [hsub, hidem, sub_self, sub_zero]

private lemma gibbs_fluctAt_sq_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s f ω) ^ 2) ≤
      Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hnn := gibbs_nonneg (μ := μ) hW (obs_sq hcf) (fun _ ↦ sq_nonneg _)
  have hexp : (fun ω ↦ (cllcFluctAt μ W s f ω) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 + (-2) * (Measure.condExp μ W s f ω * f ω)) +
        (Measure.condExp μ W s f ω) ^ 2 := funext fun _ ↦ by unfold cllcFluctAt; ring
  rw [hexp,
    gibbs_add hW (obs_add (obs_sq hf) (obs_smul (-2) (obs_mul hcf hf))) (obs_sq hcf),
    gibbs_add hW (obs_sq hf) (obs_smul (-2) (obs_mul hcf hf)),
    gibbs_smul (-2) W _, (gibbs_condExp_mul_eq μ hW s hf hf).1]
  simp_rw [← sq]
  linarith

private lemma gibbs_commuting_condExp_fluct_eq
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (s b : S) {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hcomm : Measure.condExp μ W s (Measure.condExp μ W b g) =
      Measure.condExp μ W b (Measure.condExp μ W s g)) :
    Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s (cllcFluctAt μ W b g) ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ cllcFluctAt μ W s g ω * cllcFluctAt μ W b g ω) ∧
    0 ≤ Measure.gibbs μ W (fun ω ↦ cllcFluctAt μ W s g ω * cllcFluctAt μ W b g ω) := by
  have hPb_obs := obs_fluctAt μ hW b hg
  have hPs_obs := obs_fluctAt μ hW s hg
  have hPsPb_obs := obs_fluctAt μ hW s hPb_obs
  have hcomm_P :
      cllcFluctAt μ W s (cllcFluctAt μ W b g) = cllcFluctAt μ W b (cllcFluctAt μ W s g) := by
    funext ω
    have hcs := Measure.condExp_obs (μ := μ) hW s hg
    have hcb := Measure.condExp_obs (μ := μ) hW b hg
    have hlin_s : Measure.condExp μ W s (fun ω' ↦ g ω' - Measure.condExp μ W b g ω') ω =
        Measure.condExp μ W s g ω - Measure.condExp μ W s (Measure.condExp μ W b g) ω := by
      have hi1 : Integrable (fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x)) μ :=
        (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
          (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
      have hi2 : Integrable
          (fun x ↦ Measure.cond μ W s ω x *
            Measure.condExp μ W b g (Function.update ω s x)) μ :=
        (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
          (hcb.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hcb.bd _)
      change (∫ x, Measure.cond μ W s ω x *
          (g (Function.update ω s x) - Measure.condExp μ W b g (Function.update ω s x)) ∂μ) =
        (∫ x, Measure.cond μ W s ω x * g (Function.update ω s x) ∂μ) -
          (∫ x, Measure.cond μ W s ω x * Measure.condExp μ W b g (Function.update ω s x) ∂μ)
      have hp : (fun x ↦ Measure.cond μ W s ω x *
            (g (Function.update ω s x) - Measure.condExp μ W b g (Function.update ω s x))) =
          fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x) -
            Measure.cond μ W s ω x * Measure.condExp μ W b g (Function.update ω s x) :=
        funext fun _ ↦ by ring
      rw [hp, MeasureTheory.integral_sub hi1 hi2]
    have hlin_b : Measure.condExp μ W b (fun ω' ↦ g ω' - Measure.condExp μ W s g ω') ω =
        Measure.condExp μ W b g ω - Measure.condExp μ W b (Measure.condExp μ W s g) ω := by
      have hi1 : Integrable (fun x ↦ Measure.cond μ W b ω x * g (Function.update ω b x)) μ :=
        (Measure.cond_integrable (μ := μ) hW b ω).mul_bdd
          (hg.meas.comp (Measure.measurable_update_spin ω b)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
      have hi2 : Integrable
          (fun x ↦ Measure.cond μ W b ω x *
            Measure.condExp μ W s g (Function.update ω b x)) μ :=
        (Measure.cond_integrable (μ := μ) hW b ω).mul_bdd
          (hcs.meas.comp (Measure.measurable_update_spin ω b)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hcs.bd _)
      change (∫ x, Measure.cond μ W b ω x *
          (g (Function.update ω b x) - Measure.condExp μ W s g (Function.update ω b x)) ∂μ) =
        (∫ x, Measure.cond μ W b ω x * g (Function.update ω b x) ∂μ) -
          (∫ x, Measure.cond μ W b ω x * Measure.condExp μ W s g (Function.update ω b x) ∂μ)
      have hp : (fun x ↦ Measure.cond μ W b ω x *
            (g (Function.update ω b x) - Measure.condExp μ W s g (Function.update ω b x))) =
          fun x ↦ Measure.cond μ W b ω x * g (Function.update ω b x) -
            Measure.cond μ W b ω x * Measure.condExp μ W s g (Function.update ω b x) :=
        funext fun _ ↦ by ring
      rw [hp, MeasureTheory.integral_sub hi1 hi2]
    unfold cllcFluctAt
    rw [hlin_s, hlin_b, congrFun hcomm ω]
    ring
  have heq : Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s (cllcFluctAt μ W b g) ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ cllcFluctAt μ W s g ω * cllcFluctAt μ W b g ω) := by
    simp_rw [sq]
    rw [gibbs_fluctAt_self_adj μ hW s hPb_obs hPsPb_obs, fluctAt_idem μ hW s hPb_obs,
      hcomm_P, ← gibbs_fluctAt_self_adj μ hW b hPb_obs hPs_obs, fluctAt_idem μ hW b hg]
    congr 1; funext ω; exact mul_comm _ _
  have hnn : 0 ≤ Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s (cllcFluctAt μ W b g) ω) ^ 2) :=
    gibbs_nonneg (μ := μ) hW (obs_sq hPsPb_obs) (fun _ ↦ sq_nonneg _)
  exact ⟨heq, heq ▸ hnn⟩

/-- **Core `Theorem TB` Summed Bad-Set Fluctuation Inequality
    (`cllc_gibbs_sum_bad_fluct_le_of_drift`):**
    Combines `Lemma E` on each `P_b g` with `∑_b ⟨P_b g, H P_b g⟩_W ≤ ‖H g‖_W² + 2 D_int D`,
    yielding `(θ + v) * ∑_b E_W[1_{R_b} (P_b g)²] ≤ ‖H g‖_W² + (2 D_int + v) * D`. -/
theorem cllc_gibbs_sum_bad_fluct_le_of_drift
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (NI : S → S → Prop) (N_int : S → Finset S) {D_int : ℕ}
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_comm : ∀ s b : S, s ≠ b → NI s b →
      Measure.condExp μ W s (Measure.condExp μ W b g) =
        Measure.condExp μ W b (Measure.condExp μ W s g))
    (R_bad : S → Set (S → G)) (hR_meas : ∀ b : S, MeasurableSet (R_bad b))
    (V_esc : S → (S → G) → ℝ) {KV v_lo θ v : ℝ}
    (hV_obs : ∀ b : S, Measure.Obs (V_esc b) KV)
    (hv_lo : 0 < v_lo) (hV_ge : ∀ (b : S) (ω : S → G), v_lo ≤ V_esc b ω)
    (_hθ : 0 < θ) (_hv : 0 ≤ v)
    (hdrift_R : ∀ (b : S), ∀ ω ∈ R_bad b,
      θ ≤ (∑ s : S, cllcFluctAt μ W s (V_esc b) ω) / V_esc b ω)
    (hdrift_all : ∀ (b : S) (ω : S → G),
      -v ≤ (∑ s : S, cllcFluctAt μ W s (V_esc b) ω) / V_esc b ω) :
    (θ + v) * (∑ b : S,
        Measure.gibbs μ W (Set.indicator (R_bad b) fun ω ↦ (cllcFluctAt μ W b g ω) ^ 2)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, cllcFluctAt μ W s g ω) ^ 2) +
        (2 * (D_int : ℝ) + v) * heatBathDirichlet μ W g := by
  classical
  let P : S → (S → G) → ℝ := fun s ↦ cllcFluctAt μ W s g
  have hP_obs : ∀ s : S, Measure.Obs (P s) (Kg + Kg) := fun s ↦ obs_fluctAt μ hW s hg
  let Ip : S → S → ℝ := fun s b ↦ Measure.gibbs μ W (fun ω ↦ P s ω * P b ω)
  set D : ℝ := heatBathDirichlet μ W g
  have hD_eq : D = ∑ b : S, Ip b b := by
    unfold D heatBathDirichlet Ip P cllcFluctAt; simp_rw [sq]
  have hIp_diag_nn : ∀ b : S, 0 ≤ Ip b b := fun b ↦ by
    dsimp [Ip]; simp_rw [← sq]
    exact gibbs_nonneg hW (obs_sq (hP_obs b)) (fun _ ↦ sq_nonneg _)
  -- Step 1: Apply `Lemma E` to each `P b`
  have hE_each : ∀ b : S,
      (θ + v) * Measure.gibbs μ W (Set.indicator (R_bad b) fun ω ↦ (P b ω) ^ 2) - v * Ip b b ≤
        heatBathDirichlet μ W (P b) := fun b ↦ by
    have hEb := cllc_gibbs_escape_drift_poincare μ hW (hV_obs b) hv_lo (hV_ge b) (hP_obs b)
    have hPb2 : Measure.Obs (fun ω ↦ (P b ω) ^ 2) ((Kg + Kg) * (Kg + Kg)) := obs_sq (hP_obs b)
    have hind_b : Measure.Obs (Set.indicator (R_bad b) fun ω ↦ (P b ω) ^ 2)
        ((Kg + Kg) * (Kg + Kg)) := obs_indicator_tb (hR_meas b) hPb2
    have hlow_pt : ∀ ω : S → G,
        (θ + v) * Set.indicator (R_bad b) (fun ω' ↦ (P b ω') ^ 2) ω - v * (P b ω) ^ 2 ≤
          ((∑ s : S, cllcFluctAt μ W s (V_esc b) ω) / V_esc b ω) * (P b ω) ^ 2 := fun ω ↦ by
      have hsq_nn : 0 ≤ (P b ω) ^ 2 := sq_nonneg _
      by_cases hω : ω ∈ R_bad b
      · rw [Set.indicator_of_mem hω]
        have hm := mul_le_mul_of_nonneg_right (hdrift_R b ω hω) hsq_nn
        linarith
      · rw [Set.indicator_of_notMem hω, mul_zero, zero_sub]
        have hm := mul_le_mul_of_nonneg_right (hdrift_all b ω) hsq_nn
        linarith
    have hlow_g := gibbs_mono_tb μ hW
      (obs_sub (obs_smul (θ + v) hind_b) (obs_smul v hPb2))
      (obs_mul (obs_div_pos_tb
        (obs_finset_sum Finset.univ fun s _ ↦ obs_fluctAt μ hW s (hV_obs b))
        (hV_obs b) hv_lo (hV_ge b)) hPb2)
      hlow_pt
    rw [Measure.gibbs_sub (μ := μ) hW (obs_smul (θ + v) hind_b) (obs_smul v hPb2),
      gibbs_smul (θ + v) W _, gibbs_smul v W _] at hlow_g
    have hIp_bb : Measure.gibbs μ W (fun ω ↦ (P b ω) ^ 2) = Ip b b := by
      dsimp [Ip]; simp_rw [sq]
    rw [hIp_bb] at hlow_g
    exact hlow_g.trans hEb
  have hsum_E : (θ + v) * (∑ b : S,
        Measure.gibbs μ W (Set.indicator (R_bad b) fun ω ↦ (P b ω) ^ 2)) - v * D ≤
      ∑ b : S, heatBathDirichlet μ W (P b) := by
    have hs := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hE_each b
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hD_eq] at hs
    exact hs
  -- Step 2: Bound `∑_b heatBathDirichlet μ W (P b) ≤ ‖∑_s P s‖_W² + 2 * D_int * D`
  have hIp_cs : ∀ s b : S, -((Ip s s + Ip b b) / 2) ≤ Ip s b := fun s b ↦ by
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (hP_obs s) (hP_obs b))) (fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ (P s ω + P b ω) ^ 2) =
        fun ω ↦ (P s ω * P s ω + P b ω * P b ω) + 2 * (P s ω * P b ω) := funext fun _ ↦ by ring
    rw [hexp,
      gibbs_add hW (obs_add (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs b) (hP_obs b)))
        (obs_smul 2 (obs_mul (hP_obs s) (hP_obs b))),
      gibbs_add hW (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs b) (hP_obs b)),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]; linarith
  have hterm_le : ∀ b s : S,
      Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s (P b) ω) ^ 2) ≤
        Ip s b + if s ≠ b ∧ ¬ NI s b then Ip b b + (Ip s s + Ip b b) / 2 else 0 := by
    intro b s
    by_cases hsb : s = b
    · subst hsb
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      dsimp [P]
      rw [fluctAt_idem μ hW s hg]
      dsimp [Ip, P]; simp_rw [sq]; exact le_rfl
    · by_cases hni : NI s b
      · simp only [hsb, ne_eq, not_false_eq_true, hni, not_true_eq_false, and_false, ↓reduceIte,
          add_zero]
        exact (gibbs_commuting_condExp_fluct_eq μ hW s b hg (hni_comm s b hsb hni)).1.le
      · simp only [hsb, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
        have h1 : Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s (P b) ω) ^ 2) ≤ Ip b b := by
          have hb := gibbs_fluctAt_sq_le μ hW s (hP_obs b)
          dsimp [Ip]; simp_rw [← sq]; exact hb
        linarith [hIp_cs s b]
  have hpen_int : (∑ b : S, ∑ s : S,
      if s ≠ b ∧ ¬ NI s b then Ip b b + (Ip s s + Ip b b) / 2 else 0) ≤
      2 * (D_int : ℝ) * D := by
    have hsplit : (∑ b : S, ∑ s : S,
        if s ≠ b ∧ ¬ NI s b then Ip b b + (Ip s s + Ip b b) / 2 else 0) =
        (3 / 2 : ℝ) * (∑ b : S, ∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip b b else 0) +
        (1 / 2 : ℝ) * (∑ b : S, ∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip s s else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    have heq_swap : (∑ b : S, ∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip s s else 0) =
        ∑ b : S, ∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip b b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hc : s ≠ b ∧ ¬ NI s b
      · have hc' : b ≠ s ∧ ¬ NI b s := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm b s h)⟩
        simp [hc, hc']
      · have hc' : ¬ (b ≠ s ∧ ¬ NI b s) := fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm s b h')⟩
        simp [hc, hc']
    rw [hsplit, heq_swap]
    have hrow : ∀ b : S, (∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip b b else 0) ≤
        (D_int : ℝ) * Ip b b := fun b ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn b)
      have hsub : (Finset.univ.filter fun s : S ↦ s ≠ b ∧ ¬ NI s b) ⊆ N_int b := fun s hs ↦
        hdeg_sub b s (Finset.mem_filter.mp hs).2.1.symm
          (fun h ↦ (Finset.mem_filter.mp hs).2.2 (hni_symm b s h))
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card b)
    have hsum_le : (∑ b : S, ∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip b b else 0) ≤
        (D_int : ℝ) * D := by
      calc (∑ b : S, ∑ s : S, if s ≠ b ∧ ¬ NI s b then Ip b b else 0)
          ≤ ∑ b : S, (D_int : ℝ) * Ip b b := Finset.sum_le_sum fun b _ ↦ hrow b
        _ = (D_int : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
    linarith
  have htot_sq : Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
      ∑ b : S, ∑ s : S, Ip s b := by
    have hpt : (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
        fun ω ↦ ∑ b : S, ∑ s : S, P s ω * P b ω := by
      funext ω; rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    rw [hpt, gibbs_finset_sum Finset.univ hW (fun b _ ↦ obs_finset_sum Finset.univ fun s _ ↦
      obs_mul (hP_obs s) (hP_obs b))]
    exact Finset.sum_congr rfl fun b _ ↦ gibbs_finset_sum Finset.univ hW fun s _ ↦
      obs_mul (hP_obs s) (hP_obs b)
  have hsum_dir_le : (∑ b : S, heatBathDirichlet μ W (P b)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) + 2 * (D_int : ℝ) * D := by
    have h1 : (∑ b : S, heatBathDirichlet μ W (P b)) ≤
        (∑ b : S, ∑ s : S, Ip s b) +
          ∑ b : S, ∑ s : S,
            if s ≠ b ∧ ¬ NI s b then Ip b b + (Ip s s + Ip b b) / 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ ↦ hterm_le b s
    rw [← htot_sq] at h1
    linarith
  linarith

/-! ## Section 3: Tapered `Lemma K` & `Tapered Theorem TB` (`Reading Log §56.9 (7)(b)`) -/

private lemma gibbs_inv_mul_fluct_orth
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (s : S) {ϕ g Q : (S → G) → ℝ} {Kϕ Kg KQ : ℝ}
    (hϕ : Measure.Obs ϕ Kϕ) (hg : Measure.Obs g Kg) (hQ : Measure.Obs Q KQ)
    (hϕ_inv : ∀ ω x, ϕ (Function.update ω s x) = ϕ ω)
    (hrem_inv : ∀ ω x,
      g (Function.update ω s x) - Q (Function.update ω s x) = g ω - Q ω) :
    Measure.gibbs μ W (fun ω ↦ ϕ ω * Q ω * cllcFluctAt μ W s g ω) =
      Measure.gibbs μ W (fun ω ↦ ϕ ω * (cllcFluctAt μ W s g ω) ^ 2) := by
  have hP_obs := obs_fluctAt μ hW s hg
  have hEg_obs := Measure.condExp_obs (μ := μ) hW s hg
  have horth : ∀ {ψ : (S → G) → ℝ} {Kψ : ℝ} (_hψ : Measure.Obs ψ Kψ),
      (∀ ω x, ψ (Function.update ω s x) = ψ ω) →
      Measure.gibbs μ W (fun ω ↦ ψ ω * cllcFluctAt μ W s g ω) = 0 := by
    intro ψ Kψ hψ hψ_inv
    have hpt : (fun ω ↦ ψ ω * cllcFluctAt μ W s g ω) =
        fun ω ↦ ψ ω * g ω - ψ ω * Measure.condExp μ W s g ω :=
      funext fun _ ↦ by unfold cllcFluctAt; ring
    have heq_E : Measure.condExp μ W s ψ = ψ := funext (condExp_eq_self_of_inv μ hW s hψ_inv)
    rw [hpt, Measure.gibbs_sub (μ := μ) hW (obs_mul hψ hg) (obs_mul hψ hEg_obs),
      ← (gibbs_condExp_mul_eq μ hW s hψ hg).2, heq_E, sub_self]
  have horth1 := horth (obs_mul hϕ (obs_sub hg hQ))
    (fun ω x ↦ by rw [hϕ_inv ω x, hrem_inv ω x])
  have horth2 := horth (obs_mul hϕ hEg_obs)
    (fun ω x ↦ by rw [hϕ_inv ω x, condExp_update_inv μ W s g ω x])
  have hdecomp : (fun ω ↦ ϕ ω * Q ω * cllcFluctAt μ W s g ω) =
      fun ω ↦ (ϕ ω * (cllcFluctAt μ W s g ω) ^ 2 +
        (ϕ ω * Measure.condExp μ W s g ω) * cllcFluctAt μ W s g ω) -
        (ϕ ω * (g ω - Q ω)) * cllcFluctAt μ W s g ω := by
    funext ω; unfold cllcFluctAt; ring
  rw [hdecomp,
    Measure.gibbs_sub (μ := μ) hW
      (obs_add (obs_mul hϕ (obs_sq hP_obs)) (obs_mul (obs_mul hϕ hEg_obs) hP_obs))
      (obs_mul (obs_mul hϕ (obs_sub hg hQ)) hP_obs),
    gibbs_add hW (obs_mul hϕ (obs_sq hP_obs)) (obs_mul (obs_mul hϕ hEg_obs) hP_obs),
    horth1, horth2, add_zero, sub_zero]

/-- **Tapered `Lemma K` (`cllc_tapered_frame_averaged_operatorSq` — `§56.9 (7)(b)` Part 1):**
    Fibrewise patch root-gap multipliers `Γ_root i` (`s ∈ B i → Γ_root i (update ω s x) =
    Γ_root i ω`) pass cleanly through any nonnegative taper `w i s` (`A₁ = ∑_i w i s`,
    `A₂ = ∑_i (w i s)²`, `∑_i (w i s - w i t)² ≤ 2 A₂ ε_tap`) without differentiating `Γ_root i`:
    `(∑_s E_W[(∑_i w i s Γ_root i) (P_s g)²])² ≤
      n_cov * D * A₂ * (‖∑_s P_s g‖_W² + ε_tap * D_int * D)`. -/
theorem cllc_tapered_frame_averaged_operatorSq
    {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : ι → Finset S) (NI : S → S → Prop) (N_int : S → Finset S)
    (w : ι → S → ℝ) {D_int : ℕ}
    {A₂ ε_tap : ℝ} (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap)
    (hw_supp : ∀ (i : ι) (s : S), s ∉ B i → w i s = 0)
    (hw_sum2 : ∀ s : S, (∑ i : ι, (w i s) ^ 2) = A₂)
    (hw_diff : ∀ s t : S, s ≠ t → ¬ NI s t →
      (∑ i : ι, (w i s - w i t) ^ 2) ≤ 2 * A₂ * ε_tap)
    {n_cov : ℕ} (hcov_le : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card ≤ n_cov)
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_ip : ∀ s t : S, s ≠ t → NI s t →
      0 ≤ Measure.gibbs μ W (fun ω ↦ cllcFluctAt μ W s g ω * cllcFluctAt μ W t g ω))
    (Γ_root Q_patch : ι → (S → G) → ℝ) {KΓ KQ : ℝ}
    (hΓ_obs : ∀ i : ι, Measure.Obs (Γ_root i) KΓ)
    (hQ_obs : ∀ i : ι, Measure.Obs (Q_patch i) KQ)
    (hΓ_inv : ∀ (i : ι), ∀ s ∈ B i, ∀ ω x, Γ_root i (Function.update ω s x) = Γ_root i ω)
    (hQ_rem_inv : ∀ (i : ι), ∀ s ∈ B i, ∀ ω x,
      g (Function.update ω s x) - Q_patch i (Function.update ω s x) = g ω - Q_patch i ω)
    (hQ_poinc_fib : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ (Γ_root i ω * Q_patch i ω) ^ 2) ≤
        ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2)) :
    (Measure.gibbs μ W (fun ω ↦
        ∑ s : S, (∑ i : ι, w i s * Γ_root i ω) * (cllcFluctAt μ W s g ω) ^ 2)) ^ 2 ≤
      (n_cov : ℝ) * heatBathDirichlet μ W g * A₂ *
        (Measure.gibbs μ W (fun ω ↦ (∑ s : S, cllcFluctAt μ W s g ω) ^ 2) +
          ε_tap * (D_int : ℝ) * heatBathDirichlet μ W g) := by
  classical
  let P : S → (S → G) → ℝ := fun s ↦ cllcFluctAt μ W s g
  have hP_obs : ∀ s : S, Measure.Obs (P s) (Kg + Kg) := fun s ↦ obs_fluctAt μ hW s hg
  let Ip : S → S → ℝ := fun s t ↦ Measure.gibbs μ W (fun ω ↦ P s ω * P t ω)
  set D : ℝ := heatBathDirichlet μ W g
  have hD_eq : D = ∑ s : S, Ip s s := by
    unfold D heatBathDirichlet Ip P cllcFluctAt; simp_rw [sq]
  have hIp_diag_nn : ∀ s : S, 0 ≤ Ip s s := fun s ↦ by
    dsimp [Ip]; simp_rw [← sq]
    exact gibbs_nonneg hW (obs_sq (hP_obs s)) (fun _ ↦ sq_nonneg _)
  let X : ι → (S → G) → ℝ := fun i ω ↦ Γ_root i ω * Q_patch i ω
  have hX_obs : ∀ i : ι, Measure.Obs (X i) (KΓ * KQ) := fun i ↦ obs_mul (hΓ_obs i) (hQ_obs i)
  let Hw : ι → (S → G) → ℝ := fun i ω ↦ ∑ s : S, w i s * P s ω
  have hHw_obs : ∀ i : ι, Measure.Obs (Hw i) (∑ s : S, |w i s| * (Kg + Kg)) := fun i ↦
    obs_finset_sum Finset.univ fun s _ ↦ obs_smul (w i s) (hP_obs s)
  set U_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (X i ω) ^ 2)
  set V_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2)
  set C_sum : ℝ := Measure.gibbs μ W (fun ω ↦
    ∑ s : S, (∑ i : ι, w i s * Γ_root i ω) * (P s ω) ^ 2)
  have hU_nn : 0 ≤ U_sum := Finset.sum_nonneg fun i _ ↦
    gibbs_nonneg hW (obs_sq (hX_obs i)) (fun _ ↦ sq_nonneg _)
  have hV_nn : 0 ≤ V_sum := Finset.sum_nonneg fun i _ ↦
    gibbs_nonneg hW (obs_sq (hHw_obs i)) (fun _ ↦ sq_nonneg _)
  -- Cross-term identity via `gibbs_inv_mul_fluct_orth`
  have hcross_i : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ X i ω * Hw i ω) =
        ∑ s : S, w i s * Measure.gibbs μ W (fun ω ↦ Γ_root i ω * (P s ω) ^ 2) := fun i ↦ by
    have hpt : (fun ω ↦ X i ω * Hw i ω) =
        fun ω ↦ ∑ s : S, w i s * (Γ_root i ω * Q_patch i ω * P s ω) := by
      funext ω; dsimp [X, Hw]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hpt, gibbs_finset_sum Finset.univ hW fun s _ ↦
      obs_smul (w i s) (obs_mul (hX_obs i) (hP_obs s))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [gibbs_smul (w i s) W _]
    by_cases hs : s ∈ B i
    · rw [gibbs_inv_mul_fluct_orth μ hW s (hΓ_obs i) hg (hQ_obs i)
        (hΓ_inv i s hs) (hQ_rem_inv i s hs)]
    · rw [hw_supp i s hs, zero_mul, zero_mul]
  have hcross_tot : (∑ i : ι, Measure.gibbs μ W (fun ω ↦ X i ω * Hw i ω)) = C_sum := by
    simp_rw [hcross_i]
    rw [Finset.sum_comm]
    have hC_exp : C_sum = ∑ s : S, ∑ i : ι,
        w i s * Measure.gibbs μ W (fun ω ↦ Γ_root i ω * (P s ω) ^ 2) := by
      unfold C_sum
      rw [gibbs_finset_sum Finset.univ hW fun s _ ↦
        obs_mul (obs_finset_sum Finset.univ fun i _ ↦ obs_smul (w i s) (hΓ_obs i))
          (obs_sq (hP_obs s))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpt : (fun ω ↦ (∑ i : ι, w i s * Γ_root i ω) * (P s ω) ^ 2) =
          fun ω ↦ ∑ i : ι, w i s * (Γ_root i ω * (P s ω) ^ 2) := by
        funext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, gibbs_finset_sum Finset.univ hW fun i _ ↦
        obs_smul (w i s) (obs_mul (hΓ_obs i) (obs_sq (hP_obs s)))]
      exact Finset.sum_congr rfl fun i _ ↦ gibbs_smul (w i s) W _
    rw [hC_exp]
  -- Global `(i, ω)` Cauchy–Schwarz: `C_sum² ≤ U_sum * V_sum`
  have hquad_nn : ∀ t : ℝ, 0 ≤ t ^ 2 * U_sum - 2 * t * C_sum + V_sum := fun t ↦ by
    have hterm : ∀ i : ι, 0 ≤ t ^ 2 * Measure.gibbs μ W (fun ω ↦ (X i ω) ^ 2) -
        2 * t * Measure.gibbs μ W (fun ω ↦ X i ω * Hw i ω) +
        Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) := fun i ↦ by
      have hsq_nn := gibbs_nonneg (μ := μ) hW
        (obs_sq (obs_sub (obs_smul t (hX_obs i)) (hHw_obs i))) (fun _ ↦ sq_nonneg _)
      have hexp : (fun ω ↦ (t * X i ω - Hw i ω) ^ 2) =
          fun ω ↦ (t ^ 2 * (X i ω) ^ 2 + (-2 * t) * (X i ω * Hw i ω)) + (Hw i ω) ^ 2 :=
        funext fun _ ↦ by ring
      rw [hexp,
        gibbs_add hW
          (obs_add (obs_smul (t ^ 2) (obs_sq (hX_obs i)))
            (obs_smul (-2 * t) (obs_mul (hX_obs i) (hHw_obs i))))
          (obs_sq (hHw_obs i)),
        gibbs_add hW (obs_smul (t ^ 2) (obs_sq (hX_obs i)))
          (obs_smul (-2 * t) (obs_mul (hX_obs i) (hHw_obs i))),
        gibbs_smul (t ^ 2) W _, gibbs_smul (-2 * t) W _] at hsq_nn
      linarith
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hcross_tot] at hsum
    linarith
  have hcs_global : C_sum ^ 2 ≤ U_sum * V_sum := by
    rcases eq_or_lt_of_le hU_nn with hU0 | hU_pos
    · have hC0 : C_sum = 0 := by
        by_contra hne
        have ht := hquad_nn ((V_sum + 1) / (2 * C_sum))
        rw [← hU0, mul_zero, zero_sub] at ht
        have hmul : 2 * ((V_sum + 1) / (2 * C_sum)) * C_sum = V_sum + 1 := by
          field_simp [hne]
        linarith
      rw [hC0, ← hU0]; norm_num
    · have ht := hquad_nn (C_sum / U_sum)
      have hmul : (C_sum / U_sum) ^ 2 * U_sum - 2 * (C_sum / U_sum) * C_sum =
          -(C_sum ^ 2 / U_sum) := by field_simp [hU_pos.ne']; ring
      rw [hmul] at ht
      have hle : C_sum ^ 2 / U_sum ≤ V_sum := by linarith
      rw [div_le_iff₀ hU_pos, mul_comm V_sum U_sum] at hle
      exact hle
  -- Fibrewise Poincaré bound `U_sum ≤ n_cov * D`
  have hU_le : U_sum ≤ (n_cov : ℝ) * D := by
    calc U_sum
        ≤ ∑ i : ι, ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (P s ω) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hQ_poinc_fib i
      _ = ∑ i : ι, ∑ s : S, if s ∈ B i then Ip s s else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [sq]; rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = ∑ s : S, ∑ i : ι, if s ∈ B i then Ip s s else 0 := Finset.sum_comm
      _ ≤ ∑ s : S, (n_cov : ℝ) * Ip s s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov_le s) (hIp_diag_nn s)
      _ = (n_cov : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
  -- Tapered `V_sum` bound (untouched by `Γ_root`!)
  have hV_expand : V_sum = ∑ s : S, ∑ t : S, (∑ i : ι, w i s * w i t) * Ip s t := by
    have h_each : ∀ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) =
        ∑ s : S, ∑ t : S, (w i s * w i t) * Ip s t := fun i ↦ by
      have hpt : (fun ω ↦ (Hw i ω) ^ 2) =
          fun ω ↦ ∑ s : S, ∑ t : S, (w i s * w i t) * (P s ω * P t ω) := by
        funext ω; dsimp [Hw]; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
        obs_smul (w i s * w i t) (obs_mul (hP_obs s) (hP_obs t)))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [gibbs_finset_sum Finset.univ hW fun t _ ↦
        obs_smul (w i s * w i t) (obs_mul (hP_obs s) (hP_obs t))]
      exact Finset.sum_congr rfl fun t _ ↦ gibbs_smul (w i s * w i t) W _
    unfold V_sum
    simp_rw [h_each]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul Finset.univ _ (Ip s t)).symm
  have hw_gap_id : ∀ s t : S,
      A₂ - (∑ i : ι, w i s * w i t) = (1 / 2 : ℝ) * ∑ i : ι, (w i s - w i t) ^ 2 := fun s t ↦ by
    have hsq : (∑ i : ι, (w i s - w i t) ^ 2) =
        (∑ i : ι, (w i s) ^ 2) + (∑ i : ι, (w i t) ^ 2) - 2 * ∑ i : ι, w i s * w i t := by
      have hpt : ∀ i : ι, (w i s - w i t) ^ 2 =
          (w i s) ^ 2 + (w i t) ^ 2 - 2 * (w i s * w i t) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq, hw_sum2 s, hw_sum2 t]; ring
  have hIp_cs : ∀ s t : S, -((Ip s s + Ip t t) / 2) ≤ Ip s t := fun s t ↦ by
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (hP_obs s) (hP_obs t))) (fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ (P s ω + P t ω) ^ 2) =
        fun ω ↦ (P s ω * P s ω + P t ω * P t ω) + 2 * (P s ω * P t ω) := funext fun _ ↦ by ring
    rw [hexp,
      gibbs_add hW (obs_add (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)))
        (obs_smul 2 (obs_mul (hP_obs s) (hP_obs t))),
      gibbs_add hW (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]; linarith
  have hpair_upper : ∀ s t : S,
      (∑ i : ι, w i s * w i t) * Ip s t ≤
        A₂ * Ip s t +
          if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0 := fun s t ↦ by
    have hgap_nn : 0 ≤ A₂ - ∑ i : ι, w i s * w i t := by
      rw [hw_gap_id s t]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hst : s = t
    · subst hst
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      simp_rw [← sq]; rw [hw_sum2 s]
    · by_cases hni : NI s t
      · simp only [hni, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        have hip_nn : 0 ≤ Ip s t := hni_ip s t hst hni
        nlinarith
      · simp only [hst, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
        have hdiff_le : A₂ - (∑ i : ι, w i s * w i t) ≤ A₂ * ε_tap := by
          rw [hw_gap_id s t]; linarith [hw_diff s t hst hni]
        have hdiag_nn : 0 ≤ (Ip s s + Ip t t) / 2 := by linarith [hIp_diag_nn s, hIp_diag_nn t]
        have hcs := hIp_cs s t
        nlinarith
  have hpen_sum : (∑ s : S, ∑ t : S,
      if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0) ≤
      A₂ * ε_tap * (D_int : ℝ) * D := by
    have hsplit : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0) =
        (A₂ * ε_tap / 2) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) +
        (A₂ * ε_tap / 2) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    have heq_st : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) =
        ∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hc : s ≠ t ∧ ¬ NI s t
      · have hc' : t ≠ s ∧ ¬ NI t s := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm t s h)⟩
        simp [hc, hc']
      · have hc' : ¬ (t ≠ s ∧ ¬ NI t s) := fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm s t h')⟩
        simp [hc, hc']
    rw [hsplit, heq_st]
    have hrow : ∀ s : S, (∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * Ip s s := fun s ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn s)
      have hsub : (Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NI s t) ⊆ N_int s :=
        fun t ht ↦ hdeg_sub s t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card s)
    have hsum_le : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * D := by
      calc (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0)
          ≤ ∑ s : S, (D_int : ℝ) * Ip s s := Finset.sum_le_sum fun s _ ↦ hrow s
        _ = (D_int : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
    have hcoeff_nn : 0 ≤ A₂ * ε_tap := mul_nonneg hA₂.le hε_nn
    nlinarith
  have htot_sq : Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
      ∑ s : S, ∑ t : S, Ip s t := by
    have hpt : (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
        fun ω ↦ ∑ s : S, ∑ t : S, P s ω * P t ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum Finset.univ hW fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t)
  have hV_upper : V_sum ≤
      A₂ * (Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) + ε_tap * (D_int : ℝ) * D) := by
    rw [hV_expand, htot_sq, mul_add, Finset.mul_sum]
    have h1 : (∑ s : S, ∑ t : S, (∑ i : ι, w i s * w i t) * Ip s t) ≤
        (∑ s : S, ∑ t : S, A₂ * Ip s t) +
          ∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ hpair_upper s t
    have h2 : (∑ s : S, ∑ t : S, A₂ * Ip s t) = ∑ s : S, A₂ * ∑ t : S, Ip s t :=
      Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum Finset.univ (Ip s) A₂).symm
    linarith
  have hD_nn : 0 ≤ D := hD_eq ▸ Finset.sum_nonneg fun s _ ↦ hIp_diag_nn s
  have hUV_le : U_sum * V_sum ≤
      ((n_cov : ℝ) * D) *
        (A₂ * (Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) +
          ε_tap * (D_int : ℝ) * D)) :=
    mul_le_mul hU_le hV_upper hV_nn (mul_nonneg (Nat.cast_nonneg _) hD_nn)
  exact hcs_global.trans (hUV_le.trans_eq (by ring))

/-- **`Tapered Theorem TB` (`cllc_tapered_typical_boundary_operatorSq` — `§56.9 (7)(b)` Part 2):**
    Combines `cllc_tapered_frame_averaged_operatorSq` (`Tapered Lemma K`) with
    `cllc_gibbs_sum_bad_fluct_le_of_drift` (`Lemma E` + `∑_b P_b H P_b ≤ H² + 2 D_int H`), unifying
    typical-outside mixing (`Γ_root` good on `R_badᶜ`, bad outsides left at drift rate `θ`) with
    the `O(m⁻²)` Gosset–Mozgunov / parabolic-taper threshold (`ε_tap * D_int`):
    `((c_tap * γ_bar * (1 - 2 * (2 * D_int + v) / (θ + v)) - ε_tap * D_int) /
       (1 + 2 * c_tap * γ_bar / (θ + v))) * heatBathDirichlet μ W g ≤ ‖∑_s P_s g‖_W²`. -/
theorem cllc_tapered_typical_boundary_operatorSq
    {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : ι → Finset S) (NI : S → S → Prop) (N_int : S → Finset S)
    (w : ι → S → ℝ)
    {n_cov D_int : ℕ} (hn_pos : 1 ≤ n_cov)
    {A₁ A₂ ε_tap γ_bar : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap) (hγ_nn : 0 ≤ γ_bar)
    (hw_nn : ∀ (i : ι) (s : S), 0 ≤ w i s)
    (hw_supp : ∀ (i : ι) (s : S), s ∉ B i → w i s = 0)
    (hw_sum2 : ∀ s : S, (∑ i : ι, (w i s) ^ 2) = A₂)
    (hw_diff : ∀ s t : S, s ≠ t → ¬ NI s t →
      (∑ i : ι, (w i s - w i t) ^ 2) ≤ 2 * A₂ * ε_tap)
    (hcov_le : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card ≤ n_cov)
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_comm : ∀ s b : S, s ≠ b → NI s b →
      Measure.condExp μ W s (Measure.condExp μ W b g) =
        Measure.condExp μ W b (Measure.condExp μ W s g))
    (Γ_root Q_patch : ι → (S → G) → ℝ) {KΓ KQ : ℝ}
    (hΓ_obs : ∀ i : ι, Measure.Obs (Γ_root i) KΓ)
    (hQ_obs : ∀ i : ι, Measure.Obs (Q_patch i) KQ)
    (hΓ_nn : ∀ (i : ι) (ω : S → G), 0 ≤ Γ_root i ω)
    (hΓ_inv : ∀ (i : ι), ∀ s ∈ B i, ∀ ω x, Γ_root i (Function.update ω s x) = Γ_root i ω)
    (hQ_rem_inv : ∀ (i : ι), ∀ s ∈ B i, ∀ ω x,
      g (Function.update ω s x) - Q_patch i (Function.update ω s x) = g ω - Q_patch i ω)
    (hQ_poinc_fib : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ (Γ_root i ω * Q_patch i ω) ^ 2) ≤
        ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2))
    (R_bad : S → Set (S → G)) (hR_meas : ∀ s : S, MeasurableSet (R_bad s))
    (hframe_good : ∀ (s : S) (ω : S → G), ω ∉ R_bad s →
      A₁ * Real.sqrt γ_bar ≤ ∑ i : ι, w i s * Γ_root i ω)
    (V_esc : S → (S → G) → ℝ) {KV v_lo θ v : ℝ}
    (hV_obs : ∀ s : S, Measure.Obs (V_esc s) KV)
    (hv_lo : 0 < v_lo) (hV_ge : ∀ (s : S) (ω : S → G), v_lo ≤ V_esc s ω)
    (hθ : 0 < θ) (hv : 0 ≤ v)
    (hdrift_R : ∀ (s : S), ∀ ω ∈ R_bad s,
      θ ≤ (∑ b : S, cllcFluctAt μ W b (V_esc s) ω) / V_esc s ω)
    (hdrift_all : ∀ (s : S) (ω : S → G),
      -v ≤ (∑ b : S, cllcFluctAt μ W b (V_esc s) ω) / V_esc s ω) :
    let c_tap : ℝ := A₁ ^ 2 / ((n_cov : ℝ) * A₂)
    ((c_tap * γ_bar * (1 - 2 * (2 * (D_int : ℝ) + v) / (θ + v)) - ε_tap * (D_int : ℝ)) /
        (1 + 2 * c_tap * γ_bar / (θ + v))) *
      heatBathDirichlet μ W g ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, cllcFluctAt μ W s g ω) ^ 2) := by
  intro c_tap
  have hn_pos_r : (0 : ℝ) < (n_cov : ℝ) := by exact_mod_cast hn_pos
  have hθv_pos : 0 < θ + v := by linarith
  have hc_tap_pos : 0 < c_tap := div_pos (sq_pos_of_pos hA₁) (mul_pos hn_pos_r hA₂)
  have hden_pos : 0 < 1 + 2 * c_tap * γ_bar / (θ + v) := by positivity
  set D : ℝ := heatBathDirichlet μ W g
  set Hsq : ℝ := Measure.gibbs μ W (fun ω ↦ (∑ s : S, cllcFluctAt μ W s g ω) ^ 2)
  have hP_obs : ∀ s : S, Measure.Obs (cllcFluctAt μ W s g) (Kg + Kg) :=
    fun s ↦ obs_fluctAt μ hW s hg
  have hHsq_nn : 0 ≤ Hsq :=
    gibbs_nonneg hW (obs_sq (obs_finset_sum Finset.univ fun s _ ↦ hP_obs s)) (fun _ ↦ sq_nonneg _)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (hP_obs s)) (fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0, mul_zero]; exact hHsq_nn
  · have hni_ip : ∀ s t : S, s ≠ t → NI s t →
        0 ≤ Measure.gibbs μ W (fun ω ↦ cllcFluctAt μ W s g ω * cllcFluctAt μ W t g ω) :=
      fun s t hst hni ↦ (gibbs_commuting_condExp_fluct_eq μ hW s t hg (hni_comm s t hst hni)).2
    have hK := cllc_tapered_frame_averaged_operatorSq μ hW B NI N_int w hA₂ hε_nn
      hw_supp hw_sum2 hw_diff hcov_le hni_symm hdeg_sub hdeg_card hg hni_ip
      Γ_root Q_patch hΓ_obs hQ_obs hΓ_inv hQ_rem_inv hQ_poinc_fib
    set C_sum : ℝ := Measure.gibbs μ W (fun ω ↦
      ∑ s : S, (∑ i : ι, w i s * Γ_root i ω) * (cllcFluctAt μ W s g ω) ^ 2)
    set R_tot : ℝ := ∑ s : S,
      Measure.gibbs μ W (Set.indicator (R_bad s) fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2)
    have hR_nn : 0 ≤ R_tot := Finset.sum_nonneg fun s _ ↦
      gibbs_nonneg hW (obs_indicator_tb (hR_meas s) (obs_sq (hP_obs s))) fun ω ↦ by
        by_cases hω : ω ∈ R_bad s
        · rw [Set.indicator_of_mem hω]; exact sq_nonneg _
        · rw [Set.indicator_of_notMem hω]
    have hC_nn : 0 ≤ C_sum :=
      gibbs_nonneg hW
        (obs_finset_sum Finset.univ fun s _ ↦
          obs_mul (obs_finset_sum Finset.univ fun i _ ↦ obs_smul (w i s) (hΓ_obs i))
            (obs_sq (hP_obs s)))
        fun ω ↦ Finset.sum_nonneg fun s _ ↦
          mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i s) (hΓ_nn i ω))
            (sq_nonneg _)
    -- Lower bound `A₁ * √γ_bar * (D - R_tot) ≤ C_sum`
    have hC_ge : A₁ * Real.sqrt γ_bar * (D - R_tot) ≤ C_sum := by
      have hpt : ∀ ω : S → G,
          ∑ s : S, A₁ * Real.sqrt γ_bar *
            ((cllcFluctAt μ W s g ω) ^ 2 -
              Set.indicator (R_bad s) (fun ω' ↦ (cllcFluctAt μ W s g ω') ^ 2) ω) ≤
          ∑ s : S, (∑ i : ι, w i s * Γ_root i ω) * (cllcFluctAt μ W s g ω) ^ 2 := fun ω ↦ by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        by_cases hω : ω ∈ R_bad s
        · rw [Set.indicator_of_mem hω, sub_self, mul_zero]
          exact mul_nonneg
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i s) (hΓ_nn i ω)) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hω, sub_zero]
          exact mul_le_mul_of_nonneg_right (hframe_good s ω hω) (sq_nonneg _)
      have hg_le := gibbs_mono_tb μ hW
        (obs_finset_sum Finset.univ fun s _ ↦
          obs_smul (A₁ * Real.sqrt γ_bar)
            (obs_sub (obs_sq (hP_obs s)) (obs_indicator_tb (hR_meas s) (obs_sq (hP_obs s)))))
        (obs_finset_sum Finset.univ fun s _ ↦
          obs_mul (obs_finset_sum Finset.univ fun i _ ↦ obs_smul (w i s) (hΓ_obs i))
            (obs_sq (hP_obs s)))
        hpt
      rw [gibbs_finset_sum Finset.univ hW fun s _ ↦
        obs_smul (A₁ * Real.sqrt γ_bar)
          (obs_sub (obs_sq (hP_obs s)) (obs_indicator_tb (hR_meas s) (obs_sq (hP_obs s))))] at hg_le
      have hlhs : (∑ s : S, Measure.gibbs μ W (fun ω ↦ A₁ * Real.sqrt γ_bar *
            ((cllcFluctAt μ W s g ω) ^ 2 -
              Set.indicator (R_bad s) (fun ω' ↦ (cllcFluctAt μ W s g ω') ^ 2) ω))) =
          A₁ * Real.sqrt γ_bar * (D - R_tot) := by
        have h1 : ∀ s : S, Measure.gibbs μ W (fun ω ↦ A₁ * Real.sqrt γ_bar *
              ((cllcFluctAt μ W s g ω) ^ 2 -
                Set.indicator (R_bad s) (fun ω' ↦ (cllcFluctAt μ W s g ω') ^ 2) ω)) =
            A₁ * Real.sqrt γ_bar *
              (Measure.gibbs μ W (fun ω ↦ (cllcFluctAt μ W s g ω) ^ 2) -
                Measure.gibbs μ W
                  (Set.indicator (R_bad s) fun ω' ↦ (cllcFluctAt μ W s g ω') ^ 2)) := fun s ↦ by
          rw [gibbs_smul (A₁ * Real.sqrt γ_bar) W _,
            Measure.gibbs_sub (μ := μ) hW (obs_sq (hP_obs s))
              (obs_indicator_tb (hR_meas s) (obs_sq (hP_obs s)))]
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rfl
      rw [hlhs] at hg_le
      exact hg_le
    -- Unconditional quadratic lower bound `A₁² * γ_bar * D * (D - 2 * R_tot) ≤ C_sum²`
    have hCsq_ge : A₁ ^ 2 * γ_bar * D * (D - 2 * R_tot) ≤ C_sum ^ 2 := by
      rcases le_or_gt (D - R_tot) 0 with hneg | hpos
      · have hle0 : D - 2 * R_tot ≤ 0 := by linarith
        have hlhs_le0 : A₁ ^ 2 * γ_bar * D * (D - 2 * R_tot) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
        exact hlhs_le0.trans (sq_nonneg C_sum)
      · have hnn_lhs : 0 ≤ A₁ * Real.sqrt γ_bar * (D - R_tot) := by positivity
        have hsq1 : (A₁ * Real.sqrt γ_bar * (D - R_tot)) ^ 2 ≤ C_sum ^ 2 :=
          pow_le_pow_left₀ hnn_lhs hC_ge 2
        have hrew : (A₁ * Real.sqrt γ_bar * (D - R_tot)) ^ 2 =
            A₁ ^ 2 * (Real.sqrt γ_bar) ^ 2 * (D ^ 2 - 2 * D * R_tot + R_tot ^ 2) := by ring
        rw [hrew, Real.sq_sqrt hγ_nn] at hsq1
        have hR2_nn : 0 ≤ A₁ ^ 2 * γ_bar * R_tot ^ 2 := by positivity
        nlinarith
    -- Cancel `D > 0` against `hK : C_sum² ≤ n_cov * D * A₂ * (Hsq + ε_tap * D_int * D)`
    have hcomb1 : D * (A₁ ^ 2 * γ_bar * (D - 2 * R_tot)) ≤
        D * ((n_cov : ℝ) * A₂ * (Hsq + ε_tap * (D_int : ℝ) * D)) := by
      have h := hCsq_ge.trans hK
      linarith
    have hcomb2 : A₁ ^ 2 * γ_bar * (D - 2 * R_tot) ≤
        (n_cov : ℝ) * A₂ * (Hsq + ε_tap * (D_int : ℝ) * D) :=
      le_of_mul_le_mul_left hcomb1 hD_pos
    have hnA₂_pos : 0 < (n_cov : ℝ) * A₂ := mul_pos hn_pos_r hA₂
    have hdiv_nA₂ : c_tap * γ_bar * (D - 2 * R_tot) ≤ Hsq + ε_tap * (D_int : ℝ) * D := by
      have hrew : c_tap * γ_bar * (D - 2 * R_tot) =
          (A₁ ^ 2 * γ_bar * (D - 2 * R_tot)) / ((n_cov : ℝ) * A₂) := by
        dsimp [c_tap]; ring
      rw [hrew, div_le_iff₀ hnA₂_pos]
      linarith
    -- Substitute `cllc_gibbs_sum_bad_fluct_le_of_drift` for `R_tot`
    have hdr := cllc_gibbs_sum_bad_fluct_le_of_drift μ hW NI N_int hni_symm hdeg_sub hdeg_card hg
      hni_comm R_bad hR_meas V_esc hV_obs hv_lo hV_ge hθ hv hdrift_R hdrift_all
    have hR_le : R_tot ≤ (Hsq + (2 * (D_int : ℝ) + v) * D) / (θ + v) := by
      rw [le_div_iff₀ hθv_pos]
      have hdr' : (θ + v) * R_tot ≤ Hsq + (2 * (D_int : ℝ) + v) * D := hdr
      linarith
    have hm_R := mul_le_mul_of_nonneg_left hR_le (show 0 ≤ 2 * c_tap * γ_bar by positivity)
    have hlin : (c_tap * γ_bar * (1 - 2 * (2 * (D_int : ℝ) + v) / (θ + v)) -
          ε_tap * (D_int : ℝ)) * D ≤
        (1 + 2 * c_tap * γ_bar / (θ + v)) * Hsq := by
      have hcalc : 2 * c_tap * γ_bar * ((Hsq + (2 * (D_int : ℝ) + v) * D) / (θ + v)) =
          (2 * c_tap * γ_bar / (θ + v)) * Hsq +
            c_tap * γ_bar * (2 * (2 * (D_int : ℝ) + v) / (θ + v)) * D := by
        field_simp [hθv_pos.ne']
      rw [hcalc] at hm_R
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos, mul_comm Hsq _]
    exact hlin

end CLLC3a

noncomputable section CLLC3b

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.CutSlabHeatBathCrossover4D

/-! ## Section 3: Radius-`r` Block-Projector `Lemma E` Glass-Unfreezing Reduction (`#183` §2) -/

private lemma gibbs_mono_blk
    {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (hle : ∀ ω, f ω ≤ g ω) :
    Measure.gibbs μ W f ≤ Measure.gibbs μ W g := by
  let _ : DecidableEq S := Classical.decEq S
  have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hg hf) (fun ω ↦ sub_nonneg.mpr (hle ω))
  rw [Measure.gibbs_sub (μ := μ) hW hg hf] at hnn
  linarith

/-- **Abstract Radius-`r` Block-Projector `Lemma E` (`block_projector_escape_drift_le` —
    `#183` Item 2 `ΥΠΕΡΑΓΩΓΗ` Glass-Radius Upgrade):**
    Let `J` index any finite family of bounded-radius block conditional expectations `E_blk j`
    (e.g. 2-link corners, 4-link plaquettes, or radius-2 balls `S_j ⊆ S` unfreezing single-link
    saddle glasses on `SU(2)`) satisfying:
    1. Self-adjointness & idempotence in `Measure.gibbs μ W`:
       `E_W[E_blk j f * h] = E_W[E_blk j f * E_blk j h]`,
    2. Conditional Cauchy–Schwarz `(E_blk j h)² ≤ (E_blk j V) * E_blk j (h² / V)` for positive `V`
       (`0 < v_lo ≤ V ω`).
    Then `E_W[((∑_j (V - E_blk j V)) / V) * h²] ≤ ∑_j E_W[(h - E_blk j h)²]`, and if the block
    Dirichlet form compares at the crossover window via `∑_j E_W[(h - E_blk j h)²] ≤
    κ_loc * heatBathDirichlet μ W h` (`0 < κ_loc`), any bad set `R` with block drift `≥ θ_blk`
    (`≥ -v_blk` everywhere) satisfies
    `(θ_blk + v_blk) * E_W[1_R * h²] ≤ κ_loc * heatBathDirichlet μ W h + v_blk * E_W[h²]`. -/
theorem block_projector_escape_drift_le
    {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (E_blk : J → ((S → G) → ℝ) → (S → G) → ℝ)
    {V h : (S → G) → ℝ} {KV Kh v_lo : ℝ}
    (hV : Measure.Obs V KV) (hv_lo : 0 < v_lo) (hV_ge : ∀ ω, v_lo ≤ V ω)
    (hh : Measure.Obs h Kh)
    {KE_V KE_h KE_q : ℝ}
    (hEV_obs : ∀ j : J, Measure.Obs (E_blk j V) KE_V)
    (hEh_obs : ∀ j : J, Measure.Obs (E_blk j h) KE_h)
    (hEq_obs : ∀ j : J, Measure.Obs (E_blk j (fun ω ↦ (h ω) ^ 2 / V ω)) KE_q)
    (hsa_hh : ∀ j : J,
      Measure.gibbs μ W (fun ω ↦ E_blk j h ω * h ω) =
        Measure.gibbs μ W (fun ω ↦ (E_blk j h ω) ^ 2))
    (hsa_Vq : ∀ j : J,
      Measure.gibbs μ W (fun ω ↦ E_blk j V ω * E_blk j (fun ω' ↦ (h ω') ^ 2 / V ω') ω) =
        Measure.gibbs μ W (fun ω ↦ E_blk j V ω * ((h ω) ^ 2 / V ω)))
    (hcs_blk : ∀ (j : J) (ω : S → G),
      (E_blk j h ω) ^ 2 ≤ E_blk j V ω * E_blk j (fun ω' ↦ (h ω') ^ 2 / V ω') ω) :
    Measure.gibbs μ W (fun ω ↦ ((∑ j : J, (V ω - E_blk j V ω)) / V ω) * (h ω) ^ 2) ≤
      ∑ j : J, Measure.gibbs μ W (fun ω ↦ (h ω - E_blk j h ω) ^ 2) ∧
    ∀ {R : Set (S → G)} (_hR : MeasurableSet R) {θ_blk v_blk κ_loc : ℝ},
      0 ≤ v_blk → 0 ≤ κ_loc →
      (∀ ω ∈ R, θ_blk ≤ (∑ j : J, (V ω - E_blk j V ω)) / V ω) →
      (∀ ω : S → G, -v_blk ≤ (∑ j : J, (V ω - E_blk j V ω)) / V ω) →
      (∑ j : J, Measure.gibbs μ W (fun ω ↦ (h ω - E_blk j h ω) ^ 2)) ≤
        κ_loc * heatBathDirichlet μ W h →
      (θ_blk + v_blk) * Measure.gibbs μ W (Set.indicator R fun ω ↦ (h ω) ^ 2) ≤
        κ_loc * heatBathDirichlet μ W h + v_blk * Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2) := by
  have hh2 : Measure.Obs (fun ω ↦ (h ω) ^ 2) (Kh * Kh) := obs_sq hh
  have hh2_nn : 0 ≤ Kh * Kh := (abs_nonneg _).trans (hh2.bd (Classical.arbitrary (S → G)))
  have hquot : Measure.Obs (fun ω ↦ (h ω) ^ 2 / V ω) ((Kh * Kh) / v_lo) := by
    refine ⟨hh2.meas.div hV.meas, fun ω ↦ ?_⟩
    have hVp : 0 < V ω := lt_of_lt_of_le hv_lo (hV_ge ω)
    rw [abs_div, abs_of_pos hVp]
    exact div_le_div₀ hh2_nn (hh2.bd ω) hv_lo (hV_ge ω)
  have hsingle : ∀ j : J,
      Measure.gibbs μ W (fun ω ↦ ((V ω - E_blk j V ω) / V ω) * (h ω) ^ 2) ≤
        Measure.gibbs μ W (fun ω ↦ (h ω - E_blk j h ω) ^ 2) := fun j ↦ by
    have hcs_g := (gibbs_mono_blk μ hW (obs_sq (hEh_obs j))
      (obs_mul (hEV_obs j) (hEq_obs j)) (hcs_blk j)).trans_eq (hsa_Vq j)
    have hproj : Measure.gibbs μ W (fun ω ↦ (h ω - E_blk j h ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2) -
          Measure.gibbs μ W (fun ω ↦ (E_blk j h ω) ^ 2) := by
      have hexp : (fun ω ↦ (h ω - E_blk j h ω) ^ 2) =
          fun ω ↦ ((h ω) ^ 2 + (-2) * (E_blk j h ω * h ω)) + (E_blk j h ω) ^ 2 :=
        funext fun _ ↦ by ring
      rw [hexp,
        gibbs_add hW (obs_add hh2 (obs_smul (-2) (obs_mul (hEh_obs j) hh))) (obs_sq (hEh_obs j)),
        gibbs_add hW hh2 (obs_smul (-2) (obs_mul (hEh_obs j) hh)),
        gibbs_smul (-2) W _, hsa_hh j]
      ring
    have hlhs : Measure.gibbs μ W (fun ω ↦ ((V ω - E_blk j V ω) / V ω) * (h ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2) -
          Measure.gibbs μ W (fun ω ↦ E_blk j V ω * ((h ω) ^ 2 / V ω)) := by
      have hpt : (fun ω ↦ ((V ω - E_blk j V ω) / V ω) * (h ω) ^ 2) =
          fun ω ↦ (h ω) ^ 2 - E_blk j V ω * ((h ω) ^ 2 / V ω) := by
        funext ω
        have hV_ne : V ω ≠ 0 := (lt_of_lt_of_le hv_lo (hV_ge ω)).ne'
        field_simp [hV_ne]
      rw [hpt, Measure.gibbs_sub (μ := μ) hW hh2 (obs_mul (hEV_obs j) hquot)]
    linarith
  have hdiv_obs : ∀ j : J, Measure.Obs (fun ω ↦ (V ω - E_blk j V ω) / V ω)
      ((KV + KE_V) / v_lo) := fun j ↦ by
    have hsub := obs_sub hV (hEV_obs j)
    have hsub_nn : 0 ≤ KV + KE_V := (abs_nonneg _).trans (hsub.bd (Classical.arbitrary (S → G)))
    refine ⟨hsub.meas.div hV.meas, fun ω ↦ ?_⟩
    have hVp : 0 < V ω := lt_of_lt_of_le hv_lo (hV_ge ω)
    rw [abs_div, abs_of_pos hVp]
    exact div_le_div₀ hsub_nn (hsub.bd ω) hv_lo (hV_ge ω)
  have hsum_le : Measure.gibbs μ W
      (fun ω ↦ ((∑ j : J, (V ω - E_blk j V ω)) / V ω) * (h ω) ^ 2) ≤
      ∑ j : J, Measure.gibbs μ W (fun ω ↦ (h ω - E_blk j h ω) ^ 2) := by
    have hpt : (fun ω ↦ ((∑ j : J, (V ω - E_blk j V ω)) / V ω) * (h ω) ^ 2) =
        fun ω ↦ ∑ j : J, ((V ω - E_blk j V ω) / V ω) * (h ω) ^ 2 := by
      funext ω; rw [Finset.sum_div, Finset.sum_mul]
    rw [hpt, gibbs_finset_sum Finset.univ hW fun j _ ↦ obs_mul (hdiv_obs j) hh2]
    exact Finset.sum_le_sum fun j _ ↦ hsingle j
  refine ⟨hsum_le, fun {R} hR {θ_blk v_blk κ_loc} _hv _hκ hdr_R hdr_all hcomp ↦ ?_⟩
  have hind_obs : Measure.Obs (Set.indicator R fun ω ↦ (h ω) ^ 2) (Kh * Kh) := by
    refine ⟨hh2.meas.indicator hR, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ R
    · rw [Set.indicator_of_mem hω]; exact hh2.bd ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact hh2_nn
  have htot_div_obs : Measure.Obs (fun ω ↦ (∑ j : J, (V ω - E_blk j V ω)) / V ω)
      (∑ _j : J, (KV + KE_V) / v_lo) := by
    have hs := obs_finset_sum Finset.univ fun j _ ↦ hdiv_obs j
    refine ⟨?_, fun ω ↦ ?_⟩
    · have hp : (fun ω ↦ (∑ j : J, (V ω - E_blk j V ω)) / V ω) =
          fun ω ↦ ∑ j : J, (V ω - E_blk j V ω) / V ω := funext fun _ ↦ Finset.sum_div _ _ _
      rw [hp]; exact hs.meas
    · rw [Finset.sum_div]; exact hs.bd ω
  have hlow_pt : ∀ ω : S → G,
      (θ_blk + v_blk) * Set.indicator R (fun ω' ↦ (h ω') ^ 2) ω - v_blk * (h ω) ^ 2 ≤
        ((∑ j : J, (V ω - E_blk j V ω)) / V ω) * (h ω) ^ 2 := fun ω ↦ by
    have hsq_nn : 0 ≤ (h ω) ^ 2 := sq_nonneg _
    by_cases hω : ω ∈ R
    · rw [Set.indicator_of_mem hω]
      have hm := mul_le_mul_of_nonneg_right (hdr_R ω hω) hsq_nn
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, zero_sub]
      have hm := mul_le_mul_of_nonneg_right (hdr_all ω) hsq_nn
      linarith
  have hlow_g := gibbs_mono_blk μ hW
    (obs_sub (obs_smul (θ_blk + v_blk) hind_obs) (obs_smul v_blk hh2))
    (obs_mul htot_div_obs hh2) hlow_pt
  rw [Measure.gibbs_sub (μ := μ) hW (obs_smul (θ_blk + v_blk) hind_obs) (obs_smul v_blk hh2),
    gibbs_smul (θ_blk + v_blk) W _, gibbs_smul v_blk W _] at hlow_g
  linarith [hlow_g.trans (hsum_le.trans hcomp)]

/-- **Barta Dirichlet Eigenvalue Lower Bound (`barta_block_dirichlet_ge_of_supported` —
    `Reading Log §57.3`):**
    If `h` vanishes outside `R` (`∀ ω, ω ∉ R → h ω = 0`) and `(∑_j (V - E_blk j V)) / V ≥ θ_blk`
    on `R`, then `θ_blk * E_W[h²] ≤ ∑_j E_W[(h - E_blk j h)²]` (hence `θ_blk ≤ λ_D(R)` for both
    single-link and block heat-bath Dirichlet forms, with zero global `-v_blk` assumption). -/
theorem barta_block_dirichlet_ge_of_supported
    {S J : Type*} [Fintype S] [Fintype J]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (E_blk : J → ((S → G) → ℝ) → (S → G) → ℝ)
    {V h : (S → G) → ℝ} {KV Kh v_lo : ℝ}
    (hV : Measure.Obs V KV) (hv_lo : 0 < v_lo) (hV_ge : ∀ ω, v_lo ≤ V ω)
    (hh : Measure.Obs h Kh)
    {KE_V KE_h KE_q : ℝ}
    (hEV_obs : ∀ j : J, Measure.Obs (E_blk j V) KE_V)
    (hEh_obs : ∀ j : J, Measure.Obs (E_blk j h) KE_h)
    (hEq_obs : ∀ j : J, Measure.Obs (E_blk j (fun ω ↦ (h ω) ^ 2 / V ω)) KE_q)
    (hsa_hh : ∀ j : J,
      Measure.gibbs μ W (fun ω ↦ E_blk j h ω * h ω) =
        Measure.gibbs μ W (fun ω ↦ (E_blk j h ω) ^ 2))
    (hsa_Vq : ∀ j : J,
      Measure.gibbs μ W (fun ω ↦ E_blk j V ω * E_blk j (fun ω' ↦ (h ω') ^ 2 / V ω') ω) =
        Measure.gibbs μ W (fun ω ↦ E_blk j V ω * ((h ω) ^ 2 / V ω)))
    (hcs_blk : ∀ (j : J) (ω : S → G),
      (E_blk j h ω) ^ 2 ≤ E_blk j V ω * E_blk j (fun ω' ↦ (h ω') ^ 2 / V ω') ω)
    {R : Set (S → G)} {θ_blk : ℝ}
    (hsupp : ∀ ω : S → G, ω ∉ R → h ω = 0)
    (hdr_R : ∀ ω ∈ R, θ_blk ≤ (∑ j : J, (V ω - E_blk j V ω)) / V ω) :
    θ_blk * Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2) ≤
      ∑ j : J, Measure.gibbs μ W (fun ω ↦ (h ω - E_blk j h ω) ^ 2) := by
  classical
  have hE := (block_projector_escape_drift_le μ hW E_blk hV hv_lo hV_ge hh
    hEV_obs hEh_obs hEq_obs hsa_hh hsa_Vq hcs_blk).1
  have hh2 : Measure.Obs (fun ω ↦ (h ω) ^ 2) (Kh * Kh) := obs_sq hh
  have hdiv_obs : ∀ j : J, Measure.Obs (fun ω ↦ (V ω - E_blk j V ω) / V ω)
      ((KV + KE_V) / v_lo) := fun j ↦ by
    have hsub := obs_sub hV (hEV_obs j)
    have hsub_nn : 0 ≤ KV + KE_V := (abs_nonneg _).trans (hsub.bd (Classical.arbitrary (S → G)))
    refine ⟨hsub.meas.div hV.meas, fun ω ↦ ?_⟩
    have hVp : 0 < V ω := lt_of_lt_of_le hv_lo (hV_ge ω)
    rw [abs_div, abs_of_pos hVp]
    exact div_le_div₀ hsub_nn (hsub.bd ω) hv_lo (hV_ge ω)
  have htot_div_obs : Measure.Obs (fun ω ↦ (∑ j : J, (V ω - E_blk j V ω)) / V ω)
      (∑ _j : J, (KV + KE_V) / v_lo) := by
    have hs := obs_finset_sum Finset.univ fun j _ ↦ hdiv_obs j
    refine ⟨?_, fun ω ↦ ?_⟩
    · have hp : (fun ω ↦ (∑ j : J, (V ω - E_blk j V ω)) / V ω) =
          fun ω ↦ ∑ j : J, (V ω - E_blk j V ω) / V ω := funext fun _ ↦ Finset.sum_div _ _ _
      rw [hp]; exact hs.meas
    · rw [Finset.sum_div]; exact hs.bd ω
  have hpt : ∀ ω : S → G,
      θ_blk * (h ω) ^ 2 ≤ ((∑ j : J, (V ω - E_blk j V ω)) / V ω) * (h ω) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ R
    · exact mul_le_mul_of_nonneg_right (hdr_R ω hω) (sq_nonneg _)
    · rw [hsupp ω hω, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hmono := gibbs_mono_blk μ hW (obs_smul θ_blk hh2) (obs_mul htot_div_obs hh2) hpt
  rw [gibbs_smul θ_blk W _] at hmono
  exact hmono.trans hE

end CLLC3b

noncomputable section CLLC3c

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.UnboundedCold
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-- **Abstract Discrete First-Crossing Lemma (`first_crossing_from_top_of_bounded_step`):**
    If one step from any state above `β_target` lowers `β_val` by `[c_lo, c_hi]` with
    `0 < c_lo` and `c_hi ≤ β_target - β_floor`, then starting from any `S₀` with `Inv 0 S₀` and
    `β_target < β_val S₀`, there exist `1 ≤ m ≤ ⌊(β_val S₀ - β_target) / c_lo⌋₊ + 1` and `S_exit`
    satisfying `Inv m S_exit` and `β_floor ≤ β_val S_exit ≤ β_target`. -/
theorem first_crossing_from_top_of_bounded_step
    {State : Type*} (β_val : State → ℝ) (Inv : ℕ → State → Prop)
    {β_floor β_target c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hchi_win : c_hi ≤ β_target - β_floor)
    (hstep : ∀ (k : ℕ) (S : State), Inv k S → β_target < β_val S →
      ∃ S' : State, Inv (k + 1) S' ∧
        c_lo ≤ β_val S - β_val S' ∧ β_val S - β_val S' ≤ c_hi)
    (S₀ : State) (hInv₀ : Inv 0 S₀) (hgt₀ : β_target < β_val S₀) :
    ∃ (m : ℕ) (S_exit : State),
      1 ≤ m ∧
      m ≤ Nat.floor ((β_val S₀ - β_target) / c_lo) + 1 ∧
      Inv m S_exit ∧
      β_floor ≤ β_val S_exit ∧
      β_val S_exit ≤ β_target := by
  have hind : ∀ (N : ℕ) (k : ℕ) (S : State),
      Inv k S → β_target < β_val S →
      β_val S - β_target < ((N + 1 : ℕ) : ℝ) * c_lo →
      ∃ (j : ℕ) (S_exit : State),
        1 ≤ j ∧ j ≤ N + 1 ∧ Inv (k + j) S_exit ∧
        β_floor ≤ β_val S_exit ∧ β_val S_exit ≤ β_target := by
    intro N
    induction N with
    | zero =>
        intro k S hInv hgt hlt
        obtain ⟨S', hInv', hlo', hhi'⟩ := hstep k S hInv hgt
        have h1 : ((0 + 1 : ℕ) : ℝ) * c_lo = c_lo := by norm_num
        rw [h1] at hlt
        refine ⟨1, S', le_rfl, le_rfl, hInv', by linarith, by linarith⟩
    | succ N ih =>
        intro k S hInv hgt hlt
        obtain ⟨S', hInv', hlo', hhi'⟩ := hstep k S hInv hgt
        rcases le_or_gt (β_val S') β_target with hle' | hgt'
        · exact ⟨1, S', le_rfl, by omega, hInv', by linarith, hle'⟩
        · have hlt' : β_val S' - β_target < ((N + 1 : ℕ) : ℝ) * c_lo := by
            have hcast : ((N + 1 + 1 : ℕ) : ℝ) * c_lo =
                ((N + 1 : ℕ) : ℝ) * c_lo + c_lo := by push_cast; ring
            linarith
          obtain ⟨j', S_exit, hj1, hj_le, hInv_ex, hfl_ex, hhi_ex⟩ :=
            ih (k + 1) S' hInv' hgt' hlt'
          refine ⟨j' + 1, S_exit, by omega, by omega, ?_, hfl_ex, hhi_ex⟩
          have heq : k + (j' + 1) = (k + 1) + j' := by omega
          rwa [heq]
  let N₀ := Nat.floor ((β_val S₀ - β_target) / c_lo)
  have hdiv_lt : (β_val S₀ - β_target) / c_lo < ((N₀ + 1 : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((β_val S₀ - β_target) / c_lo)
    exact_mod_cast h1
  have hlt₀ : β_val S₀ - β_target < ((N₀ + 1 : ℕ) : ℝ) * c_lo :=
    (div_lt_iff₀ hc_lo).mp hdiv_lt
  obtain ⟨m, S_exit, hm1, hm_le, hInv_m, hfl, hhi⟩ := hind N₀ 0 S₀ hInv₀ hgt₀ hlt₀
  rw [zero_add] at hInv_m
  exact ⟨m, S_exit, hm1, hm_le, hInv_m, hfl, hhi⟩

private instance instNeZeroTwoPowMul {M₀ : ℕ} [NeZero M₀] (k : ℕ) :
    NeZero (2 ^ k * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)) (NeZero.ne M₀)⟩

/-- **Scale-Halving First-Crossing Lemma (`first_crossing_scale_halving_from_bare`):**
    Handles torus-side-indexed witness families `Family L` (`2 * L → L`): starting on `2 ^ N * M₀`
    at `N := ⌊(β_bare - β_target) / c_lo⌋₊ + 1` (`β_target < β_bare`), first crossing hits at step
    `1 ≤ m ≤ N` on coarse side `L_exit := 2 ^ (N - m) * M₀ ≥ M₀` with `2 ^ m * L_exit = 2 ^ N * M₀`
    and `β_floor ≤ β_val S_exit ≤ β_target`. -/
theorem first_crossing_scale_halving_from_bare
    {M₀ : ℕ} [NeZero M₀]
    (Family : ∀ L : ℕ, [NeZero L] → Type*)
    (β_val : ∀ {L : ℕ} [NeZero L], Family L → ℝ)
    (Inv : ∀ (L : ℕ) [NeZero L], ℕ → Family L → Prop)
    {β_floor β_target c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hchi_win : c_hi ≤ β_target - β_floor)
    (hstep : ∀ {L : ℕ} [_iL : NeZero L] (_hL : M₀ ≤ L) (k : ℕ)
      (S : @Family (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩),
      @Inv (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ k S →
      β_target < @β_val (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ S →
      ∃ S' : Family L, Inv L (k + 1) S' ∧
        c_lo ≤ @β_val (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ S - β_val S' ∧
        @β_val (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ S - β_val S' ≤ c_hi)
    {β_bare : ℝ} (hgt_bare : β_target < β_bare)
    (S₀ : Family (2 ^ (Nat.floor ((β_bare - β_target) / c_lo) + 1) * M₀))
    (hInv₀ : Inv (2 ^ (Nat.floor ((β_bare - β_target) / c_lo) + 1) * M₀) 0 S₀)
    (hβ₀ : β_val S₀ = β_bare) :
    let N := Nat.floor ((β_bare - β_target) / c_lo) + 1
    ∃ (m : ℕ), ∃ (_hm_le : m ≤ N),
      1 ≤ m ∧
      M₀ ≤ 2 ^ (N - m) * M₀ ∧
      2 ^ m * (2 ^ (N - m) * M₀) = 2 ^ N * M₀ ∧
      ∃ S_exit : Family (2 ^ (N - m) * M₀),
        Inv (2 ^ (N - m) * M₀) m S_exit ∧
        β_floor ≤ β_val S_exit ∧
        β_val S_exit ≤ β_target := by
  intro N
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hcast_step : ∀ {a L : ℕ} [ia : NeZero a] [iL : NeZero L],
      a = 2 * L → M₀ ≤ L → ∀ (k : ℕ) (S : Family a),
      Inv a k S → β_target < β_val S →
      ∃ S' : Family L, Inv L (k + 1) S' ∧
        c_lo ≤ β_val S - β_val S' ∧ β_val S - β_val S' ≤ c_hi := by
    intro a L ia iL ha hL k S hInv hgt
    subst ha
    have hi : ia = ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ := Subsingleton.elim _ _
    subst hi
    exact hstep hL k S hInv hgt
  have hcast_exit : ∀ {a b : ℕ} [ia : NeZero a] [ib : NeZero b],
      a = b → ∀ (m_step : ℕ) (S : Family a),
      Inv a m_step S → β_floor ≤ β_val S → β_val S ≤ β_target →
      ∃ S' : Family b, Inv b m_step S' ∧ β_floor ≤ β_val S' ∧ β_val S' ≤ β_target := by
    intro a b ia ib hab m_step S hInv hfl hhi
    subst hab
    have hi : ia = ib := Subsingleton.elim _ _
    subst hi
    exact ⟨S, hInv, hfl, hhi⟩
  -- Induction on remaining fuel `R : ℕ` for `S : Family (2 ^ (R + 1) * M₀)`
  have hind : ∀ (R : ℕ) (k : ℕ) (S : Family (2 ^ (R + 1) * M₀)),
      Inv (2 ^ (R + 1) * M₀) k S →
      β_target < β_val S →
      β_val S - β_target < ((R + 1 : ℕ) : ℝ) * c_lo →
      ∃ (j : ℕ), ∃ (_hj_le : j ≤ R + 1),
        1 ≤ j ∧
        ∃ S_exit : Family (2 ^ (R + 1 - j) * M₀),
          Inv (2 ^ (R + 1 - j) * M₀) (k + j) S_exit ∧
          β_floor ≤ β_val S_exit ∧
          β_val S_exit ≤ β_target := by
    intro R
    induction R with
    | zero =>
        intro k S hInv hgt hlt
        let L : ℕ := 2 ^ 0 * M₀
        have hpow1 : 2 ^ (0 + 1) * M₀ = 2 * L := by dsimp [L]; ring
        have hL_ge : M₀ ≤ L := by dsimp [L]; omega
        obtain ⟨S', hInv', hlo', hhi'⟩ := hcast_step hpow1 hL_ge k S hInv hgt
        have h1 : ((0 + 1 : ℕ) : ℝ) * c_lo = c_lo := by norm_num
        rw [h1] at hlt
        exact ⟨1, le_rfl, le_rfl, S', hInv', by linarith, by linarith⟩
    | succ R ih =>
        intro k S hInv hgt hlt
        let L : ℕ := 2 ^ (R + 1) * M₀
        have hL_ge : M₀ ≤ L := Nat.le_mul_of_pos_left M₀ (Nat.two_pow_pos (R + 1))
        have hpow_succ : 2 ^ (R + 1 + 1) * M₀ = 2 * L := by
          dsimp [L]; rw [Nat.pow_succ']; ring
        obtain ⟨S', hInv', hlo', hhi'⟩ := hcast_step hpow_succ hL_ge k S hInv hgt
        rcases le_or_gt (β_val S') β_target with hle' | hgt'
        · have heq1 : 2 ^ (R + 1) * M₀ = 2 ^ (R + 1 + 1 - 1) * M₀ := by congr 2
          exact ⟨1, by omega, le_rfl, hcast_exit heq1 (k + 1) S' hInv' (by linarith) hle'⟩
        · have hlt' : β_val S' - β_target < ((R + 1 : ℕ) : ℝ) * c_lo := by
            have hcast : ((R + 1 + 1 : ℕ) : ℝ) * c_lo =
                ((R + 1 : ℕ) : ℝ) * c_lo + c_lo := by push_cast; ring
            linarith
          obtain ⟨j', hj'_le, hj'1, S_exit, hInv_ex, hfl_ex, hhi_ex⟩ :=
            ih (k + 1) S' hInv' hgt' hlt'
          have heq_sub : 2 ^ (R + 1 - j') * M₀ = 2 ^ (R + 1 + 1 - (j' + 1)) * M₀ := by
            congr 2; omega
          have hk_eq : k + (j' + 1) = (k + 1) + j' := by omega
          rw [← hk_eq] at hInv_ex
          exact ⟨j' + 1, by omega, by omega,
            hcast_exit heq_sub (k + (j' + 1)) S_exit hInv_ex hfl_ex hhi_ex⟩
  let R₀ := Nat.floor ((β_bare - β_target) / c_lo)
  have hN_eq : N = R₀ + 1 := rfl
  have hdiv_lt : (β_bare - β_target) / c_lo < ((R₀ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one ((β_bare - β_target) / c_lo)
  have hlt₀ : β_val S₀ - β_target < ((R₀ + 1 : ℕ) : ℝ) * c_lo := by
    rw [hβ₀]; exact (div_lt_iff₀ hc_lo).mp hdiv_lt
  have hgt_S₀ : β_target < β_val S₀ := by rwa [hβ₀]
  obtain ⟨m, hm_le, hm1, S_exit, hInv_m, hfl, hhi⟩ := hind R₀ 0 S₀ hInv₀ hgt_S₀ hlt₀
  rw [zero_add] at hInv_m
  have hM_le : M₀ ≤ 2 ^ (N - m) * M₀ :=
    Nat.le_mul_of_pos_left M₀ (Nat.two_pow_pos (N - m))
  have hmul_pow : 2 ^ m * (2 ^ (N - m) * M₀) = 2 ^ N * M₀ := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hm_le]
  exact ⟨m, hm_le, hm1, hM_le, hmul_pow, S_exit, hInv_m, hfl, hhi⟩

/-- **Schedule-Free & Continuity-Free `(UNB)` Closing Weld
    (`unboundedCold_of_scaleHalving_firstCrossing_and_exitCold`):**
    Formalizes `Reading Log §54.8(1)` (`#173` Item 2(a)) directly on `CoupledL1SchurTheory`:
    if every bare coupling `β > max 0 β_target` initializes a witness on `2 ^ N * M₀`, every witness
    above `β_target` on `2 * L` (`M₀ ≤ L`) blocks in one step to `L` with `β_eff` drop in
    `[c_lo, c_hi]` (`0 < c_lo`, `c_hi ≤ β_target - β_floor`), and every witness in the exit window
    `[β_floor, β_target]` at any `L_exit ≥ M₀` has `theoryDefect ≤ 1 / 80`, then:
    1. For every `β > max 0 β_target`, the box `2 ^ (⌊(β - β_target) / c_lo⌋₊ + 1) * M₀` is cold
       (`swapDefect4D G F.wilsonPlaq β ... ≤ 1 / 80`);
    2. `UnboundedCold (swapDefect4D G F.wilsonPlaq)` holds with **zero 2-loop schedule and zero IVT
       continuity**! -/
theorem unboundedCold_of_scaleHalving_firstCrossing_and_exitCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ : ℕ} [NeZero M₀]
    (Tube : ∀ {L : ℕ} [NeZero L], CoupledL1SchurTheory G r₀ L → Prop)
    {β_floor β_target c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hchi_win : c_hi ≤ β_target - β_floor)
    (hinit : ∀ {β : ℝ} (_hβ : max 0 β_target < β) (N : ℕ),
      ∃ T₀ : CoupledL1SchurTheory G r₀ (2 ^ N * M₀),
        Tube T₀ ∧
        T₀.s_plaq = F.wilsonPlaq ∧
        T₀.β_bare = β ∧
        T₀.β_eff = β ∧
        T₀.sharpnesses.length = 0)
    (hstep : ∀ {L : ℕ} [_iL : NeZero L] (_hL : M₀ ≤ L)
      (T : @CoupledL1SchurTheory G _ _ _ _ _ _ _ _ r₀ (2 * L)
        ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩),
      @Tube (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ T →
      T.s_plaq = F.wilsonPlaq →
      β_target < T.β_eff →
      ∃ T' : CoupledL1SchurTheory G r₀ L,
        Tube T' ∧
        T'.s_plaq = F.wilsonPlaq ∧
        T'.β_bare = T.β_bare ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        c_lo ≤ T.β_eff - T'.β_eff ∧
        T.β_eff - T'.β_eff ≤ c_hi)
    (hexit_cold : ∀ {L_exit : ℕ} [NeZero L_exit] (_hL : M₀ ≤ L_exit)
      (T_ex : CoupledL1SchurTheory G r₀ L_exit),
      Tube T_ex →
      T_ex.s_plaq = F.wilsonPlaq →
      β_floor ≤ T_ex.β_eff →
      T_ex.β_eff ≤ β_target →
      theoryDefect G T_ex.sideTheory L_exit ≤ 1 / 80) :
    (∀ {β : ℝ}, max 0 β_target < β →
      let N := Nat.floor ((β - β_target) / c_lo) + 1
      swapDefect4D G F.wilsonPlaq β (2 ^ N * M₀) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have hcold_above : ∀ {β : ℝ}, max 0 β_target < β →
      let N := Nat.floor ((β - β_target) / c_lo) + 1
      swapDefect4D G F.wilsonPlaq β (2 ^ N * M₀) ≤ 1 / 80 := by
    intro β hβ_max N
    have hβ_nn : 0 ≤ β := ((le_max_left 0 β_target).trans hβ_max.le)
    have hβ_gt : β_target < β := lt_of_le_of_lt (le_max_right 0 β_target) hβ_max
    let Inv (L : ℕ) [NeZero L] (k : ℕ) (T : CoupledL1SchurTheory G r₀ L) : Prop :=
      Tube T ∧
      T.s_plaq = F.wilsonPlaq ∧
      T.β_bare = β ∧
      T.sharpnesses.length = k
    obtain ⟨T₀, hT₀_tube, hT₀_s, hT₀_bare, hT₀_eff, hT₀_len⟩ := hinit hβ_max N
    have hInv₀ : Inv (2 ^ N * M₀) 0 T₀ := ⟨hT₀_tube, hT₀_s, hT₀_bare, hT₀_len⟩
    have hstep_inv : ∀ {L : ℕ} [iL : NeZero L] (_hL : M₀ ≤ L) (k : ℕ)
        (T : @CoupledL1SchurTheory G _ _ _ _ _ _ _ _ r₀ (2 * L)
          ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩),
        @Inv (2 * L) ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩ k T →
        β_target < T.β_eff →
        ∃ T' : CoupledL1SchurTheory G r₀ L,
          Inv L (k + 1) T' ∧ c_lo ≤ T.β_eff - T'.β_eff ∧ T.β_eff - T'.β_eff ≤ c_hi := by
      intro L iL hL k T ⟨hTt, hTs, hTb, hTlen⟩ hgt
      obtain ⟨T', hT't, hT's, hT'b, hT'len, hlo, hhi⟩ := hstep hL T hTt hTs hgt
      exact ⟨T', ⟨hT't, hT's, hT'b.trans hTb, hT'len.trans (congrArg (· + 1) hTlen)⟩, hlo, hhi⟩
    obtain ⟨m, hm_le, _hm1, hL_ge, hmul_eq, T_ex, hInv_ex, hfl_ex, hhi_ex⟩ :=
      first_crossing_scale_halving_from_bare (M₀ := M₀)
        (fun L _ ↦ CoupledL1SchurTheory G r₀ L)
        (fun T ↦ T.β_eff) Inv hc_lo hchi_win hstep_inv hβ_gt T₀ hInv₀ hT₀_eff
    rcases hInv_ex with ⟨hEx_tube, hEx_s, hEx_b, hEx_len⟩
    set L_exit := 2 ^ (N - m) * M₀
    have hdef_ex : theoryDefect G T_ex.sideTheory L_exit ≤ 1 / 80 :=
      hexit_cold hL_ge T_ex hEx_tube hEx_s hfl_ex hhi_ex
    have _ : NeZero (2 ^ T_ex.sharpnesses.length * L_exit) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne L_exit)⟩
    have hdef_eq : theoryDefect G T_ex.sideTheory L_exit =
        swapDefect4D G F.wilsonPlaq β (2 ^ N * M₀) := by
      rw [T_ex.hpush, theoryDefect_blockAlong G T_ex.hs_cont T_ex.sharpnesses
        (wilsonTheory G T_ex.hs_cont T_ex.β_bare) L_exit,
        theoryDefect_wilsonTheory G T_ex.hs_cont T_ex.hβ_bare
          (2 ^ T_ex.sharpnesses.length * L_exit),
        hEx_s, hEx_b, hEx_len, hmul_eq]
    rwa [← hdef_eq]
  refine ⟨hcold_above, fun B ↦ ?_⟩
  let β := max B (max 0 β_target) + 1
  have hB_le : B ≤ β := by dsimp [β]; linarith [le_max_left B (max 0 β_target)]
  have hmax_lt : max 0 β_target < β := by dsimp [β]; linarith [le_max_right B (max 0 β_target)]
  let N := Nat.floor ((β - β_target) / c_lo) + 1
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hpos_side : 0 < 2 ^ N * M₀ := Nat.mul_pos (Nat.two_pow_pos N) hM₀_pos
  exact ⟨β, hB_le, 2 ^ N * M₀, hpos_side, hcold_above hmax_lt⟩


end CLLC3c

noncomputable section CLLC4

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.QuotientCoverAndUVEquiv4D

/-- **Pointwise-Lattice Upgrade of `MCD3c`
    (`curvQuad_channelState_symmetries_of_pointwise_lattice`):**
    Transfers pointwise finite-torus Riemann index symmetries of
    `latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l))` to the continuum
    GNS `mcGNSChannelState`, with **zero `c_curvQuad_sub = 0` requirement** (hence compatible with
    vacuum-tadpole subtraction `mcFullyCenteredRenormTower4D` in `MCUV4a`). -/
theorem curvQuad_channelState_symmetries_of_pointwise_lattice
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D)
    (hCurv_pt : ∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad j i k l)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j l k)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad k l i j)) m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad j i k l)) = -ch (embedTag4D (.curvQuad i j k l))) ∧
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad i j l k)) = -ch (embedTag4D (.curvQuad i j k l))) ∧
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad k l i j)) = ch (embedTag4D (.curvQuad i j k l))) := by
  intro ch
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
  have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
  have hsign_trans : ∀ (α₁ α₂ : CurvatureChannelTag4D) (s_gn : ℝ),
      tagWickPhase α₁ = tagWickPhase α₂ →
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D α₁) m x U =
          s_gn * latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D α₂) m x U) →
      ch (embedTag4D α₁) = (s_gn : ℂ) • ch (embedTag4D α₂) := by
    intro α₁ α₂ s_gn hwick_eq hobs_eq
    ext f
    refine ext_of_mcGNSState_inner_eq W_mix hpos_W fun r βs F ↦ ?_
    let f1 : SchwartzMap (SpacetimeN 1) ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
    change ⟪mcGNSState W_mix hpos_W r βs F, mcGNSState W_mix hpos_W 1 ![embedTag4D α₁] f1⟫_ℂ =
      ⟪mcGNSState W_mix hpos_W r βs F,
        (s_gn : ℂ) • mcGNSState W_mix hpos_W 1 ![embedTag4D α₂] f1⟫_ℂ
    rw [inner_smul_right, mcGNSState_inner_general, mcGNSState_inner_general]
    let ξ₁ : Fin (r + 1) → FullChannelIdx4D :=
      Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₁]
    let ξ₂ : Fin (r + 1) → FullChannelIdx4D :=
      Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₂]
    have hS_rel : ∀ G_s : OffDiagSchwartzSubmodule (r + 1),
        S_mix (r + 1) ξ₁ G_s = (s_gn : ℂ) * S_mix (r + 1) ξ₂ G_s := by
      intro G_s
      have hlat : ∀ m : ℕ,
          latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
            (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ a) m) G_s.1 =
          (s_gn : ℂ) *
            latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
              (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ a) m) G_s.1 := by
        intro m
        rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hcorr : latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (r + 1) (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ a) m) x =
            s_gn * latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (r + 1) (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ a) m) x := by
          unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
          rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq (β_lat m)
            (cube4 (N_lat m))]
          congr 1; funext U
          rw [Fin.prod_univ_succAbove _ (Fin.last r), Fin.prod_univ_succAbove _ (Fin.last r)]
          have hlast₁ : ξ₁ (Fin.last r) = embedTag4D α₁ :=
            Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₁] 0
          have hlast₂ : ξ₂ (Fin.last r) = embedTag4D α₂ :=
            Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₂] 0
          have hinit : ∀ a : Fin r, ξ₁ ((Fin.last r).succAbove a) =
              ξ₂ ((Fin.last r).succAbove a) := fun a ↦ by
            have hcast : (Fin.last r).succAbove a = Fin.castAdd 1 a := by
              ext; simp [Fin.succAbove, Fin.lt_def]
            rw [hcast]; simp [ξ₁, ξ₂]
          simp only [hlast₁, hlast₂, hobs_eq, hinit]
          ring
        dsimp only
        rw [hcorr, Complex.ofReal_mul]; ring
      exact tendsto_nhds_unique (hLat_mix (r + 1) ξ₁ G_s)
        (((hLat_mix (r + 1) ξ₂ G_s).const_mul (s_gn : ℂ)).congr fun m ↦ (hlat m).symm)
    have hwick_prod : (∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ₁ a)) =
        ∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ₂ a) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      refine Fin.addCases (fun _ ↦ by simp only [ξ₁, ξ₂, Fin.append_left]) (fun b ↦ ?_) a
      fin_cases b
      simp [ξ₁, ξ₂, fullWickPhase4D_tag, hwick_eq]
    have htube_eq : ∀ ζ ∈ ForwardTubeSet r,
        tubeFn_mixed r ξ₁ ζ = (s_gn : ℂ) * tubeFn_mixed r ξ₂ ζ := by
      intro ζ hζ
      suffices hz : (fun w ↦ tubeFn_mixed r ξ₁ w - (s_gn : ℂ) * tubeFn_mixed r ξ₂ w) ζ = 0 from
        sub_eq_zero.mp hz
      have hH : DifferentiableOn ℂ
          (fun w ↦ tubeFn_mixed r ξ₁ w - (s_gn : ℂ) * tubeFn_mixed r ξ₂ w) (ForwardTubeSet r) :=
        (hHolo r ξ₁).sub ((hHolo r ξ₂).const_mul _)
      refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero hH
        (fun G_s {τ₀} hτ₀ hgap ↦ ?_) ζ hζ
      have hord : ∀ x : SpacetimeN (r + 1), G_s.1 x ≠ 0 →
          ∀ j : Fin r, 0 < x j.succ 0 - x j.castSucc 0 :=
        fun x hx j ↦ lt_of_lt_of_le hτ₀ (hgap x hx j)
      have hb₁ := hBridge r ξ₁ G_s hord
      have hb₂ := hBridge r ξ₂ G_s hord
      have hint₁ := integrable_offDiag_mul_wick_of_gap (hHolo r ξ₁) G_s hτ₀ hgap
      have hint₂ := (integrable_offDiag_mul_wick_of_gap (hHolo r ξ₂) G_s hτ₀ hgap).const_mul
        (s_gn : ℂ)
      have hpt : ∀ x : SpacetimeN (r + 1),
          G_s.1 x * (tubeFn_mixed r ξ₁ (wickDiff r x) - (s_gn : ℂ) *
            tubeFn_mixed r ξ₂ (wickDiff r x)) =
          G_s.1 x * tubeFn_mixed r ξ₁ (wickDiff r x) -
            (s_gn : ℂ) * (G_s.1 x * tubeFn_mixed r ξ₂ (wickDiff r x)) := fun _ ↦ by ring
      simp_rw [hpt]
      rw [integral_sub hint₁ hint₂, integral_const_mul, ← hb₁, ← hb₂, hS_rel G_s, hwick_prod]
      ring
    have ht₁ := hbdry r ξ₁ timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzStarRevProd r 1 F f1)
    have ht₂ := (hbdry r ξ₂ timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzStarRevProd r 1 F f1)).const_mul (s_gn : ℂ)
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN (r + 1),
          (schwartzStarRevProd r 1 F f1) x *
            tubeFn_mixed r ξ₁ (minkowskiTubeDiff r timeAxisEta ε x)) =
        (s_gn : ℂ) * (∫ x : SpacetimeN (r + 1),
          (schwartzStarRevProd r 1 F f1) x *
            tubeFn_mixed r ξ₂ (minkowskiTubeDiff r timeAxisEta ε x)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [htube_eq _ (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j)]
      ring
    exact tendsto_nhds_unique (ht₁.congr' hev) ht₂
  refine ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩
  · have h := hsign_trans (.curvQuad j i k l) (.curvQuad i j k l) (-1)
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by rw [(hCurv_pt i j k l m x U).1]; ring)
    simpa using h
  · have h := hsign_trans (.curvQuad i j l k) (.curvQuad i j k l) (-1)
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by rw [(hCurv_pt i j k l m x U).2.1]; ring)
    simpa using h
  · have h := hsign_trans (.curvQuad k l i j) (.curvQuad i j k l) 1
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by rw [(hCurv_pt i j k l m x U).2.2, one_mul])
    simpa using h

/-- **Centered-Renormalization Upgrade of `MCG4`
    (`layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope`):**
    Welds `P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base` (`MCUV4a`) directly
    into `MCG4` (`MultiChannelGlaserBoostAndOPE4D`), removing `hSub_zero` (`c_curvQuad_sub = 0`),
    `hc_sub_zero`, `hMix_zero`, and `hTr_zero`, so `ymExpect4D = 0` holds across all `274` primary
    curvature tags at every finite spacing while inhabiting both `ClayCompleteYangMills4D G L` and
    `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope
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
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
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
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      base_renorm.Z_curvQuad j i k l k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad i j l k k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad k l i j k_idx = base_renorm.Z_curvQuad i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      let N_sub := fun j ↦ twoLoopTorusSide M₀ K (ν j)
      let β_sub := fun j ↦ twoLoopBetaSchedule G L β_cross δβ (ν j)
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell :
      let N_sub := fun j ↦ twoLoopTorusSide M₀ K (ν j)
      let β_sub := fun j ↦ twoLoopBetaSchedule G L β_cross δβ (ν j)
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_sub k : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
              (twoLoopSpacing ℓ_conf M₀ (ν k)) n
              (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                  (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) y| ≤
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
    (hLocal_noether :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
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
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  let renorm := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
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
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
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
  have hφ_mean0 : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))),
      ymExpect4D G L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (φ_sub k x) = 0 := by
    intro k x
    unfold φ_sub rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_sub k)
        (cube4 (N_sub k)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_sub k)
        (cube4 (N_sub k))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_sub k)) L.carrier.wilsonPlaq
      (β_sub k) (plaqCubeCellField L.carrier.wilsonPlaq)
      (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hCurv_pt := (mcFullyCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_sub β_sub base_renorm φ_sub hφ_cont hφ_mean0).2.2.2.2 hZ_curv_symm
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
    (canonicalWickPhaseInr θ_sign) S_mix tubeFn hHolo hPoly hBridge hEuclid_ward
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
  have hCurv := curvQuad_channelState_symmetries_of_pointwise_lattice L.carrier F_faith.rep
    N_sub a_sub β_sub φ_sub renorm hCurv_pt (canonicalWickPhaseInr θ_sign)
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix hSO3_sp tubeFn hHolo
    hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm (fun _ ↦ rfl) hz_tr_ne hZ_tr_lim (canonicalWickPhaseInr θ_sign) S_mix hLat_mix
    tubeFn hHolo hPoly hBridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
    S_mix hLat_mix M_shell hM_shell tubeFn hHolo hPoly
    hScalar hBridge hLoc hPseudo hStress hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    sys.hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix tubeFn hHolo hPoly hBridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hAnom.1 hAnom.2
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hNoether_pair :
      ∀ (r s : ℕ) (αs : Fin r → pair.1.ChannelIdx) (βs : Fin s → pair.1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let φ_g := pair.1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := pair.1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp pair.1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ)
          atTop
          (𝓝 ⟪φ_g, P_borchers pair.1 ν_dir
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ) := by
    intro r s αs βs R₀ hR₀ f g hf hg ν_dir
    dsimp only
    simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
    exact hLocal_noether r s αs βs hR₀ f g hf hg ν_dir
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


end CLLC4

noncomputable section CLLC5

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.ClayCompleteJaffeWittenTarget4D


/-- **Bridge 1 (`killingAmplitudeRatio_and_cAFCube_laws`):**
    Verifies the one-home library definitions `killingAmplitudeRatio`
    (`QuotientContinuumUniversality4D`), `cAFCube`, and `twoPointRadialAF`
    (`UVShortDistanceAFAndAnnulus4D`): positivity, exact `SU(2)`/`SO(3)` rational evaluations
    (`9 / 7744` vs `16 / 121`, ratio `(32 / 3)^2`), exact covariance
    `(killingAmplitudeRatio F_sc L)^2 * cAFCube d_sc F_sc.c_R N_g =
    cAFCube L.repDim (killingRatio L) N_g`, and continuity + `r → 0+` scaling limit of
    `twoPointRadialAF c_AF`. -/
theorem killingAmplitudeRatio_and_cAFCube_laws
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {N_g : ℕ} (hNg : 0 < N_g)
    {c_AF : ℝ} (hc_AF : 0 < c_AF) :
    0 < killingAmplitudeRatio F_sc L ∧
    0 < cAFCube d_sc F_sc.c_R N_g ∧
    0 < cAFCube L.repDim (killingRatio L) N_g ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCube 3 1 3 = 16 / 121 ∧
    (killingAmplitudeRatio F_sc L) ^ 2 * cAFCube d_sc F_sc.c_R N_g =
      cAFCube L.repDim (killingRatio L) N_g ∧
    (∀ r : ℝ, 0 < r → 0 < twoPointRadialAF c_AF r) ∧
    ContinuousOn (twoPointRadialAF c_AF) (Set.Ioi 0) ∧
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
  have hd_sc : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hd_L : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hNg_r : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hNg
  have hρ_pos : 0 < killingAmplitudeRatio F_sc L := by
    unfold killingAmplitudeRatio
    positivity
  have hc_sc : 0 < cAFCube d_sc F_sc.c_R N_g := by
    unfold cAFCube
    positivity
  have hc_G : 0 < cAFCube L.repDim (killingRatio L) N_g := by
    unfold cAFCube
    positivity
  have hcov :
      (killingAmplitudeRatio F_sc L) ^ 2 * cAFCube d_sc F_sc.c_R N_g =
        cAFCube L.repDim (killingRatio L) N_g := by
    unfold killingAmplitudeRatio cAFCube
    field_simp [hd_sc.ne', hd_L.ne', hcR.ne', hkL.ne']
  have hpos_r : ∀ r : ℝ, 0 < r → 0 < twoPointRadialAF c_AF r := fun r hr ↦ by
    unfold twoPointRadialAF
    exact div_pos hc_AF (mul_pos (pow_pos hr 8) (by positivity))
  have hcont : ContinuousOn (twoPointRadialAF c_AF) (Set.Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hinv_cont : ContinuousAt (fun x : ℝ ↦ 1 / x) r :=
      continuousAt_const.div continuousAt_id hr0.ne'
    have h1r_ne : (1 : ℝ) / r ≠ 0 := (one_div_pos.mpr hr0).ne'
    have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) r :=
      (Real.continuousAt_log h1r_ne).comp hinv_cont
    have hden_cont : ContinuousAt (fun x : ℝ ↦ x ^ 8 * (1 + (Real.log (1 / x)) ^ 2)) r :=
      (continuousAt_id.pow 8).mul (continuousAt_const.add (hlog_cont.pow 2))
    have hden_ne : r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) ≠ 0 :=
      (mul_pos (pow_pos hr0 8) (by positivity)).ne'
    exact (continuousAt_const.div hden_cont hden_ne).continuousWithinAt
  have hlim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF c_AF r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
    have hinv_top : Tendsto (fun r : ℝ ↦ 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.congr fun r ↦ (one_div r).symm
    have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    have hlog_inv_zero : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hlog_top)
    have hden1 : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹ + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 + 1)) :=
      hlog_inv_zero.add tendsto_const_nhds
    rw [zero_add] at hden1
    have hquot : Tendsto (fun r : ℝ ↦ c_AF / (((Real.log (1 / r)) ^ 2)⁻¹ + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF / 1)) :=
      tendsto_const_nhds.div hden1 one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hlog_top.eventually (eventually_gt_atTop 0)] with r hr hlog_pos
    have hr_pos : 0 < r := hr
    have hr8_ne : r ^ 8 ≠ 0 := (pow_pos hr_pos 8).ne'
    have hlog2_ne : (Real.log (1 / r)) ^ 2 ≠ 0 := (pow_pos hlog_pos 2).ne'
    dsimp only [twoPointRadialAF]
    field_simp [hr8_ne, hlog2_ne]
  exact ⟨hρ_pos, hc_sc, hc_G, by unfold cAFCube; norm_num, by unfold cAFCube; norm_num,
    hcov, hpos_r, hcont, hlim⟩

/-- **Bridge 2 (`hasenfratz_quotientSchedule_of_faithfulFormB`):**
    Given Form B `(M₀, β_sc₀, δβ_sc)` on `(G_sc, F_sc)` and ANY Hasenfratz–Hasenfratz 1-loop
    finite shift `Δβ_1loop : ℝ`, shifts by a sufficiently large integer `m₁ : ℕ`
    (`M₁ := dyadicConfBase M₀ m₁`) so that BOTH:
    1. `(M₁, β_sc₁, δβ_sc₁)` (`β_sc₁ := β_sc₀ + m₁ * (c₁_F * log 2)`, `δβ_sc₁ m := δβ_sc (m + m₁)`)
       satisfies Form B on `(G_sc, F_sc)` with `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m =
       faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁)`; AND
    2. `(β_cross, δβ_G)` satisfies the quotient Caswell-Jones two-loop conditions on `(G, L)` with
       `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
       faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m` identically for all `m : ℕ`! -/
theorem hasenfratz_quotientSchedule_of_faithfulFormB
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold₀ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (Δβ_1loop : ℝ) :
    ∃ (m₁ : ℕ) (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ) (β_cross : ℝ) (δβ_G : ℕ → ℝ),
      let M₁ : ℕ := dyadicConfBase M₀ m₁
      0 < M₁ ∧
      2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) ∧
      Tendsto δβ_sc₁ atTop (𝓝 0) ∧
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
      2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) ∧
      Tendsto δβ_G atTop (𝓝 0) ∧
      (∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = twoLoopSpacing ℓ_conf M₀ (m + m₁)) ∧
      (∀ m : ℕ,
        killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
          faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) := by
  let r_K : ℝ := killingCouplingRatio F_sc L
  let c₁_G : ℝ := oneLoopBetaSlope4D G L
  let c₁_F : ℝ := faithfulOneLoopSlope F_sc
  have hid0 := killingCouplingRatio_pos_and_schedule_eq F_sc L (fun _ ↦ 1) 0 (fun _ ↦ 0) 0
  have hrK_pos : 0 < r_K := hid0.1
  have hrK_ne : r_K ≠ 0 := hrK_pos.ne'
  have hsl_eq : c₁_F = r_K * c₁_G := hid0.2.1
  have hc1G_pos : 0 < c₁_G := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hc1F_pos : 0 < c₁_F := hsl_eq ▸ mul_pos hrK_pos hc1G_pos
  have hc1F_ne : c₁_F ≠ 0 := hc1F_pos.ne'
  have hc1G_ne : c₁_G ≠ 0 := hc1G_pos.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A_F : ℕ → ℝ := fun k ↦ β_sc₀ / c₁_F + (k : ℝ) * Real.log 2
  let A_G : ℕ → ℝ := fun k ↦ (β_sc₀ - Δβ_1loop) / c₁_F + (k : ℝ) * Real.log 2
  let seq : ℕ → ℝ := fun k ↦
    δβ_sc k / r_K + c₁_G * (51 / 121 : ℝ) * (Real.log (A_F k) - Real.log (A_G k))
  have hAG_top : Tendsto A_G atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop)
  have hseq_zero : Tendsto seq atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ δβ_sc k / r_K) atTop (𝓝 0) := by
      have h := hδ_sc_zero.div_const r_K
      rwa [zero_div] at h
    let Δc : ℝ := Δβ_1loop / c₁_F
    have hdiv0 : Tendsto (fun k : ℕ ↦ Δc / A_G k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hAG_top
    have h1_tend : Tendsto (fun k : ℕ ↦ 1 + Δc / A_G k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv0
    have hlog_tend : Tendsto (fun k : ℕ ↦ Real.log (1 + Δc / A_G k)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1_tend
      rwa [Real.log_one] at h
    have ht2 := hlog_tend.const_mul (c₁_G * (51 / 121 : ℝ))
    rw [mul_zero] at ht2
    have ht2' : Tendsto
        (fun k : ℕ ↦ c₁_G * (51 / 121 : ℝ) * (Real.log (A_F k) - Real.log (A_G k)))
        atTop (𝓝 0) := by
      refine ht2.congr' ?_
      filter_upwards [hAG_top.eventually (eventually_gt_atTop 0),
        hAG_top.eventually (eventually_gt_atTop (-Δc))] with k hk_pos hk_sum
      have hAF_eq : A_F k = A_G k + Δc := by
        dsimp only [A_F, A_G, Δc]; rw [sub_div]; ring
      have hAF_pos : 0 < A_F k := by rw [hAF_eq]; linarith
      have hk_ne : A_G k ≠ 0 := hk_pos.ne'
      have hrat : A_F k / A_G k = 1 + Δc / A_G k := by
        rw [hAF_eq]; field_simp [hk_ne]
      rw [← Real.log_div hAF_pos.ne' hk_ne, hrat]
    have hsum := ht1.add ht2'
    rwa [add_zero] at hsum
  have hev_AG2 : ∀ᶠ k : ℕ in atTop, 2 ≤ A_G k :=
    hAG_top.eventually (eventually_ge_atTop 2)
  have hev_seq_lo : ∀ᶠ k : ℕ in atTop, -c₁_G ≤ seq k :=
    hseq_zero.eventually (eventually_ge_nhds (neg_lt_zero.mpr hc1G_pos))
  obtain ⟨m₁, hm₁_all⟩ := (hev_AG2.and hev_seq_lo).exists_forall_of_atTop
  let β_sc₁ : ℝ := β_sc₀ + (m₁ : ℝ) * (c₁_F * Real.log 2)
  let δβ_sc₁ : ℕ → ℝ := fun m ↦ δβ_sc (m + m₁)
  let β_cross : ℝ := (β_sc₁ - Δβ_1loop) / r_K
  let δβ_G : ℕ → ℝ := fun m ↦ seq (m + m₁)
  refine ⟨m₁, β_sc₁, δβ_sc₁, β_cross, δβ_G, ?_⟩
  intro M₁
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hM₁_pos : 0 < M₁ := mul_pos (pow_pos zero_lt_two m₁) hM₀_pos
  have hbase_eq : ∀ m : ℕ, dyadicConfBase M₁ m = dyadicConfBase M₀ (m + m₁) := fun m ↦ by
    dsimp [M₁, dyadicConfBase]; rw [pow_add]; ring
  have hspac_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = twoLoopSpacing ℓ_conf M₀ (m + m₁) :=
    fun m ↦ by unfold twoLoopSpacing; rw [hbase_eq m]
  have hF_shift : ∀ m : ℕ,
      faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m =
        faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + m₁) := fun m ↦ by
    unfold faithfulTwoLoopBetaSchedule
    dsimp only [β_sc₁, δβ_sc₁, c₁_F]
    have hlog_arg :
        (β_sc₀ + (m₁ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2)) /
            faithfulOneLoopSlope F_sc + (m : ℝ) * Real.log 2 =
          β_sc₀ / faithfulOneLoopSlope F_sc + ((m + m₁ : ℕ) : ℝ) * Real.log 2 := by
      have hc1F_ne' : faithfulOneLoopSlope F_sc ≠ 0 := hc1F_ne
      rw [add_div, mul_left_comm (m₁ : ℝ) (faithfulOneLoopSlope F_sc) (Real.log 2),
        mul_div_cancel_left₀ _ hc1F_ne']
      push_cast
      ring
    rw [hlog_arg]
    push_cast
    ring
  have hβ_sc₁ : 2 * c₁_F ≤ β_sc₁ := by
    dsimp [β_sc₁]
    have hnn : 0 ≤ (m₁ : ℝ) * (c₁_F * Real.log 2) := by positivity
    linarith
  have hδ_sc₁_lo : ∀ m : ℕ, -c₁_F ≤ δβ_sc₁ m := fun m ↦ hδ_sc_lo (m + m₁)
  have hδ_sc₁_zero : Tendsto δβ_sc₁ atTop (𝓝 0) := hδ_sc_zero.comp (tendsto_add_atTop_nat m₁)
  have hcold₁ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80 :=
    fun m ↦ by rw [hF_shift m, hbase_eq m]; exact hcold₀ (m + m₁)
  have hAG_m1 : 2 ≤ A_G m₁ := (hm₁_all m₁ le_rfl).1
  have hβc : 2 * c₁_G ≤ β_cross := by
    have hAG_eq : β_cross / c₁_G = A_G m₁ := by
      dsimp only [β_cross, β_sc₁, A_G]
      rw [hsl_eq]
      field_simp [hrK_ne, hc1G_ne]
      ring
    rw [← le_div_iff₀ hc1G_pos, hAG_eq]
    exact hAG_m1
  have hδG_lo : ∀ m : ℕ, -c₁_G ≤ δβ_G m := fun m ↦ (hm₁_all (m + m₁) (Nat.le_add_left m₁ m)).2
  have hδG_zero : Tendsto δβ_G atTop (𝓝 0) := hseq_zero.comp (tendsto_add_atTop_nat m₁)
  have hmatch : ∀ m : ℕ,
      r_K * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m := fun m ↦ by
    rw [hF_shift m]
    unfold twoLoopBetaSchedule faithfulTwoLoopBetaSchedule
    dsimp only
    have hlogG : β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2 = A_G (m + m₁) := by
      dsimp only [β_cross, β_sc₁, A_G]
      change ((β_sc₀ + (m₁ : ℝ) * (c₁_F * Real.log 2) - Δβ_1loop) / r_K) / c₁_G +
          (m : ℝ) * Real.log 2 =
        (β_sc₀ - Δβ_1loop) / c₁_F + ((m + m₁ : ℕ) : ℝ) * Real.log 2
      rw [hsl_eq]
      push_cast
      field_simp [hrK_ne, hc1G_ne]
      ring
    have hlogF :
        β_sc₀ / faithfulOneLoopSlope F_sc + ((m + m₁ : ℕ) : ℝ) * Real.log 2 = A_F (m + m₁) := rfl
    rw [hlogG, hlogF]
    dsimp only [δβ_G, seq, β_cross, β_sc₁]
    change r_K *
        (((β_sc₀ + (m₁ : ℝ) * (c₁_F * Real.log 2) - Δβ_1loop) / r_K) +
          (m : ℝ) * (c₁_G * Real.log 2) +
          c₁_G * (51 / 121 : ℝ) * Real.log (A_G (m + m₁)) +
          (δβ_sc (m + m₁) / r_K +
            c₁_G * (51 / 121 : ℝ) * (Real.log (A_F (m + m₁)) - Real.log (A_G (m + m₁))))) +
        Δβ_1loop =
      β_sc₀ + ((m + m₁ : ℕ) : ℝ) * (c₁_F * Real.log 2) +
        c₁_F * (51 / 121 : ℝ) * Real.log (A_F (m + m₁)) + δβ_sc (m + m₁)
    have h1 : r_K * ((β_sc₀ + (m₁ : ℝ) * (c₁_F * Real.log 2) - Δβ_1loop) / r_K) =
        β_sc₀ + (m₁ : ℝ) * (c₁_F * Real.log 2) - Δβ_1loop := mul_div_cancel₀ _ hrK_ne
    have h2 : r_K * (δβ_sc (m + m₁) / r_K) = δβ_sc (m + m₁) := mul_div_cancel₀ _ hrK_ne
    rw [hsl_eq] at h1 ⊢
    push_cast
    linear_combination h1 + h2
  exact ⟨hM₁_pos, hβ_sc₁, hδ_sc₁_lo, hδ_sc₁_zero, hcold₁, hβc, hδG_lo, hδG_zero,
    hspac_eq, hmatch⟩


/-- **Bridge 6 (`quotient_offDiag_hLat_af_general_cover`):**
    Transfers off-diagonal (`4 * δ ≤ r`) short-distance two-point asymptotic freedom for ANY
    radial model `G_model : ℝ → ℝ` (in particular `twoPointRadialAF c_AF`) from `(G_sc, F_sc)`
    at `(β_sc, Z_sc)` to `(G, L.carrier)` along ANY subsequence `ν : ℕ → ℕ` (`StrictMono ν`),
    using only `hsite_diff_ge2` at `n = 2`. -/
theorem quotient_offDiag_hLat_af_general_cover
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
    (β_cross : ℝ) (δβ : ℕ → ℝ)
    (β_sc Z_sc : ℕ → ℝ)
    (G_model : ℝ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hLat_af_sc : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (hsite_diff_2 : ∀ {δ_s : ℝ}, 0 < δ_s →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2,
            euclidNormSq4 (y i) ≤
              ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                (twoLoopBetaSchedule G L β_cross δβ (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  intro ε hε
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_sc (ε / 2) (half_pos hε)
  refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
  obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_diff_2 (half_pos hr)
  let W_r : ℝ := 1 + r ^ 8 * (Real.log (1 / r)) ^ 2
  have hW_pos : 0 < W_r := by dsimp [W_r]; positivity
  have hε_small : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ (ε / 2) / W_r :=
    hε_zero.eventually (eventually_le_nhds (div_pos (half_pos hε) hW_pos))
  have hball_ev : ∀ᶠ m : ℕ in atTop,
      8 * r < (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
    hIR.eventually (eventually_gt_atTop (8 * r))
  have hev_m : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
          G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    filter_upwards [hr₀ r hr hr_le hδ h4δ, hev_diff, hε_small, hball_ev] with
      m hm_af hm_diff hm_ε hm_ball x hx0 hx1
    have hx_shell : x ∈ offDiagShell4D 2 (r / 2) := by
      intro i j hij
      have h0_sq : (x 0 0) ^ 2 ≤ δ ^ 2 := by
        have hx0' := hx0
        rw [euclidNormSq4_eq] at hx0'
        nlinarith [sq_nonneg (x 0 1), sq_nonneg (x 0 2), sq_nonneg (x 0 3)]
      have h1_sq : (x 1 0 - r) ^ 2 ≤ δ ^ 2 := by
        have hx1' := hx1
        rw [euclidNormSq4_eq] at hx1'
        have hs0 : (x 1 - ![r, 0, 0, 0]) 0 = x 1 0 - r := by simp
        rw [hs0] at hx1'
        nlinarith [sq_nonneg ((x 1 - ![r, 0, 0, 0]) 1),
          sq_nonneg ((x 1 - ![r, 0, 0, 0]) 2),
          sq_nonneg ((x 1 - ![r, 0, 0, 0]) 3)]
      have h0_le : x 0 0 ≤ δ := by nlinarith [h0_sq, hδ]
      have h1_ge : r - δ ≤ x 1 0 := by nlinarith [h1_sq, hδ]
      have hsep0 : r / 2 ≤ x 1 0 - x 0 0 := by linarith
      have h01 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := by
        rw [euclidNormSq4_eq]
        have hs : (x 0 - x 1) 0 = x 0 0 - x 1 0 := rfl
        rw [hs]
        nlinarith [sq_nonneg ((x 0 - x 1) 1), sq_nonneg ((x 0 - x 1) 2),
          sq_nonneg ((x 0 - x 1) 3), hsep0, hr]
      have h10 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 1 - x 0) := by
        rw [euclidNormSq4_eq]
        have hs : (x 1 - x 0) 0 = x 1 0 - x 0 0 := rfl
        rw [hs]
        nlinarith [sq_nonneg ((x 1 - x 0) 1), sq_nonneg ((x 1 - x 0) 2),
          sq_nonneg ((x 1 - x 0) 3), hsep0, hr]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h01
      · exact h10
      · exact (hij rfl).elim
    have hx_ball : ∀ i : Fin 2,
        euclidNormSq4 (x i) ≤
          ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2 := by
      have h2r_le :
          2 * r ≤ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4 := by
        linarith
      intro i
      fin_cases i
      · calc euclidNormSq4 (x 0)
            ≤ δ ^ 2 := hx0
          _ ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
          _ ≤ ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2r_le 2
      · have hx1_le : euclidNormSq4 (x 1) ≤ (2 * r) ^ 2 := by
          have hx1' := hx1
          rw [euclidNormSq4_eq] at hx1' ⊢
          have hpw : ∀ μ : Fin 4,
              (x 1 μ) ^ 2 ≤
                2 * ((x 1 - ![r, 0, 0, 0]) μ) ^ 2 +
                  2 * ((![r, 0, 0, 0] : Spacetime4) μ) ^ 2 := fun μ ↦ by
            have hid : x 1 μ =
                (x 1 - ![r, 0, 0, 0]) μ + (![r, 0, 0, 0] : Spacetime4) μ := by
              simp [Pi.sub_apply]
            rw [hid]
            nlinarith [sq_nonneg ((x 1 - ![r, 0, 0, 0]) μ - (![r, 0, 0, 0] : Spacetime4) μ)]
          have hp0 := hpw 0
          have hp1 := hpw 1
          have hp2 := hpw 2
          have hp3 := hpw 3
          have hr0 : (![r, 0, 0, 0] : Spacetime4) 0 = r := rfl
          have hr1 : (![r, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
          have hr2 : (![r, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
          have hr3 : (![r, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
          rw [hr0] at hp0; rw [hr1] at hp1; rw [hr2] at hp2; rw [hr3] at hp3
          have hδ2 : δ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
          nlinarith [hx1', hp0, hp1, hp2, hp3, hδ2]
        exact le_trans hx1_le (pow_le_pow_left₀ (by positivity) h2r_le 2)
    have hdiff_x := hm_diff x hx_shell hx_ball
    have hsc_af := hm_af x hx0 hx1
    have htri := abs_sub_le
      (siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 x)
      (siteCorr F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 x)
      (G_model (euclidNorm4 (x 0 - x 1)))
    have hfac_nn : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 := by positivity
    have hmul_tri := mul_le_mul_of_nonneg_left htri hfac_nn
    rw [mul_add] at hmul_tri
    have hterm1 : r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
          siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) 2 x| ≤ ε / 2 := by
      have hd1 := mul_le_mul_of_nonneg_left (hdiff_x.trans hm_ε) hfac_nn
      have hle_W : r ^ 8 * (Real.log (1 / r)) ^ 2 ≤ W_r := by dsimp [W_r]; linarith
      have hd2 : r ^ 8 * (Real.log (1 / r)) ^ 2 * ((ε / 2) / W_r) ≤
          W_r * ((ε / 2) / W_r) :=
        mul_le_mul_of_nonneg_right hle_W (div_nonneg (half_pos hε).le hW_pos.le)
      rw [mul_div_cancel₀ _ hW_pos.ne'] at hd2
      exact hd1.trans hd2
    linarith
  exact hν.tendsto_atTop.eventually hev_m

end CLLC5

end Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
