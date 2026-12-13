/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OSPoincareAndTubeRelation4D
import Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

/-!
# Global 2-Point Forward-Tube Polynomial Bounds, Universal `q_norm` & Positive `Z_loopPoly`
# Rescaling, Full `SO⁺(1,3)` & Improper `O(3)` Multi-Channel Covariance, Magnetic-Weyl
# Orthogonality, and Layer-3B Weld (`Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 30 (`MCTW1`–`MCTW4`, staked strictly before code at commit `ff72e2a48c`, 2026-11-24 EST),
and Coordinator Dispatch `#320`/`#329` (Group II/III multi-channel continuum tower, 100%
deduplicated from Wall-5 Section 29 `WLB`). Classical analytic tools (`O(3)` parity decomposition,
Gram diagonal dominance, positive operator rescaling) are `W = 0`; the earning is the
kernel-verified multi-channel discharge across `MCTW1`–`MCTW4`.

## Summary of proved results

1. **`MCTW1a` (Global `HasTubePolyBound 0`/`1` & Universal `q_norm` Schwartz-Seminorm Bound):**
   - `mcSystemTubeKernel_hasGlobalTubePolyBound1`: via the polarized `momentumMeasure` forward-cone
     spectral representation on `OSHilbertC (mcOSData sys.hmc_os)` (`mc_cone_all`), the seam-join
     identity `inner_mcTubeStateKernel_eq_mcTubeKernel`, and `mcTubeStateKernel_poly_le` at `R = 1`,
     proves global `HasTubePolyBound 0` and global `HasTubePolyBound 1` (removing the
     `‖imVec4 (ζ 0)‖ ≤ R` cutoff uniformly across all of `ForwardTubeSet 1`!) with explicit
     inverse-cone-gap exponent linear in `p_chan (αs 0) + p_chan (αs 1)`.
   - `mcGNSChannelState_universal_seminorm_bound`: extracts an explicit universal `q_norm : ℕ`
     (independent of `α : FullChannelIdx4D`) such that every `mcGNSChannelState W_sys hpos_sys α`
     is bounded by `C_α * sup_{Iic (q_norm * (fullChanDim4D α + 1))} seminorm f`.
2. **`MCTW1b` (Loop-Centered Renormalization Tower & Positive `Z_loopPoly` Rescaling):**
   - `mcLoopCenteredRenormTower4D` & `mcLoopCenteredRenormTower_expect_eq_zero`: centers all `274`
     primary tags, all `DisplacedPlaqMonomial4D`, and all `ClosedLoopPoly4D` by `fieldMean`,
     proving exact finite-torus `ymExpect4D = 0` on `cube4 (N_lat m)`.
   - `clayComplete_rescale_loopPoly`: exact positive diagonal `Z_loopPoly` rescaling invariance
     theorem on `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D`.
   - `mcLoopPoly_rescaling_discharges_norm_bounds`: combines `MCTW1a` and
     `loopPoly_schwartz_ball_rescaling` to retire `q_norm`, `hLoopPoly_norm_upper`, and
     `hLoopPoly_norm_lower` to bare single-channel loop excitation.
3. **`MCTW2` (Full `SO⁺(1,3)` & Improper Spatial `O(3)` Multi-Channel Covariance):**
   - `allChannels_tube_and_boundary_lorentz_cov`: lifts `basis_tube_lorentz_cov` and
     `basis_boundary_lorentz_cov` from `basisChan` to arbitrary `αs : Fin n → FullChannelIdx4D`
     via `sys.toBasis` across all `Λ : ProperOrthochronousLorentz4`, together with full
     `PoincareProper4D` unitary intertwining on `mcGNSState`.
   - `spatialRefl_o3_tube_and_boundary_cov`: constructs the three improper spatial reflections
     `spatialReflMat4D k = thetaMat4D * rot0kPiSO4 k ∈ O(3) \ SO(3)` (`k ∈ {1, 2, 3}`) directly
     from `sys : MCTensorSO4System` and `hTimeRefl`, lifts exact 2-point `spatialReflSign`
     covariance from `S_mix 2` to `mcSystemTubeKernel sys hTimeRefl 1` via
     `eq_zero_on_forwardTubeSet_of_wick_zero`, and passes to `W_sys 2` as `ε → 0⁺`.
4. **`MCTW3` (Unconditional `O(3)` Magnetic-Weyl Orthogonality & Gram Diagonal Dominance):**
   - `weyl_orthog_all18_of_mcTensorSO4System`: combines `MCTW2` (`spatialReflMat4D 1, 2, 3`) with
     proper rotation `swap12Neg3SO3 ∈ SO(3) ⊂ SO⁺(1,3)` (`basis_boundary_lorentz_cov`) and
     `hCurvQuad_antisymm_right` to prove `ch (curvQuad 0 1 2 3) f - ch (curvQuad 0 2 3 1) f` is
     strictly orthogonal to all `18` operators `{0^{++}, 0^{-+}, T_{μν}}` on every `O(3)`-invariant
     compactly supported `f` (explicitly attained by `cubeBump4D r hr (t₀ • basisVec4 0)`),
     retiring `hExcited_curvQuad_weyl` to a single reflection-pair lower bound `hrefl_weyl`.
   - `linearIndependent_of_strictly_diag_dominant_gram`: strict Gram-matrix diagonal dominance
     implies `LinearIndependent ℂ v`, with sharp `≤` counterexample `v 0 = v 1 = (1 : ℂ)`.
5. **`MCTW4` (`layer3B_clayComplete_of_goodEvent_cover_o3Weyl_and_loopExcited`):**
   Master Layer-3B upgrade of `MCTA4b` retiring `hExcited_curvQuad_weyl`, `q_norm`,
   `hLoopPoly_norm_upper`, and `hLoopPoly_norm_lower`.

## What this file does not prove

* `MCTW1a` proves global `HasTubePolyBound m` (without `‖imVec4‖ ≤ R` cutoff) for `m = 0` and
  `m = 1` (1-point and 2-point forward-tube kernels) and explicit linear-in-`fullChanDim4D`
  universal `q_norm` Schwartz-seminorm domination of `mcGNSChannelState`. Global
  `HasTubePolyBound m` for `m ≥ 2` without the `‖imVec4‖ ≤ R` cutoff (where
  `OffDiagTubePolyBoundAndLocality4D.cwf_decay_poly` carries an `exp(B²/4)` Gaussian shift factor)
  remains explicitly open; `mcSystemTubeKernel_hasBoundedImTubePolyBound` covers all `m` on
  bounded-imaginary-part slices.
* `MCTW4` takes as explicit hypotheses the lattice-to-continuum off-diagonal limit `(S, S_mix)`,
  `G_good` bridge/cover inputs, `hrefl_0mp`/`hrefl_st`/`hrefl_weyl`, bare `hLoop_excited`,
  `hPoly_excited`, `hDim_filtration_unbounded`, excited `1 ≤ r ∧ 1 ≤ s` Noether normalization,
  and short-distance lattice OPE kernel convergence.
* `MCTW4` also takes `hgap : OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ`, the mass gap of
  the continuum limit, and `hconv_G`, the convergence of the lattice Schwinger functions to that
  limit, as hypotheses. Its conclusion `∃ Q : ClayCompleteYangMills4D G L, …` is reached from the
  gap: the gap is carried and is not derived.
* Changed 2026-11-28 (section 9C of the Clay-synthesis stake page). Before this date the
  excited-channel hypothesis `hSpec_witnesses_reduced` of `MCTW4` was asked of every
  mixed system over the limit. That form is refuted by a degenerate system, so the hypotheses
  of `MCTW4` could not all hold. It is now asked only of a mixed family that is a limit of
  the lattice channel functionals along `ν₀ ∘ μ` (`IsQuotientMixedLatticeLimitAlong`). No
  hypothesis is proved by this change.
* Changed 2026-11-28 (sections 9H and 9I of the Clay-synthesis stake page).
  `mcLoopCenteredRenormTower4D` keeps the curvature mixing of the base tower (before: it set
  it to zero); `MCTW4` takes the index symmetries of that mixing (`hMix_symm`), and
  `buildRescaledClayComplete_mctw` takes `hMix_symm` in place of `hMix_zero`. Each is at least
  as general as before. No hypothesis is proved by this change.
* `(UNB)`, `52.8(2)`, `52.8(3)`, and `CLAY_STATEMENT_4D` remain `OPEN`. The four-dimensional
  continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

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
open Aperanton.OffDiagBoostCurves Aperanton.OffDiagTimeGap Aperanton.MellinGap
open Aperanton.OffDiagL1 (mem_shellS)
open Aperanton.L1Translates (trS)
open Aperanton.OSRealTime Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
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
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

noncomputable section

/-!
## Section 1 (`MCTW1a`): Global 2-Point `HasTubePolyBound` and Universal `q_norm`
Schwartz-Seminorm Domination from Lattice Limits
-/

section GlobalTubePolyAndUniversalQNorm

/-- Diagonal forward-tube Laplace–Fourier integral against `momentumMeasure`. -/
private def mcSpecLaplaceDiag
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (v : OSHilbertC (mcOSData sys.hmc_os)) (z : Fin 4 → ℂ) : ℂ :=
  ∫ q : Spacetime4,
    Complex.exp (Complex.I * (minkowskiInner4 q (reVec4 z) : ℂ) -
      (minkowskiInner4 q (imVec4 z) : ℂ)) ∂(momentumMeasure (mcOSSpaceTimeLaws sys.hmc_os) v)

private lemma mcSpecLaplaceDiag_norm_le
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (v : OSHilbertC (mcOSData sys.hmc_os))
    {z : Fin 4 → ℂ} (hz : imVec4 z ∈ ClosedForwardCone4D) :
    ‖mcSpecLaplaceDiag sys v z‖ ≤ ‖v‖ ^ 2 := by
  let μ := momentumMeasure (mcOSSpaceTimeLaws sys.hmc_os) v
  have hae : ∀ᵐ q ∂μ, q ∈ ClosedForwardCone4D := by
    rw [ae_iff]; exact mc_cone_all sys v
  have hbound : ∀ᵐ q ∂μ,
      ‖Complex.exp (Complex.I * (minkowskiInner4 q (reVec4 z) : ℂ) -
        (minkowskiInner4 q (imVec4 z) : ℂ))‖ ≤ (1 : ℝ) := by
    filter_upwards [hae] with q hq
    rw [Complex.norm_exp]
    have hre : (Complex.I * (minkowskiInner4 q (reVec4 z) : ℂ) -
        (minkowskiInner4 q (imVec4 z) : ℂ)).re = -minkowskiInner4 q (imVec4 z) := by simp
    rw [hre, Real.exp_le_one_iff]
    linarith [minkowskiInner4_nonneg_of_cone hq hz]
  have hle : ‖mcSpecLaplaceDiag sys v z‖ ≤ ∫ _q : Spacetime4, (1 : ℝ) ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae
      ((Integrable.of_bound (continuous_tubeExp (reVec4 z) (imVec4 z)).aestronglyMeasurable 1
        hbound).norm)
      (integrable_const (1 : ℝ)) hbound
  rw [integral_const, smul_eq_mul, mul_one,
    momentumMeasure_real_univ (mcOSSpaceTimeLaws sys.hmc_os) v] at hle
  exact hle

private lemma mcSpecLaplaceDiag_coord_diffAt
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (v : OSHilbertC (mcOSData sys.hmc_os))
    (ζ₀ : Fin 4 → ℂ) (hζ₀ : imVec4 ζ₀ ∈ ForwardCone4D) (μ₀ : Fin 4) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ mcSpecLaplaceDiag sys v (Function.update ζ₀ μ₀ z)) (ζ₀ μ₀) := by
  let μ := momentumMeasure (mcOSSpaceTimeLaws sys.hmc_os) v
  let m : ℝ := coneMargin (imVec4 ζ₀)
  have hm : 0 < m := coneMargin_pos hζ₀
  let r : ℝ := m / 4
  have hr : 0 < r := by positivity
  have hae : ∀ᵐ q ∂μ, q ∈ ClosedForwardCone4D := by
    rw [ae_iff]; exact mc_cone_all sys v
  let F : ℂ → Spacetime4 → ℂ := fun z q ↦
    Complex.exp (Complex.I * (minkowskiInner4 q (reVec4 (Function.update ζ₀ μ₀ z)) : ℂ) -
      (minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) : ℂ))
  let F' : ℂ → Spacetime4 → ℂ := fun z q ↦
    (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) * F z q
  have hF_eq : ∀ z q, F z q =
      Complex.exp (∑ ν : Fin 4,
        Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update ζ₀ μ₀ z ν) := by
    intro z q
    dsimp [F]
    congr 1
    rw [minkowskiInner4_eq_sum_etaSign, minkowskiInner4_eq_sum_etaSign]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ) * ((Function.update ζ₀ μ₀ z ν).re : ℂ)) -
        (etaSign ν : ℂ) * (q ν : ℂ) * ((Function.update ζ₀ μ₀ z ν).im : ℂ) =
      Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ)) * Function.update ζ₀ μ₀ z ν
    calc Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ) * ((Function.update ζ₀ μ₀ z ν).re : ℂ)) -
          (etaSign ν : ℂ) * (q ν : ℂ) * ((Function.update ζ₀ μ₀ z ν).im : ℂ)
        = Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ)) *
            (((Function.update ζ₀ μ₀ z ν).re : ℂ) +
              ((Function.update ζ₀ μ₀ z ν).im : ℂ) * Complex.I) := by
          linear_combination -((etaSign ν : ℂ) * (q ν : ℂ) *
            ((Function.update ζ₀ μ₀ z ν).im : ℂ)) * Complex.I_sq
      _ = Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ)) * Function.update ζ₀ μ₀ z ν := by
          rw [Complex.re_add_im]
  have hderiv_pt : ∀ (q : Spacetime4) (z : ℂ), HasDerivAt (fun w ↦ F w q) (F' z q) z := by
    intro q z
    have hlin : HasDerivAt (fun w : ℂ ↦
          ∑ ν : Fin 4, Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update ζ₀ μ₀ w ν)
        (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) z := by
      have hsum : (fun w : ℂ ↦ ∑ ν : Fin 4,
            Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update ζ₀ μ₀ w ν) =
          fun w : ℂ ↦ Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ) * w +
            ∑ ν ∈ Finset.univ.erase μ₀,
              Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * ζ₀ ν := by
        funext w
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
      rw [hsum]
      simpa using ((hasDerivAt_id z).const_mul
        (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ))).add_const
        (∑ ν ∈ Finset.univ.erase μ₀, Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * ζ₀ ν)
    have hexp := hlin.cexp
    have heq1 : (fun w ↦ F w q) =
        fun w ↦ Complex.exp (∑ ν : Fin 4,
          Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update ζ₀ μ₀ w ν) :=
      funext fun w ↦ hF_eq w q
    rw [heq1, show F' z q = Complex.exp (∑ ν : Fin 4,
        Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update ζ₀ μ₀ z ν) *
        (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) by rw [← hF_eq z q]; dsimp [F']; ring]
    exact hexp
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
    (continuous_tubeExp (reVec4 (Function.update ζ₀ μ₀ z))
      (imVec4 (Function.update ζ₀ μ₀ z))).aestronglyMeasurable
  have hF_int : Integrable (F (ζ₀ μ₀)) μ := by
    refine Integrable.of_bound (hF_meas (ζ₀ μ₀)) 1 ?_
    filter_upwards [hae] with q hq
    dsimp [F]
    rw [Function.update_eq_self, Complex.norm_exp]
    have hre : (Complex.I * (minkowskiInner4 q (reVec4 ζ₀) : ℂ) -
        (minkowskiInner4 q (imVec4 ζ₀) : ℂ)).re = -minkowskiInner4 q (imVec4 ζ₀) := by simp
    rw [hre, Real.exp_le_one_iff]
    linarith [minkowskiInner4_nonneg_of_cone hq ⟨hζ₀.1.le, hζ₀.2.le⟩]
  have hF'_meas : AEStronglyMeasurable (F' (ζ₀ μ₀)) μ := by
    have hc : Continuous (fun q : Spacetime4 ↦ Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) :=
      continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply μ₀)))
    exact hc.aestronglyMeasurable.mul (hF_meas (ζ₀ μ₀))
  have hbd : ∀ᵐ q ∂μ, ∀ z ∈ Metric.ball (ζ₀ μ₀) r,
      ‖F' z q‖ ≤ 1 / (Real.exp 1 * (m / 2)) := by
    filter_upwards [hae] with q hq z hz
    have hdist : ‖z - ζ₀ μ₀‖ < m / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have hcone := (update_imVec4_mem_cone hζ₀ μ₀ hdist).2 q hq
    dsimp [F', F]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, Complex.norm_exp]
    have heta : |etaSign μ₀| = 1 := by unfold etaSign; split_ifs <;> norm_num
    have hre : (Complex.I * (minkowskiInner4 q (reVec4 (Function.update ζ₀ μ₀ z)) : ℂ) -
        (minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) : ℂ)).re =
        -minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) := by simp
    rw [heta, one_mul, hre]
    calc |q μ₀| * Real.exp (-minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)))
        ≤ q 0 * Real.exp (-((m / 2) * q 0)) :=
          mul_le_mul (abs_coord_le_zero_of_cone hq μ₀)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hq.1
      _ ≤ 1 / (Real.exp 1 * (m / 2)) := mul_exp_neg_le (by positivity) hq.1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (ζ₀ μ₀) hr)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbd (integrable_const _)
    (Eventually.of_forall fun q z _ ↦ hderiv_pt q z)).2.differentiableAt

/-- Polarized forward-tube Laplace–Fourier pairing on `OSHilbertC (mcOSData sys.hmc_os)`. -/
private def mcSpecLaplacePol
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (u v : OSHilbertC (mcOSData sys.hmc_os)) (z : Fin 4 → ℂ) : ℂ :=
  (1 / 4 : ℂ) *
    (mcSpecLaplaceDiag sys (u + v) z - mcSpecLaplaceDiag sys (u - v) z -
      Complex.I * mcSpecLaplaceDiag sys (u + Complex.I • v) z +
      Complex.I * mcSpecLaplaceDiag sys (u - Complex.I • v) z)

private lemma mcSpecLaplacePol_wick
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (u v : OSHilbertC (mcOSData sys.hmc_os))
    {τ : ℝ} (hτ : 0 < τ) (y : Fin 4 → ℝ) :
    mcSpecLaplacePol sys u v (wickVec4 τ y) =
      inner ℂ u (osSemigroupC (mcOSData sys.hmc_os) τ
        (mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ) v)) := by
  let D := mcOSData sys.hmc_os
  let A : OSHilbertC D →L[ℂ] OSHilbertC D :=
    (osSemigroupC D τ).comp (mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ))
  have hdiag : ∀ w : OSHilbertC D,
      mcSpecLaplaceDiag sys w (wickVec4 τ y) = inner ℂ w (A w) := by
    intro w
    let x_sp : Spacetime4 := spaceVec (fun k : Fin 3 ↦ y k.succ)
    have hst : stOp (osST D (mcSpaceOp sys.hmc_os)) x_sp w =
        mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ) w := by
      change osRealTime D (-(0 : ℝ)) (Cx.map (mcSpaceOp sys.hmc_os (fun k : Fin 3 ↦ y k.succ)) w) =
        mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ) w
      rw [neg_zero, osRealTime_zero D (mcOS_hcont sys.hmc_os)]; rfl
    have hspec := inner_semigroup_stOp_eq_integral (mcOSSpaceTimeLaws sys.hmc_os)
      (fun u' ↦ energyMeasure_zero_eq_zero D (mcOS_hcont sys.hmc_os) u') w hτ x_sp
    rw [hst] at hspec
    change _ = inner ℂ w (osSemigroupC D τ (mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ) w))
    rw [show osSemigroupC D τ = Cx.map (osSemigroup D τ) from rfl, hspec]
    unfold mcSpecLaplaceDiag
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    have hre_w : reVec4 (wickVec4 τ y) = x_sp := by
      funext μ; fin_cases μ <;> simp [reVec4, wickVec4, x_sp, spaceVec] <;> rfl
    have him_w : imVec4 (wickVec4 τ y) = τ • basisVec4 0 := by
      funext μ; fin_cases μ <;> simp [imVec4, wickVec4, basisVec4]
    have hmi_im : minkowskiInner4 q (τ • basisVec4 0) = τ * q 0 := by
      unfold minkowskiInner4 basisVec4; simp [mul_comm]
    dsimp only
    rw [hre_w, him_w, hmi_im, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold mcSpecLaplacePol
  rw [hdiag (u + v), hdiag (u - v), hdiag (u + Complex.I • v), hdiag (u - Complex.I • v)]
  change _ = inner ℂ u (A v)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma mcSpecLaplacePol_norm_le
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (u v : OSHilbertC (mcOSData sys.hmc_os))
    {z : Fin 4 → ℂ} (hz : imVec4 z ∈ ClosedForwardCone4D) :
    ‖mcSpecLaplacePol sys u v z‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  unfold mcSpecLaplacePol
  rw [norm_mul]
  have h14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  rw [h14]
  have htri :
      ‖mcSpecLaplaceDiag sys (u + v) z - mcSpecLaplaceDiag sys (u - v) z -
        Complex.I * mcSpecLaplaceDiag sys (u + Complex.I • v) z +
        Complex.I * mcSpecLaplaceDiag sys (u - Complex.I • v) z‖ ≤
      ‖mcSpecLaplaceDiag sys (u + v) z‖ + ‖mcSpecLaplaceDiag sys (u - v) z‖ +
        ‖mcSpecLaplaceDiag sys (u + Complex.I • v) z‖ +
        ‖mcSpecLaplaceDiag sys (u - Complex.I • v) z‖ := by
    have h1 := norm_add_le
      (mcSpecLaplaceDiag sys (u + v) z - mcSpecLaplaceDiag sys (u - v) z -
        Complex.I * mcSpecLaplaceDiag sys (u + Complex.I • v) z)
      (Complex.I * mcSpecLaplaceDiag sys (u - Complex.I • v) z)
    have h2 := norm_sub_le
      (mcSpecLaplaceDiag sys (u + v) z - mcSpecLaplaceDiag sys (u - v) z)
      (Complex.I * mcSpecLaplaceDiag sys (u + Complex.I • v) z)
    have h3 := norm_sub_le
      (mcSpecLaplaceDiag sys (u + v) z) (mcSpecLaplaceDiag sys (u - v) z)
    rw [norm_mul, Complex.norm_I, one_mul] at h1 h2
    linarith
  have hb1 := mcSpecLaplaceDiag_norm_le sys (u + v) hz
  have hb2 := mcSpecLaplaceDiag_norm_le sys (u - v) hz
  have hb3 := mcSpecLaplaceDiag_norm_le sys (u + Complex.I • v) hz
  have hb4 := mcSpecLaplaceDiag_norm_le sys (u - Complex.I • v) hz
  have hp1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h := parallelogram_law_with_norm (𝕜 := ℂ) u v
    nlinarith
  have hp2 : ‖u + Complex.I • v‖ ^ 2 + ‖u - Complex.I • v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h := parallelogram_law_with_norm (𝕜 := ℂ) u (Complex.I • v)
    rw [norm_smul, Complex.norm_I, one_mul] at h
    nlinarith
  nlinarith

private lemma mcSystemTubeKernel1_balanced_bound
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (α β : FullChannelIdx4D) {s : ℝ} (hs : 0 < s)
    {ζ : Fin 1 → Fin 4 → ℂ}
    (hζ_shift : (fun _ : Fin 1 ↦ fun μ : Fin 4 ↦
      if μ = 0 then ζ 0 0 - Complex.I * (s : ℂ) else ζ 0 μ) ∈ ForwardTubeSet 1) :
    let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
    let hw_norm : ∀ γ, ‖w γ‖ = 1 :=
      fun γ ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) γ).1
    let hw_dual : ∀ γ, star (w γ) * (θ_sign γ : ℂ) = w γ :=
      fun γ ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot γ).1
    let hV := mcSpaceOpC_laws sys.hmc_os w
    let z_half : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 (s / 2) 0
    let u := mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm hw_dual
      sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
      (mc_coneDecay sys) 0 ![α] z_half
    let v := mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm hw_dual
      sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
      (mc_coneDecay sys) 0 ![β] z_half
    ‖mcSystemTubeKernel sys hTimeRefl 1 ![α, β] ζ‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  intro w hw_norm hw_dual hV z_half u v
  have hz_half_mem : z_half ∈ ForwardTubeSet 1 := fun _ ↦ by
    have him : imVec4 (wickVec4 (s / 2) 0) = (s / 2) • basisVec4 0 := by
      funext μ; fin_cases μ <;> simp [imVec4, wickVec4, basisVec4]
    change imVec4 (wickVec4 (s / 2) 0) ∈ ForwardCone4D
    rw [him]
    refine ⟨by simp [basisVec4]; linarith, ?_⟩
    have hsq_pos : 0 < (s / 2) ^ 2 := sq_pos_of_pos (by linarith)
    unfold minkowskiSq4; simp [basisVec4]; linarith
  have hshift_eq : ∀ (u' v' : OSHilbertC (mcOSData sys.hmc_os))
      (c : ℝ), (∀ (τ : ℝ) (y : Fin 4 → ℝ), 0 < τ →
        inner ℂ u' (osSemigroupC (mcOSData sys.hmc_os) τ
          (mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ) v')) =
        (c : ℂ) * inner ℂ u (osSemigroupC (mcOSData sys.hmc_os) τ
          (mcSpaceOpC sys.hmc_os (fun k : Fin 3 ↦ y k.succ) v))) →
      ∀ ξ : Fin 1 → Fin 4 → ℂ, ξ ∈ ForwardTubeSet 1 →
        mcSpecLaplacePol sys u' v' (ξ 0) =
          (c : ℂ) * mcSystemTubeKernel sys hTimeRefl 1 ![α, β]
            (fun _ μ ↦ if μ = 0 then ξ 0 0 + Complex.I * (s : ℂ) else ξ 0 μ) := by
    intro u' v' c hc ξ hξ
    let shiftUp : (Fin 1 → Fin 4 → ℂ) → (Fin 1 → Fin 4 → ℂ) :=
      fun η _ μ ↦ if μ = 0 then η 0 0 + Complex.I * (s : ℂ) else η 0 μ
    have hshift_mem : ∀ η ∈ ForwardTubeSet 1, shiftUp η ∈ ForwardTubeSet 1 := by
      intro η hη _
      have him : imVec4 (shiftUp η 0) = imVec4 (η 0) + s • basisVec4 0 := by
        funext μ; fin_cases μ <;> simp [imVec4, shiftUp, basisVec4]
      rw [him]
      have h1 := hη 0
      refine ⟨by simp [basisVec4]; linarith [h1.1], ?_⟩
      have h12 : 0 < imVec4 (η 0) 0 ^ 2 - imVec4 (η 0) 1 ^ 2 - imVec4 (η 0) 2 ^ 2 -
          imVec4 (η 0) 3 ^ 2 := h1.2
      unfold minkowskiSq4
      simp [basisVec4]
      nlinarith [h1.1, h12, hs, mul_pos h1.1 hs, sq_pos_of_pos hs]
    let diff : (Fin 1 → Fin 4 → ℂ) → ℂ := fun η ↦
      mcSpecLaplacePol sys u' v' (η 0) -
        (c : ℂ) * mcSystemTubeKernel sys hTimeRefl 1 ![α, β] (shiftUp η)
    suffices h0 : diff ξ = 0 from sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero (m := 1) (H := diff) ?_ ?_ ξ hξ
    · intro j₀ μ₀ η₀ hη₀
      have hj0 : j₀ = 0 := Subsingleton.elim j₀ 0
      subst hj0
      have hupd0 : ∀ z : ℂ, Function.update η₀ 0 (Function.update (η₀ 0) μ₀ z) 0 =
          Function.update (η₀ 0) μ₀ z := fun z ↦ by simp
      have hd1 : DifferentiableAt ℂ
          (fun z : ℂ ↦ mcSpecLaplacePol sys u' v'
            (Function.update η₀ 0 (Function.update (η₀ 0) μ₀ z) 0)) (η₀ 0 μ₀) := by
        simp_rw [hupd0]
        unfold mcSpecLaplacePol
        exact (((((mcSpecLaplaceDiag_coord_diffAt sys (u' + v') (η₀ 0) (hη₀ 0) μ₀).sub
          (mcSpecLaplaceDiag_coord_diffAt sys (u' - v') (η₀ 0) (hη₀ 0) μ₀)).sub
          ((mcSpecLaplaceDiag_coord_diffAt sys (u' + Complex.I • v') (η₀ 0) (hη₀ 0) μ₀).const_mul
            Complex.I)).add
          ((mcSpecLaplaceDiag_coord_diffAt sys (u' - Complex.I • v') (η₀ 0) (hη₀ 0) μ₀).const_mul
            Complex.I)).const_mul (1 / 4 : ℂ))
      have hd2 : DifferentiableAt ℂ
          (fun z : ℂ ↦ (c : ℂ) * mcSystemTubeKernel sys hTimeRefl 1 ![α, β]
            (shiftUp (Function.update η₀ 0 (Function.update (η₀ 0) μ₀ z)))) (η₀ 0 μ₀) := by
        have hT := mcSystemTubeKernel_differentiableOn sys hTimeRefl 1 ![α, β]
        have hopen : IsOpen (ForwardTubeSet 1) := isOpen_forwardTubeSet 1
        have hTat : DifferentiableAt ℂ (mcSystemTubeKernel sys hTimeRefl 1 ![α, β]) (shiftUp η₀) :=
          hT.differentiableAt (hopen.mem_nhds (hshift_mem η₀ hη₀))
        have hmap : DifferentiableAt ℂ
            (fun z : ℂ ↦ shiftUp (Function.update η₀ 0 (Function.update (η₀ 0) μ₀ z)))
            (η₀ 0 μ₀) := by
          refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun ν ↦ ?_
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          simp only [shiftUp, Function.update_self]
          by_cases hν0 : ν = 0
          · subst hν0; simp only [↓reduceIte]
            by_cases hμ0 : μ₀ = 0
            · subst hμ0; simp only [Function.update_self]
              exact differentiableAt_id.add (differentiableAt_const _)
            · simp only [Function.update_of_ne (Ne.symm hμ0)]
              exact differentiableAt_const _
          · simp only [hν0, ↓reduceIte]
            by_cases hμν : ν = μ₀
            · subst hμν; simp only [Function.update_self]; exact differentiableAt_id
            · simp only [Function.update_of_ne hμν]; exact differentiableAt_const _
        have heq_at : shiftUp (Function.update η₀ 0 (Function.update (η₀ 0) μ₀ (η₀ 0 μ₀))) =
            shiftUp η₀ := by simp
        have hTat' : DifferentiableAt ℂ (mcSystemTubeKernel sys hTimeRefl 1 ![α, β])
            (shiftUp (Function.update η₀ 0 (Function.update (η₀ 0) μ₀ (η₀ 0 μ₀)))) := by
          rwa [heq_at]
        exact (hTat'.comp (η₀ 0 μ₀) hmap).const_mul (c : ℂ)
      exact hd1.sub hd2
    · intro τ y hτ
      dsimp only [diff]
      rw [mcSpecLaplacePol_wick sys u' v' (hτ 0) (y 0), hc (τ 0) (y 0) (hτ 0)]
      have hsp := spaceOp_mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
        w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
        hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![β]
        (fun k : Fin 3 ↦ y 0 k.succ) hz_half_mem
      have hsh1_mem : shiftSlot0 0 (spaceVec (fun k : Fin 3 ↦ y 0 k.succ)) z_half ∈
          ForwardTubeSet 1 := fun j ↦ by
        rw [Subsingleton.elim j 0]
        have him : imVec4 (shiftSlot0 0 (spaceVec (fun k : Fin 3 ↦ y 0 k.succ)) z_half 0) =
            imVec4 (z_half 0) := by
          funext μ; fin_cases μ <;> simp [imVec4, shiftSlot0, spaceVec]
        rw [him]; exact hz_half_mem 0
      have hsg := osSemigroupC_mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
        w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
        hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![β] (hτ 0) hsh1_mem
      have hsh2_mem :
          shiftImagTime0 0 (τ 0) (shiftSlot0 0 (spaceVec (fun k : Fin 3 ↦ y 0 k.succ)) z_half) ∈
            ForwardTubeSet 1 := fun j ↦ by
        rw [Subsingleton.elim j 0]
        have him : imVec4 (shiftImagTime0 0 (τ 0)
              (shiftSlot0 0 (spaceVec (fun k : Fin 3 ↦ y 0 k.succ)) z_half) 0) =
            (s / 2 + τ 0) • basisVec4 0 := by
          funext μ; fin_cases μ <;>
            simp [imVec4, shiftImagTime0, shiftSlot0, spaceVec, z_half, wickVec4, basisVec4]
        rw [him]
        refine ⟨by simp [basisVec4]; linarith [hτ 0], ?_⟩
        have hsq_pos : 0 < (s / 2 + τ 0) ^ 2 := sq_pos_of_pos (by linarith [hτ 0])
        unfold minkowskiSq4; simp [basisVec4]; linarith
      have hjoin := inner_mcTubeStateKernel_eq_mcTubeKernel sys.hmc_os sys.hPerm_mix hTimeRefl
        sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
        (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 0 ![α] ![β]
        hz_half_mem hsh2_mem
      have hchan : (fun k : Fin (0 + 1 + 0 + 1) ↦
            Fin.append (fun i : Fin 1 ↦ (![α] : Fin 1 → FullChannelIdx4D) (Fin.rev i)) ![β]
              (Fin.cast (Nat.add_assoc 1 0 1) k)) = ![α, β] := by
        funext k; fin_cases k <;> rfl
      have hpt : seamJoin 0 0 z_half
            (shiftImagTime0 0 (τ 0)
              (shiftSlot0 0 (spaceVec (fun k : Fin 3 ↦ y 0 k.succ)) z_half)) =
          shiftUp (fun j ↦ wickVec4 (τ j) (y j)) := by
        funext j μ
        fin_cases j; fin_cases μ
        · simp [seamJoin, shiftUp, shiftImagTime0, shiftSlot0, spaceVec, z_half, wickVec4]
          ring
        all_goals
          simp [seamJoin, shiftUp, shiftImagTime0, shiftSlot0, spaceVec, z_half, wickVec4]
          rfl
      dsimp only [u, v]
      rw [hsp, hsg, hjoin, hchan, hpt]
      change (c : ℂ) * mcSystemTubeKernel sys hTimeRefl 1 ![α, β]
          (shiftUp (fun j ↦ wickVec4 (τ j) (y j))) -
        (c : ℂ) * mcSystemTubeKernel sys hTimeRefl 1 ![α, β]
          (shiftUp (fun j ↦ wickVec4 (τ j) (y j))) = 0
      exact sub_self _
  let ξ : Fin 1 → Fin 4 → ℂ := fun _ μ ↦
    if μ = 0 then ζ 0 0 - Complex.I * (s : ℂ) else ζ 0 μ
  have hre_ξ : (fun _ : Fin 1 ↦ fun μ : Fin 4 ↦
      if μ = 0 then ξ 0 0 + Complex.I * (s : ℂ) else ξ 0 μ) = ζ := by
    funext j μ
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    dsimp only [ξ]
    by_cases hμ : μ = 0
    · subst hμ; simp
    · simp [hμ]
  by_cases hu0 : u = 0
  · have hzero := hshift_eq 0 v 1 (fun τ y _ ↦ by
      rw [hu0, inner_zero_left, Complex.ofReal_one, one_mul]) ξ hζ_shift
    rw [hre_ξ, Complex.ofReal_one, one_mul] at hzero
    have hpol0 : mcSpecLaplacePol sys 0 v (ξ 0) = 0 := by
      unfold mcSpecLaplacePol
      have hneg : ∀ w_v : OSHilbertC (mcOSData sys.hmc_os),
          mcSpecLaplaceDiag sys (-w_v) (ξ 0) = mcSpecLaplaceDiag sys w_v (ξ 0) := by
        intro w_v
        have hmeq : momentumMeasure (mcOSSpaceTimeLaws sys.hmc_os) (-w_v) =
            momentumMeasure (mcOSSpaceTimeLaws sys.hmc_os) w_v := by
          refine momentumMeasure_unique (mcOSSpaceTimeLaws sys.hmc_os) (-w_v)
            (ν := momentumMeasure (mcOSSpaceTimeLaws sys.hmc_os) w_v) fun x ↦ ?_
          rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
          exact momentumMeasure_spec (mcOSSpaceTimeLaws sys.hmc_os) w_v x
        unfold mcSpecLaplaceDiag; rw [hmeq]
      rw [zero_add, zero_add, zero_sub, zero_sub, hneg v, hneg (Complex.I • v),
        sub_self, zero_sub, neg_add_cancel, mul_zero]
    rw [← hzero, hpol0, norm_zero]; positivity
  · by_cases hv0 : v = 0
    · have hzero := hshift_eq u 0 1 (fun τ y _ ↦ by
        rw [hv0, map_zero, map_zero, inner_zero_right, mul_zero]) ξ hζ_shift
      rw [hre_ξ, Complex.ofReal_one, one_mul] at hzero
      have hpol0 : mcSpecLaplacePol sys u 0 (ξ 0) = 0 := by
        unfold mcSpecLaplacePol
        simp only [smul_zero, add_zero, sub_zero, sub_self, zero_sub, neg_add_cancel, mul_zero]
      rw [← hzero, hpol0, norm_zero]; positivity
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let r_u : ℝ := Real.sqrt (‖v‖ / ‖u‖)
      let r_v : ℝ := Real.sqrt (‖u‖ / ‖v‖)
      have hru_v : r_u * r_v = 1 := by
        dsimp [r_u, r_v]
        rw [← Real.sqrt_mul (div_nonneg hvn.le hun.le)]
        have hdiv1 : (‖v‖ / ‖u‖) * (‖u‖ / ‖v‖) = 1 := by field_simp [hun.ne', hvn.ne']
        rw [hdiv1, Real.sqrt_one]
      let u' : OSHilbertC (mcOSData sys.hmc_os) := (r_u : ℂ) • u
      let v' : OSHilbertC (mcOSData sys.hmc_os) := (r_v : ℂ) • v
      have heq := hshift_eq u' v' 1 (fun τ y _ ↦ by
        dsimp only [u', v']
        rw [(mcSpaceOpC sys.hmc_os _).map_smul (r_v : ℂ) v,
          (osSemigroupC (mcOSData sys.hmc_os) τ).map_smul (r_v : ℂ),
          inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, hru_v, Complex.ofReal_one, one_mul])
        ξ hζ_shift
      rw [hre_ξ, Complex.ofReal_one, one_mul] at heq
      rw [← heq]
      have hcl : imVec4 (ξ 0) ∈ ClosedForwardCone4D := ⟨(hζ_shift 0).1.le, (hζ_shift 0).2.le⟩
      have hbd := mcSpecLaplacePol_norm_le sys u' v' hcl
      have hu'_sq : ‖u'‖ ^ 2 = ‖u‖ * ‖v‖ := by
        dsimp [u', r_u]
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (div_nonneg hvn.le hun.le), div_mul_eq_mul_div, div_eq_iff hun.ne']
        ring
      have hv'_sq : ‖v'‖ ^ 2 = ‖u‖ * ‖v‖ := by
        dsimp [v', r_v]
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (div_nonneg hun.le hvn.le), div_mul_eq_mul_div, div_eq_iff hvn.ne']
        ring
      rw [hu'_sq, hv'_sq] at hbd
      linarith

/-- Explicit `R = 1` norm bound on `mcTubeStateKernel 0 ![α] ![wickVec4 (s/2) 0]` with
    universal `α`-independent `d_g_1` and linear-in-`p_chan α` exponent `d_g_1 + p_chan α`. -/
private lemma mcTubeStateKernel0_wick_norm_le
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    ∃ (d_g1 : ℕ) (C_st : FullChannelIdx4D → ℝ),
      (∀ α : FullChannelIdx4D, 0 ≤ C_st α) ∧
      ∀ (α : FullChannelIdx4D) {s : ℝ}, 0 < s → s ≤ 1 / 2 →
        let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
        let hw_norm : ∀ γ, ‖w γ‖ = 1 :=
          fun γ ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) γ).1
        let hw_dual : ∀ γ, star (w γ) * (θ_sign γ : ℂ) = w γ :=
          fun γ ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot γ).1
        let hV := mcSpaceOpC_laws sys.hmc_os w
        ‖mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm hw_dual
            sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1
            hV.2.2.2 (mc_coneDecay sys) 0 ![α] (fun _ ↦ wickVec4 (s / 2) 0)‖ ≤
          C_st α * s ^ (-(d_g1 + sys.p_chan α : ℤ)) := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ γ, ‖w γ‖ = 1 :=
    fun γ ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) γ).1
  have hw_dual : ∀ γ, star (w γ) * (θ_sign γ : ℂ) = w γ :=
    fun γ ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot γ).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  obtain ⟨C_tube, d_c, d_W, d_g, hCt_nn, htube_bd⟩ :=
    norm_cwTube_poly_le (B := 4) (by norm_num) 2 1 1
  let C_st : FullChannelIdx4D → ℝ := fun α ↦
    C_tube * (2 : ℝ) ^ d_c * (4 * sys.C_chan α * (2 : ℝ) ^ (sys.p_chan α)) *
      (4 : ℝ) ^ d_W * (4 : ℝ) ^ (d_g + sys.p_chan α)
  have hCst_nn : ∀ α : FullChannelIdx4D, 0 ≤ C_st α := fun α ↦ by
    have := sys.hC_chan_ge_one α; dsimp [C_st]; positivity
  refine ⟨d_g, C_st, hCst_nn, fun α {s} hs hs_le ↦ ?_⟩
  let ζ : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 (s / 2) 0
  let g : ℝ := s / 4
  let s₀ : ℝ := s / 8
  let μ : ℝ := s₀ / 2
  have hg0 : 0 < g := by dsimp [g]; linarith
  have hg1 : g ≤ 1 := by dsimp [g]; linarith
  have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith
  have hμ : 0 < μ := by dsimp [μ, s₀]; linarith
  have hz_s₀ : ∀ j : Fin 1,
      eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (ζ j 0).im := fun _ ↦ by
    have he0 : eucl (fun k : Fin 3 ↦ (wickVec4 (s / 2) 0 k.succ).im) = 0 := by
      unfold eucl wickVec4; simp
    change eucl (fun k : Fin 3 ↦ (wickVec4 (s / 2) 0 k.succ).im) + 2 * s₀ <
      (wickVec4 (s / 2) 0 0).im
    rw [he0]
    simp only [wickVec4, ↓reduceIte, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    dsimp [s₀]; linarith
  dsimp only
  rw [mcTubeStateKernel_eq_mcVs0 sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm hw_dual
    sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
    (mc_coneDecay sys) hs₀ 0 ![α] hz_s₀]
  let p_pt : TP 1 := shiftGapState s₀ (tubeCoord 1 ζ)
  have hp_mem : p_pt ∈ tubeSet 1 3 :=
    shiftGapState_mem_tubeSet_of_narrow hs₀.le fun j ↦ by
      change eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (-Complex.I * ζ j 0).re
      rw [re_neg_I_mul]; exact hz_s₀ j
  have htend := (mcVs0_tendsto sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm hw_dual
    sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
    (mc_coneDecay sys) hs₀ 0 ![α] hp_mem).norm
  have hbox_p : ∀ j : Fin 1, ‖p_pt.1 j‖ ≤ (4 : ℝ) ∧ (p_pt.1 j).re ≤ (4 : ℝ) ∧
      eucl (fun k : Fin 3 ↦ (p_pt.2 j k).im) + g ≤ (p_pt.1 j).re := by
    intro j
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    have hp1 : p_pt.1 0 = ((3 * s / 8 : ℝ) : ℂ) := by
      change -Complex.I * (Complex.I * ((s / 2 : ℝ) : ℂ)) - ((s / 8 : ℝ) : ℂ) = _
      have hI : -Complex.I * Complex.I = (1 : ℂ) := by
        calc -Complex.I * Complex.I = -(Complex.I ^ 2) := by ring
          _ = 1 := by rw [Complex.I_sq]; ring
      rw [← mul_assoc, hI, one_mul]
      push_cast; ring
    have hp2 : eucl (fun k : Fin 3 ↦ (p_pt.2 0 k).im) = 0 := by
      unfold eucl; simp [p_pt, shiftGapState, tubeCoord, ζ, wickVec4]
    rw [hp1, hp2, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
    refine ⟨by linarith, by linarith, ?_⟩
    dsimp [g]; linarith
  have hmin_eq : min 1 (2 * μ) = g / 2 := by
    have hle : 2 * μ ≤ 1 := by dsimp [μ, s₀]; linarith
    rw [min_eq_right hle]; dsimp [μ, s₀, g]; ring
  have hginv : (min 1 (2 * μ))⁻¹ = 2 * g⁻¹ := by
    rw [hmin_eq]; field_simp [hg0.ne']
  have hGn_le : ∀ n : ℕ, ‖mcVn sys.hmc_os w hs₀ 0 n ![α] p_pt‖ ≤
      C_st α * s ^ (-(d_g + sys.p_chan α : ℤ)) := fun n ↦ by
    have hTH := mcWordSys_tubeHyp sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm
      hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1
      hV.2.2.2 hμ
    have ho_len := mcStateLetters_ord_sum s₀ hs₀ 0 n ![α]
    have hcw := htube_bd (mcWordSys sys.hmc_os w μ) hTH (mc_coneDecay sys) hg0 hg1
      (by norm_num : (1 : ℝ) ≤ 4) (mcStateLetters s₀ hs₀ 0 n ![α]) p_pt.1 p_pt.2 ho_len hbox_p
    have hnu : (∏ j : Fin (0 + 1 + 1),
        mcNuL sys.C_chan sys.p_chan μ (mcLettersOf (mcStateLetters s₀ hs₀ 0 n ![α] j))) =
        4 * sys.C_chan α * (2 : ℝ) ^ (sys.p_chan α) * (g⁻¹) ^ (sys.p_chan α) := by
      rw [mcStateLetters_nu_prod sys.C_chan sys.p_chan s₀ hs₀ 0 n ![α]]
      have hginv' : (min 1 (2 * (s₀ / 2)))⁻¹ = 2 * g⁻¹ := by
        change (min 1 (2 * μ))⁻¹ = 2 * g⁻¹
        exact hginv
      refine (Fin.prod_univ_one _).trans ?_
      change 4 * sys.C_chan α * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ (sys.p_chan α) = _
      rw [hginv', mul_pow]
      ring
    rw [hnu] at hcw
    have hg_eq : g⁻¹ = 4 * s⁻¹ := by
      change (s / 4)⁻¹ = 4 * s⁻¹
      rw [inv_div]; ring
    have hzp : s ^ (-(d_g + sys.p_chan α : ℤ)) = (s⁻¹) ^ d_g * (s⁻¹) ^ (sys.p_chan α) := by
      rw [← Nat.cast_add, _root_.zpow_neg, zpow_natCast, ← inv_pow, pow_add]
    refine hcw.trans_eq ?_
    rw [hzp, hg_eq]
    dsimp only [C_st]
    rw [mul_pow, mul_pow, pow_add (4 : ℝ) d_g (sys.p_chan α)]
    ring
  exact le_of_tendsto htend (Eventually.of_forall hGn_le)

/-- **`MCTW1a` Part 1 (`mcSystemTubeKernel_hasGlobalTubePolyBound1`):**
    Proves **global** `HasTubePolyBound 0` and **global** `HasTubePolyBound 1` on
    `mcSystemTubeKernel sys hTimeRefl` (removing the `‖imVec4 (ζ 0)‖ ≤ R` cap uniformly across all
    of `ForwardTubeSet 1`!), together with the sharper uniform bounded-cone-gap bound with
    explicit linear-in-`p_chan` exponent `2 * d_g1 + p_chan α + p_chan β`. -/
theorem mcSystemTubeKernel_hasGlobalTubePolyBound1
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    (∀ αs : Fin 1 → FullChannelIdx4D,
      HasTubePolyBound 0 (mcSystemTubeKernel sys hTimeRefl 0 αs)) ∧
    (∀ α β : FullChannelIdx4D,
      HasTubePolyBound 1 (mcSystemTubeKernel sys hTimeRefl 1 ![α, β])) ∧
    (∃ (d_g1 : ℕ) (C_pair : FullChannelIdx4D → FullChannelIdx4D → ℝ),
      (∀ α β : FullChannelIdx4D, 0 ≤ C_pair α β) ∧
      ∀ (α β : FullChannelIdx4D) (ζ : Fin 1 → Fin 4 → ℂ), ζ ∈ ForwardTubeSet 1 →
        ‖mcSystemTubeKernel sys hTimeRefl 1 ![α, β] ζ‖ ≤
          C_pair α β *
            (min 1 (coneGap4D (imVec4 (ζ 0)))) ^
              (-(2 * d_g1 + sys.p_chan α + sys.p_chan β : ℤ))) := by
  obtain ⟨d_g1, C_st, hCst_nn, hst_bd⟩ := mcTubeStateKernel0_wick_norm_le sys hTimeRefl
  let C_pair : FullChannelIdx4D → FullChannelIdx4D → ℝ := fun α β ↦
    2 * C_st α * C_st β * (2 : ℝ) ^ (2 * d_g1 + sys.p_chan α + sys.p_chan β)
  have hCp_nn : ∀ α β : FullChannelIdx4D, 0 ≤ C_pair α β := fun α β ↦ by
    have := hCst_nn α; have := hCst_nn β; dsimp [C_pair]; positivity
  have hunif : ∀ (α β : FullChannelIdx4D) (ζ : Fin 1 → Fin 4 → ℂ), ζ ∈ ForwardTubeSet 1 →
      ‖mcSystemTubeKernel sys hTimeRefl 1 ![α, β] ζ‖ ≤
        C_pair α β *
          (min 1 (coneGap4D (imVec4 (ζ 0)))) ^
            (-(2 * d_g1 + sys.p_chan α + sys.p_chan β : ℤ)) := by
    intro α β ζ hζ
    let g_cap : ℝ := min 1 (coneGap4D (imVec4 (ζ 0)))
    have hg_pos : 0 < g_cap := lt_min one_pos (coneGap4D_pos (hζ 0))
    have hg_le1 : g_cap ≤ 1 := min_le_left _ _
    have hg_le_gap : g_cap ≤ coneGap4D (imVec4 (ζ 0)) := min_le_right _ _
    let s : ℝ := g_cap / 2
    have hs_pos : 0 < s := half_pos hg_pos
    have hs_le : s ≤ 1 / 2 := by dsimp [s]; linarith
    have hshift : (fun _ : Fin 1 ↦ fun μ : Fin 4 ↦
        if μ = 0 then ζ 0 0 - Complex.I * (s : ℂ) else ζ 0 μ) ∈ ForwardTubeSet 1 := fun _ ↦ by
      have him : imVec4 (fun μ : Fin 4 ↦
          if μ = 0 then ζ 0 0 - Complex.I * (s : ℂ) else ζ 0 μ) =
          imVec4 (ζ 0) - s • basisVec4 0 := by
        funext μ; fin_cases μ <;> simp [imVec4, basisVec4]
      rw [him]
      have hgap_eq : coneGap4D (imVec4 (ζ 0)) =
          (imVec4 (ζ 0) 0) -
            Real.sqrt ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 + (imVec4 (ζ 0) 3) ^ 2) := rfl
      have hsq_nn : 0 ≤ (imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 + (imVec4 (ζ 0) 3) ^ 2 := by
        positivity
      have h0_pos : 0 < imVec4 (ζ 0) 0 - s := by
        have hsqrt_nn : 0 ≤ Real.sqrt ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 +
            (imVec4 (ζ 0) 3) ^ 2) := Real.sqrt_nonneg _
        dsimp [s]; linarith
      refine ⟨by simpa [basisVec4] using h0_pos, ?_⟩
      unfold minkowskiSq4
      simp only [Pi.sub_apply, Pi.smul_apply, basisVec4, ↓reduceIte, smul_eq_mul, mul_one,
        Fin.reduceEq, mul_zero, sub_zero]
      have hlt : Real.sqrt ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 + (imVec4 (ζ 0) 3) ^ 2) <
          imVec4 (ζ 0) 0 - s := by
        dsimp [s]; linarith
      have hsq_lt : (Real.sqrt ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 +
            (imVec4 (ζ 0) 3) ^ 2)) ^ 2 < (imVec4 (ζ 0) 0 - s) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 +
          (imVec4 (ζ 0) 3) ^ 2)]) hlt
      rw [Real.sq_sqrt hsq_nn] at hsq_lt
      linarith
    have hbal := mcSystemTubeKernel1_balanced_bound sys hTimeRefl α β hs_pos hshift
    have hbu := hst_bd α hs_pos hs_le
    have hbv := hst_bd β hs_pos hs_le
    have hprod : 2 * (C_st α * s ^ (-(d_g1 + sys.p_chan α : ℤ))) *
          (C_st β * s ^ (-(d_g1 + sys.p_chan β : ℤ))) =
        C_pair α β * g_cap ^ (-(2 * d_g1 + sys.p_chan α + sys.p_chan β : ℤ)) := by
      have hz : ∀ n : ℕ, s ^ (-(n : ℤ)) = (2 : ℝ) ^ n * (g_cap⁻¹) ^ n := fun n ↦ by
        rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
        change ((g_cap / 2)⁻¹) ^ n = _
        rw [inv_div, div_eq_mul_inv, mul_pow]
      have hzg : ∀ n : ℕ, g_cap ^ (-(n : ℤ)) = (g_cap⁻¹) ^ n := fun n ↦ by
        rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      have hcα : (d_g1 + sys.p_chan α : ℤ) = ((d_g1 + sys.p_chan α : ℕ) : ℤ) :=
        (Nat.cast_add _ _).symm
      have hcβ : (d_g1 + sys.p_chan β : ℤ) = ((d_g1 + sys.p_chan β : ℕ) : ℤ) :=
        (Nat.cast_add _ _).symm
      have hcP : (2 * d_g1 + sys.p_chan α + sys.p_chan β : ℤ) =
          ((2 * d_g1 + sys.p_chan α + sys.p_chan β : ℕ) : ℤ) := by norm_cast
      have hpow2 : (2 : ℝ) ^ (2 * d_g1 + sys.p_chan α + sys.p_chan β) =
          (2 : ℝ) ^ (d_g1 + sys.p_chan α) * (2 : ℝ) ^ (d_g1 + sys.p_chan β) := by
        rw [← pow_add]; congr 1; omega
      have hpowg : (g_cap⁻¹) ^ (2 * d_g1 + sys.p_chan α + sys.p_chan β) =
          (g_cap⁻¹) ^ (d_g1 + sys.p_chan α) * (g_cap⁻¹) ^ (d_g1 + sys.p_chan β) := by
        rw [← pow_add]; congr 1; omega
      rw [hcα, hcβ, hcP, hz, hz, hzg]
      dsimp only [C_pair]
      rw [hpow2, hpowg]; ring
    refine hbal.trans ?_
    rw [← hprod]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hbu zero_le_two) hbv
      (norm_nonneg _) (mul_nonneg zero_le_two (mul_nonneg (hCst_nn α) (by positivity)))
  refine ⟨fun αs ↦ ?_, fun α β ↦ ?_, d_g1, C_pair, hCp_nn, hunif⟩
  · refine ⟨‖mcSystemTubeKernel sys hTimeRefl 0 αs 0‖, 0, 0, norm_nonneg _, fun ζ _ ↦ ?_⟩
    rw [Subsingleton.elim ζ 0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact le_rfl
  · let P : ℕ := 2 * d_g1 + sys.p_chan α + sys.p_chan β
    refine ⟨C_pair α β, P, P, hCp_nn α β, fun ζ hζ ↦ ?_⟩
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have hgap_pos : 0 < coneGap4D (imVec4 (ζ 0)) := coneGap4D_pos (hζ 0)
    have hgap_le : coneGap4D (imVec4 (ζ 0)) ≤ 1 + ‖ζ 0‖ := by
      have h1 : coneGap4D (imVec4 (ζ 0)) ≤ imVec4 (ζ 0) 0 := by
        unfold coneGap4D
        linarith [Real.sqrt_nonneg ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 +
          (imVec4 (ζ 0) 3) ^ 2)]
      have h2 : imVec4 (ζ 0) 0 ≤ ‖ζ 0 0‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm (ζ 0 0))
      have h3 : ‖ζ 0 0‖ ≤ ‖ζ 0‖ := norm_le_pi_norm (ζ 0) 0
      linarith
    have hrat : (min 1 (coneGap4D (imVec4 (ζ 0)))) ^ (-(P : ℤ)) ≤
        (1 + ‖ζ 0‖) ^ P * (coneGap4D (imVec4 (ζ 0))) ^ (-(P : ℤ)) := by
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      rcases le_total 1 (coneGap4D (imVec4 (ζ 0))) with hge | hle
      · rw [min_eq_left hge, one_pow, inv_one]
        have h1 : (coneGap4D (imVec4 (ζ 0))) ^ P ≤ (1 + ‖ζ 0‖) ^ P :=
          pow_le_pow_left₀ hgap_pos.le hgap_le P
        have hp_pos : 0 < (coneGap4D (imVec4 (ζ 0))) ^ P := pow_pos hgap_pos P
        exact (le_mul_inv_iff₀ hp_pos).mpr (by rwa [one_mul])
      · rw [min_eq_right hle]
        have h1 : (1 : ℝ) ≤ (1 + ‖ζ 0‖) ^ P := one_le_pow₀ (by linarith [norm_nonneg (ζ 0)])
        calc ((coneGap4D (imVec4 (ζ 0))) ^ P)⁻¹
            = 1 * ((coneGap4D (imVec4 (ζ 0))) ^ P)⁻¹ := (one_mul _).symm
          _ ≤ (1 + ‖ζ 0‖) ^ P * ((coneGap4D (imVec4 (ζ 0))) ^ P)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
    have hP_cast : (2 * d_g1 + sys.p_chan α + sys.p_chan β : ℤ) = (P : ℤ) := by
      dsimp [P]
    have hu1 := hunif α β ζ hζ
    rw [hP_cast] at hu1
    refine hu1.trans ?_
    rw [mul_assoc (C_pair α β)]
    exact mul_le_mul_of_nonneg_left hrat (hCp_nn α β)

private lemma norm_rampShiftVec1_timeAxisEta :
    ‖rampShiftVec 1 timeAxisEta‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro μ
  fin_cases k <;> fin_cases μ <;> simp [rampShiftVec, timeAxisEta]

private lemma iteratedFDeriv_succ_cons_eq_fderiv_mctw {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (m : ℕ) (v₀ : E) (vt : Fin m → E) (z : E) :
    iteratedFDeriv ℝ (m + 1) g z (Fin.cons v₀ vt) =
      fderiv ℝ (fun w : E ↦ iteratedFDeriv ℝ m g w vt) z v₀ := by
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) z :=
    (hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))) z
  have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ vt).hasFDerivAt.comp z
    hd.hasFDerivAt).fderiv
  exact (ContinuousLinearMap.ext_iff.mp hcomp v₀).symm

private lemma fderiv_iteratedFDeriv_apply_comm_mctw {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ∀ (m : ℕ) (vs : Fin m → E) (y u : E),
      fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ m g z vs) y u =
        iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ g z u) y vs := by
  intro m
  induction m with
  | zero =>
    intro vs y u
    simp only [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro vs y u
    rw [← Fin.cons_self_tail vs]
    set v₀ := vs 0
    set vt := Fin.tail vs
    have hgu_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : E ↦ fderiv ℝ g z u) :=
      (ContinuousLinearMap.apply ℝ ℂ u).contDiff.comp (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hL_eq : (fun z : E ↦ iteratedFDeriv ℝ (m + 1) g z (Fin.cons v₀ vt)) =
        fun z : E ↦ fderiv ℝ (fun w : E ↦ iteratedFDeriv ℝ m g w vt) z v₀ :=
      funext fun z ↦ iteratedFDeriv_succ_cons_eq_fderiv_mctw hg m v₀ vt z
    have hR : iteratedFDeriv ℝ (m + 1) (fun z : E ↦ fderiv ℝ g z u) y (Fin.cons v₀ vt) =
        fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ m (fun w : E ↦ fderiv ℝ g w u) z vt) y v₀ :=
      iteratedFDeriv_succ_cons_eq_fderiv_mctw hgu_cd m v₀ vt y
    have hih_fn : (fun z : E ↦ iteratedFDeriv ℝ m (fun w : E ↦ fderiv ℝ g w u) z vt) =
        fun z : E ↦ fderiv ℝ (fun w : E ↦ iteratedFDeriv ℝ m g w vt) z u :=
      funext fun z ↦ (ih vt z u).symm
    rw [hL_eq, hR, hih_fn]
    let ψ : E → ℂ := fun w ↦ iteratedFDeriv ℝ m g w vt
    have hψ_diff : Differentiable ℝ (fderiv ℝ ψ) := by
      have hψ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ vt).contDiff.comp
          (contDiff_infty.mpr fun k ↦
            hg.iteratedFDeriv_right (m := (k : ℕ∞)) (i := m) (by exact_mod_cast le_top))
      exact (hψ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
    have hψ_c2 : ContDiffAt ℝ 2 ψ y := by
      have hψ_2 : ContDiff ℝ 2 ψ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ vt).contDiff.comp
          (hg.iteratedFDeriv_right (m := (2 : ℕ∞)) (i := m) (by exact_mod_cast le_top))
      exact hψ_2.contDiffAt
    have heval_v₀ : fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z v₀) y =
        (ContinuousLinearMap.apply ℝ ℂ v₀).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ v₀).hasFDerivAt.comp y (hψ_diff y).hasFDerivAt).fderiv
    have heval_u : fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z u) y =
        (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp y (hψ_diff y).hasFDerivAt).fderiv
    change fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z v₀) y u =
      fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z u) y v₀
    rw [heval_v₀, heval_u]
    exact (hψ_c2.isSymmSndFDerivAt (by simp)).eq u v₀

private lemma seminorm_rampDerivCLM1_le (a j : ℕ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    SchwartzMap.seminorm ℂ a j (rampDerivCLM 1 timeAxisEta F) ≤
      SchwartzMap.seminorm ℂ a (j + 1) F := by
  refine SchwartzMap.seminorm_le_bound ℂ a j _ (apply_nonneg _ _) fun x ↦ ?_
  have hnorm_j : ‖iteratedFDeriv ℝ j (⇑(rampDerivCLM 1 timeAxisEta F)) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ := by
    refine (iteratedFDeriv ℝ j (⇑(rampDerivCLM 1 timeAxisEta F)) x).opNorm_le_bound
      (norm_nonneg _) fun vs ↦ ?_
    let e := rampShiftVec 1 timeAxisEta
    let ws : Fin (j + 1) → SpacetimeN 2 := Fin.cons e vs
    have h1 : iteratedFDeriv ℝ j (⇑(rampDerivCLM 1 timeAxisEta F)) x vs =
        iteratedFDeriv ℝ (j + 1) (⇑F) x ws := by
      have hfn : (⇑(rampDerivCLM 1 timeAxisEta F) : SpacetimeN 2 → ℂ) =
          fun z ↦ fderiv ℝ (⇑F) z e := rfl
      have hF_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑F) := F.smooth'
      rw [hfn, ← fderiv_iteratedFDeriv_apply_comm_mctw hF_cd j vs x e,
        iteratedFDeriv_succ_cons_eq_fderiv_mctw hF_cd j e vs x]
    rw [h1]
    calc ‖iteratedFDeriv ℝ (j + 1) (⇑F) x ws‖
        ≤ ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * ∏ l : Fin (j + 1), ‖ws l‖ :=
          (iteratedFDeriv ℝ (j + 1) (⇑F) x).le_opNorm ws
      _ = ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * (‖e‖ * ∏ l : Fin j, ‖vs l‖) := by
          rw [Fin.prod_univ_succ]; simp only [ws, Fin.cons_zero, Fin.cons_succ]
      _ ≤ ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * (1 * ∏ l : Fin j, ‖vs l‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right norm_rampShiftVec1_timeAxisEta
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * ∏ l : Fin j, ‖vs l‖ := by rw [one_mul]
  exact (mul_le_mul_of_nonneg_left hnorm_j (by positivity)).trans
    (SchwartzMap.le_seminorm ℂ a (j + 1) F x)

private lemma seminorm_rampDerivCLM1_pow_le (r a j : ℕ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    SchwartzMap.seminorm ℂ a j (((rampDerivCLM 1 timeAxisEta) ^ r) F) ≤
      SchwartzMap.seminorm ℂ a (j + r) F := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine (seminorm_rampDerivCLM1_le a j _).trans ?_
    have h := ih (j + 1)
    rwa [show j + 1 + r = j + (r + 1) by omega] at h

private lemma seminorm_onePtSpacetimeCLE_le (a j : ℕ) (f : SchwartzMap Spacetime4 ℂ) :
    SchwartzMap.seminorm ℂ a j
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f) ≤
      SchwartzMap.seminorm ℂ a j f := by
  refine SchwartzMap.seminorm_le_bound ℂ a j _ (apply_nonneg _ _) fun x ↦ ?_
  have hnorm_x : ‖x‖ = ‖onePtSpacetimeCLE x‖ := by
    have h1 : ‖x‖ = ‖x 0‖ := by
      refine le_antisymm ?_ (norm_le_pi_norm x 0)
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k; rw [Subsingleton.elim k 0]
    exact h1
  have hderiv : ‖iteratedFDeriv ℝ j
        (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f)) x‖ ≤
      ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)‖ := by
    have hcomp : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f) :
        SpacetimeN 1 → ℂ) = (⇑f) ∘ (onePtSpacetimeCLE : SpacetimeN 1 →L[ℝ] Spacetime4) := rfl
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (onePtSpacetimeCLE : _ →L[ℝ] _)
      (f.smooth ⊤) x (by simp)]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun vs ↦ ?_
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    calc ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x) (fun k ↦ onePtSpacetimeCLE (vs k))‖
        ≤ ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)‖ *
            ∏ k : Fin j, ‖onePtSpacetimeCLE (vs k)‖ :=
          (iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)‖ * ∏ k : Fin j, ‖vs k‖ := by
          congr 1
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          refine le_antisymm (norm_le_pi_norm (vs k) 0) ?_
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro i; rw [Subsingleton.elim i 0]; exact le_rfl
  rw [hnorm_x]
  exact (mul_le_mul_of_nonneg_left hderiv (by positivity)).trans
    (SchwartzMap.le_seminorm ℂ a j f (onePtSpacetimeCLE x))

private lemma boundaryWightman1_seminorm_bound_of_poly
    {T : (Fin 1 → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet 1))
    (hT_poly : HasBoundedImTubePolyBound 1 T)
    {C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet 1,
      ‖T ζ‖ ≤ C * (∏ j : Fin 1, (1 + ‖ζ j‖) ^ p) *
        (∏ j : Fin 1, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ)))) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ F : SchwartzMap (SpacetimeN 2) ℂ,
      ‖boundedImBoundaryWightman T hT_holo hT_poly timeAxisEta timeAxisEta_mem_forwardCone4D F‖ ≤
        C_W * (Finset.Iic ((9 + p, p + 1) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) F := by
  let η := timeAxisEta
  have hη : η ∈ ForwardCone4D := timeAxisEta_mem_forwardCone4D
  have hT_glob : HasTubePolyBound 1 T := ⟨C, p, p, hC, hB⟩
  let deg : ℕ := 4 * (1 + 1) + 1
  let K_sem : ℕ := deg + 1 * p
  have hK_eq : K_sem = 9 + p := by dsimp [K_sem, deg]; omega
  let I_deg : ℝ := ∫ x : SpacetimeN 2, (1 + ‖x‖) ^ (-(deg : ℝ))
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let C_η : ℝ := C * (2 + 2 * ‖η‖) ^ (1 * p) * (coneGap4D η) ^ (-(1 * p : ℤ)) *
      (2 : ℝ) ^ K_sem * I_deg
  have hCη_nn : 0 ≤ C_η := by
    have := coneGap4D_pos hη; dsimp [C_η]; positivity
  refine ⟨C_η * ((p + 2 : ℕ) : ℝ), by positivity, fun F ↦ ?_⟩
  let q_all : Seminorm ℂ (SchwartzMap (SpacetimeN 2) ℂ) :=
    (Finset.Iic ((9 + p, p + 1) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ)
  have htend_W := (tendsto_boundedIm_boundary T hT_holo hT_poly η hη F).norm
  have hq_ramp : ∀ r : ℕ, r ≤ p + 1 →
      (Finset.Iic ((K_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ)
        (((rampDerivCLM 1 η) ^ r) F) ≤ q_all F := by
    intro r hr
    refine Seminorm.finset_sup_apply_le (apply_nonneg q_all F) fun kl hkl ↦ ?_
    rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hk, hl⟩
    have hl0 : kl.2 = 0 := Nat.le_zero.mp hl
    change SchwartzMap.seminorm ℂ kl.1 kl.2 (((rampDerivCLM 1 η) ^ r) F) ≤ q_all F
    rw [hl0]
    refine (seminorm_rampDerivCLM1_pow_le r kl.1 0 F).trans ?_
    rw [zero_add]
    have hmem : (kl.1, r) ∈ Finset.Iic ((9 + p, p + 1) : ℕ × ℕ) :=
      Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, hr⟩)
    exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) hmem) F
  have hpair_bd : ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ (r : ℕ), r ≤ p + 1 →
      ‖tubePairing 1 T η s (((rampDerivCLM 1 η) ^ r) F)‖ ≤
        C_η * s ^ (-(p : ℤ)) * q_all F := by
    intro s hs0 hs1 r hr
    have hpb := norm_tubePairing_le hC hB hη hs0 (by linarith) (((rampDerivCLM 1 η) ^ r) F)
    dsimp only at hpb
    have hpow_eq : s ^ (-(((1 : ℕ) : ℤ) * (p : ℤ))) = s ^ (-(p : ℤ)) := by simp
    rw [hpow_eq] at hpb
    exact hpb.trans (mul_le_mul_of_nonneg_left (hq_ramp r hr)
      (mul_nonneg hCη_nn (zpow_nonneg hs0.le _)))
  refine le_of_tendsto htend_W ?_
  have hev : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT one_pos
  filter_upwards [hev] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le
  rw [tubePairing_taylor_eq hT_holo hT_glob hη hε0 hε1 p F]
  have h1 : ‖∑ r ∈ Finset.range (p + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
          tubePairing 1 T η 1 (((rampDerivCLM 1 η) ^ r) F)‖ ≤
      ∑ _r ∈ Finset.range (p + 1), C_η * q_all F := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr
        (Nat.one_le_cast.mpr (Nat.factorial_pos r))
    have h1e : (1 - ε) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hcoef1 : (1 : ℝ) / (Nat.factorial r : ℝ) * (1 - ε) ^ r ≤ 1 :=
      (mul_le_mul hfac1 h1e (pow_nonneg (by linarith) r) zero_le_one).trans (by rw [one_mul])
    have hpb := hpair_bd one_pos le_rfl r (by have := Finset.mem_range.mp hr; omega)
    rw [_root_.one_zpow, mul_one] at hpb
    exact (mul_le_mul hcoef1 hpb (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h2 : ‖(Complex.I ^ (p + 1) / (Nat.factorial p : ℂ)) *
        ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ p *
          tubePairing 1 T η s (((rampDerivCLM 1 η) ^ (p + 1)) F)‖ ≤
      C_η * q_all F := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
    have hfac1 : (1 : ℝ) / (Nat.factorial p : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos p))).mpr
        (Nat.one_le_cast.mpr (Nat.factorial_pos p))
    have hint : ‖∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ p *
          tubePairing 1 T η s (((rampDerivCLM 1 η) ^ (p + 1)) F)‖ ≤ C_η * q_all F := by
      have hbd_int : ∀ s ∈ Set.Ioc ε 1,
          ‖((s - ε : ℝ) : ℂ) ^ p * tubePairing 1 T η s (((rampDerivCLM 1 η) ^ (p + 1)) F)‖ ≤
            C_η * q_all F := by
        intro s hs
        have hs0 : 0 < s := lt_trans hε0 hs.1
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
        have hpb := hpair_bd hs0 hs.2 (p + 1) le_rfl
        have hse : (s - ε) ^ p ≤ s ^ p := pow_le_pow_left₀ (by linarith [hs.1]) (by linarith) p
        have hcan : s ^ p * s ^ (-(p : ℤ)) = 1 := by
          rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero p hs0.ne')]
        calc (s - ε) ^ p * ‖tubePairing 1 T η s (((rampDerivCLM 1 η) ^ (p + 1)) F)‖
            ≤ s ^ p * (C_η * s ^ (-(p : ℤ)) * q_all F) :=
              mul_le_mul hse hpb (norm_nonneg _) (pow_nonneg hs0.le p)
          _ = C_η * (s ^ p * s ^ (-(p : ℤ))) * q_all F := by ring
          _ = C_η * q_all F := by rw [hcan, mul_one]
      have hlen : (1 - ε : ℝ) ≤ 1 := by linarith
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1)
        (C := C_η * q_all F) fun s hs ↦ by
          rw [Set.uIoc_of_le hε1] at hs
          exact hbd_int s hs
      rw [abs_of_nonneg (by linarith)] at hle
      exact hle.trans (mul_le_of_le_one_right (mul_nonneg hCη_nn (apply_nonneg _ _)) hlen)
    exact (mul_le_mul hfac1 hint (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  refine (norm_add_le _ _).trans ?_
  have hsum_c : (∑ _r ∈ Finset.range (p + 1), C_η * q_all F) =
      ((p + 1 : ℕ) : ℝ) * (C_η * q_all F) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle_tot := add_le_add h1 h2
  rw [hsum_c] at hle_tot
  refine hle_tot.trans_eq ?_
  push_cast; ring

/-- **`MCTW1a` Part 2 (`mcGNSChannelState_universal_seminorm_bound`):**
    From `MCTW1a` Part 1 (`mcSystemTubeKernel_hasGlobalTubePolyBound1`) and `sys.p_chan =
    fullChanDim4D`, constructs a SINGLE universal integer `q_norm : ℕ` (independent of
    `α : FullChannelIdx4D`) such that every `mcGNSChannelState W_sys hpos_sys α` is bounded in
    Hilbert norm by `C_α * sup_{Iic (q_norm * (fullChanDim4D α + 1))} seminorm f`. -/
theorem mcGNSChannelState_universal_seminorm_bound
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hp_dim : ∀ α : FullChannelIdx4D, sys.p_chan α = fullChanDim4D α)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    ∃ q_norm : ℕ, ∀ α : FullChannelIdx4D, ∃ C_α : ℝ, 0 < C_α ∧
      ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖mcGNSChannelState W_sys hpos_sys α f‖ ≤
          C_α * (Finset.Iic (q_norm * (fullChanDim4D α + 1),
            q_norm * (fullChanDim4D α + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f := by
  intro W_sys hpos_sys
  obtain ⟨_, _, d_g1, C_pair, hCp_nn, hunif⟩ :=
    mcSystemTubeKernel_hasGlobalTubePolyBound1 sys hTimeRefl
  let q_norm : ℕ := 2 * d_g1 + 11
  refine ⟨q_norm, fun α ↦ ?_⟩
  let p_α : ℕ := 2 * d_g1 + sys.p_chan α + sys.p_chan α
  have hB_α : ∀ ζ ∈ ForwardTubeSet 1,
      ‖mcSystemTubeKernel sys hTimeRefl 1 ![α, α] ζ‖ ≤
        C_pair α α * (∏ j : Fin 1, (1 + ‖ζ j‖) ^ p_α) *
          (∏ j : Fin 1, (coneGap4D (imVec4 (ζ j))) ^ (-(p_α : ℤ))) := by
    intro ζ hζ
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have hgap_pos : 0 < coneGap4D (imVec4 (ζ 0)) := coneGap4D_pos (hζ 0)
    have hgap_le : coneGap4D (imVec4 (ζ 0)) ≤ 1 + ‖ζ 0‖ := by
      have h1 : coneGap4D (imVec4 (ζ 0)) ≤ imVec4 (ζ 0) 0 := by
        unfold coneGap4D
        linarith [Real.sqrt_nonneg ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 +
          (imVec4 (ζ 0) 3) ^ 2)]
      have h2 : imVec4 (ζ 0) 0 ≤ ‖ζ 0 0‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm (ζ 0 0))
      have h3 : ‖ζ 0 0‖ ≤ ‖ζ 0‖ := norm_le_pi_norm (ζ 0) 0
      linarith
    have hrat : (min 1 (coneGap4D (imVec4 (ζ 0)))) ^ (-(p_α : ℤ)) ≤
        (1 + ‖ζ 0‖) ^ p_α * (coneGap4D (imVec4 (ζ 0))) ^ (-(p_α : ℤ)) := by
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      rcases le_total 1 (coneGap4D (imVec4 (ζ 0))) with hge | hle
      · rw [min_eq_left hge, one_pow, inv_one]
        exact (le_mul_inv_iff₀ (pow_pos hgap_pos p_α)).mpr
          (by rw [one_mul]; exact pow_le_pow_left₀ hgap_pos.le hgap_le p_α)
      · rw [min_eq_right hle]
        have h1 : (1 : ℝ) ≤ (1 + ‖ζ 0‖) ^ p_α := one_le_pow₀ (by linarith [norm_nonneg (ζ 0)])
        calc ((coneGap4D (imVec4 (ζ 0))) ^ p_α)⁻¹
            = 1 * ((coneGap4D (imVec4 (ζ 0))) ^ p_α)⁻¹ := (one_mul _).symm
          _ ≤ (1 + ‖ζ 0‖) ^ p_α * ((coneGap4D (imVec4 (ζ 0))) ^ p_α)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
    exact (hunif α α ζ hζ).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrat (hCp_nn α α))
  obtain ⟨C_W, hCW_nn, hW_bd⟩ := boundaryWightman1_seminorm_bound_of_poly
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl 1 ![α, α])
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl 1 ![α, α])
    (hCp_nn α α) hB_α
  let K_prod : ℝ := (2 : ℝ) ^ (p_α + 2)
  let C_α : ℝ := Real.sqrt (C_W * K_prod) + 1
  have hCα_pos : 0 < C_α := by dsimp [C_α]; linarith [Real.sqrt_nonneg (C_W * K_prod)]
  refine ⟨C_α, hCα_pos, fun f ↦ ?_⟩
  let F₁ : SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  let q_f : ℝ := (Finset.Iic (q_norm * (fullChanDim4D α + 1),
      q_norm * (fullChanDim4D α + 1))).sup
        (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  have hqf_nn : 0 ≤ q_f := apply_nonneg _ f
  have hN_le : 9 + p_α ≤ q_norm * (fullChanDim4D α + 1) := by
    have hp_eq : p_α = 2 * d_g1 + 2 * fullChanDim4D α := by
      dsimp [p_α]; rw [hp_dim α]; omega
    dsimp [q_norm]; rw [hp_eq]; nlinarith
  have hp_le : p_α + 1 ≤ q_norm * (fullChanDim4D α + 1) := by omega
  have hF1_le : ∀ a j : ℕ, a ≤ 9 + p_α → j ≤ p_α + 1 →
      (Finset.Iic ((a, j) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) F₁ ≤ q_f := by
    intro a j ha hj
    refine Seminorm.finset_sup_apply_le hqf_nn fun kl hkl ↦ ?_
    rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hka, hlj⟩
    change SchwartzMap.seminorm ℂ kl.1 kl.2 F₁ ≤ q_f
    refine (seminorm_onePtSpacetimeCLE_le kl.1 kl.2 f).trans ?_
    have hmem : kl ∈ Finset.Iic (q_norm * (fullChanDim4D α + 1),
        q_norm * (fullChanDim4D α + 1)) :=
      Finset.mem_Iic.mpr
        (Prod.mk_le_mk.mpr ⟨hka.trans (ha.trans hN_le), hlj.trans (hj.trans hp_le)⟩)
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) hmem) f
  have hstar_le : (Finset.Iic ((9 + p_α, p_α + 1) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) (schwartzStarRevProd 1 1 F₁ F₁) ≤
      K_prod * q_f ^ 2 := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun kl hkl ↦ ?_
    rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hk9, hlp⟩
    change SchwartzMap.seminorm ℂ kl.1 kl.2 (schwartzStarRevProd 1 1 F₁ F₁) ≤ K_prod * q_f ^ 2
    refine (schwartzStarRevProd_seminorm_le 1 1 F₁ F₁ kl.1 kl.2).trans ?_
    have hpow2 : (2 : ℝ) ^ (kl.2 + 1) ≤ K_prod := by
      dsimp [K_prod]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : ((Finset.Iic (kl.1, kl.2)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) F₁) *
        ((Finset.Iic (kl.1, kl.2)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) F₁) ≤ q_f ^ 2 := by
      rw [sq]
      exact mul_le_mul (hF1_le kl.1 kl.2 hk9 hlp) (hF1_le kl.1 kl.2 hk9 hlp)
        (apply_nonneg _ F₁) hqf_nn
    rw [mul_assoc]
    exact mul_le_mul hpow2 hsq (mul_nonneg (apply_nonneg _ F₁) (apply_nonneg _ F₁)) (by positivity)
  have hnorm_sq : ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 ≤ (C_W * K_prod) * q_f ^ 2 := by
    have hinner : ⟪mcGNSChannelState W_sys hpos_sys α f,
        mcGNSChannelState W_sys hpos_sys α f⟫_ℂ =
        W_sys 2 ![α, α] (schwartzStarRevProd 1 1 F₁ F₁) := by
      change ⟪mcGNSState W_sys hpos_sys 1 ![α] F₁, mcGNSState W_sys hpos_sys 1 ![α] F₁⟫_ℂ = _
      rw [mcGNSState_inner_general]
      have happ : Fin.append (fun k : Fin 1 ↦ (![α] : Fin 1 → FullChannelIdx4D) (Fin.rev k)) ![α] =
          ![α, α] := by funext k; fin_cases k <;> rfl
      rw [happ]
    have hre : ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 =
        (W_sys 2 ![α, α] (schwartzStarRevProd 1 1 F₁ F₁)).re := by
      have h1 : RCLike.re ⟪mcGNSChannelState W_sys hpos_sys α f,
          mcGNSChannelState W_sys hpos_sys α f⟫_ℂ =
          ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [← h1, hinner]; rfl
    have hle_norm : ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 ≤
        ‖W_sys 2 ![α, α] (schwartzStarRevProd 1 1 F₁ F₁)‖ := by
      rw [hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hW := hW_bd (schwartzStarRevProd 1 1 F₁ F₁)
    exact hle_norm.trans (hW.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hstar_le hCW_nn))
  have hrt : ‖mcGNSChannelState W_sys hpos_sys α f‖ ≤ Real.sqrt (C_W * K_prod) * q_f := by
    have h1 := Real.sqrt_le_sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hqf_nn] at h1
    exact h1
  refine hrt.trans (mul_le_mul_of_nonneg_right ?_ hqf_nn)
  dsimp [C_α]; linarith

end GlobalTubePolyAndUniversalQNorm


/-!
## Section 2 (`MCTW1b`): Loop-Centered Renormalization Tower, Exact Positive `Z_loopPoly`
Diagonal Rescaling Invariance, and Retirement of `q_norm` / `hLoopPoly_norm_upper/lower`
-/

section LoopCenteringAndRescaling

/-- Full channel-centered `CurvatureRenormTower4D` (`mcLoopCenteredRenormTower4D`):
    extends `mcMixCenteredRenormTower4D` (since 2026-11-28 the curvature mixing of the base
    tower is kept, not set to zero) by also setting `c_poly`, `c_loopPoly`, and
    `c_auxLoop` to their exact finite-torus `fieldMean` on `cube4 (N_lat m)`, guaranteeing exact
    `ymExpect4D = 0` across all `274` primary tags, all `DisplacedPlaqMonomial4D`, and all
    primary/auxiliary `ClosedLoopPoly4D` at every finite rung `(m, x)`. -/
def mcLoopCenteredRenormTower4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D) : CurvatureRenormTower4D where
  r_mix := base.r_mix
  Z_0mp := base.Z_0mp
  hZ_0mp_pos := base.hZ_0mp_pos
  Z_2pp_diag := base.Z_2pp_diag
  hZ_2pp_diag_pos := base.hZ_2pp_diag_pos
  Z_2pp_off := base.Z_2pp_off
  hZ_2pp_off_pos := base.hZ_2pp_off_pos
  Z_trace_mix := base.Z_trace_mix
  c_trace_sub := fun _ ↦ 0
  Z_curvQuad := base.Z_curvQuad
  hZ_curvQuad_pos := base.hZ_curvQuad_pos
  curvQuadMix := base.curvQuadMix
  c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
  c_curvQuad_sub := fun i j k l m ↦
    base.Z_curvQuad i j k l m *
        fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (latticeCurvQuadRaw C.rep i j k l) +
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        base.curvQuadMix i j k l m a b c d' *
          fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (latticeCurvQuadRaw C.rep a b c d')
  Z_poly := base.Z_poly
  hZ_poly_pos := base.hZ_poly_pos
  polyMix := base.polyMix
  hPolyMix_len := base.hPolyMix_len
  hPolyMix_rad := base.hPolyMix_rad
  c_poly := fun w m ↦
    fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m))
  Z_loopPoly := base.Z_loopPoly
  hZ_loopPoly_pos := base.hZ_loopPoly_pos
  loopPolyMix := base.loopPolyMix
  hLoopPolyMix_rad := base.hLoopPolyMix_rad
  c_loopPoly := fun p m ↦
    fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (closedLoopPolyCombo C.rep p (base.loopPolyMix p m))
  Z_auxLoop := base.Z_auxLoop
  hZ_auxLoop_pos := base.hZ_auxLoop_pos
  auxLoopMix := base.auxLoopMix
  hAuxLoopMix_rad := base.hAuxLoopMix_rad
  c_auxLoop := fun p m ↦
    fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (closedLoopPolyCombo R_aux p (base.auxLoopMix p m))

/-- **`MCTW1b` Part 1 (`mcLoopCenteredRenormTower_expect_eq_zero` — zero open hypotheses):**
    For `P_loop := mcLoopCenteredRenormTower4D C R_aux N_lat β_lat base` and any centered
    continuous `0^{++}` scalar field `φ_0pp`, **every** channel `α : FullChannelIdx4D` (all `274`
    primary tags, all `DisplacedPlaqMonomial4D`, and all primary & auxiliary `ClosedLoopPoly4D`)
    has exact finite-torus expectation `ymExpect4D = 0` at every `(m, x)`, while preserving
    `c_trace_sub = 0`, the base tower's `curvQuadMix`, `c_curvQuad_trace = 0`, the exact lattice
    trace identity, and pointwise rank-4 Riemann index symmetries for symmetric `Z_curvQuad`
    and symmetric `curvQuadMix`. -/
theorem mcLoopCenteredRenormTower_expect_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0) :
    let P_loop := mcLoopCenteredRenormTower4D C R_aux N_lat β_lat base
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeChannelObs4D C R_aux N_lat φ_0pp P_loop α m x) = 0) ∧
    (∀ m : ℕ, P_loop.c_trace_sub m = 0) ∧
    (∀ i j k l m a b c d',
      P_loop.curvQuadMix i j k l m a b c d' = base.curvQuadMix i j k l m a b c d') ∧
    (∀ i j k l m, P_loop.c_curvQuad_trace i j k l m = 0) ∧
    (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
          (embedTag4D (.stress2pp μ μ)) m x U) =
        base.Z_trace_mix m * φ_0pp m x U) ∧
    ((∀ (i j k l : Fin 4) (m : ℕ),
        base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
        base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
        base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m) →
      (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
        base.curvQuadMix j i k l m b a c d' = base.curvQuadMix i j k l m a b c d' ∧
        base.curvQuadMix i j l k m a b d' c = base.curvQuadMix i j k l m a b c d' ∧
        base.curvQuadMix k l i j m c d' a b = base.curvQuadMix i j k l m a b c d') →
      (∀ (i j k l : Fin 4) (m : ℕ),
        P_loop.c_curvQuad_sub j i k l m = -P_loop.c_curvQuad_sub i j k l m ∧
        P_loop.c_curvQuad_sub i j l k m = -P_loop.c_curvQuad_sub i j k l m ∧
        P_loop.c_curvQuad_sub k l i j m = P_loop.c_curvQuad_sub i j k l m) ∧
      (∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
          (U : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
            (embedTag4D (.curvQuad j i k l)) m x U =
          -latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
            (embedTag4D (.curvQuad i j k l)) m x U ∧
        latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
            (embedTag4D (.curvQuad i j l k)) m x U =
          -latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
            (embedTag4D (.curvQuad i j k l)) m x U ∧
        latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
            (embedTag4D (.curvQuad k l i j)) m x U =
          latticeChannelObs4D C R_aux N_lat φ_0pp P_loop
            (embedTag4D (.curvQuad i j k l)) m x U)) := by
  intro P_loop
  have hprim := mcFullyCenteredRenormTower_primary_expect_eq_zero C R_aux N_lat β_lat base
    φ_0pp hφ_cont hφ_mean0
  have hprimMix := mcMixCenteredRenormTower_primary_expect_eq_zero C R_aux N_lat β_lat base
    φ_0pp hφ_cont hφ_mean0
  let P_unit : CurvatureRenormTower4D :=
    { r_mix := base.r_mix
      Z_0mp := fun _ ↦ 1
      hZ_0mp_pos := fun _ ↦ one_pos
      Z_2pp_diag := fun _ ↦ 1
      hZ_2pp_diag_pos := fun _ ↦ one_pos
      Z_2pp_off := fun _ ↦ 1
      hZ_2pp_off_pos := fun _ ↦ one_pos
      Z_trace_mix := fun _ ↦ 0
      c_trace_sub := fun _ ↦ 0
      Z_curvQuad := fun _ _ _ _ _ ↦ 1
      hZ_curvQuad_pos := fun _ _ _ _ _ ↦ one_pos
      curvQuadMix := fun _ _ _ _ _ _ _ _ _ ↦ 0
      c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
      c_curvQuad_sub := fun _ _ _ _ _ ↦ 0
      Z_poly := fun _ _ ↦ 1
      hZ_poly_pos := fun _ _ ↦ one_pos
      polyMix := base.polyMix
      hPolyMix_len := base.hPolyMix_len
      hPolyMix_rad := base.hPolyMix_rad
      c_poly := fun _ _ ↦ 0
      Z_loopPoly := fun _ _ ↦ 1
      hZ_loopPoly_pos := fun _ _ ↦ one_pos
      loopPolyMix := base.loopPolyMix
      hLoopPolyMix_rad := base.hLoopPolyMix_rad
      c_loopPoly := fun _ _ ↦ 0
      Z_auxLoop := fun _ _ ↦ 1
      hZ_auxLoop_pos := fun _ _ ↦ one_pos
      auxLoopMix := base.auxLoopMix
      hAuxLoopMix_rad := base.hAuxLoopMix_rad
      c_auxLoop := fun _ _ ↦ 0 }
  let φ_zero : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun _ _ _ ↦ 0
  have hunit_laws := fun α m ↦ latticeChannelObs4D_laws C R_aux N_lat φ_zero (fun _ ↦ 0)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const)
    P_unit α m
  have hcenter_sub : ∀ (m : ℕ) (z : ℝ)
      (ψ : Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ),
      (∀ x v U, ψ (x + v) (shiftConfig v U) = ψ x U) →
      (∀ x, Continuous (ψ x)) →
      ∀ x : Site4D (cube4 (N_lat m)),
        ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (fun U ↦ z * (ψ x U - fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) ψ)) = 0 := by
    intro m z ψ hsh hcont x
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G C.continuous_wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (hcont x) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq (β_lat m)
        (cube4 (N_lat m))]
    unfold fieldMean
    rw [ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) C.wilsonPlaq (β_lat m) ψ hsh x,
      sub_self, mul_zero]
  have hall_zero : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (latticeChannelObs4D C R_aux N_lat φ_0pp P_loop α m x) = 0 := by
    intro α m x
    rcases α with t | w | p | p
    · have heq : latticeChannelObs4D C R_aux N_lat φ_0pp P_loop (Sum.inl t) m x =
          latticeChannelObs4D C R_aux N_lat φ_0pp
            (mcMixCenteredRenormTower4D C N_lat β_lat base) (embedTag4D t) m x := by
        cases t <;> rfl
      rw [heq]
      exact hprimMix.1 t m x
    · have hsh : ∀ (y v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
          displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) (y + v)
          (shiftConfig v U) = displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) y U := by
        intro y v U
        have h : (1 : ℝ) * (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) (y + v)
              (shiftConfig v U) - 0) =
            1 * (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) y U - 0) :=
          (hunit_laws (embedPoly4D w) m).2.1 y v U
        simpa only [one_mul, sub_zero] using h
      have hct : ∀ y : Site4D (cube4 (N_lat m)),
          Continuous (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) y) := by
        intro y
        have h : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            (1 : ℝ) * (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) y U - 0)) :=
          (hunit_laws (embedPoly4D w) m).2.2.2 y
        simpa only [one_mul, sub_zero] using h
      exact hcenter_sub m (base.Z_poly w m) (displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m))
        hsh hct x
    · have hsh : ∀ (y v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
          closedLoopPolyCombo C.rep p (base.loopPolyMix p m) (y + v)
          (shiftConfig v U) = closedLoopPolyCombo C.rep p (base.loopPolyMix p m) y U := by
        intro y v U
        have h : (1 : ℝ) * (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) (y + v)
              (shiftConfig v U) - 0) =
            1 * (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) y U - 0) :=
          (hunit_laws (embedLoopPoly4D p) m).2.1 y v U
        simpa only [one_mul, sub_zero] using h
      have hct : ∀ y : Site4D (cube4 (N_lat m)),
          Continuous (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) y) := by
        intro y
        have h : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            (1 : ℝ) * (closedLoopPolyCombo C.rep p (base.loopPolyMix p m) y U - 0)) :=
          (hunit_laws (embedLoopPoly4D p) m).2.2.2 y
        simpa only [one_mul, sub_zero] using h
      exact hcenter_sub m (base.Z_loopPoly p m)
        (closedLoopPolyCombo C.rep p (base.loopPolyMix p m)) hsh hct x
    · have hsh : ∀ (y v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
          closedLoopPolyCombo R_aux p (base.auxLoopMix p m) (y + v)
          (shiftConfig v U) = closedLoopPolyCombo R_aux p (base.auxLoopMix p m) y U := by
        intro y v U
        have h : (1 : ℝ) * (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) (y + v)
              (shiftConfig v U) - 0) =
            1 * (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) y U - 0) :=
          (hunit_laws (embedAuxLoopPoly4D p) m).2.1 y v U
        simpa only [one_mul, sub_zero] using h
      have hct : ∀ y : Site4D (cube4 (N_lat m)),
          Continuous (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) y) := by
        intro y
        have h : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            (1 : ℝ) * (closedLoopPolyCombo R_aux p (base.auxLoopMix p m) y U - 0)) :=
          (hunit_laws (embedAuxLoopPoly4D p) m).2.2.2 y
        simpa only [one_mul, sub_zero] using h
      exact hcenter_sub m (base.Z_auxLoop p m)
        (closedLoopPolyCombo R_aux p (base.auxLoopMix p m)) hsh hct x
  refine ⟨hall_zero, fun _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    hprim.2.2.2.1, fun hZ_symm hMix_symm ↦ ?_⟩
  have hfacts := mcMixCenteredRenormTower_mix_and_sub_symmetries C R_aux N_lat β_lat base
    hZ_symm hMix_symm
  exact ⟨hfacts.2.2.2.1, hfacts.2.2.2.2 φ_0pp⟩

private lemma latticeMixedSiteCorr_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (c : Fin n → ℝ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (y : SpacetimeN n) :
    latticeMixedSiteCorr s β N a n (fun i x U ↦ c i * φs i x U) y =
      (∏ i : Fin n, c i) * latticeMixedSiteCorr s β N a n φs y := by
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  have hprod : (fun U : Link4D N → G ↦ ∏ i : Fin n,
        c i * φs i (idxSite N (cellIdx a n y i)) U) =
      fun U ↦ (∏ i : Fin n, c i) * ∏ i : Fin n, φs i (idxSite N (cellIdx a n y i)) U :=
    funext fun U ↦ Finset.prod_mul_distrib
  rw [hprod, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]

private lemma latticeMixedSchwinger_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (c : Fin n → ℝ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β N a n (fun i x U ↦ c i * φs i x U) F =
      ((∏ i : Fin n, c i : ℝ) : ℂ) * latticeMixedSchwinger s β N a n φs F := by
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [latticeMixedSiteCorr_const_mul, Complex.ofReal_mul]
  ring

private def loopRescaleFactor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (α_loop : ClosedLoopPoly4D → ℝ) (γ : jw1.ChannelIdx) : ℝ :=
  @dite ℝ (∃ p : ClosedLoopPoly4D, jw1.embedLoopPoly p = γ) (Classical.propDecidable _)
    (fun h ↦ α_loop h.choose) (fun _ ↦ 1)

private lemma loopRescaleFactor_embedLoopPoly
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (α_loop : ClosedLoopPoly4D → ℝ) (p : ClosedLoopPoly4D) :
    loopRescaleFactor jw1 α_loop (jw1.embedLoopPoly p) = α_loop p := by
  unfold loopRescaleFactor
  cases Classical.propDecidable (∃ q : ClosedLoopPoly4D, jw1.embedLoopPoly q = jw1.embedLoopPoly p)
  with
  | isFalse h => exact absurd ⟨p, rfl⟩ h
  | isTrue h => exact congrArg α_loop (jw1.embedLoopPoly.injective h.choose_spec)

private lemma loopRescaleFactor_embedTag
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (α_loop : ClosedLoopPoly4D → ℝ) (t : CurvatureChannelTag4D) :
    loopRescaleFactor jw1 α_loop (jw1.embedTag t) = 1 := by
  unfold loopRescaleFactor
  cases Classical.propDecidable (∃ q : ClosedLoopPoly4D, jw1.embedLoopPoly q = jw1.embedTag t)
  with
  | isFalse _ => rfl
  | isTrue h =>
    obtain ⟨q, hq⟩ := h
    exact absurd hq.symm (jw1.hTag_disjoint_loopPoly t q)

private lemma loopRescaleFactor_embedPoly
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (α_loop : ClosedLoopPoly4D → ℝ) (w : DisplacedPlaqMonomial4D) :
    loopRescaleFactor jw1 α_loop (jw1.embedPoly w) = 1 := by
  unfold loopRescaleFactor
  cases Classical.propDecidable (∃ q : ClosedLoopPoly4D, jw1.embedLoopPoly q = jw1.embedPoly w)
  with
  | isFalse _ => rfl
  | isTrue h =>
    obtain ⟨q, hq⟩ := h
    exact absurd hq.symm (jw1.hPoly_disjoint_loopPoly w q)

private lemma loopRescaleFactor_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {α_loop : ClosedLoopPoly4D → ℝ} (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (γ : jw1.ChannelIdx) :
    0 < loopRescaleFactor jw1 α_loop γ := by
  unfold loopRescaleFactor
  cases Classical.propDecidable (∃ q : ClosedLoopPoly4D, jw1.embedLoopPoly q = γ) with
  | isFalse _ => exact one_pos
  | isTrue h => exact hα_pos h.choose

/-- Positive diagonal `Z_loopPoly` rescaling operator on `ClayCompleteYangMills4D G L`,
    preserving `toGroundedYangMills4D`, `jw2_asymptotic_freedom`, and `stressMatrixElem`
    definitionally while scaling `Z_loopPoly p m ↦ α_loop p * Z_loopPoly p m`. -/
def clayCompleteRescaleLoopPoly
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L)
    (α_loop : ClosedLoopPoly4D → ℝ)
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (q_norm' : ℕ)
    (hup' : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ∀ f : SchwartzMap Spacetime4 ℂ,
        (Finset.Iic (q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1),
          q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1))).sup
            (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
        ‖((α_loop p : ℝ) : ℂ) • Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f -
          ⟪Q.jw1_local_poly.Ω_full,
            ((α_loop p : ℝ) : ℂ) •
              Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f⟫_ℂ •
            Q.jw1_local_poly.Ω_full‖ ≤ 1)
    (hlo' : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        (Finset.Iic (q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1),
          q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1))).sup
            (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
        ⟪Q.jw1_local_poly.Ω_full,
          ((α_loop p : ℝ) : ℂ) •
            Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f⟫_ℂ = 0 ∧
        (1 / 2 : ℝ) ≤
          ‖((α_loop p : ℝ) : ℂ) •
            Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f‖) :
    ClayCompleteYangMills4D G L :=
  let jw1 := Q.jw1_local_poly
  let resc : jw1.ChannelIdx → ℝ := loopRescaleFactor jw1 α_loop
  let hresc_pos : ∀ γ, 0 < resc γ := loopRescaleFactor_pos jw1 hα_pos
  let hresc_tag : ∀ t, resc (jw1.embedTag t) = 1 := loopRescaleFactor_embedTag jw1 α_loop
  let hresc_poly : ∀ w, resc (jw1.embedPoly w) = 1 := loopRescaleFactor_embedPoly jw1 α_loop
  let hresc_loop : ∀ p, resc (jw1.embedLoopPoly p) = α_loop p :=
    loopRescaleFactor_embedLoopPoly jw1 α_loop
  let cprod : ∀ {n : ℕ}, (Fin n → jw1.ChannelIdx) → ℝ := fun αs ↦ ∏ i, resc (αs i)
  have hcprod_pos : ∀ {n : ℕ} (αs : Fin n → jw1.ChannelIdx), 0 < cprod αs := fun αs ↦
    Finset.prod_pos fun i _ ↦ hresc_pos (αs i)
  have hcprod_tag : ∀ {n : ℕ} (ts : Fin n → CurvatureChannelTag4D),
      cprod (fun i ↦ jw1.embedTag (ts i)) = 1 := fun ts ↦
    Finset.prod_eq_one fun i _ ↦ hresc_tag (ts i)
  let jw1' : MultiChannelCurvatureFieldSystem4D G L Q.toGroundedYangMills4DCore :=
    { H_full := jw1.H_full
      Ω_full := jw1.Ω_full
      hΩ_full_norm := jw1.hΩ_full_norm
      iotaCore := jw1.iotaCore
      hΩ_full_eq := jw1.hΩ_full_eq
      U_full := jw1.U_full
      hU_full_one := jw1.hU_full_one
      hU_full_mul := jw1.hU_full_mul
      hU_full_vacuum := jw1.hU_full_vacuum
      hU_full_unitary := jw1.hU_full_unitary
      hU_full_trans_cont := jw1.hU_full_trans_cont
      hU_full_iota := jw1.hU_full_iota
      Δ_full := jw1.Δ_full
      hΔ_full_pos := jw1.hΔ_full_pos
      hΔ_full_le_core := jw1.hΔ_full_le_core
      hFourier_spec_all_full := jw1.hFourier_spec_all_full
      hFourier_spec_perp_full := jw1.hFourier_spec_perp_full
      U_tube_full := jw1.U_tube_full
      hTube_full_real := jw1.hTube_full_real
      hTube_full_semigroup := jw1.hTube_full_semigroup
      hTube_full_lorentz := jw1.hTube_full_lorentz
      hTube_full_massGap := jw1.hTube_full_massGap
      hTube_full_iota := jw1.hTube_full_iota
      ChannelIdx := jw1.ChannelIdx
      embedTag := jw1.embedTag
      embedPoly := jw1.embedPoly
      embedLoopPoly := jw1.embedLoopPoly
      hTag_disjoint_poly := jw1.hTag_disjoint_poly
      hTag_disjoint_loopPoly := jw1.hTag_disjoint_loopPoly
      hPoly_disjoint_loopPoly := jw1.hPoly_disjoint_loopPoly
      chanDim := jw1.chanDim
      hChanDim_tag := jw1.hChanDim_tag
      Z_0mp := jw1.Z_0mp
      hZ_0mp_pos := jw1.hZ_0mp_pos
      Z_2pp_diag := jw1.Z_2pp_diag
      hZ_2pp_diag_pos := jw1.hZ_2pp_diag_pos
      Z_2pp_off := jw1.Z_2pp_off
      hZ_2pp_off_pos := jw1.hZ_2pp_off_pos
      Z_trace_mix := jw1.Z_trace_mix
      c_trace_sub := jw1.c_trace_sub
      Z_curvQuad := jw1.Z_curvQuad
      hZ_curvQuad_pos := jw1.hZ_curvQuad_pos
      curvQuadMix := jw1.curvQuadMix
      c_curvQuad_trace := jw1.c_curvQuad_trace
      c_curvQuad_sub := jw1.c_curvQuad_sub
      Z_poly := jw1.Z_poly
      hZ_poly_pos := jw1.hZ_poly_pos
      polyMix := jw1.polyMix
      hPolyMix_len := jw1.hPolyMix_len
      c_poly := jw1.c_poly
      Z_loopPoly := fun p m ↦ α_loop p * jw1.Z_loopPoly p m
      hZ_loopPoly_pos := fun p m ↦ mul_pos (hα_pos p) (jw1.hZ_loopPoly_pos p m)
      loopPolyMix := jw1.loopPolyMix
      c_loopPoly := jw1.c_loopPoly
      φ_chan := fun γ m x U ↦ resc γ * jw1.φ_chan γ m x U
      r_chan := jw1.r_chan
      hr_chan_tendsto_zero := jw1.hr_chan_tendsto_zero
      hφ_chan_gauge_inv := fun γ m x g U ↦ by rw [jw1.hφ_chan_gauge_inv]
      hφ_chan_shift_cov := fun γ m x v U ↦ by rw [jw1.hφ_chan_shift_cov]
      hφ_chan_local := fun γ m x U V hUV ↦ by rw [jw1.hφ_chan_local γ m x U V hUV]
      hφ_chan_cont := fun γ m x ↦ continuous_const.mul (jw1.hφ_chan_cont γ m x)
      hPin_scalar0pp := fun m ↦ by
        funext x U; rw [hresc_tag .scalar0pp, one_mul, jw1.hPin_scalar0pp]
      hPin_pseudoscalar0mp := fun m x U ↦ by
        rw [hresc_tag .pseudoscalar0mp, one_mul, jw1.hPin_pseudoscalar0mp]
      hPin_stress2pp := fun μ ν m x U ↦ by
        rw [hresc_tag (.stress2pp μ ν), one_mul, jw1.hPin_stress2pp]
      hPin_curvQuad := fun i j k l m x U ↦ by
        rw [hresc_tag (.curvQuad i j k l), one_mul, jw1.hPin_curvQuad]
      hPin_poly := fun w m x U ↦ by
        rw [hresc_poly w, one_mul, jw1.hPin_poly]
      hPin_loopPoly := fun p m x U ↦ by
        rw [hresc_loop p, jw1.hPin_loopPoly, mul_assoc]
      schwinger_mixed := fun n αs ↦ ((cprod αs : ℝ) : ℂ) • jw1.schwinger_mixed n αs
      hSchwinger_mixed_zero := fun αs F ↦ by
        simp [cprod, jw1.hSchwinger_mixed_zero]
      hSchwinger_scalar_eq := fun n ↦ by
        have h1 : cprod (fun _ : Fin n ↦ jw1.embedTag .scalar0pp) = 1 :=
          hcprod_tag (fun _ ↦ .scalar0pp)
        rw [h1, Complex.ofReal_one, one_smul, jw1.hSchwinger_scalar_eq]
      hSchwinger_mixed_shift := fun n αs a F ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, jw1.hSchwinger_mixed_shift]
      hLattice_origin_mixed := fun n αs F ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        have ht := (jw1.hLattice_origin_mixed n αs F).const_mul ((cprod αs : ℝ) : ℂ)
        refine ht.congr fun m ↦ ?_
        have : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
        exact (latticeMixedSchwinger_const_mul L.carrier.wilsonPlaq (Q.β_lat m)
          (cube4 (Q.N_lat m)) (Q.a_lat m) n (fun i ↦ resc (αs i))
          (fun i ↦ jw1.φ_chan (αs i) m) F.1).symm
      channelWickPhase := jw1.channelWickPhase
      hWickPhase_tag := jw1.hWickPhase_tag
      hWickPhase_ne_zero := jw1.hWickPhase_ne_zero
      wightman_mixed := fun n αs ↦ ((cprod αs : ℝ) : ℂ) • jw1.wightman_mixed n αs
      hWightman_mixed_zero := fun αs F ↦ by
        simp [cprod, jw1.hWightman_mixed_zero]
      hWightman_scalar_eq := fun n ↦ by
        have h1 : cprod (fun _ : Fin n ↦ jw1.embedTag .scalar0pp) = 1 :=
          hcprod_tag (fun _ ↦ .scalar0pp)
        rw [h1, Complex.ofReal_one, one_smul, jw1.hWightman_scalar_eq]
      tubeFn_mixed := fun m αs ζ ↦ ((cprod αs : ℝ) : ℂ) * jw1.tubeFn_mixed m αs ζ
      hTube_mixed_holo := fun m αs j₀ μ₀ ζ₀ hζ₀ ↦
        (jw1.hTube_mixed_holo m αs j₀ μ₀ ζ₀ hζ₀).const_mul _
      hTube_mixed_schwinger_bridge := fun m αs F hord ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        have hmul : (fun x : SpacetimeN (m + 1) ↦
              F.1 x * (((cprod αs : ℝ) : ℂ) * jw1.tubeFn_mixed m αs (wickDiff m x))) =
            fun x ↦ ((cprod αs : ℝ) : ℂ) * (F.1 x * jw1.tubeFn_mixed m αs (wickDiff m x)) :=
          funext fun _ ↦ by ring
        rw [hmul, integral_const_mul, ← jw1.hTube_mixed_schwinger_bridge m αs F hord]
        ring
      hTube_mixed_wightman_boundary := fun m αs η hη F ↦ by
        have ht := (jw1.hTube_mixed_wightman_boundary m αs η hη F).const_mul ((cprod αs : ℝ) : ℂ)
        refine ht.congr fun ε ↦ ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      hWightman_mixed_shift := fun n αs a F ↦ by
        simp only [_root_.smul_apply, smul_eq_mul, jw1.hWightman_mixed_shift]
      hWightman_mixed_locality := fun n αs i hi F hF ↦ by
        have hcp : cprod (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩) = cprod αs :=
          Equiv.prod_comp (Equiv.swap i ⟨i.1 + 1, hi⟩) (fun k ↦ resc (αs k))
        simp only [_root_.smul_apply, smul_eq_mul]
        rw [hcp, jw1.hWightman_mixed_locality n αs i hi F hF]
      hWightman_pseudoscalar_lorentz := fun n Λ F ↦ by
        have h1 : cprod (fun _ : Fin n ↦ jw1.embedTag .pseudoscalar0mp) = 1 :=
          hcprod_tag (fun _ ↦ .pseudoscalar0mp)
        simp only [_root_.smul_apply, smul_eq_mul, h1, Complex.ofReal_one, one_mul,
          jw1.hWightman_pseudoscalar_lorentz]
      hWightman_stress1_lorentz := fun n γs hγs μ ν Λ F ↦ by
        have hcp : ∀ a b : Fin 4,
            cprod (Fin.cons (jw1.embedTag (.stress2pp a b)) γs) = 1 := fun a b ↦ by
          dsimp [cprod]; rw [Fin.prod_univ_succ, Fin.cons_zero, hresc_tag, one_mul]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [Fin.cons_succ]
          rcases hγs i with hi | hi <;> rw [hi, hresc_tag]
        simp only [_root_.smul_apply, smul_eq_mul, hcp, Complex.ofReal_one, one_mul]
        exact jw1.hWightman_stress1_lorentz n γs hγs μ ν Λ F
      hWightman_curvQuad1_lorentz := fun n γs hγs i j k l Λ F ↦ by
        have hcp : ∀ a b c d' : Fin 4,
            cprod (Fin.cons (jw1.embedTag (.curvQuad a b c d')) γs) = 1 := fun a b c d' ↦ by
          dsimp [cprod]; rw [Fin.prod_univ_succ, Fin.cons_zero, hresc_tag, one_mul]
          refine Finset.prod_eq_one fun r _ ↦ ?_
          rw [Fin.cons_succ]
          rcases hγs r with hr | hr <;> rw [hr, hresc_tag]
        simp only [_root_.smul_apply, smul_eq_mul, hcp, Complex.ofReal_one, one_mul]
        exact jw1.hWightman_curvQuad1_lorentz n γs hγs i j k l Λ F
      channelState := fun γ ↦ ((resc γ : ℝ) : ℂ) • jw1.channelState γ
      hState_scalar0pp := fun R hR f hf ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul,
          jw1.hState_scalar0pp R hR f hf]
      hState_chan_trans := fun γ a f ↦ by
        simp only [_root_.smul_apply, map_smul, jw1.hState_chan_trans]
      hState_chan_vacuum_inner := fun γ R hR f hf ↦ by
        simp only [_root_.smul_apply, smul_eq_mul]
        rw [inner_smul_right, jw1.hState_chan_vacuum_inner γ R hR f hf]
        dsimp [cprod]; rw [Fin.prod_univ_one]; rfl
      hState_chan_inner := fun α β R hR f g hf hg ↦ by
        simp only [_root_.smul_apply, smul_eq_mul]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          jw1.hState_chan_inner α β R hR f g hf hg, ← mul_assoc]
        dsimp [cprod]; rw [Fin.prod_univ_two, Complex.ofReal_mul]; rfl
      mixedState := fun n αs ↦ ((cprod αs : ℝ) : ℂ) • jw1.mixedState n αs
      hMixedState_zero := fun αs F ↦ by
        simp only [cprod, Fin.prod_univ_zero, Complex.ofReal_one,
          one_smul, jw1.hMixedState_zero]
      hMixedState_scalar := fun n F ↦ by
        have h1 : cprod (fun _ : Fin n ↦ jw1.embedTag .scalar0pp) = 1 :=
          hcprod_tag (fun _ ↦ .scalar0pp)
        simp only [h1, Complex.ofReal_one, one_smul,
          jw1.hMixedState_scalar]
      hMixedState_one := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [jw1.hMixedState_one α R hR f hf]
        dsimp [cprod]; rw [Fin.prod_univ_one]; rfl
      hMixedState_dense := by
        have hsub : Submodule.span ℂ
              (⋃ (n : ℕ) (αs : Fin n → jw1.ChannelIdx), Set.range (jw1.mixedState n αs)) ≤
            Submodule.span ℂ
              (⋃ (n : ℕ) (αs : Fin n → jw1.ChannelIdx),
                Set.range (((cprod αs : ℝ) : ℂ) • jw1.mixedState n αs)) := by
          refine Submodule.span_le.mpr ?_
          rintro v hv
          rcases Set.mem_iUnion.mp hv with ⟨n, hv⟩
          rcases Set.mem_iUnion.mp hv with ⟨αs, hv⟩
          rcases hv with ⟨F, rfl⟩
          have hcne : ((cprod αs : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hcprod_pos αs).ne'
          have heq : jw1.mixedState n αs F =
              (((cprod αs : ℝ) : ℂ)⁻¹) • ((((cprod αs : ℝ) : ℂ) • jw1.mixedState n αs) F) := by
            change jw1.mixedState n αs F =
              (((cprod αs : ℝ) : ℂ)⁻¹) • (((cprod αs : ℝ) : ℂ) • jw1.mixedState n αs F)
            rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
          rw [heq]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨αs, ⟨F, rfl⟩⟩⟩
        exact jw1.hMixedState_dense.mono (SetLike.coe_subset_coe.mpr hsub)
      hMixedState_trans := fun n αs a F ↦ by
        simp only [_root_.smul_apply, map_smul, jw1.hMixedState_trans]
      hMixedState_inner := fun r s αs βs R hR f g hf hg ↦ by
        simp only [_root_.smul_apply, smul_eq_mul]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          jw1.hMixedState_inner r s αs βs R hR f g hf hg, ← mul_assoc]
        have hcp_app : cprod (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs) =
            cprod αs * cprod βs := by
          dsimp [cprod]
          rw [Fin.prod_univ_add]
          congr 1
          · simpa only [Fin.append_left, Fin.revPerm_apply] using
              Equiv.prod_comp (Fin.revPerm (n := r)) (fun k : Fin r ↦ resc (αs k))
          · exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.append_right]
        rw [hcp_app, Complex.ofReal_mul]
      hCurvQuad_antisymm_left := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact jw1.hCurvQuad_antisymm_left i j k l
      hCurvQuad_antisymm_right := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact jw1.hCurvQuad_antisymm_right i j k l
      hCurvQuad_pair_symm := fun i j k l ↦ by
        ext f
        simp only [hresc_tag, Complex.ofReal_one, one_smul,
          jw1.hCurvQuad_pair_symm]
      hExcited_curvQuad_weyl := by
        obtain ⟨i, j, k, l, R, hR, f, hf, hvac, hne⟩ := jw1.hExcited_curvQuad_weyl
        refine ⟨i, j, k, l, R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · intro c₀ c₁ c₂
          simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne c₀ c₁ c₂
      hParity_orthog := fun f g ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact jw1.hParity_orthog f g
      hExcited_scalar0pp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := jw1.hExcited_scalar0pp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne
      hExcited_pseudoscalar0mp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := jw1.hExcited_pseudoscalar0mp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne
      hExcited_stress01 := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := jw1.hExcited_stress01
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne
      hPoly_excited := fun w hw ↦ by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := jw1.hPoly_excited w hw
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact hne
      q_norm := q_norm'
      hLoopPoly_norm_upper := fun p hp f hf ↦ by
        simp only [_root_.smul_apply, hresc_loop p]
        exact hup' p hp f hf
      hLoopPoly_norm_lower := fun p hp ↦ by
        obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hlo' p hp
        refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
        · simp only [_root_.smul_apply, hresc_loop p]; exact hvac
        · simp only [_root_.smul_apply, hresc_loop p]; exact hnorm
      hDim_filtration_unbounded := fun D ↦ by
        obtain ⟨w, p, f, hw, hp, hdim, hvac, hli_w, hli_p, hli_wf⟩ :=
          jw1.hDim_filtration_unbounded D
        refine ⟨w, p, f, hw, hp, hdim, ?_, ?_, ?_, ?_⟩
        · intro i
          simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact hvac i
        · have heq : (fun i : Fin D ↦ ((resc (jw1.embedPoly (w i)) : ℝ) : ℂ) •
              jw1.channelState (jw1.embedPoly (w i))) =
              fun i ↦ jw1.channelState (jw1.embedPoly (w i)) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_w
        · let u_loop : Fin D → ℂˣ := fun i ↦
            Units.mk0 ((α_loop (p i) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (hα_pos (p i)).ne')
          have heq : (fun i : Fin D ↦ ((resc (jw1.embedLoopPoly (p i)) : ℝ) : ℂ) •
                jw1.channelState (jw1.embedLoopPoly (p i))) =
              fun i ↦ u_loop i • jw1.channelState (jw1.embedLoopPoly (p i)) :=
            funext fun i ↦ by rw [hresc_loop]; rfl
          rw [heq]
          exact hli_p.units_smul u_loop
        · have heq : (fun i : Fin D ↦ (((resc (jw1.embedPoly (w i)) : ℝ) : ℂ) •
                jw1.channelState (jw1.embedPoly (w i))) (f i)) =
              fun i ↦ jw1.channelState (jw1.embedPoly (w i)) (f i) :=
            funext fun i ↦ by
              simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_wf }
  let jw3' : ConservedContinuumStressTensorClause4D G L Q.toGroundedYangMills4DCore jw1' :=
    { stressMatrixElem := Q.jw3_stress_tensor.stressMatrixElem
      hStress_vacuum_state := fun ψ μ ν f ↦ by
        simp only [jw1', hresc_tag, Complex.ofReal_one, one_smul]
        exact Q.jw3_stress_tensor.hStress_vacuum_state ψ μ ν f
      hStress_borchers_matrix_elem := fun r s αs βs R hR f h g hf hh hg μ ν ↦ by
        let f' : Fin r → SchwartzMap Spacetime4 ℂ := fun k ↦ ((resc (αs k) : ℝ) : ℂ) • f k
        let g' : Fin s → SchwartzMap Spacetime4 ℂ := fun k ↦ ((resc (βs k) : ℝ) : ℂ) • g k
        have hf' : ∀ k : Fin r, ∀ v : Spacetime4, f' k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
          fun k v hv ↦ hf k v fun h0 ↦ hv (by
            change ((resc (αs k) : ℝ) : ℂ) * f k v = 0; rw [h0, mul_zero])
        have hg' : ∀ k : Fin s, ∀ v : Spacetime4, g' k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
          fun k v hv ↦ hg k v fun h0 ↦ hv (by
            change ((resc (βs k) : ℝ) : ℂ) * g k v = 0; rw [h0, mul_zero])
        have hF_eq : schwartzProdOfCpt r R f' hR hf' =
            ((cprod αs : ℝ) : ℂ) • schwartzProdOfCpt r R f hR hf := by
          ext x
          simp only [schwartzProdOfCpt_apply, _root_.smul_apply, smul_eq_mul, f', cprod]
          rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
        have hG_eq : schwartzProdOfCpt s R g' hR hg' =
            ((cprod βs : ℝ) : ℂ) • schwartzProdOfCpt s R g hR hg := by
          ext x
          simp only [schwartzProdOfCpt_apply, _root_.smul_apply, smul_eq_mul, g', cprod]
          rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
        have hst_L : jw1'.mixedState r αs (schwartzProdOfCpt r R f hR hf) =
            jw1.mixedState r αs (schwartzProdOfCpt r R f' hR hf') := by
          rw [hF_eq, map_smul]; rfl
        have hst_R : jw1'.mixedState s βs (schwartzProdOfCpt s R g hR hg) =
            jw1.mixedState s βs (schwartzProdOfCpt s R g' hR hg') := by
          rw [hG_eq, map_smul]; rfl
        have hFG_eq : schwartzProdOfCpt (r + (s + 1)) R (starRevAppend f' (Fin.cons h g')) hR
              (starRevAppend_bdd hf' (fun k ↦ Fin.cases (by simpa using hh)
                (fun j ↦ by simpa using hg' j) k)) =
            ((cprod (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
              (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs)) : ℝ) : ℂ) •
            schwartzProdOfCpt (r + (s + 1)) R (starRevAppend f (Fin.cons h g)) hR
              (starRevAppend_bdd hf (fun k ↦ Fin.cases (by simpa using hh)
                (fun j ↦ by simpa using hg j) k)) := by
          ext x
          simp only [schwartzProdOfCpt_apply, _root_.smul_apply, smul_eq_mul, cprod]
          rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp only [starRevAppend, Fin.append_left, f']
            change star (((resc (αs (Fin.rev i)) : ℝ) : ℂ) * f (Fin.rev i) _) =
              ((resc (αs (Fin.rev i)) : ℝ) : ℂ) * star (f (Fin.rev i) _)
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
          · refine Fin.cases ?_ (fun l ↦ ?_) j
            · simp only [starRevAppend, Fin.append_right, Fin.cons_zero, hresc_tag,
                Complex.ofReal_one, one_mul]
            · simp only [starRevAppend, Fin.append_right, Fin.cons_succ, g',
                _root_.smul_apply, smul_eq_mul]
        rw [hst_L, hst_R, Q.jw3_stress_tensor.hStress_borchers_matrix_elem r s αs βs R hR
          f' h g' hf' hh hg' μ ν, hFG_eq, map_smul]
        rfl
      hStress_symm_state := fun μ ν ↦ by
        ext f
        simp only [jw1', hresc_tag, Complex.ofReal_one, one_smul]
        exact DFunLike.congr_fun (Q.jw3_stress_tensor.hStress_symm_state μ ν) f
      hStress_symm_elem := Q.jw3_stress_tensor.hStress_symm_elem
      hStress_conserved_state := fun ν f ↦ by
        have hfn : (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
              jw1'.channelState (jw1'.embedTag (.stress2pp μ ν))
                (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) =
            fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
              jw1.channelState (jw1.embedTag (.stress2pp μ ν))
                (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f) := by
          funext s
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          simp only [jw1', hresc_tag, Complex.ofReal_one, one_smul]
        rw [hfn]
        exact Q.jw3_stress_tensor.hStress_conserved_state ν f
      hStress_conserved_elem := Q.jw3_stress_tensor.hStress_conserved_elem
      c_trace_anom := Q.jw3_stress_tensor.c_trace_anom
      hc_trace_anom_ne_zero := Q.jw3_stress_tensor.hc_trace_anom_ne_zero
      hQuantum_trace_anomaly := fun f ↦ by
        have hL : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
              jw1'.channelState (jw1'.embedTag (.stress2pp μ μ)) f) =
            ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
              jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f :=
          Finset.sum_congr rfl fun μ _ ↦ by
            simp only [jw1', hresc_tag, Complex.ofReal_one,
              one_smul]
        have hR : jw1'.channelState (jw1'.embedTag .scalar0pp) f =
            jw1.channelState (jw1.embedTag .scalar0pp) f := by
          simp only [jw1', hresc_tag, Complex.ofReal_one, one_smul]
        rw [hL, hR]
        exact Q.jw3_stress_tensor.hQuantum_trace_anomaly f
      hStress00_nonzero := by
        obtain ⟨f, hf⟩ := Q.jw3_stress_tensor.hStress00_nonzero
        refine ⟨f, ?_⟩
        simp only [jw1', hresc_tag, Complex.ofReal_one, one_smul]
        exact hf
      timeCutoff := Q.jw3_stress_tensor.timeCutoff
      hTimeCutoff_int_one := Q.jw3_stress_tensor.hTimeCutoff_int_one
      hTimeCutoff_supp := Q.jw3_stress_tensor.hTimeCutoff_supp
      spatialCutoffSeq := Q.jw3_stress_tensor.spatialCutoffSeq
      hSpatialCutoff_plateau := Q.jw3_stress_tensor.hSpatialCutoff_plateau
      hPoincare_momentum_gen := fun r αs F φ ν ↦ by
        have hst : jw1'.mixedState r αs F = jw1.mixedState r αs (((cprod αs : ℝ) : ℂ) • F) := by
          rw [map_smul]; rfl
        rw [hst]
        exact Q.jw3_stress_tensor.hPoincare_momentum_gen r αs (((cprod αs : ℝ) : ℂ) • F) φ ν }
  let jw4' : ShortDistanceWilsonOPEClause4D G L Q.toGroundedYangMills4D jw1'
      Q.jw2_asymptotic_freedom :=
    { r_OPE := Q.jw4_wilson_ope.r_OPE
      hr_OPE_pos := Q.jw4_wilson_ope.hr_OPE_pos
      M_rem := Q.jw4_wilson_ope.M_rem
      hM_rem_zero_ge := Q.jw4_wilson_ope.hM_rem_zero_ge
      hM_rem_atTop := Q.jw4_wilson_ope.hM_rem_atTop
      opeBasis := Q.jw4_wilson_ope.opeBasis
      wilsonIdentityC := Q.jw4_wilson_ope.wilsonIdentityC
      wilsonC := fun a b K k z ↦
        (((resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ : ℝ) : ℂ) *
          Q.jw4_wilson_ope.wilsonC a b K k z
      logPower := Q.jw4_wilson_ope.logPower
      ampBound := fun a b K k ↦
        (resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ * Q.jw4_wilson_ope.ampBound a b K k
      hWilsonC_power_log_bound := fun a b K k z hz0 hz_le ↦ by
        have hrp := hresc_pos (Q.jw4_wilson_ope.opeBasis a b K k)
        have hbd := Q.jw4_wilson_ope.hWilsonC_power_log_bound a b K k z hz0 hz_le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le)]
        exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hrp.le)).trans_eq (by ring)
      remConst := fun a b K n γs x₀ δ_spec g ↦
        cprod γs * Q.jw4_wilson_ope.remConst a b K n γs x₀ δ_spec g
      hOPE_asymptotic_remainder := fun a b K n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec
          F_center hδ hz0 hz_le hρ0 h4ρ hρ_pow hfl hfr hgj hgij hFab hFsp hFct ↦ by
        have hrem := Q.jw4_wilson_ope.hOPE_asymptotic_remainder a b K n γs x₀ z δ_spec ρ f_left
          f_right g F_ab F_spec F_center hδ hz0 hz_le hρ0 h4ρ hρ_pow hfl hfr hgj hgij hFab hFsp hFct
        have hcp2 :
            cprod (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) = cprod γs := by
          dsimp [cprod]
          rw [Fin.prod_univ_succ, Fin.cons_zero, hresc_tag, one_mul]
          simp_rw [Fin.cons_succ]
          rw [Fin.prod_univ_succ, Fin.cons_zero, hresc_tag, one_mul]
          simp_rw [Fin.cons_succ]
        have hcp1 : ∀ k : Fin K,
            (((resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ : ℝ) : ℂ) *
              ((cprod (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) : ℝ) : ℂ) =
              ((cprod γs : ℝ) : ℂ) := fun k ↦ by
          dsimp [cprod]
          rw [Fin.prod_univ_succ, Fin.cons_zero, Complex.ofReal_mul, ← mul_assoc,
            ← Complex.ofReal_mul,
            inv_mul_cancel₀ (hresc_pos (Q.jw4_wilson_ope.opeBasis a b K k)).ne',
            Complex.ofReal_one, one_mul]
          simp_rw [Fin.cons_succ]
        have hdiff_eq :
            jw1'.schwinger_mixed (n + 2)
                (Fin.cons (jw1'.embedTag a) (Fin.cons (jw1'.embedTag b) γs)) F_ab -
              (Q.jw4_wilson_ope.wilsonIdentityC a b z * (∫ u : Spacetime4, f_left u) *
                  (∫ v : Spacetime4, f_right v) * jw1'.schwinger_mixed n γs F_spec +
                ∑ k : Fin K,
                  ((((resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ : ℝ) : ℂ) *
                      Q.jw4_wilson_ope.wilsonC a b K k z) * (∫ v : Spacetime4, f_right v) *
                    jw1'.schwinger_mixed (n + 1)
                      (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) F_center) =
            ((cprod γs : ℝ) : ℂ) *
              (jw1.schwinger_mixed (n + 2)
                  (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) F_ab -
                (Q.jw4_wilson_ope.wilsonIdentityC a b z * (∫ u : Spacetime4, f_left u) *
                    (∫ v : Spacetime4, f_right v) * jw1.schwinger_mixed n γs F_spec +
                  ∑ k : Fin K, Q.jw4_wilson_ope.wilsonC a b K k z *
                    (∫ v : Spacetime4, f_right v) *
                    jw1.schwinger_mixed (n + 1)
                      (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) F_center)) := by
          simp only [jw1', LinearMap.smul_apply, smul_eq_mul]
          rw [hcp2]
          have hsum : (∑ k : Fin K,
                ((((resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ : ℝ) : ℂ) *
                    Q.jw4_wilson_ope.wilsonC a b K k z) * (∫ v : Spacetime4, f_right v) *
                  (((cprod (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) : ℝ) : ℂ) *
                    jw1.schwinger_mixed (n + 1)
                      (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) F_center)) =
              ((cprod γs : ℝ) : ℂ) * ∑ k : Fin K, Q.jw4_wilson_ope.wilsonC a b K k z *
                (∫ v : Spacetime4, f_right v) *
                jw1.schwinger_mixed (n + 1)
                  (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) F_center := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc ((((resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ : ℝ) : ℂ) *
                    Q.jw4_wilson_ope.wilsonC a b K k z) * (∫ v : Spacetime4, f_right v) *
                  (((cprod (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) : ℝ) : ℂ) *
                    jw1.schwinger_mixed (n + 1)
                      (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) F_center)
                = ((((resc (Q.jw4_wilson_ope.opeBasis a b K k))⁻¹ : ℝ) : ℂ) *
                    ((cprod (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) : ℝ) : ℂ)) *
                  (Q.jw4_wilson_ope.wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
                    jw1.schwinger_mixed (n + 1)
                      (Fin.cons (Q.jw4_wilson_ope.opeBasis a b K k) γs) F_center) := by ring
              _ = _ := by rw [hcp1 k]
          rw [hsum]; ring
        rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcprod_pos γs).le]
        exact (mul_le_mul_of_nonneg_left hrem (hcprod_pos γs).le).trans_eq (by ring)
      hIdentity_scalar_ne_zero := Q.jw4_wilson_ope.hIdentity_scalar_ne_zero
      hIdentity_scalar_af_limit := Q.jw4_wilson_ope.hIdentity_scalar_af_limit }
  { toGroundedYangMills4D := Q.toGroundedYangMills4D
    jw1_local_poly := jw1'
    jw2_asymptotic_freedom := Q.jw2_asymptotic_freedom
    jw3_stress_tensor := jw3'
    jw4_wilson_ope := jw4'
    cp10_tube_holo :=
      { hCoreTube_cont := Q.cp10_tube_holo.hCoreTube_cont
        hCoreTube_holo := Q.cp10_tube_holo.hCoreTube_holo
        hFullTube_cont := Q.cp10_tube_holo.hFullTube_cont
        hFullTube_holo := Q.cp10_tube_holo.hFullTube_holo } }

/-- **`MCTW1b` Part 2 (`clayComplete_rescale_loopPoly` — zero open hypotheses):**
    Exact positive diagonal `Z_loopPoly` rescaling invariance of `ClayCompleteYangMills4D G L`
    and `ClayCompleteFaithfulYangMills4D G F_faith`: scaling `Z_loopPoly p m ↦ α_loop p *
    Z_loopPoly p m` with `∀ p, 0 < α_loop p` preserves every clause of
    `MultiChannelCurvatureFieldSystem4D`, `JW-2`, `JW-3` (with zero extra sesquilinearity
    assumption on `stressMatrixElem`), `JW-4`, `CP-10`, and any faithful companion carrier
    `F_faith` whenever the rescaled loop channel satisfies `[1/2, 1]` bounds at `q_norm'`. -/
theorem clayComplete_rescale_loopPoly
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L)
    (α_loop : ClosedLoopPoly4D → ℝ)
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (q_norm' : ℕ)
    (hup' : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ∀ f : SchwartzMap Spacetime4 ℂ,
        (Finset.Iic (q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1),
          q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1))).sup
            (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
        ‖((α_loop p : ℝ) : ℂ) • Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f -
          ⟪Q.jw1_local_poly.Ω_full,
            ((α_loop p : ℝ) : ℂ) •
              Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f⟫_ℂ •
            Q.jw1_local_poly.Ω_full‖ ≤ 1)
    (hlo' : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        (Finset.Iic (q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1),
          q_norm' * (Q.jw1_local_poly.chanDim (Q.jw1_local_poly.embedLoopPoly p) + 1))).sup
            (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
        ⟪Q.jw1_local_poly.Ω_full,
          ((α_loop p : ℝ) : ℂ) •
            Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f⟫_ℂ = 0 ∧
        (1 / 2 : ℝ) ≤
          ‖((α_loop p : ℝ) : ℂ) •
            Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f‖) :
    let Q' := clayCompleteRescaleLoopPoly Q α_loop hα_pos q_norm' hup' hlo'
    Q'.toGroundedYangMills4D = Q.toGroundedYangMills4D ∧
    Q'.jw2_asymptotic_freedom = Q.jw2_asymptotic_freedom ∧
    Q'.jw1_local_poly.q_norm = q_norm' ∧
    (∀ (p : ClosedLoopPoly4D) (m : ℕ),
      Q'.jw1_local_poly.Z_loopPoly p m = α_loop p * Q.jw1_local_poly.Z_loopPoly p m) ∧
    (∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ),
      Q'.jw1_local_poly.channelState (Q'.jw1_local_poly.embedLoopPoly p) f =
        ((α_loop p : ℝ) : ℂ) • Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f) ∧
    (∀ (t : CurvatureChannelTag4D) (f : SchwartzMap Spacetime4 ℂ),
      Q'.jw1_local_poly.channelState (Q'.jw1_local_poly.embedTag t) f =
        Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag t) f) ∧
    (∀ {d_F : ℕ} (F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F),
      Module.finrank ℝ F_faith.lieAlg =
        Module.finrank ℝ
          (Aperanton.SimpleLieMatrixReduction4D.lieTangent
            (Aperanton.SimpleLieMatrixReduction4D.carrierRange L)
            (Aperanton.SimpleLieMatrixReduction4D.isClosed_carrierRange L)) →
      ∀ (ch_f : ClosedLoopPoly4D → Q.jw1_local_poly.ChannelIdx)
        (Z_f : ClosedLoopPoly4D → ℕ → ℝ),
        (∀ p m, 0 < Z_f p m) →
        ∀ (mix_f : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
          (c_f : ClosedLoopPoly4D → ℕ → ℝ),
          (∀ p m x U, Q.jw1_local_poly.φ_chan (ch_f p) m x U =
            Z_f p m * (closedLoopPolyCombo F_faith.rep p (mix_f p m) x U - c_f p m)) →
          Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  intro Q'
  refine ⟨rfl, rfl, rfl, fun _ _ ↦ rfl, fun p f ↦ ?_, fun t f ↦ ?_,
    fun F_faith hLie ch_f Z_f hZ_f mix_f c_f hPin_f ↦ ?_⟩
  · change ((loopRescaleFactor Q.jw1_local_poly α_loop
        (Q.jw1_local_poly.embedLoopPoly p) : ℝ) : ℂ) •
      Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedLoopPoly p) f = _
    rw [loopRescaleFactor_embedLoopPoly]
  · change ((loopRescaleFactor Q.jw1_local_poly α_loop (Q.jw1_local_poly.embedTag t) : ℝ) : ℂ) •
      Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag t) f = _
    rw [loopRescaleFactor_embedTag, Complex.ofReal_one, one_smul]
  · refine ⟨{
      L := L
      clay := Q'
      hLieDim_eq := hLie
      faithfulLoopChan := ch_f
      Z_faithfulLoop := fun p m ↦ loopRescaleFactor Q.jw1_local_poly α_loop (ch_f p) * Z_f p m
      hZ_faithfulLoop_pos := fun p m ↦
        mul_pos (loopRescaleFactor_pos Q.jw1_local_poly hα_pos (ch_f p)) (hZ_f p m)
      faithfulLoopMix := mix_f
      c_faithfulLoop := c_f
      hPin_faithfulLoop := fun p m x U ↦ by
        change loopRescaleFactor Q.jw1_local_poly α_loop (ch_f p) *
            Q.jw1_local_poly.φ_chan (ch_f p) m x U = _
        rw [hPin_f p m x U]
        exact (mul_assoc _ _ _).symm }⟩

/-- **`MCTW1b` Part 3 (`mcLoopPoly_rescaling_discharges_norm_bounds`):**
    Combines `MCTW1a` (`mcGNSChannelState_universal_seminorm_bound`) with
    `loopPoly_schwartz_ball_rescaling` to produce a single universal `q_norm : ℕ` and positive
    loop rescalings `α_loop : ClosedLoopPoly4D → ℝ` discharging both `hLoopPoly_norm_upper`
    (`≤ 1`) and `hLoopPoly_norm_lower` (`≥ 1/2`) from bare vacuum-orthogonality and bare
    single-channel loop excitation (`∃ R₀ > 0, f₀, supp f₀ ⊆ B(R₀) ∧ ch p f₀ ≠ 0`). -/
theorem mcLoopPoly_rescaling_discharges_norm_bounds
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R_rep : ContUnitaryRep G d)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hp_dim : ∀ α : FullChannelIdx4D, sys.p_chan α = fullChanDim4D α)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hLoop_orth :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      ∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ),
        ⟪mcGNSVacuum W_sys hpos_sys,
          mcGNSChannelState W_sys hpos_sys (embedLoopPoly4D p) f⟫_ℂ = 0)
    (hLoop_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
          mcGNSChannelState W_sys hpos_sys (embedLoopPoly4D p) f₀ ≠ 0) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    ∃ (q_norm : ℕ) (α_loop : ClosedLoopPoly4D → ℝ),
      (∀ p : ClosedLoopPoly4D, 0 < α_loop p) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f -
            ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f‖) := by
  intro W_sys hpos_sys ch Ω_f
  obtain ⟨q_norm, hq_bd⟩ := mcGNSChannelState_universal_seminorm_bound sys hp_dim hTimeRefl
  have hW0 : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN 0) ℂ),
      W_sys 0 αs F = F 0 :=
    (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)).1
  have hΩ_norm : ‖Ω_f‖ = 1 := mcGNSVacuum_norm W_sys hpos_sys hW0
  obtain ⟨α_loop, hα_pos, hup, hlo⟩ := loopPoly_schwartz_ball_rescaling R_rep Ω_f hΩ_norm q_norm
    (fun p ↦ ch (embedLoopPoly4D p)) hLoop_orth (fun p _ ↦ hq_bd (embedLoopPoly4D p)) hLoop_excited
  have hcoe_smul : ∀ (r : ℝ) (v : mcSeparableHilbert W_sys hpos_sys),
      ((r : ℝ) : ℂ) • v = r • v := fun r v ↦ by
    change (algebraMap ℝ ℂ r) • v = r • v
    exact algebraMap_smul ℂ r v
  refine ⟨q_norm, α_loop, hα_pos, fun p hp f hf ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hcoe_smul]
    exact hup p hp f hf
  · obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hlo p hp
    refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
    · rw [hcoe_smul]
      exact hvac
    · rw [hcoe_smul]
      exact hnorm

end LoopCenteringAndRescaling


/-!
## Section 3 (`MCTW2`): Full `SO⁺(1, 3)` Multi-Channel Tube/Boundary/GNS Covariance and
Improper Spatial `O(3)` Reflections (`spatialReflMat4D k = thetaMat4D * rot0kPiSO4 k`)
-/

section FullLorentzAndImproperO3Covariance

private lemma tubeFn_mixed_all_basis_eq
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    {tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ}
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (canonicalWickPhaseInr θ_sign) (αs i)) *
          S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    letI : DecidableEq (Σ s : sys.SectorIdx, Fin (sys.secDim s)) := Classical.decEq _
    tubeFn_mixed m αs ζ =
      ∑ us ∈ Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support),
        ((∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
          tubeFn_mixed m (fun k ↦ sys.basisChan (us k)) ζ := by
  classical
  let u₀ : Σ s : sys.SectorIdx, Fin (sys.secDim s) := ⟨sys.secScalar, sys.idxScalar⟩
  let S_pref : ℕ → Finset (Fin (m + 1) → Σ s : sys.SectorIdx, Fin (sys.secDim s)) :=
    fun r ↦ Fintype.piFinset (fun k : Fin (m + 1) ↦
      if k.1 < r then (sys.toBasis (αs k)).support else {u₀})
  let chan_pref : ℕ → (Fin (m + 1) → Σ s : sys.SectorIdx, Fin (sys.secDim s)) →
      (Fin (m + 1) → FullChannelIdx4D) :=
    fun r us k ↦ if k.1 < r then sys.basisChan (us k) else αs k
  let coef_pref : ℕ → (Fin (m + 1) → Σ s : sys.SectorIdx, Fin (sys.secDim s)) → ℝ :=
    fun r us ↦ ∏ k : Fin (m + 1), if k.1 < r then mcMinkBasisCoeff sys (αs k) (us k) else 1
  have hpref : ∀ r : ℕ, r ≤ m + 1 →
      tubeFn_mixed m αs ζ =
        ∑ us ∈ S_pref r, ((coef_pref r us : ℝ) : ℂ) * tubeFn_mixed m (chan_pref r us) ζ := by
    intro r
    induction r with
    | zero =>
      intro _
      have hS0 : S_pref 0 = {fun _ ↦ u₀} := by
        ext us
        simp only [S_pref, Fintype.mem_piFinset, Nat.not_lt_zero, ↓reduceIte, Finset.mem_singleton,
          funext_iff]
      rw [hS0, Finset.sum_singleton]
      have hc0 : coef_pref 0 (fun _ ↦ u₀) = 1 := by simp [coef_pref]
      have hch0 : chan_pref 0 (fun _ ↦ u₀) = αs := by funext k; simp [chan_pref]
      rw [hc0, hch0, Complex.ofReal_one, one_mul]
    | succ r ih =>
      intro hr
      let k₀ : Fin (m + 1) := ⟨r, by omega⟩
      rw [ih (by omega)]
      have hstep : ∑ us ∈ S_pref r,
            ((coef_pref r us : ℝ) : ℂ) * tubeFn_mixed m (chan_pref r us) ζ =
          ∑ us ∈ S_pref r, ∑ u ∈ (sys.toBasis (αs k₀)).support,
            ((coef_pref (r + 1) (Function.update us k₀ u) : ℝ) : ℂ) *
              tubeFn_mixed m (chan_pref (r + 1) (Function.update us k₀ u)) ζ := by
        refine Finset.sum_congr rfl fun us _ ↦ ?_
        have hk0_chan : chan_pref r us k₀ = αs k₀ := by
          simp [chan_pref, k₀]
        have hslot := tubeFn_mixed_slot_basis_eq sys hHolo hBridge m (chan_pref r us) k₀ hζ
        rw [hk0_chan] at hslot
        rw [hslot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hch_upd : Function.update (chan_pref r us) k₀ (sys.basisChan u) =
            chan_pref (r + 1) (Function.update us k₀ u) := by
          funext k
          by_cases hk : k = k₀
          · subst hk; simp [chan_pref, k₀]
          · have hne : k.1 ≠ r := fun h ↦ hk (Fin.ext h)
            simp only [Function.update_of_ne hk, chan_pref]
            have hlt : k.1 < r + 1 ↔ k.1 < r := by omega
            simp only [hlt]
        have hcoef_upd : coef_pref r us * mcMinkBasisCoeff sys (αs k₀) u =
            coef_pref (r + 1) (Function.update us k₀ u) := by
          dsimp only [coef_pref]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun k : Fin (m + 1) ↦
                if k.1 < r + 1 then mcMinkBasisCoeff sys (αs k) (Function.update us k₀ u k) else 1)
              (Finset.mem_univ k₀)]
          have hk0_lt : k₀.1 < r + 1 := Nat.lt_succ_self r
          have hk0_nlt : ¬ k₀.1 < r := Nat.lt_irrefl r
          simp only [hk0_nlt, hk0_lt, ↓reduceIte, Function.update_self, one_mul]
          have herase :
              (∏ k ∈ Finset.univ.erase k₀,
                if k.1 < r then mcMinkBasisCoeff sys (αs k) (us k) else 1) =
              ∏ k ∈ Finset.univ.erase k₀,
                if k.1 < r + 1 then mcMinkBasisCoeff sys (αs k) (Function.update us k₀ u k)
                else 1 := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hkne : k ≠ k₀ := Finset.ne_of_mem_erase hk
            have hne : k.1 ≠ r := fun h ↦ hkne (Fin.ext h)
            have hlt : k.1 < r + 1 ↔ k.1 < r := by omega
            simp only [hlt, Function.update_of_ne hkne]
          rw [herase, mul_comm]
        rw [hch_upd, ← mul_assoc, ← Complex.ofReal_mul, hcoef_upd]
      rw [hstep, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ Function.update p.1 k₀ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        simp only [S_pref, Fintype.mem_piFinset] at hp1 ⊢
        intro k
        by_cases hk : k = k₀
        · subst hk; simp [k₀, hp2]
        · have hne : k.1 ≠ r := fun h ↦ hk (Fin.ext h)
          have hlt : k.1 < r + 1 ↔ k.1 < r := by omega
          simpa [Function.update_of_ne hk, hlt] using hp1 k
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨h1a, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨h2a, _⟩
        simp only [S_pref, Fintype.mem_piFinset] at h1a h2a
        have h2 : p₁.2 = p₂.2 := by
          have := congrFun heq k₀
          simpa only [Function.update_self] using this
        have h1 : p₁.1 = p₂.1 := by
          funext k
          by_cases hk : k = k₀
          · subst hk
            have ha := h1a k₀; have hb := h2a k₀
            simp [k₀] at ha hb
            exact ha.trans hb.symm
          · have := congrFun heq k
            simpa only [Function.update_of_ne hk] using this
        exact Prod.ext h1 h2
      · intro us hus
        simp only [S_pref, Fintype.mem_piFinset] at hus
        refine ⟨(Function.update us k₀ u₀, us k₀), ?_, by simp⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [S_pref, Fintype.mem_piFinset]
          intro k
          by_cases hk : k = k₀
          · subst hk; simp [k₀]
          · have hne : k.1 ≠ r := fun h ↦ hk (Fin.ext h)
            have hlt : k.1 < r + 1 ↔ k.1 < r := by omega
            simpa [Function.update_of_ne hk, hlt] using hus k
        · simpa [k₀] using hus k₀
      · intro _ _; rfl
  have hall := hpref (m + 1) le_rfl
  have hS_all : S_pref (m + 1) =
      Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support) := by
    ext us; simp only [S_pref, Fintype.mem_piFinset, Fin.is_lt, ↓reduceIte]
  rw [hS_all] at hall
  refine hall.trans (Finset.sum_congr rfl fun us _ ↦ ?_)
  have hc : coef_pref (m + 1) us = ∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) := by
    dsimp only [coef_pref]
    refine Finset.prod_congr rfl fun k _ ↦ ite_eq_left k.isLt
  have hch : chan_pref (m + 1) us = fun k ↦ sys.basisChan (us k) := by
    funext k; dsimp only [chan_pref]; exact ite_eq_left k.isLt
  rw [hc, hch]

private lemma coneGap4D_smul_mctw {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    coneGap4D (c • y) = c * coneGap4D y := by
  unfold coneGap4D
  have h1 : (c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 =
      c ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by ring
  change c * y 0 - Real.sqrt ((c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2) =
    c * (y 0 - Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2))
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

private lemma norm_minkowskiTubeDiff_slot_le_mctw {m : ℕ} (η : Spacetime4) {ε : ℝ} (hε : 0 ≤ ε)
    (x : SpacetimeN (m + 1)) (j : Fin m) :
    ‖minkowskiTubeDiff m η ε x j‖ ≤ 2 * ‖x‖ + ε * ‖η‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro μ
  dsimp [minkowskiTubeDiff]
  have h1 : ‖(((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
      Complex.I * ((ε * η μ : ℝ) : ℂ))‖ ≤
      |x j.succ μ - x j.castSucc μ| + ε * |η μ| := by
    calc ‖(((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ))‖
        ≤ ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ +
            ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |x j.succ μ - x j.castSucc μ| + ε * |η μ| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
  have hx1 : |x j.succ μ| ≤ ‖x‖ :=
    (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
  have hx2 : |x j.castSucc μ| ≤ ‖x‖ :=
    (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
  have hη1 : |η μ| ≤ ‖η‖ := norm_le_pi_norm η μ
  have hsub : |x j.succ μ - x j.castSucc μ| ≤ 2 * ‖x‖ :=
    (abs_sub _ _).trans (by linarith)
  nlinarith

private lemma continuous_minkowskiTubeDiff_mctw (m : ℕ) (η : Spacetime4) (ε : ℝ) :
    Continuous (minkowskiTubeDiff m η ε) := by
  refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
  unfold minkowskiTubeDiff
  fun_prop

private lemma integrable_one_add_norm_spacetimeN_mctw (n : ℕ) :
    Integrable (fun x : SpacetimeN n ↦ (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)))
      (volume : Measure (SpacetimeN n)) := by
  refine integrable_one_add_norm ?_
  have hfr : Module.finrank ℝ (SpacetimeN n) = 4 * n := by
    simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
    ring
  rw [hfr]
  push_cast
  linarith

private lemma boundaryDist_all_basis_eq
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    {tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ}
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (canonicalWickPhaseInr θ_sign) (αs i)) *
          S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ) :
    letI : DecidableEq (Σ s : sys.SectorIdx, Fin (sys.secDim s)) := Classical.decEq _
    let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
    W_mix n αs F =
      ∑ us ∈ Fintype.piFinset (fun k : Fin n ↦ (sys.toBasis (αs k)).support),
        ((∏ k : Fin n, mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
          W_mix n (fun k ↦ sys.basisChan (us k)) F := by
  classical
  intro W_mix
  rcases n with _ | m
  · have hpi : Fintype.piFinset (fun k : Fin 0 ↦ (sys.toBasis (αs k)).support) = {Fin.elim0} := by
      ext us; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun k ↦ Fin.elim0 k, fun _ k ↦ Fin.elim0 k⟩
    rw [hpi, Finset.sum_singleton, Fin.prod_univ_zero, Complex.ofReal_one, one_mul]
    rfl
  · have hL := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1 m αs
      timeAxisEta timeAxisEta_mem_forwardCone4D F
    have hR := tendsto_finsetSum
      (Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support))
      fun us _ ↦ ((boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1 m
        (fun k ↦ sys.basisChan (us k)) timeAxisEta timeAxisEta_mem_forwardCone4D F).const_mul
        ((∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ)
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN (m + 1), F x * tubeFn_mixed m αs
            (minkowskiTubeDiff m timeAxisEta ε x)) =
          ∑ us ∈ Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support),
            ((∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
              ∫ x : SpacetimeN (m + 1), F x *
                tubeFn_mixed m (fun k ↦ sys.basisChan (us k))
                  (minkowskiTubeDiff m timeAxisEta ε x) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      have hpt : ∀ x : SpacetimeN (m + 1),
          F x * tubeFn_mixed m αs (minkowskiTubeDiff m timeAxisEta ε x) =
            ∑ us ∈ Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support),
              ((∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
                (F x * tubeFn_mixed m (fun k ↦ sys.basisChan (us k))
                  (minkowskiTubeDiff m timeAxisEta ε x)) := fun x ↦ by
        rw [tubeFn_mixed_all_basis_eq sys hHolo hBridge m αs
          (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j), Finset.mul_sum]
        exact Finset.sum_congr rfl fun us _ ↦ by ring
      simp_rw [hpt]
      have hint : ∀ us ∈ Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support),
          Integrable (fun x : SpacetimeN (m + 1) ↦
            ((∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
              (F x * tubeFn_mixed m (fun k ↦ sys.basisChan (us k))
                (minkowskiTubeDiff m timeAxisEta ε x))) volume := fun us _ ↦ by
        let R_b : ℝ := ε * ‖timeAxisEta‖ + 1
        have hRb : 0 < R_b := by dsimp [R_b]; positivity
        obtain ⟨C, M, p, hC, hB⟩ := hPoly m (fun k ↦ sys.basisChan (us k)) R_b hRb
        let T_u := tubeFn_mixed m (fun k ↦ sys.basisChan (us k))
        have hcont : Continuous (fun x : SpacetimeN (m + 1) ↦
            F x * T_u (minkowskiTubeDiff m timeAxisEta ε x)) :=
          F.continuous.mul ((hHolo m _).continuousOn.comp_continuous
            (continuous_minkowskiTubeDiff_mctw m timeAxisEta ε)
            (fun x j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j))
        let deg : ℕ := 4 * (m + 1) + 1
        let K_d : ℕ := deg + m * M
        let C_η : ℝ := C * (2 + ε * ‖timeAxisEta‖) ^ (m * M) *
          (coneGap4D timeAxisEta) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))
        let S_F : ℝ := (2 : ℝ) ^ K_d * (Finset.Iic ((K_d, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
        have hgap_pos : 0 < coneGap4D timeAxisEta := coneGap4D_pos timeAxisEta_mem_forwardCone4D
        have hCη_nn : 0 ≤ C_η := by dsimp [C_η]; positivity
        have hdom : Integrable (fun x : SpacetimeN (m + 1) ↦
            (C_η * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))) volume :=
          (integrable_one_add_norm_spacetimeN_mctw (m + 1)).const_mul _
        have hI : Integrable (fun x : SpacetimeN (m + 1) ↦
            F x * T_u (minkowskiTubeDiff m timeAxisEta ε x)) volume := by
          refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
          have hmem : minkowskiTubeDiff m timeAxisEta ε x ∈ ForwardTubeSet m :=
            fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j
          have him_le : ∀ j : Fin m, ‖imVec4 (minkowskiTubeDiff m timeAxisEta ε x j)‖ ≤ R_b := by
            intro j
            have him_j : imVec4 (minkowskiTubeDiff m timeAxisEta ε x j) = ε • timeAxisEta := by
              funext μ; simp [imVec4, minkowskiTubeDiff]
            rw [him_j, norm_smul, Real.norm_of_nonneg hε.le]; dsimp [R_b]; linarith
          have h0 := hB _ hmem him_le
          have hgap_j : ∀ j : Fin m,
              coneGap4D (imVec4 (minkowskiTubeDiff m timeAxisEta ε x j)) =
                ε * coneGap4D timeAxisEta := fun j ↦ by
            have him_j : imVec4 (minkowskiTubeDiff m timeAxisEta ε x j) = ε • timeAxisEta := by
              funext μ; simp [imVec4, minkowskiTubeDiff]
            rw [him_j]; exact coneGap4D_smul_mctw hε.le timeAxisEta
          have hnorm_j : ∀ j : Fin m,
              1 + ‖minkowskiTubeDiff m timeAxisEta ε x j‖ ≤
                (2 + ε * ‖timeAxisEta‖) * (1 + ‖x‖) := fun j ↦ by
            have h1 := norm_minkowskiTubeDiff_slot_le_mctw timeAxisEta hε.le x j
            have hxnn : 0 ≤ ‖x‖ := norm_nonneg x
            have henn : 0 ≤ ε * ‖timeAxisEta‖ := by positivity
            nlinarith
          have hprod1 : (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m timeAxisEta ε x j‖) ^ M) ≤
              (2 + ε * ‖timeAxisEta‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
            calc (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m timeAxisEta ε x j‖) ^ M)
                ≤ ∏ _j : Fin m, ((2 + ε * ‖timeAxisEta‖) * (1 + ‖x‖)) ^ M :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                    (fun j _ ↦ pow_le_pow_left₀ (by positivity) (hnorm_j j) M)
              _ = _ := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow,
                    mul_comm M m]
          have hprod2 : (∏ j : Fin m,
                (coneGap4D (imVec4 (minkowskiTubeDiff m timeAxisEta ε x j))) ^ (-(p : ℤ))) =
              (coneGap4D timeAxisEta) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by
            simp_rw [hgap_j]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_zpow, mul_pow,
              ← zpow_natCast (ε ^ _), ← zpow_natCast ((coneGap4D timeAxisEta) ^ _),
              ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm (ε ^ _)]
            congr 1 <;> congr 1 <;> ring
          have hT_le : ‖T_u (minkowskiTubeDiff m timeAxisEta ε x)‖ ≤
              C_η * (1 + ‖x‖) ^ (m * M) := by
            rw [hprod2] at h0
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod1 hC) (by positivity :
                0 ≤ (coneGap4D timeAxisEta) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)))
            refine h0.trans (hmul.trans_eq ?_); dsimp [C_η]; ring
          have hF_bd : (1 + ‖x‖) ^ K_d * ‖F x‖ ≤ S_F := by
            have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (K_d, 0))
              (k := K_d) (n := 0) le_rfl le_rfl F x
            rw [norm_iteratedFDeriv_zero] at h; exact h
          have h1x : 0 < 1 + ‖x‖ := by positivity
          rw [norm_mul]
          calc ‖F x‖ * ‖T_u (minkowskiTubeDiff m timeAxisEta ε x)‖
              ≤ ‖F x‖ * (C_η * (1 + ‖x‖) ^ (m * M)) :=
                mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
            _ = C_η * ((1 + ‖x‖) ^ K_d * ‖F x‖) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
                rw [Real.rpow_neg h1x.le, Real.rpow_natCast]
                dsimp [K_d]; rw [pow_add]
                field_simp [h1x.ne']
            _ ≤ (C_η * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
                rw [mul_assoc, mul_assoc C_η S_F]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hF_bd (Real.rpow_nonneg h1x.le _)) hCη_nn
        exact hI.const_mul _
      rw [integral_finsetSum _ hint]
      exact Finset.sum_congr rfl fun us _ ↦ integral_const_mul _ _
    exact tendsto_nhds_unique (hL.congr' hev) hR

/-- **`MCTW2` Part 1 (`allChannels_tube_and_boundary_lorentz_cov`):**
    Lifts `basis_tube_lorentz_cov` and `basis_boundary_lorentz_cov` from `basisChan` to
    **arbitrary** multi-channel tuples `αs : Fin n → FullChannelIdx4D` via `sys.toBasis` across
    the entire proper orthochronous Lorentz group `SO⁺(1, 3)`, together with exact
    `PoincareProper4D` unitary intertwining on `mcGNSState`. -/
theorem allChannels_tube_and_boundary_lorentz_cov
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    {tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ}
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (canonicalWickPhaseInr θ_sign) (αs i)) *
          S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    letI : DecidableEq (Σ s : sys.SectorIdx, Fin (sys.secDim s)) := Classical.decEq _
    let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
    let hW_shift := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.2
    let hL_laws := mcLorentzAlg_laws sys hHolo hPoly hBridge
    let U := mcGNSPoincare W_mix hpos_W hW_shift (mcLorentzAlg sys) hL_laws.2.2.2.2.1
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) (Λ : ProperOrthochronousLorentz4)
        (ζ : Fin m → Fin 4 → ℂ), ζ ∈ ForwardTubeSet m →
      tubeFn_mixed m αs (lorentzTubeAct m Λ⁻¹ ζ) =
        ∑ us ∈ Fintype.piFinset (fun k : Fin (m + 1) ↦ (sys.toBasis (αs k)).support),
          ((∏ k : Fin (m + 1), mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
            ∑ js : (∀ k : Fin (m + 1), Fin (sys.secDim (us k).1)),
              (∏ k : Fin (m + 1), sys.M_cso4 (us k).1 (embedLorentzWick Λ) (js k) (us k).2) *
                tubeFn_mixed m (fun k ↦ sys.basisChan ⟨(us k).1, js k⟩) ζ) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (Λ : ProperOrthochronousLorentz4)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      W_mix n αs (schwartzLorentzN n Λ F) =
        ∑ us ∈ Fintype.piFinset (fun k : Fin n ↦ (sys.toBasis (αs k)).support),
          ((∏ k : Fin n, mcMinkBasisCoeff sys (αs k) (us k) : ℝ) : ℂ) *
            ∑ js : (∀ k : Fin n, Fin (sys.secDim (us k).1)),
              (∏ k : Fin n, sys.M_cso4 (us k).1 (embedLorentzWick Λ) (js k) (us k).2) *
                W_mix n (fun k ↦ sys.basisChan ⟨(us k).1, js k⟩) F) ∧
    (∀ (g : PoincareProper4D) (n : ℕ) (αs : Fin n → FullChannelIdx4D)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      U g (mcGNSState W_mix hpos_W n αs F) =
        mcGNSEmbed W_mix hpos_W
          (mcBorchersShift g.a (mcLorentzAlg sys g.Λ (DFinsupp.single ⟨n, αs⟩ F)))) := by
  classical
  intro W_mix hW_shift hL_laws U
  refine ⟨?_, ?_, ?_⟩
  · intro m αs Λ ζ hζ
    have hζ_act : lorentzTubeAct m Λ⁻¹ ζ ∈ ForwardTubeSet m :=
      lorentzTubeAct_mem_forwardTubeSet m Λ⁻¹ hζ
    rw [tubeFn_mixed_all_basis_eq sys hHolo hBridge m αs hζ_act]
    refine Finset.sum_congr rfl fun us _ ↦ ?_
    congr 1
    exact basis_tube_lorentz_cov sys hHolo hBridge m (fun k ↦ (us k).1) Λ ζ hζ (fun k ↦ (us k).2)
  · intro n αs Λ F
    rw [boundaryDist_all_basis_eq sys hHolo hPoly hBridge n αs (schwartzLorentzN n Λ F)]
    refine Finset.sum_congr rfl fun us _ ↦ ?_
    congr 1
    exact basis_boundary_lorentz_cov sys hHolo hPoly hBridge n (fun k ↦ (us k).1)
      (fun k ↦ (us k).2) Λ F
  · intro g n αs F
    exact mcGNSPoincare_embed W_mix hpos_W hW_shift (mcLorentzAlg sys) hL_laws.2.2.2.2.1 g
      (DFinsupp.single ⟨n, αs⟩ F)

/-- Proper `SO(4)` `π`-rotation in the `(0, k + 1)`-plane (`rot0kPiSO4 k`, `k : Fin 3`). -/
def rot0kPiSO4 (k : Fin 3) : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨Matrix.diagonal (fun μ : Fin 4 ↦ if μ = 0 ∨ μ = k.succ then (-1 : ℝ) else 1), by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal]
    · rw [Matrix.det_diagonal]
      fin_cases k <;> simp [Fin.prod_univ_four]⟩

/-- Improper spatial reflection `spatialReflMat4D k = thetaMat4D * rot0kPiSO4 k ∈ O(3) \ SO(3)`
    flipping spatial coordinate `k.succ ∈ {1, 2, 3}` while fixing Euclidean/Minkowski time `x 0`. -/
def spatialReflMat4D (k : Fin 3) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  thetaMat4D * ⟨(rot0kPiSO4 k).1, (rot0kPiSO4 k).2.1⟩

/-- Exact algebraic properties of `spatialReflMat4D k` (`diag`, `det = -1`, involution, fixes
    `basisVec4 0`, and commutes with `thetaMat4D`). -/
theorem spatialReflMat4D_props (k : Fin 3) :
    (spatialReflMat4D k).1 = Matrix.diagonal (fun μ : Fin 4 ↦ if μ = k.succ then (-1 : ℝ) else 1) ∧
    (spatialReflMat4D k).1.det = -1 ∧
    spatialReflMat4D k * spatialReflMat4D k = 1 ∧
    Matrix.mulVec (spatialReflMat4D k).1 (basisVec4 0) = basisVec4 0 ∧
    (∀ v : Spacetime4, ∀ μ : Fin 4,
      Matrix.mulVec (spatialReflMat4D k).1 v μ = (if μ = k.succ then (-1 : ℝ) else 1) * v μ) := by
  have hdiag : (spatialReflMat4D k).1 =
      Matrix.diagonal (fun μ : Fin 4 ↦ if μ = k.succ then (-1 : ℝ) else 1) := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [spatialReflMat4D, thetaMat4D, rot0kPiSO4, Matrix.mul_apply, Matrix.diagonal]
  have hdet : (spatialReflMat4D k).1.det = -1 := by
    rw [hdiag, Matrix.det_diagonal]
    fin_cases k <;> simp
  have hsq : spatialReflMat4D k * spatialReflMat4D k = 1 := by
    apply Subtype.ext
    change (spatialReflMat4D k).1 * (spatialReflMat4D k).1 = 1
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hmul : ∀ v : Spacetime4, ∀ μ : Fin 4,
      Matrix.mulVec (spatialReflMat4D k).1 v μ = (if μ = k.succ then (-1 : ℝ) else 1) * v μ := by
    intro v μ
    rw [hdiag, Matrix.mulVec_diagonal]
  have hfix0 : Matrix.mulVec (spatialReflMat4D k).1 (basisVec4 0) = basisVec4 0 := by
    funext μ
    rw [hmul]
    fin_cases k <;> fin_cases μ <;> simp [basisVec4]
  exact ⟨hdiag, hdet, hsq, hfix0, hmul⟩

/-- Proper `SO(3)` spatial rotation `(x_1, x_2, x_3) ↦ (x_2, x_1, -x_3)`
    (`det = +1`, involution). -/
def swap12Neg3SO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1],
    mem_so3_of_mul_transpose_and_det
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by
        rw [Matrix.det_fin_three]
        norm_num)⟩

/-- Embedding of `swap12Neg3SO3` into `ProperOrthochronousLorentz4` (`SO⁺(1, 3)`). -/
def swap12Neg3Lorentz : ProperOrthochronousLorentz4 :=
  blockSO3Lorentz swap12Neg3SO3

/-- The fourfold sum against the columns `0, 1, 2, 3` of `swap12Neg3Lorentz.mat` keeps the one
    term `(a, b, c, d) = (0, 2, 1, 3)`, with the sign `-1`: the sixteen entries of the matrix are
    read by `rfl`, and each of the four sums is opened once. -/
private lemma swap12Neg3Lorentz_mat_sum_collapse (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (swap12Neg3Lorentz.mat a 0 : ℂ) * (swap12Neg3Lorentz.mat b 1 : ℂ) *
        (swap12Neg3Lorentz.mat c 2 : ℂ) * (swap12Neg3Lorentz.mat d 3 : ℂ) * W a b c d) =
      -W 0 2 1 3 := by
  have h00 : swap12Neg3Lorentz.mat 0 0 = 1 := rfl
  have h10 : swap12Neg3Lorentz.mat 1 0 = 0 := rfl
  have h20 : swap12Neg3Lorentz.mat 2 0 = 0 := rfl
  have h30 : swap12Neg3Lorentz.mat 3 0 = 0 := rfl
  have h01 : swap12Neg3Lorentz.mat 0 1 = 0 := rfl
  have h11 : swap12Neg3Lorentz.mat 1 1 = 0 := rfl
  have h21 : swap12Neg3Lorentz.mat 2 1 = 1 := rfl
  have h31 : swap12Neg3Lorentz.mat 3 1 = 0 := rfl
  have h02 : swap12Neg3Lorentz.mat 0 2 = 0 := rfl
  have h12 : swap12Neg3Lorentz.mat 1 2 = 1 := rfl
  have h22 : swap12Neg3Lorentz.mat 2 2 = 0 := rfl
  have h32 : swap12Neg3Lorentz.mat 3 2 = 0 := rfl
  have h03 : swap12Neg3Lorentz.mat 0 3 = 0 := rfl
  have h13 : swap12Neg3Lorentz.mat 1 3 = 0 := rfl
  have h23 : swap12Neg3Lorentz.mat 2 3 = 0 := rfl
  have h33 : swap12Neg3Lorentz.mat 3 3 = -1 := rfl
  simp only [Fin.sum_univ_four, h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32,
    h03, h13, h23, h33, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero, mul_neg, neg_mul]

/-- Exact `spatialReflMat4D k` parity sign on every primary curvature tag. -/
def spatialReflSign (k : Fin 3) : CurvatureChannelTag4D → ℝ
  | .scalar0pp => 1
  | .pseudoscalar0mp => -1
  | .stress2pp μ ν => (if μ = k.succ then -1 else 1) * (if ν = k.succ then -1 else 1)
  | .curvQuad i j l r =>
      (if i = k.succ then -1 else 1) * (if j = k.succ then -1 else 1) *
        (if l = k.succ then -1 else 1) * (if r = k.succ then -1 else 1)

/-- Action of spatial reflection `spatialReflMat4D k` on forward-tube difference tuples. -/
def spatialReflTubeAct (m : ℕ) (k : Fin 3) (ζ : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ((if μ = k.succ then (-1 : ℝ) else 1 : ℝ) : ℂ) * ζ j μ

private lemma spatialReflTubeAct_mem_forwardTube (m : ℕ) (k : Fin 3)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    spatialReflTubeAct m k ζ ∈ ForwardTubeSet m := by
  intro j
  have him : imVec4 (spatialReflTubeAct m k ζ j) =
      fun μ ↦ (if μ = k.succ then (-1 : ℝ) else 1) * imVec4 (ζ j) μ := by
    funext μ
    simp [imVec4, spatialReflTubeAct]
  have h1 := hζ j
  rw [him]
  refine ⟨?_, ?_⟩
  · have h0 : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simpa [h0] using h1.1
  · have h12 := h1.2
    unfold minkowskiSq4 at h12 ⊢
    have hsq : ∀ μ : Fin 4, ((if μ = k.succ then (-1 : ℝ) else 1) * imVec4 (ζ j) μ) ^ 2 =
        (imVec4 (ζ j) μ) ^ 2 := fun μ ↦ by
      split_ifs <;> ring
    simpa only [hsq] using h12

private def tagToBasis
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign) :
    CurvatureChannelTag4D → Σ s : sys.SectorIdx, Fin (sys.secDim s)
  | .scalar0pp => ⟨sys.secScalar, sys.idxScalar⟩
  | .pseudoscalar0mp => ⟨sys.secPseudo, sys.idxPseudo⟩
  | .stress2pp μ ν => ⟨sys.secStress, sys.equivStress (μ, ν)⟩
  | .curvQuad i j l r => ⟨sys.secCurv, sys.equivCurv (i, j, l, r)⟩

private lemma basisChan_tagToBasis
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign) (t : CurvatureChannelTag4D) :
    sys.basisChan (tagToBasis sys t) = embedTag4D t := by
  cases t with
  | scalar0pp => exact sys.hBasis_scalar
  | pseudoscalar0mp => exact sys.hBasis_pseudo
  | stress2pp μ ν => exact sys.hBasis_stress (μ, ν)
  | curvQuad i j l r => exact sys.hBasis_curv (i, j, l, r)

private lemma wickConjMat_rot0kPi_eq (k : Fin 3) (a b : Fin 4) :
    wickConjMat (embedSO4Real (rot0kPiSO4 k)) a b =
      if a = b then (((rot0kPiSO4 k).1 a a : ℝ) : ℂ) else 0 := by
  have h := wickConjMat_embedSO4Real_mul_wickFactor (rot0kPiSO4 k) a b
  have hne : indexWickFactor a ≠ 0 := by
    unfold indexWickFactor; fin_cases a <;> simp
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    exact mul_right_cancel₀ hne (h.trans (mul_comm _ _))
  · simp only [hab, ↓reduceIte]
    have h0 : (rot0kPiSO4 k).1 a b = 0 := by
      change Matrix.diagonal (fun μ : Fin 4 ↦ if μ = 0 ∨ μ = k.succ then (-1 : ℝ) else 1) a b = 0
      exact Matrix.diagonal_apply_ne _ hab
    rw [h0, Complex.ofReal_zero, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hne

private lemma rot0kPi_diag_eq_theta_mul_spatial (k : Fin 3) (μ : Fin 4) :
    (rot0kPiSO4 k).1 μ μ =
      (if μ = 0 then (-1 : ℝ) else 1) * (if μ = k.succ then (-1 : ℝ) else 1) := by
  fin_cases k <;> fin_cases μ <;> simp [rot0kPiSO4, Matrix.diagonal]

private lemma D_so4_rot0kPi_tag
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (k : Fin 3) (t : CurvatureChannelTag4D) (j : Fin (sys.secDim (tagToBasis sys t).1)) :
    sys.D_so4 (tagToBasis sys t).1 (rot0kPiSO4 k) j (tagToBasis sys t).2 =
      if j = (tagToBasis sys t).2 then θ_sign (embedTag4D t) * spatialReflSign k t else 0 := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_ne : ∀ α, w α ≠ 0 :=
    fun α ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) α).2
  cases t with
  | scalar0pp =>
    have hj : j = sys.idxScalar := sys.hSecScalar_dim j
    subst hj
    simp only [tagToBasis, ↓reduceIte, sys.hD_scalar, sys.hθ_tag, tagThetaSign4D, spatialReflSign,
      mul_one]
  | pseudoscalar0mp =>
    have hj : j = sys.idxPseudo := sys.hSecPseudo_dim j
    subst hj
    simp only [tagToBasis, ↓reduceIte, sys.hD_pseudo, sys.hθ_tag, tagThetaSign4D, spatialReflSign]
    norm_num
  | stress2pp μ ν =>
    let p := sys.equivStress.symm j
    have hj_eq : j = sys.equivStress p := (sys.equivStress.apply_symm_apply j).symm
    have hM := sys.hM_embedSO4 sys.secStress (rot0kPiSO4 k) j (sys.equivStress (μ, ν))
    rw [hj_eq, sys.hM_stress, sys.hBasis_stress, sys.hBasis_stress] at hM
    change mcWickConjMat2 (embedSO4Real (rot0kPiSO4 k)) p (μ, ν) *
        w (embedTag4D (.stress2pp p.1 p.2)) =
      w (embedTag4D (.stress2pp μ ν)) *
        (sys.D_so4 sys.secStress (rot0kPiSO4 k) (sys.equivStress p) (sys.equivStress (μ, ν)) : ℂ)
      at hM
    by_cases hp : p = (μ, ν)
    · have hj_self : j = sys.equivStress (μ, ν) := hj_eq.trans (congrArg sys.equivStress hp)
      simp only [tagToBasis, hj_self, ↓reduceIte]
      rw [hp] at hM
      have hm2 : mcWickConjMat2 (embedSO4Real (rot0kPiSO4 k)) (μ, ν) (μ, ν) =
          (((rot0kPiSO4 k).1 μ μ * (rot0kPiSO4 k).1 ν ν : ℝ) : ℂ) := by
        change wickConjMat (embedSO4Real (rot0kPiSO4 k)) μ μ *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) ν ν = _
        rw [wickConjMat_rot0kPi_eq, wickConjMat_rot0kPi_eq]
        simp
      rw [hm2] at hM
      have hDc : (sys.D_so4 sys.secStress (rot0kPiSO4 k) (sys.equivStress (μ, ν))
            (sys.equivStress (μ, ν)) : ℂ) =
          (((rot0kPiSO4 k).1 μ μ * (rot0kPiSO4 k).1 ν ν : ℝ) : ℂ) :=
        mul_left_cancel₀ (hw_ne _) (hM.symm.trans (mul_comm _ _))
      have hDr : sys.D_so4 sys.secStress (rot0kPiSO4 k) (sys.equivStress (μ, ν))
            (sys.equivStress (μ, ν)) = (rot0kPiSO4 k).1 μ μ * (rot0kPiSO4 k).1 ν ν :=
        Complex.ofReal_injective hDc
      rw [hDr, rot0kPi_diag_eq_theta_mul_spatial k μ, rot0kPi_diag_eq_theta_mul_spatial k ν,
        sys.hθ_tag, tagThetaSign4D, spatialReflSign]
      ring
    · have hj_ne : j ≠ sys.equivStress (μ, ν) := fun h ↦
        hp (sys.equivStress.injective (hj_eq.symm.trans h))
      simp only [tagToBasis]
      refine Eq.trans ?_ (ite_eq_right hj_ne).symm
      have hm0 : mcWickConjMat2 (embedSO4Real (rot0kPiSO4 k)) p (μ, ν) = 0 := by
        change wickConjMat (embedSO4Real (rot0kPiSO4 k)) p.1 μ *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) p.2 ν = 0
        rw [wickConjMat_rot0kPi_eq, wickConjMat_rot0kPi_eq]
        by_cases h1 : p.1 = μ
        · have h2 : p.2 ≠ ν := fun h2 ↦ hp (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      rw [hm0, zero_mul] at hM
      have hDc : (sys.D_so4 sys.secStress (rot0kPiSO4 k) (sys.equivStress p)
            (sys.equivStress (μ, ν)) : ℂ) = 0 :=
        (mul_eq_zero.mp hM.symm).resolve_left (hw_ne _)
      rw [hj_eq]
      exact Complex.ofReal_injective (hDc.trans Complex.ofReal_zero.symm)
  | curvQuad i j' l r =>
    let p := sys.equivCurv.symm j
    have hj_eq : j = sys.equivCurv p := (sys.equivCurv.apply_symm_apply j).symm
    have hM := sys.hM_embedSO4 sys.secCurv (rot0kPiSO4 k) j (sys.equivCurv (i, j', l, r))
    rw [hj_eq, sys.hM_curv, sys.hBasis_curv, sys.hBasis_curv] at hM
    change mcWickConjMat4 (embedSO4Real (rot0kPiSO4 k)) p (i, j', l, r) *
        w (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) =
      w (embedTag4D (.curvQuad i j' l r)) *
        (sys.D_so4 sys.secCurv (rot0kPiSO4 k) (sys.equivCurv p)
          (sys.equivCurv (i, j', l, r)) : ℂ) at hM
    by_cases hp : p = (i, j', l, r)
    · have hj_self : j = sys.equivCurv (i, j', l, r) := hj_eq.trans (congrArg sys.equivCurv hp)
      simp only [tagToBasis, hj_self, ↓reduceIte]
      rw [hp] at hM
      have hm4 : mcWickConjMat4 (embedSO4Real (rot0kPiSO4 k)) (i, j', l, r) (i, j', l, r) =
          (((rot0kPiSO4 k).1 i i * (rot0kPiSO4 k).1 j' j' *
            (rot0kPiSO4 k).1 l l * (rot0kPiSO4 k).1 r r : ℝ) : ℂ) := by
        change wickConjMat (embedSO4Real (rot0kPiSO4 k)) i i *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) j' j' *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) l l *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) r r = _
        rw [wickConjMat_rot0kPi_eq, wickConjMat_rot0kPi_eq, wickConjMat_rot0kPi_eq,
          wickConjMat_rot0kPi_eq]
        simp
      rw [hm4] at hM
      have hDc : (sys.D_so4 sys.secCurv (rot0kPiSO4 k) (sys.equivCurv (i, j', l, r))
            (sys.equivCurv (i, j', l, r)) : ℂ) =
          (((rot0kPiSO4 k).1 i i * (rot0kPiSO4 k).1 j' j' *
            (rot0kPiSO4 k).1 l l * (rot0kPiSO4 k).1 r r : ℝ) : ℂ) :=
        mul_left_cancel₀ (hw_ne _) (hM.symm.trans (mul_comm _ _))
      have hDr : sys.D_so4 sys.secCurv (rot0kPiSO4 k) (sys.equivCurv (i, j', l, r))
            (sys.equivCurv (i, j', l, r)) =
          (rot0kPiSO4 k).1 i i * (rot0kPiSO4 k).1 j' j' *
            (rot0kPiSO4 k).1 l l * (rot0kPiSO4 k).1 r r :=
        Complex.ofReal_injective hDc
      rw [hDr, rot0kPi_diag_eq_theta_mul_spatial k i, rot0kPi_diag_eq_theta_mul_spatial k j',
        rot0kPi_diag_eq_theta_mul_spatial k l, rot0kPi_diag_eq_theta_mul_spatial k r,
        sys.hθ_tag, tagThetaSign4D, spatialReflSign]
      ring
    · have hj_ne : j ≠ sys.equivCurv (i, j', l, r) := fun h ↦
        hp (sys.equivCurv.injective (hj_eq.symm.trans h))
      simp only [tagToBasis]
      refine Eq.trans ?_ (ite_eq_right hj_ne).symm
      have hm0 : mcWickConjMat4 (embedSO4Real (rot0kPiSO4 k)) p (i, j', l, r) = 0 := by
        change wickConjMat (embedSO4Real (rot0kPiSO4 k)) p.1 i *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) p.2.1 j' *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) p.2.2.1 l *
            wickConjMat (embedSO4Real (rot0kPiSO4 k)) p.2.2.2 r = 0
        rw [wickConjMat_rot0kPi_eq, wickConjMat_rot0kPi_eq, wickConjMat_rot0kPi_eq,
          wickConjMat_rot0kPi_eq]
        by_cases h1 : p.1 = i
        · by_cases h2 : p.2.1 = j'
          · by_cases h3 : p.2.2.1 = l
            · have h4 : p.2.2.2 ≠ r := fun h4 ↦ hp (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
              simp [h1, h2, h3, h4]
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [hm0, zero_mul] at hM
      have hDc : (sys.D_so4 sys.secCurv (rot0kPiSO4 k) (sys.equivCurv p)
            (sys.equivCurv (i, j', l, r)) : ℂ) = 0 :=
        (mul_eq_zero.mp hM.symm).resolve_left (hw_ne _)
      rw [hj_eq]
      exact Complex.ofReal_injective (hDc.trans Complex.ofReal_zero.symm)

private lemma schwinger_primaryTag_spatialRefl
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (k : Fin 3) (n : ℕ) (ts : Fin n → CurvatureChannelTag4D)
    (F : OffDiagSchwartzSubmodule n) :
    S_mix n (fun i ↦ embedTag4D (ts i)) (offDiagO4N n (spatialReflMat4D k) F) =
      ((∏ i : Fin n, spatialReflSign k (ts i) : ℝ) : ℂ) *
        S_mix n (fun i ↦ embedTag4D (ts i)) F := by
  let R := rot0kPiSO4 k
  let R_o4 : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨R.1, R.2.1⟩
  have hcomm : spatialReflMat4D k = R_o4 * thetaMat4D := by
    apply Subtype.ext
    change thetaMat4D.1 * R.1 = R.1 * thetaMat4D.1
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [R, rot0kPiSO4, thetaMat4D, Matrix.mul_apply, Matrix.diagonal]
  have hchan :
      (fun i : Fin n ↦ embedTag4D (ts i)) = fun i ↦ sys.basisChan (tagToBasis sys (ts i)) :=
    funext fun i ↦ (basisChan_tagToBasis sys (ts i)).symm
  rw [hcomm, offDiagO4N_mul, hTimeRefl, hchan,
    sys.hSchwinger_so4_basis n (fun i ↦ tagToBasis sys (ts i)) R F]
  let js₀ : ∀ i : Fin n, Fin (sys.secDim (tagToBasis sys (ts i)).1) :=
    fun i ↦ (tagToBasis sys (ts i)).2
  have hsum : (∑ js : (∀ i : Fin n, Fin (sys.secDim (tagToBasis sys (ts i)).1)),
        ((∏ i : Fin n, sys.D_so4 (tagToBasis sys (ts i)).1 R (js i) (js₀ i) : ℝ) : ℂ) *
          S_mix n (fun i ↦ sys.basisChan ⟨(tagToBasis sys (ts i)).1, js i⟩) F) =
      ((∏ i : Fin n, θ_sign (embedTag4D (ts i)) * spatialReflSign k (ts i) : ℝ) : ℂ) *
        S_mix n (fun i ↦ sys.basisChan (tagToBasis sys (ts i))) F := by
    rw [Finset.sum_eq_single js₀]
    · congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hd := D_so4_rot0kPi_tag sys k (ts i) (js₀ i)
      simpa [js₀, R] using hd
    · intro js _ hne
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, js i ≠ js₀ i := by
        by_contra hall
        exact hne (funext fun i ↦ Decidable.byContradiction fun h ↦ hall ⟨i, h⟩)
      have h0 : sys.D_so4 (tagToBasis sys (ts i₀)).1 R (js i₀) (js₀ i₀) = 0 := by
        have hd := D_so4_rot0kPi_tag sys k (ts i₀) (js i₀)
        simpa [js₀, R, hi₀] using hd
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, Complex.ofReal_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ js₀) hnot
  rw [hsum, ← hchan, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; congr 1
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hth1 : (∏ i : Fin n, θ_sign (embedTag4D (ts i)) * θ_sign (embedTag4D (ts i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ sys.hmc_os.1 (embedTag4D (ts i))
  rw [hth1, one_mul]

/-- **`MCTW2` Part 2 (`spatialRefl_o3_tube_and_boundary_cov`):**
    Lifts the three improper spatial reflections `spatialReflMat4D k = thetaMat4D * rot0kPiSO4 k`
    (`k ∈ {0, 1, 2}`, axes `1, 2, 3`, `det = -1`) from `S_mix` (`MCTensorSO4System` + `hTimeRefl`,
    zero new symmetry axioms!) to **all** `n`-point primary-tag forward-tube kernels
    `mcSystemTubeKernel sys hTimeRefl m` via `eq_zero_on_forwardTubeSet_of_wick_zero` and to
    their Minkowski boundary Wightman distributions `W_sys n` as `ε → 0⁺`. -/
theorem spatialRefl_o3_tube_and_boundary_cov
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (∀ (m : ℕ) (k : Fin 3) (ts : Fin (m + 1) → CurvatureChannelTag4D)
        (ζ : Fin m → Fin 4 → ℂ), ζ ∈ ForwardTubeSet m →
      mcSystemTubeKernel sys hTimeRefl m (fun i ↦ embedTag4D (ts i))
          (spatialReflTubeAct m k ζ) =
        ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ) *
          mcSystemTubeKernel sys hTimeRefl m (fun i ↦ embedTag4D (ts i)) ζ) ∧
    (∀ (n : ℕ) (k : Fin 3) (ts : Fin n → CurvatureChannelTag4D)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      W_sys n (fun i ↦ embedTag4D (ts i)) (schwartzO4N n (spatialReflMat4D k) F) =
        ((∏ i : Fin n, spatialReflSign k (ts i) : ℝ) : ℂ) *
          W_sys n (fun i ↦ embedTag4D (ts i)) F) := by
  intro W_sys
  have htube : ∀ (m : ℕ) (k : Fin 3) (ts : Fin (m + 1) → CurvatureChannelTag4D)
      (ζ : Fin m → Fin 4 → ℂ), ζ ∈ ForwardTubeSet m →
      mcSystemTubeKernel sys hTimeRefl m (fun i ↦ embedTag4D (ts i))
          (spatialReflTubeAct m k ζ) =
        ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ) *
          mcSystemTubeKernel sys hTimeRefl m (fun i ↦ embedTag4D (ts i)) ζ := by
    intro m k ts ζ hζ
    let αs : Fin (m + 1) → FullChannelIdx4D := fun i ↦ embedTag4D (ts i)
    let Q := spatialReflMat4D k
    have hQp := spatialReflMat4D_props k
    let diffFn : (Fin m → Fin 4 → ℂ) → ℂ := fun z ↦
      mcSystemTubeKernel sys hTimeRefl m αs (spatialReflTubeAct m k z) -
        ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ) *
          mcSystemTubeKernel sys hTimeRefl m αs z
    suffices h0 : diffFn ζ = 0 from sub_eq_zero.mp h0
    have hdiff_holo : DifferentiableOn ℂ diffFn (ForwardTubeSet m) := by
      have hact_diff : Differentiable ℂ (spatialReflTubeAct m k) :=
        differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ by
          have h1 : Differentiable ℂ (fun x : Fin m → Fin 4 → ℂ ↦ x j) := differentiable_apply j
          have h2 : Differentiable ℂ (fun v : Fin 4 → ℂ ↦ v μ) := differentiable_apply μ
          exact (differentiable_const _).mul (h2.comp h1)
      exact ((mcSystemTubeKernel_differentiableOn sys hTimeRefl m αs).comp
          hact_diff.differentiableOn fun z hz ↦ spatialReflTubeAct_mem_forwardTube m k hz).sub
        ((mcSystemTubeKernel_differentiableOn sys hTimeRefl m αs).const_mul _)
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (fun j₀ μ₀ ζ₀ hζ₀ ↦ by
        have hopen := isOpen_forwardTubeSet m
        have hat := hdiff_holo.differentiableAt (hopen.mem_nhds hζ₀)
        have hupd : DifferentiableAt ℂ
            (fun w : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ w)) (ζ₀ j₀ μ₀) := by
          refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun μ ↦ ?_
          by_cases hj : j = j₀
          · subst hj; simp only [Function.update_self]
            by_cases hμ : μ = μ₀
            · subst hμ; simp only [Function.update_self]; exact differentiableAt_id
            · simp only [Function.update_of_ne hμ]; exact differentiableAt_const _
          · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
        have heq : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by simp
        have hat' : DifferentiableAt ℂ diffFn
            (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀))) := by
          rwa [heq]
        exact hat'.comp (ζ₀ j₀ μ₀) hupd)
      (fun τ y hτ ↦ ?_) ζ hζ
    let x := cumSpacetime m τ y
    let xQ := o4EquivN (m + 1) Q x
    have hxQ_time : ∀ i : Fin (m + 1), xQ i 0 = x i 0 := fun i ↦ by
      change Matrix.mulVec Q.1 (x i) 0 = x i 0
      rw [hQp.2.2.2.2 (x i) 0]
      have h0 : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [h0]
    have hx_ord : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 := fun j ↦ by
      have hd := cumSpacetime_diff m τ y j 0
      simp only [↓reduceIte] at hd; dsimp [x]; linarith [hτ j, hd]
    have hxQ_ord : ∀ j : Fin m, 0 < xQ j.succ 0 - xQ j.castSucc 0 := fun j ↦ by
      rw [hxQ_time j.succ, hxQ_time j.castSucc]; exact hx_ord j
    have hwick_eq : spatialReflTubeAct m k (wickDiff m x) = wickDiff m xQ := by
      funext j μ
      change ((if μ = k.succ then (-1 : ℝ) else 1 : ℝ) : ℂ) * wickDiff m x j μ = wickDiff m xQ j μ
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hne : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp only [hne, ↓reduceIte, Complex.ofReal_one, one_mul, wickDiff, hxQ_time]
      · have h1 : xQ j.succ μ = (if μ = k.succ then (-1 : ℝ) else 1) * x j.succ μ :=
          hQp.2.2.2.2 (x j.succ) μ
        have h2 : xQ j.castSucc μ = (if μ = k.succ then (-1 : ℝ) else 1) * x j.castSucc μ :=
          hQp.2.2.2.2 (x j.castSucc) μ
        simp only [wickDiff, hμ0, ↓reduceIte, h1, h2]
        push_cast; ring
    rw [← wickDiff_cumSpacetime m τ y]
    dsimp only [diffFn]
    rw [hwick_eq]
    let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
    have hL := tendsto_wick_schwinger_prodBump_tubeFn
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_bridge sys hTimeRefl) m αs xQ hxQ_ord
    have hR := (tendsto_wick_schwinger_prodBump_tubeFn
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_bridge sys hTimeRefl) m αs x hx_ord).const_mul
      ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ)
    let d_min : ℝ := (insert (1 : ℝ)
      (Finset.univ.image (fun j : Fin m ↦ x j.succ 0 - x j.castSucc 0))).min'
      (Finset.insert_nonempty _ _)
    have hd_pos : 0 < d_min := by
      rw [Finset.lt_min'_iff]; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact one_pos
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv'; exact hx_ord j
    have hx_sep : ∀ i j : Fin (m + 1), i ≠ j → d_min ^ 2 ≤ euclidNormSq4 (x i - x j) :=
      sep_of_gapD x hd_pos.le fun j ↦ Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    obtain ⟨N, hN⟩ := exists_pow_half_le (by positivity : (0 : ℝ) < d_min / 4)
    have hev : (fun n : ℕ ↦
        mcSvExt ((∏ i : Fin (m + 1), w (αs i)) • S_mix (m + 1) αs)
          (trS xQ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))) =ᶠ[atTop]
        (fun n : ℕ ↦ ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ) *
          mcSvExt ((∏ i : Fin (m + 1), w (αs i)) • S_mix (m + 1) αs)
            (trS x (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have h4 : 4 * (1 / 2 : ℝ) ^ n ≤ d_min := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN; linarith
      let Fn := trS x (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))
      have hmF : Fn ∈ OffDiagSchwartzSubmodule (m + 1) :=
        (mem_shellS.mp (mem_shellS_of_near hd_pos (pow_half_pos n) h4 hx_sep
          (fun z hz l ↦ near_of_trS_prodBump_ne_zero (pow_half_pos n) hz l))).1
      have htr_o4 : trS xQ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)) =
          (offDiagO4N (m + 1) Q ⟨Fn, hmF⟩).1 := by
        ext z
        change (∏ i : Fin (m + 1), nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (z i - xQ i)) =
          ∏ i : Fin (m + 1), nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)
            (Matrix.mulVec Q.1 (z i) - x i)
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hnb : ∀ v : Spacetime4,
            nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (Matrix.mulVec Q.1 v) =
              nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) v := fun v ↦ by
          change (((bumpMass _ _)⁻¹ : ℝ) : ℂ) * radialRaw _ 0 (Matrix.mulVec Q.1 v) =
            (((bumpMass _ _)⁻¹ : ℝ) : ℂ) * radialRaw _ 0 v
          have hr := radialRaw_o4 Q ((1 / 2 : ℝ) ^ n) 0 v
          rw [map_zero] at hr
          exact congrArg _ hr.symm
        rw [← hnb (Matrix.mulVec Q.1 (z i) - x i), Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          show Q.1 * Q.1 = 1 from congrArg Subtype.val hQp.2.2.1, Matrix.one_mulVec]
        rfl
      have hmFQ : trS xQ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)) ∈
          OffDiagSchwartzSubmodule (m + 1) := by
        rw [htr_o4]; exact (offDiagO4N (m + 1) Q ⟨Fn, hmF⟩).2
      rw [mcSvExt_of_mem hmFQ, mcSvExt_of_mem hmF]
      have hsub : (⟨trS xQ (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)), hmFQ⟩ :
          OffDiagSchwartzSubmodule (m + 1)) = offDiagO4N (m + 1) Q ⟨Fn, hmF⟩ :=
        Subtype.ext htr_o4
      change (∏ i : Fin (m + 1), w (αs i)) * S_mix (m + 1) αs _ =
        ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ) *
          ((∏ i : Fin (m + 1), w (αs i)) * S_mix (m + 1) αs ⟨Fn, hmF⟩)
      rw [hsub, schwinger_primaryTag_spatialRefl sys hTimeRefl k (m + 1) ts ⟨Fn, hmF⟩]
      ring
    exact sub_eq_zero.mpr (tendsto_nhds_unique (hL.congr' hev) hR)
  refine ⟨htube, fun n k ts F ↦ ?_⟩
  rcases n with _ | m
  · have hF0 : schwartzO4N 0 (spatialReflMat4D k) F = F := by
      ext x; exact congrArg F (Subsingleton.elim _ x)
    rw [hF0, Fin.prod_univ_zero, Complex.ofReal_one, one_mul]
  · let Q := spatialReflMat4D k
    have hQp := spatialReflMat4D_props k
    have hL := (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)).2.1 m
      (fun i ↦ embedTag4D (ts i)) timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzO4N (m + 1) Q F)
    have hR := ((boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)).2.1 m
      (fun i ↦ embedTag4D (ts i)) timeAxisEta timeAxisEta_mem_forwardCone4D F).const_mul
      ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ)
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN (m + 1),
            (schwartzO4N (m + 1) Q F) x *
              mcSystemTubeKernel sys hTimeRefl m (fun i ↦ embedTag4D (ts i))
                (minkowskiTubeDiff m timeAxisEta ε x)) =
          ((∏ i : Fin (m + 1), spatialReflSign k (ts i) : ℝ) : ℂ) *
            ∫ x : SpacetimeN (m + 1),
              F x * mcSystemTubeKernel sys hTimeRefl m (fun i ↦ embedTag4D (ts i))
                (minkowskiTubeDiff m timeAxisEta ε x) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hmp := measurePreserving_o4EquivN (m + 1) Q
      rw [← hmp.integral_comp' (f := (o4EquivN (m + 1) Q).toHomeomorph.toMeasurableEquiv),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hQx : (o4EquivN (m + 1) Q).toHomeomorph.toMeasurableEquiv x = o4EquivN (m + 1) Q x := rfl
      rw [hQx]
      have hF_inv : (schwartzO4N (m + 1) Q F) (o4EquivN (m + 1) Q x) = F x := by
        change F (o4EquivN (m + 1) Q (o4EquivN (m + 1) Q x)) = F x
        congr 1; funext i
        change Matrix.mulVec Q.1 (Matrix.mulVec Q.1 (x i)) = x i
        rw [Matrix.mulVec_mulVec, show Q.1 * Q.1 = 1 from congrArg Subtype.val hQp.2.2.1,
          Matrix.one_mulVec]
      have hmt : minkowskiTubeDiff m timeAxisEta ε (o4EquivN (m + 1) Q x) =
          spatialReflTubeAct m k (minkowskiTubeDiff m timeAxisEta ε x) := by
        funext j μ
        change ((Matrix.mulVec Q.1 (x j.succ) μ - Matrix.mulVec Q.1 (x j.castSucc) μ : ℝ) : ℂ) +
            Complex.I * ((ε * timeAxisEta μ : ℝ) : ℂ) =
          ((if μ = k.succ then (-1 : ℝ) else 1 : ℝ) : ℂ) *
            (((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
              Complex.I * ((ε * timeAxisEta μ : ℝ) : ℂ))
        rw [hQp.2.2.2.2 (x j.succ) μ, hQp.2.2.2.2 (x j.castSucc) μ]
        fin_cases k <;> fin_cases μ <;> simp [timeAxisEta] <;> ring
      rw [hF_inv, hmt, htube m k ts _
        (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j)]
      ring
    exact tendsto_nhds_unique (hL.congr' hev) hR

end FullLorentzAndImproperO3Covariance


/-!
## Section 4 (`MCTW3`): Unconditional `O(3)` Magnetic-Weyl Orthogonality to All `18`
Lower-Spin Channels (`0^{++} ⊕ 0^{-+} ⊕ 2^{++}`), Lattice-ReflPair Weyl Discharge, and
Strict Gram-Matrix Diagonal-Dominance Linear Independence
-/

section MagneticWeylOrthogonalityAndGramDominance

private lemma swap12Neg3Lorentz_mat_mul_self :
    swap12Neg3Lorentz.mat * swap12Neg3Lorentz.mat = 1 := by
  have hsq : swap12Neg3SO3.1 * swap12Neg3SO3.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap12Neg3SO3, Matrix.mul_apply, Fin.sum_univ_three]
  change blockSO3Mat swap12Neg3SO3.1 * blockSO3Mat swap12Neg3SO3.1 = 1
  rw [← blockSO3Mat_mul, hsq, blockSO3Mat_one]

private lemma swap12Neg3Lorentz_inv_eq_self : swap12Neg3Lorentz⁻¹ = swap12Neg3Lorentz := by
  refine lorentz_ext_mat ?_
  calc swap12Neg3Lorentz⁻¹.mat
      = swap12Neg3Lorentz⁻¹.mat * 1 := (Matrix.mul_one _).symm
    _ = swap12Neg3Lorentz⁻¹.mat * (swap12Neg3Lorentz.mat * swap12Neg3Lorentz.mat) := by
        rw [swap12Neg3Lorentz_mat_mul_self]
    _ = (swap12Neg3Lorentz⁻¹.mat * swap12Neg3Lorentz.mat) * swap12Neg3Lorentz.mat := by
        rw [Matrix.mul_assoc]
    _ = 1 * swap12Neg3Lorentz.mat := by
        change (swap12Neg3Lorentz.invMat * swap12Neg3Lorentz.mat) * swap12Neg3Lorentz.mat = _
        rw [swap12Neg3Lorentz.hinv_mul]
    _ = swap12Neg3Lorentz.mat := Matrix.one_mul _

/-- Concrete positive-time `O(3)`-invariant radial bump `radialBump r hr (t₀ • basisVec4 0)`:
    non-zero at `t₀ • basisVec4 0`, supported in `euclidNormSq4 v ≤ (|t₀| + r) ^ 2` (and in
    `t₀ - r ≤ v 0` when `r < t₀`), and strictly invariant under `spatialReflMat4D 0, 1, 2` and
    `swap12Neg3Lorentz`. -/
theorem radialBump_o3_invariant {r : ℝ} (hr : 0 < r) (t₀ : ℝ) :
    let f := radialBump r hr (t₀ • basisVec4 0)
    f (t₀ • basisVec4 0) ≠ 0 ∧
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ (|t₀| + r) ^ 2) ∧
    (∀ v : Spacetime4, f v ≠ 0 → t₀ - r ≤ v 0) ∧
    (∀ (k : Fin 3) (v : Spacetime4), f (Matrix.mulVec (spatialReflMat4D k).1 v) = f v) ∧
    (∀ v : Spacetime4, f (Matrix.mulVec swap12Neg3Lorentz.mat v) = f v) := by
  intro f
  have hne0 : f (t₀ • basisVec4 0) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re] at hre
    have hpos : 0 < (radialRaw r (t₀ • basisVec4 0) (t₀ • basisVec4 0)).re :=
      radialRaw_re_center_pos hr (t₀ • basisVec4 0)
    exact hpos.ne' hre
  have hsupp : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ (|t₀| + r) ^ 2 := by
    intro v hv
    have hlt : euclidNormSq4 (v - t₀ • basisVec4 0) < r ^ 2 := lt_of_radialRaw_ne_zero hv
    have h0 : (v 0 - t₀) ^ 2 ≤ r ^ 2 := by
      have hle : (v 0 - t₀) ^ 2 ≤ euclidNormSq4 (v - t₀ • basisVec4 0) := by
        rw [euclidNormSq4_eq]
        have hsub0 : (v - t₀ • basisVec4 0) 0 = v 0 - t₀ := by simp [basisVec4]
        rw [hsub0]
        nlinarith [sq_nonneg ((v - t₀ • basisVec4 0) 1), sq_nonneg ((v - t₀ • basisVec4 0) 2),
          sq_nonneg ((v - t₀ • basisVec4 0) 3)]
      exact hle.trans hlt.le
    have habs0 : |v 0 - t₀| ≤ r := by
      have h := sq_le_sq.mp h0
      rwa [abs_of_pos hr] at h
    have hv0_le : |v 0| ≤ |t₀| + r := by
      calc |v 0| = |(v 0 - t₀) + t₀| := by congr 1; ring
        _ ≤ |v 0 - t₀| + |t₀| := abs_add_le _ _
        _ ≤ r + |t₀| := by linarith
        _ = |t₀| + r := by ring
    have hdiff_eq : euclidNormSq4 v - euclidNormSq4 (v - t₀ • basisVec4 0) =
        2 * t₀ * v 0 - t₀ ^ 2 := by
      rw [euclidNormSq4_eq, euclidNormSq4_eq]
      simp [basisVec4]; ring
    have hv0_sq : (v 0) ^ 2 ≤ (|t₀| + r) ^ 2 := by
      rw [← sq_abs (v 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hv0_le 2
    have hsp : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 =
        euclidNormSq4 (v - t₀ • basisVec4 0) - (v 0 - t₀) ^ 2 := by
      rw [euclidNormSq4_eq]; simp [basisVec4]; ring
    have hbound : euclidNormSq4 v ≤ (|t₀| + r) ^ 2 := by
      have h1 : 2 * t₀ * v 0 - t₀ ^ 2 ≤ 2 * |t₀| * (|t₀| + r) - t₀ ^ 2 := by
        have htv : t₀ * v 0 ≤ |t₀| * |v 0| := (le_abs_self _).trans_eq (abs_mul t₀ (v 0))
        have htv2 : |t₀| * |v 0| ≤ |t₀| * (|t₀| + r) :=
          mul_le_mul_of_nonneg_left hv0_le (abs_nonneg t₀)
        linarith
      have htsq : |t₀| ^ 2 = t₀ ^ 2 := sq_abs t₀
      nlinarith [hlt, hdiff_eq, h1, htsq]
    exact hbound
  have hpos_t : ∀ v : Spacetime4, f v ≠ 0 → t₀ - r ≤ v 0 := by
    intro v hv
    have hlt : euclidNormSq4 (v - t₀ • basisVec4 0) < r ^ 2 := lt_of_radialRaw_ne_zero hv
    have h0 : (v 0 - t₀) ^ 2 ≤ r ^ 2 := by
      have hle : (v 0 - t₀) ^ 2 ≤ euclidNormSq4 (v - t₀ • basisVec4 0) := by
        rw [euclidNormSq4_eq]
        have hsub0 : (v - t₀ • basisVec4 0) 0 = v 0 - t₀ := by simp [basisVec4]
        rw [hsub0]
        nlinarith [sq_nonneg ((v - t₀ • basisVec4 0) 1), sq_nonneg ((v - t₀ • basisVec4 0) 2),
          sq_nonneg ((v - t₀ • basisVec4 0) 3)]
      exact hle.trans hlt.le
    have habs0 : |v 0 - t₀| ≤ r := by
      have h := sq_le_sq.mp h0
      rwa [abs_of_pos hr] at h
    linarith [(abs_le.mp habs0).1]
  have hrefl : ∀ (k : Fin 3) (v : Spacetime4),
      f (Matrix.mulVec (spatialReflMat4D k).1 v) = f v := by
    intro k v
    change radialRaw r (t₀ • basisVec4 0) (Matrix.mulVec (spatialReflMat4D k).1 v) =
      radialRaw r (t₀ • basisVec4 0) v
    have hc : Matrix.mulVec (spatialReflMat4D k).1 (t₀ • basisVec4 0) = t₀ • basisVec4 0 := by
      rw [Matrix.mulVec_smul, (spatialReflMat4D_props k).2.2.2.1]
    have hr4 := radialRaw_o4 (spatialReflMat4D k) r (t₀ • basisVec4 0) v
    change radialRaw r (t₀ • basisVec4 0) v =
      radialRaw r (Matrix.mulVec (spatialReflMat4D k).1 (t₀ • basisVec4 0))
        (Matrix.mulVec (spatialReflMat4D k).1 v) at hr4
    rw [hc] at hr4
    exact hr4.symm
  have hswap : ∀ v : Spacetime4, f (Matrix.mulVec swap12Neg3Lorentz.mat v) = f v := by
    intro v
    change radialRaw r (t₀ • basisVec4 0)
        (Matrix.mulVec (blockSO3Orthogonal swap12Neg3SO3).1 v) =
      radialRaw r (t₀ • basisVec4 0) v
    have hc : Matrix.mulVec (blockSO3Orthogonal swap12Neg3SO3).1 (t₀ • basisVec4 0) =
        t₀ • basisVec4 0 := by
      have he : Matrix.mulVec (blockSO3Mat swap12Neg3SO3.1) (basisVec4 0) = basisVec4 0 := by
        funext μ
        have hsum : Matrix.mulVec (blockSO3Mat swap12Neg3SO3.1) (basisVec4 0) μ =
            blockSO3Mat swap12Neg3SO3.1 μ 0 := by
          simp [Matrix.mulVec, dotProduct, basisVec4]
        rw [hsum]
        refine Fin.cases ?_ (fun i ↦ ?_) μ
        · rw [blockSO3Mat_zero_zero]; simp [basisVec4]
        · rw [blockSO3Mat_succ_zero]; simp [basisVec4, Fin.succ_ne_zero]
      change Matrix.mulVec (blockSO3Mat swap12Neg3SO3.1) (t₀ • basisVec4 0) = t₀ • basisVec4 0
      rw [Matrix.mulVec_smul, he]
    have hr4 := radialRaw_o4 (blockSO3Orthogonal swap12Neg3SO3) r (t₀ • basisVec4 0) v
    change radialRaw r (t₀ • basisVec4 0) v =
      radialRaw r (Matrix.mulVec (blockSO3Orthogonal swap12Neg3SO3).1 (t₀ • basisVec4 0))
        (Matrix.mulVec (blockSO3Orthogonal swap12Neg3SO3).1 v) at hr4
    rw [hc] at hr4
    exact hr4.symm
  exact ⟨hne0, hsupp, hpos_t, hrefl, hswap⟩

/-- **`MCTW3` Part 1 (`weyl_orthog_all18_of_mcTensorSO4System`):**
    Combines `MCTW2` (`spatialReflMat4D 0, 1, 2`) with the proper rotation
    `swap12Neg3Lorentz ∈ SO(3) ⊂ SO⁺(1, 3)` (`pseudoscalar_stress_curvQuad_lorentz_of_wick_so4`)
    and `hCurv_asym_right` to prove unconditionally that on every `O(3)`-invariant compactly
    supported `f`, `ψ_w := ch (curvQuad 0 1 2 3) f - ch (curvQuad 0 2 3 1) f` is strictly
    orthogonal to **all 18** operators `{0^{++}, 0^{-+}, T_{μν}}`, immediately discharging
    `hExcited_curvQuad_weyl` whenever `ψ_w` is vacuum-orthogonal and non-zero. -/
theorem weyl_orthog_all18_of_mcTensorSO4System
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hCurv_asym_right :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      mcGNSChannelState W_sys hpos_sys (embedTag4D (.curvQuad 0 2 1 3)) =
        -mcGNSChannelState W_sys hpos_sys (embedTag4D (.curvQuad 0 2 3 1)))
    {R : ℝ} (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf_supp : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_refl : ∀ (k : Fin 3) (v : Spacetime4), f (Matrix.mulVec (spatialReflMat4D k).1 v) = f v)
    (hf_swap : ∀ v : Spacetime4, f (Matrix.mulVec swap12Neg3Lorentz.mat v) = f v) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    let ψ_w := ch (embedTag4D (.curvQuad 0 1 2 3)) f - ch (embedTag4D (.curvQuad 0 2 3 1)) f
    ⟪ψ_w, ch (embedTag4D .scalar0pp) f⟫_ℂ = 0 ∧
    ⟪ψ_w, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
    (∀ μ ν : Fin 4, ⟪ψ_w, ch (embedTag4D (.stress2pp μ ν)) f⟫_ℂ = 0) ∧
    (⟪Ω_f, ch (embedTag4D (.curvQuad 0 1 2 3)) f⟫_ℂ = 0 →
      ⟪Ω_f, ch (embedTag4D (.curvQuad 0 2 3 1)) f⟫_ℂ = 0 →
      ch (embedTag4D (.curvQuad 0 1 2 3)) f ≠ ch (embedTag4D (.curvQuad 0 2 3 1)) f →
      ∃ (i j k l : Fin 4) (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f'⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f' ≠
            c₀ • ch (embedTag4D .scalar0pp) f' +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f' +
              ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • ch (embedTag4D (.stress2pp μ ν)) f') := by
  intro W_sys hpos_sys ch Ω_f ψ_w
  let F_ff : SchwartzMap (SpacetimeN 2) ℂ :=
    schwartzProdOfCpt 2 R (starRevAppend (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)) hR
      (starRevAppend_bdd (r := 1) (s := 1) (fun _ ↦ hf_supp) (fun _ ↦ hf_supp))
  have hF_refl : ∀ k : Fin 3, schwartzO4N 2 (spatialReflMat4D k) F_ff = F_ff := fun k ↦ by
    ext x
    change F_ff (fun i ↦ Matrix.mulVec (spatialReflMat4D k).1 (x i)) = F_ff x
    simp only [F_ff, schwartzProdOfCpt_apply, Fin.prod_univ_two, starRevAppend]
    change star (f (Matrix.mulVec (spatialReflMat4D k).1 (x 0))) *
        f (Matrix.mulVec (spatialReflMat4D k).1 (x 1)) =
      star (f (x 0)) * f (x 1)
    rw [hf_refl k (x 0), hf_refl k (x 1)]
  have hF_swap : schwartzLorentzN 2 swap12Neg3Lorentz F_ff = F_ff := by
    ext x
    change F_ff (fun i ↦ Matrix.mulVec swap12Neg3Lorentz.mat (x i)) = F_ff x
    simp only [F_ff, schwartzProdOfCpt_apply, Fin.prod_univ_two, starRevAppend]
    change star (f (Matrix.mulVec swap12Neg3Lorentz.mat (x 0))) *
        f (Matrix.mulVec swap12Neg3Lorentz.mat (x 1)) =
      star (f (x 0)) * f (x 1)
    rw [hf_swap (x 0), hf_swap (x 1)]
  have hO3 := (spatialRefl_o3_tube_and_boundary_cov sys hTimeRefl).2
  have hkill_pair : ∀ (k : Fin 3) (t₁ t₂ : CurvatureChannelTag4D),
      spatialReflSign k t₁ * spatialReflSign k t₂ = -1 →
      ⟪ch (embedTag4D t₁) f, ch (embedTag4D t₂) f⟫_ℂ = 0 := by
    intro k t₁ t₂ hsign
    rw [mcGNSChannelState_inner W_sys hpos_sys (embedTag4D t₁) (embedTag4D t₂) R hR f f
      hf_supp hf_supp]
    have hts : ![embedTag4D t₁, embedTag4D t₂] = fun i : Fin 2 ↦ embedTag4D (![t₁, t₂] i) := by
      funext i; fin_cases i <;> rfl
    rw [hts]
    have hcov := hO3 2 k ![t₁, t₂] F_ff
    rw [hF_refl k, Fin.prod_univ_two] at hcov
    change W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff =
      ((spatialReflSign k t₁ * spatialReflSign k t₂ : ℝ) : ℂ) *
        W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff at hcov
    rw [hsign, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hcov
    have h2 : (2 : ℂ) * W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff = 0 := by
      calc (2 : ℂ) * W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff
          = W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff +
              W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff := two_mul _
        _ = (-W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff) +
              W_sys 2 (fun i ↦ embedTag4D (![t₁, t₂] i)) F_ff := by nth_rw 1 [hcov]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have horth_sc : ⟪ψ_w, ch (embedTag4D .scalar0pp) f⟫_ℂ = 0 := by
    dsimp [ψ_w]
    rw [inner_sub_left,
      hkill_pair 0 (.curvQuad 0 1 2 3) .scalar0pp (by simp [spatialReflSign]),
      hkill_pair 0 (.curvQuad 0 2 3 1) .scalar0pp (by simp [spatialReflSign]), sub_self]
  have horth_st : ∀ μ ν : Fin 4, ⟪ψ_w, ch (embedTag4D (.stress2pp μ ν)) f⟫_ℂ = 0 := by
    intro μ ν
    let k₀ : Fin 3 := if μ ≠ 1 ∧ ν ≠ 1 then 0 else if μ ≠ 2 ∧ ν ≠ 2 then 1 else 2
    have hs1 :
        spatialReflSign k₀ (.curvQuad 0 1 2 3) * spatialReflSign k₀ (.stress2pp μ ν) = -1 := by
      fin_cases μ <;> fin_cases ν <;> simp [k₀, spatialReflSign]
    have hs2 :
        spatialReflSign k₀ (.curvQuad 0 2 3 1) * spatialReflSign k₀ (.stress2pp μ ν) = -1 := by
      fin_cases μ <;> fin_cases ν <;> simp [k₀, spatialReflSign]
    dsimp [ψ_w]
    rw [inner_sub_left, hkill_pair k₀ (.curvQuad 0 1 2 3) (.stress2pp μ ν) hs1,
      hkill_pair k₀ (.curvQuad 0 2 3 1) (.stress2pp μ ν) hs2, sub_self]
  have horth_ps : ⟪ψ_w, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 := by
    obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl) (mcSystemTubeKernel_bridge sys hTimeRefl)
    have hcurv_lor := (pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
      (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      hPseudo hStress hCurv_so4).2.2 1 ![embedTag4D .pseudoscalar0mp]
      (fun r ↦ by fin_cases r; exact Or.inr rfl) 0 1 2 3 swap12Neg3Lorentz F_ff
    rw [hF_swap] at hcurv_lor
    have hsum_collapse :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (swap12Neg3Lorentz.mat a 0 : ℂ) * (swap12Neg3Lorentz.mat b 1 : ℂ) *
            (swap12Neg3Lorentz.mat c 2 : ℂ) * (swap12Neg3Lorentz.mat d 3 : ℂ) *
            W_sys 2 (Fin.cons (embedTag4D (.curvQuad a b c d)) ![embedTag4D .pseudoscalar0mp])
              F_ff) =
        -W_sys 2 (Fin.cons (embedTag4D (.curvQuad 0 2 1 3)) ![embedTag4D .pseudoscalar0mp])
          F_ff :=
      swap12Neg3Lorentz_mat_sum_collapse fun a b c d ↦
        W_sys 2 (Fin.cons (embedTag4D (.curvQuad a b c d)) ![embedTag4D .pseudoscalar0mp]) F_ff
    rw [hsum_collapse] at hcurv_lor
    have hcons1 : Fin.cons (embedTag4D (.curvQuad 0 1 2 3)) ![embedTag4D .pseudoscalar0mp] =
        ![embedTag4D (.curvQuad 0 1 2 3), embedTag4D .pseudoscalar0mp] := by
      funext i; fin_cases i <;> rfl
    have hcons2 : Fin.cons (embedTag4D (.curvQuad 0 2 1 3)) ![embedTag4D .pseudoscalar0mp] =
        ![embedTag4D (.curvQuad 0 2 1 3), embedTag4D .pseudoscalar0mp] := by
      funext i; fin_cases i <;> rfl
    rw [hcons1, hcons2] at hcurv_lor
    have heq_in : ⟪ch (embedTag4D (.curvQuad 0 1 2 3)) f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ =
        ⟪ch (embedTag4D (.curvQuad 0 2 3 1)) f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ := by
      rw [mcGNSChannelState_inner W_sys hpos_sys _ _ R hR f f hf_supp hf_supp, hcurv_lor,
        ← mcGNSChannelState_inner W_sys hpos_sys _ _ R hR f f hf_supp hf_supp]
      have hneg : ch (embedTag4D (.curvQuad 0 2 1 3)) f = -ch (embedTag4D (.curvQuad 0 2 3 1)) f :=
        congrArg (fun T : SchwartzMap Spacetime4 ℂ →L[ℂ] _ ↦ T f) hCurv_asym_right
      rw [hneg, inner_neg_left, neg_neg]
    dsimp [ψ_w]
    rw [inner_sub_left, heq_in, sub_self]
  refine ⟨horth_sc, horth_ps, horth_st, fun hvac1 hvac2 hne ↦
    excited_curvQuad_weyl_of_orthog_and_ne Ω_f ch hR f hf_supp hvac1 hvac2
      horth_sc horth_ps horth_st hne⟩

/-- The step of `weyl_excited_of_cover_reflPair_diff_pos` that leaves the lattice behind: if the two
    curvature channels `curvQuad 0 1 2 3` and `curvQuad 0 2 3 1` give one state on every bump
    `nbump ((1 / 2) ^ n)`, then their tube state kernels agree on the whole forward tube.  (The
    states of the translated bumps agree by the translation law of the GNS group; the semigroup
    carries that to the Wick points; a function holomorphic on the tube that vanishes there is
    zero.)  It is a statement of its own so that it is elaborated under its own limit. -/
private lemma tubeStateKernel0_curvQuad_eq_of_nbump_states_eq_mctw
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hstates :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      ∀ n : ℕ,
        ch (embedTag4D (.curvQuad 0 1 2 3)) (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)) =
          ch (embedTag4D (.curvQuad 0 2 3 1)) (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n))) :
    ∀ ζ ∈ ForwardTubeSet 1,
      mcSystemTubeStateKernel0 sys hTimeRefl (embedTag4D (.curvQuad 0 1 2 3)) ζ =
        mcSystemTubeStateKernel0 sys hTimeRefl (embedTag4D (.curvQuad 0 2 3 1)) ζ := by
  let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
  let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let ch := mcGNSChannelState W_sys hpos_sys
  let q₁ : FullChannelIdx4D := embedTag4D (.curvQuad 0 1 2 3)
  let q₂ : FullChannelIdx4D := embedTag4D (.curvQuad 0 2 3 1)
  have hnone : ∀ n : ℕ, ch q₁ (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)) =
      ch q₂ (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)) := hstates
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  let D := mcOSData sys.hmc_os
  let V₁ := mcSystemTubeStateKernel0 sys hTimeRefl q₁
  let V₂ := mcSystemTubeStateKernel0 sys hTimeRefl q₂
  have hKh1 := mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![q₁]
  have hKh2 := mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![q₂]
  have hKp1 := mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![q₁]
  have hKp2 := mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![q₂]
  have hW_shift := (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)).2.2
  have hL_laws := mcLorentzAlg_laws sys (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl)
  have hU_laws := mcGNSPoincare_laws W_sys hpos_sys hW_shift (mcLorentzAlg sys)
    hL_laws.1 hL_laws.2.1 hL_laws.2.2.1 hL_laws.2.2.2.1 hL_laws.2.2.2.2.1
  have hgn_eq : ∀ (a_sp : SpacetimeN 1) (n : ℕ),
      let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
      mcGenWightmanStateSucc 0 V₁ hKh1 hKp1 gn = mcGenWightmanStateSucc 0 V₂ hKh2 hKp2 gn := by
    intro a_sp n gn
    have hgn_cle : gn = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE
        (SchwartzMap.compSubConstCLM ℂ (a_sp 0) (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n))) := by
      ext x
      change (∏ k : Fin 1, nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (x k - a_sp k)) =
        nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (x 0 - a_sp 0)
      rw [Fin.prod_univ_one]
    have hch_tr :
        mcGNSState W_sys hpos_sys 1 ![q₁] gn = mcGNSState W_sys hpos_sys 1 ![q₂] gn := by
      rw [hgn_cle]
      change ch q₁ (SchwartzMap.compSubConstCLM ℂ (a_sp 0) _) =
        ch q₂ (SchwartzMap.compSubConstCLM ℂ (a_sp 0) _)
      rw [← hU_laws.2.2.2.2.2.1 q₁ (a_sp 0), ← hU_laws.2.2.2.2.2.1 q₂ (a_sp 0), hnone n]
    have hnorm0 : ⟪mcGenWightmanStateSucc 0 V₁ hKh1 hKp1 gn -
          mcGenWightmanStateSucc 0 V₂ hKh2 hKp2 gn,
        mcGenWightmanStateSucc 0 V₁ hKh1 hKp1 gn -
          mcGenWightmanStateSucc 0 V₂ hKh2 hKp2 gn⟫_ℂ = 0 := by
      have hi : ∀ a b : FullChannelIdx4D,
          ⟪mcGenWightmanStateSucc 0 (mcSystemTubeStateKernel0 sys hTimeRefl a)
              (mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl
                sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
                (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![a])
              (mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w
                hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
                hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![a]) gn,
            mcGenWightmanStateSucc 0 (mcSystemTubeStateKernel0 sys hTimeRefl b)
              (mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl
                sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
                (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![b])
              (mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w
                hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
                hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![b]) gn⟫_ℂ =
          ⟪mcGNSState W_sys hpos_sys 1 ![a] gn, mcGNSState W_sys hpos_sys 1 ![b] gn⟫_ℂ :=
        fun a b ↦
          (mcOSWightmanState_inner sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm
            hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
            hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 1 1 ![a] ![b] gn gn).trans
            (mcGNSState_inner_general W_sys hpos_sys 1 1 ![a] ![b] gn gn).symm
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hi q₁ q₁, hi q₁ q₂, hi q₂ q₁,
        hi q₂ q₂, hch_tr]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
  have hV_wick : ∀ (τ : ℝ) (_ : 0 < τ) (y : Fin 3 → ℝ),
      V₁ (stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y)) =
        V₂ (stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y)) := by
    intro τ hτ y
    let a_sp : SpacetimeN 1 := fun _ ↦ spaceVec y
    let η := timeAxisEta
    have hη := timeAxisEta_mem_forwardCone4D
    let R_bd : ℝ := (τ + 1) * ‖η‖ + 1
    have hR_pos : 0 < R_bd := by dsimp [R_bd]; positivity
    have hsg_eval : ∀ (a : FullChannelIdx4D) (n : ℕ),
        let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
        let Va := mcSystemTubeStateKernel0 sys hTimeRefl a
        let hKha := mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl
          sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
          (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![a]
        let hKpa := mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w
          hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
          hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![a]
        osSemigroupC D τ (mcGenWightmanStateSucc 0 Va hKha hKpa gn) =
          ∫ x : SpacetimeN 1, gn x • Va (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) := by
      intro a n gn Va hKha hKpa
      obtain ⟨C, M, p, hC, hB⟩ := hKpa R_bd hR_pos
      have hLHS : Tendsto (fun ε : ℝ ↦ osSemigroupC D τ (mcGenStateTubePairing 0 Va η ε gn))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (osSemigroupC D τ (mcGenWightmanStateSucc 0 Va hKha hKpa gn))) :=
        ((osSemigroupC D τ).continuous.tendsto _).comp
          (tendsto_mcGenStateTubePairing 0 Va hKha hKpa gn)
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          osSemigroupC D τ (mcGenStateTubePairing 0 Va η ε gn) =
            mcGenStateTubePairing 0 Va η (τ + ε) gn := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin]
          with ε hε
        have hε1 : ε < 1 := hε.1
        have hεR : ε * ‖η‖ ≤ R_bd := by dsimp [R_bd]; nlinarith [hε1, hτ, norm_nonneg η]
        have hint : Integrable (fun x : SpacetimeN 1 ↦ gn x • Va (stateTubeDiff 0 η ε x))
            volume :=
          (integrable_and_norm_mcGenStateTubePairing_le 0 hKha hR_pos hC hB hη hε.2 hεR gn).1
        unfold mcGenStateTubePairing
        rw [← (osSemigroupC D τ).integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [map_smul]
        have hsg := osSemigroupC_mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl
          sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
          (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![a] hτ
          (stateTubeDiff_mem_forwardTube hη hε.2 x)
        have hsg' : osSemigroupC D τ (Va (stateTubeDiff 0 η ε x)) =
            Va (shiftImagTime0 0 τ (stateTubeDiff 0 η ε x)) := hsg
        rw [hsg']
        congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
        fin_cases μ
        · simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta]; ring
        all_goals simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta]
      have hInt_poly : Integrable (fun x : SpacetimeN 1 ↦ ‖gn x‖ * (1 + ‖x‖) ^ M) volume := by
        let K_d : ℕ := 5 + M
        let S_g : ℝ := (2 : ℝ) ^ K_d * (Finset.Iic ((K_d, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) gn
        have hdom : Integrable (fun x : SpacetimeN 1 ↦ S_g * (1 + ‖x‖) ^ (-(5 : ℝ))) volume :=
          (integrable_one_add_norm_spacetimeN_mctw 1).const_mul S_g
        refine hdom.mono' (gn.continuous.norm.mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have h1x : 0 < 1 + ‖x‖ := by positivity
        have hle : (1 + ‖x‖) ^ K_d * ‖gn x‖ ≤ S_g := by
          have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (K_d, 0))
            (k := K_d) (n := 0) le_rfl le_rfl gn x
          rw [norm_iteratedFDeriv_zero] at h; exact h
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖gn x‖ * (1 + ‖x‖) ^ M
            = ((1 + ‖x‖) ^ K_d * ‖gn x‖) * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
              rw [Real.rpow_neg h1x.le, Real.rpow_ofNat]
              dsimp [K_d]; rw [pow_add]; field_simp [h1x.ne']
          _ ≤ S_g * (1 + ‖x‖) ^ (-(5 : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h1x.le _)
      have hcont_τ : ContinuousAt (fun t : ℝ ↦ mcGenStateTubePairing 0 Va η t gn) τ := by
        refine continuousAt_of_dominated (F := fun t x ↦ gn x • Va (stateTubeDiff 0 η t x))
          (bound := fun x ↦ (C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) *
            (‖gn x‖ * (1 + ‖x‖) ^ M)) ?_ ?_ (hInt_poly.const_mul _) ?_
        · filter_upwards [Ioo_mem_nhds (half_lt_self hτ) (lt_add_one τ)] with t ht
          have htR : t * ‖η‖ ≤ R_bd := by dsimp [R_bd]; nlinarith [ht.2, norm_nonneg η]
          exact (integrable_and_norm_mcGenStateTubePairing_le 0 hKha hR_pos hC hB hη
            (lt_trans (half_pos hτ) ht.1) htR gn).1.aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhds (half_lt_self hτ) (lt_add_one τ)] with t ht
          refine Eventually.of_forall fun x ↦ ?_
          have ht_pos : 0 < t := lt_trans (half_pos hτ) ht.1
          have htR : t * ‖η‖ ≤ R_bd := by dsimp [R_bd]; nlinarith [ht.2, norm_nonneg η]
          have hmem := stateTubeDiff_mem_forwardTube hη ht_pos x
          have him_le : ∀ j : Fin 1, ‖imVec4 (stateTubeDiff 0 η t x j)‖ ≤ R_bd := fun j ↦ by
            rw [imVec4_stateTubeDiff, norm_smul, Real.norm_of_nonneg ht_pos.le]; exact htR
          have h0 := hB _ hmem him_le
          rw [Fin.prod_univ_one, Fin.prod_univ_one, imVec4_stateTubeDiff] at h0
          have hcg_smul : coneGap4D (t • η) = t * coneGap4D η := coneGap4D_smul_mctw ht_pos.le η
          have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
          have hgap_le : (coneGap4D (t • η)) ^ (-(p : ℤ)) ≤
              ((τ / 2) * coneGap4D η) ^ (-(p : ℤ)) := by
            rw [hcg_smul, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos (mul_pos (half_pos hτ) hgap_pos) p)
              (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right ht.1.le hgap_pos.le) p)
          have h1_le : 1 + ‖stateTubeDiff 0 η t x 0‖ ≤ (2 + R_bd) * (1 + ‖x‖) := by
            have hn_le : ‖stateTubeDiff 0 η t x 0‖ ≤ ‖x‖ + R_bd := by
              rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro μ
              dsimp [stateTubeDiff]
              have hxμ : |x 0 μ| ≤ ‖x‖ := (norm_le_pi_norm (x 0) μ).trans (norm_le_pi_norm x 0)
              have hημ : |t * η μ| ≤ R_bd := by
                rw [abs_mul, abs_of_pos ht_pos]
                exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm η μ) ht_pos.le).trans htR
              calc ‖((x 0 μ : ℝ) : ℂ) + Complex.I * ((t * η μ : ℝ) : ℂ)‖
                  ≤ |x 0 μ| + |t * η μ| := (norm_add_le _ _).trans_eq (by
                    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                      Real.norm_eq_abs, Real.norm_eq_abs])
                _ ≤ ‖x‖ + R_bd := add_le_add hxμ hημ
            nlinarith [norm_nonneg x]
          rw [norm_smul]
          have hV_le : ‖Va (stateTubeDiff 0 η t x)‖ ≤
              (C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) * (1 + ‖x‖) ^ M := by
            calc ‖Va (stateTubeDiff 0 η t x)‖
                ≤ C * ((2 + R_bd) * (1 + ‖x‖)) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ)) :=
                  h0.trans (mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1_le M) hC)
                    hgap_le (by rw [hcg_smul]; positivity) (by positivity))
              _ = _ := by rw [mul_pow]; ring
          calc ‖gn x‖ * ‖Va (stateTubeDiff 0 η t x)‖
              ≤ ‖gn x‖ * ((C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) *
                  (1 + ‖x‖) ^ M) := mul_le_mul_of_nonneg_left hV_le (norm_nonneg _)
            _ = _ := by ring
        · refine Eventually.of_forall fun x ↦ ?_
          have hmap : ContinuousAt (fun t : ℝ ↦ stateTubeDiff 0 η t x) τ :=
            continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun μ ↦ by
              refine Fin.cases ?_ (fun i ↦ i.elim0) j
              simp only [stateTubeDiff, Fin.cases_zero]
              fun_prop
          have hVa_at : ContinuousAt Va (stateTubeDiff 0 η τ x) :=
            hKha.continuousOn.continuousAt
              ((isOpen_forwardTubeSet 1).mem_nhds (stateTubeDiff_mem_forwardTube hη hτ x))
          have hc : ContinuousAt (fun _ : ℝ ↦ gn x) τ := continuousAt_const
          exact hc.smul
            (ContinuousAt.comp (f := fun t : ℝ ↦ stateTubeDiff 0 η t x) hVa_at hmap)
      have hRHS : Tendsto (fun ε : ℝ ↦ mcGenStateTubePairing 0 Va η (τ + ε) gn)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (mcGenStateTubePairing 0 Va η τ gn)) := by
        have hadd : Tendsto (fun ε : ℝ ↦ τ + ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 τ) := by
          have h0 : Tendsto (fun ε : ℝ ↦ τ + ε) (𝓝 0) (𝓝 (τ + 0)) :=
            (continuous_const.add continuous_id).tendsto 0
          rw [add_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        exact hcont_τ.tendsto.comp hadd
      have hpt_τ : ∀ x : SpacetimeN 1, stateTubeDiff 0 η τ x =
          shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) := fun x ↦ by
        funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
        fin_cases μ <;> simp [stateTubeDiff, shiftImagTime0, η, timeAxisEta]
      have heq_t := tendsto_nhds_unique (hLHS.congr' hev) hRHS
      refine heq_t.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
      dsimp only; rw [hpt_τ x]
    have hpt_τ_all : ∀ x : SpacetimeN 1, stateTubeDiff 0 η τ x =
        shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) := fun x ↦ by
      funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [stateTubeDiff, shiftImagTime0, η, timeAxisEta]
    have hdiff_int0 : ∀ n : ℕ,
        let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
        (∫ x : SpacetimeN 1, gn x •
          (V₁ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) -
            V₂ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))))) = 0 := by
      intro n gn
      have h1 := hsg_eval q₁ n
      have h2 := hsg_eval q₂ n
      have heq_i : (∫ x : SpacetimeN 1,
            gn x • V₁ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) =
          ∫ x : SpacetimeN 1, gn x • V₂ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) :=
        h1.symm.trans ((congrArg (fun v ↦ osSemigroupC D τ v) (hgn_eq a_sp n)).trans h2)
      have hI1 : Integrable (fun x : SpacetimeN 1 ↦
          gn x • V₁ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) volume := by
        obtain ⟨C, M, p, hC, hB⟩ := hKp1 R_bd hR_pos
        have hI := (integrable_and_norm_mcGenStateTubePairing_le 0 hKh1 hR_pos hC hB hη hτ
          (by dsimp [R_bd]; nlinarith [norm_nonneg η]) gn).1
        exact hI.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [hpt_τ_all x]; rfl)
      have hI2 : Integrable (fun x : SpacetimeN 1 ↦
          gn x • V₂ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) volume := by
        obtain ⟨C, M, p, hC, hB⟩ := hKp2 R_bd hR_pos
        have hI := (integrable_and_norm_mcGenStateTubePairing_le 0 hKh2 hR_pos hC hB hη hτ
          (by dsimp [R_bd]; nlinarith [norm_nonneg η]) gn).1
        exact hI.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [hpt_τ_all x]; rfl)
      simp_rw [smul_sub]
      rw [integral_sub hI1 hI2, heq_i, sub_self]
    let g_diff : SpacetimeN 1 → OSHilbertC D := fun x ↦
      V₁ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) -
        V₂ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))
    have hg_cont : Continuous g_diff := by
      have hmap : Continuous (fun x : SpacetimeN 1 ↦
          shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) :=
        continuous_pi fun j ↦ continuous_pi fun μ ↦ by
          refine Fin.cases ?_ (fun i ↦ i.elim0) j
          by_cases hμ : μ = 0 <;> simp only [shiftImagTime0, Fin.cases_zero, hμ, ↓reduceIte] <;>
            fun_prop
      have hmem_map : ∀ x : SpacetimeN 1,
          shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) ∈ ForwardTubeSet 1 := fun x j ↦ by
        refine Fin.cases ?_ (fun i ↦ i.elim0) j
        have him : imVec4 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) 0) =
            τ • basisVec4 0 := by
          funext μ; fin_cases μ <;> simp [imVec4, shiftImagTime0, basisVec4]
        change imVec4 _ ∈ ForwardCone4D; rw [him]
        refine ⟨by simpa [basisVec4] using hτ, ?_⟩
        have hsq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
        unfold minkowskiSq4; simp [basisVec4]; linarith
      exact (hKh1.continuousOn.comp_continuous hmap hmem_map).sub
        (hKh2.continuousOn.comp_continuous hmap hmem_map)
    have hga0 : g_diff a_sp = 0 := by
      by_contra hne_a
      have hε : 0 < ‖g_diff a_sp‖ := norm_pos_iff.mpr hne_a
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
        (‖g_diff a_sp‖ / 2) (half_pos hε)
      obtain ⟨n, hn⟩ := exists_pow_half_le (half_pos hδ_pos)
      let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
      have hint_gn : ∫ x : SpacetimeN 1, gn x = 1 := by
        change ∫ x : SpacetimeN 1, prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 (x - a_sp) = 1
        rw [integral_sub_right_eq_self]
        exact integral_prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1
      have hint_ngn : ∫ x : SpacetimeN 1, ‖gn x‖ = 1 := by
        change ∫ x : SpacetimeN 1, ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 (x - a_sp)‖ = 1
        rw [integral_sub_right_eq_self
          (fun z : SpacetimeN 1 ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 z‖) a_sp]
        exact integral_norm_prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1
      have hint_g : Integrable (fun x : SpacetimeN 1 ↦ gn x • g_diff x) volume := by
        have hc : Continuous (fun x : SpacetimeN 1 ↦ gn x • g_diff x) :=
          gn.continuous.smul hg_cont
        have hcs : HasCompactSupport (fun x : SpacetimeN 1 ↦ gn x • g_diff x) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall a_sp ((1 / 2 : ℝ) ^ n)) fun x hx ↦ ?_
          rw [Metric.mem_closedBall, dist_eq_norm]
          by_contra hgt
          have h0 : gn x = 0 := prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hgt)
          exact hx (by simp [h0])
        exact hc.integrable_of_hasCompactSupport hcs
      have hsub_eq : -g_diff a_sp = ∫ x : SpacetimeN 1, gn x • (g_diff x - g_diff a_sp) := by
        have h1 : (∫ x : SpacetimeN 1, gn x • g_diff a_sp) = g_diff a_sp := by
          rw [integral_smul_const, hint_gn, one_smul]
        simp_rw [smul_sub]
        rw [integral_sub hint_g (gn.integrable.smul_const (g_diff a_sp)), hdiff_int0 n, h1,
          zero_sub]
      have hle_half : ‖g_diff a_sp‖ ≤ ‖g_diff a_sp‖ / 2 := by
        have hnorm_eq : ‖g_diff a_sp‖ =
            ‖∫ x : SpacetimeN 1, gn x • (g_diff x - g_diff a_sp)‖ := by
          rw [← hsub_eq, norm_neg]
        refine hnorm_eq.le.trans ((norm_integral_le_integral_norm _).trans ?_)
        have hpt_le : ∀ x : SpacetimeN 1,
            ‖gn x • (g_diff x - g_diff a_sp)‖ ≤ (‖g_diff a_sp‖ / 2) * ‖gn x‖ := by
          intro x
          rw [norm_smul]
          by_cases hgn0 : gn x = 0
          · simp [hgn0]
          · have hdist : dist x a_sp < δ := by
              rw [dist_eq_norm]
              have hle_rn : ‖x - a_sp‖ ≤ (1 / 2 : ℝ) ^ n := by
                by_contra hgt
                exact hgn0 (prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hgt))
              linarith
            have hd := (hδ hdist).le
            rw [dist_eq_norm] at hd
            calc ‖gn x‖ * ‖g_diff x - g_diff a_sp‖
                ≤ ‖gn x‖ * (‖g_diff a_sp‖ / 2) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
              _ = (‖g_diff a_sp‖ / 2) * ‖gn x‖ := mul_comm _ _
        have hmono := integral_mono
          (hint_g.sub (gn.integrable.smul_const (g_diff a_sp)) |>.congr
            (Eventually.of_forall fun x ↦ (smul_sub _ _ _).symm) |>.norm)
          (gn.integrable.norm.const_mul (‖g_diff a_sp‖ / 2)) hpt_le
        rw [integral_const_mul, hint_ngn, mul_one] at hmono
        exact hmono
      linarith
    have hpt_st : shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ)) =
        stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y) := by
      funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [shiftImagTime0, stateWickDiff, a_sp, timeVec, spaceVec]
    have hga0' : V₁ (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))) -
        V₂ (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))) = 0 := hga0
    rw [hpt_st] at hga0'
    exact sub_eq_zero.mp hga0'
  have hV_all : ∀ ζ ∈ ForwardTubeSet 1, V₁ ζ = V₂ ζ := by
    intro ζ hζ
    suffices hinner : ∀ χ : OSHilbertC D, ⟪χ, V₁ ζ - V₂ ζ⟫_ℂ = 0 from
      sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (V₁ ζ - V₂ ζ)))
    intro χ
    let H_χ : (Fin 1 → Fin 4 → ℂ) → ℂ := fun z ↦ innerSL ℂ χ (V₁ z - V₂ z)
    have hH_holo : DifferentiableOn ℂ H_χ (ForwardTubeSet 1) :=
      (innerSL ℂ χ).differentiable.comp_differentiableOn (hKh1.sub hKh2)
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (fun j₀ μ₀ ζ₀ hζ₀ ↦ by
        have hat := hH_holo.differentiableAt ((isOpen_forwardTubeSet 1).mem_nhds hζ₀)
        have hupd : DifferentiableAt ℂ
            (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) (ζ₀ j₀ μ₀) := by
          refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun μ ↦ ?_
          by_cases hj : j = j₀
          · subst hj; simp only [Function.update_self]
            by_cases hμ : μ = μ₀
            · subst hμ; simp only [Function.update_self]; exact differentiableAt_id
            · simp only [Function.update_of_ne hμ]; exact differentiableAt_const _
          · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
        have heq : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by simp
        have hat' : DifferentiableAt ℂ H_χ
            (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀))) := by
          rwa [heq]
        exact hat'.comp (ζ₀ j₀ μ₀) hupd)
      (fun τ y hτ ↦ by
        have hpt : (fun j : Fin 1 ↦ wickVec4 (τ j) (y j)) =
            stateWickDiff 0 (fun _ ↦ timeVec (τ 0) + spaceVec (fun k : Fin 3 ↦ y 0 k.succ)) := by
          funext j μ; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          fin_cases μ <;> simp [wickVec4, stateWickDiff, timeVec, spaceVec] <;> rfl
        dsimp [H_χ]
        rw [hpt, hV_wick (τ 0) (hτ 0) (fun k : Fin 3 ↦ y 0 k.succ), sub_self, inner_zero_right])
      ζ hζ
  exact hV_all

/-- Lattice-cover reflection-pair discharge of `hExcited_curvQuad_weyl`
    (`weyl_excited_of_cover_reflPair_diff_pos`): from `hmean0` on `curvQuad 0 1 2 3` and
    `curvQuad 0 2 3 1`, `hCurv_asym_right`, and a single cover reflection-pair two-point lower
    bound `hrefl_weyl` on `φ_sc (curvQuad 0 1 2 3) - φ_sc (curvQuad 0 2 3 1)`, finds an
    `O(4)`-invariant radial bump `nbump ((1/2)^n)` on which `ch (0123) f ≠ ch (0231) f` and
    discharges `hExcited_curvQuad_weyl` via `weyl_orthog_all18_of_mcTensorSO4System`. -/
theorem weyl_excited_of_cover_reflPair_diff_pos
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_shift : ∀ (β : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G),
      φ_G β k (x + v) (shiftConfig v U) = φ_G β k x U)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    (hφ_sc_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k))),
      Continuous (φ_sc β k x))
    (hs_sc_cont : Continuous s_sc)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F_s.1) atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F_s.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F_s.1) atTop (𝓝 0))
    (hmean0_1 : Tendsto (fun k : ℕ ↦
      ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G (embedTag4D (.curvQuad 0 1 2 3)) k 0))
      atTop (𝓝 0))
    (hmean0_2 : Tendsto (fun k : ℕ ↦
      ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G (embedTag4D (.curvQuad 0 2 3 1)) k 0))
      atTop (𝓝 0))
    (hCurv_asym_right :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      mcGNSChannelState W_sys hpos_sys (embedTag4D (.curvQuad 0 2 1 3)) =
        -mcGNSChannelState W_sys hpos_sys (embedTag4D (.curvQuad 0 2 3 1)))
    {R_w t_w v_w : ℝ} (hR_w : 0 < R_w) (ht_w : 0 < t_w) (hv_w : 0 < v_w)
    (f_w : SchwartzMap Spacetime4 ℂ)
    (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
    (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0)
    (hrefl_weyl : ∀ᶠ k : ℕ in atTop,
      let φ_diff : Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ :=
        fun x U ↦ φ_sc (embedTag4D (.curvQuad 0 1 2 3)) k x U -
          φ_sc (embedTag4D (.curvQuad 0 2 3 1)) k x U
      v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
        (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
          ![φ_diff, φ_diff]
          (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    ∃ (i j k l : Fin 4) (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
      ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f'⟫_ℂ = 0 ∧
      ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
        ch (embedTag4D (.curvQuad i j k l)) f' ≠
          c₀ • ch (embedTag4D .scalar0pp) f' +
            c₁ • ch (embedTag4D .pseudoscalar0mp) f' +
            ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • ch (embedTag4D (.stress2pp μ ν)) f' := by
  intro W_sys hpos_sys ch Ω_f
  let q₁ : FullChannelIdx4D := embedTag4D (.curvQuad 0 1 2 3)
  let q₂ : FullChannelIdx4D := embedTag4D (.curvQuad 0 2 3 1)
  let F₂ := reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos
  have hvac_mclu := (mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice s_G s_sc N_lat a_lat
    β_G β_sc φ_G hφ_shift φ_sc (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
    S_mix hLat_mix hmixed_schwinger_diff
    (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl)
    hpos_sys θ_sign sys.hmc_os.1).1
  have hvac1 : ∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω_f, ch q₁ f⟫_ℂ = 0 := (hvac_mclu q₁ hmean0_1).2.2
  have hvac2 : ∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω_f, ch q₂ f⟫_ℂ = 0 := (hvac_mclu q₂ hmean0_2).2.2
  have hdiff_exp : ∀ k : ℕ,
      let φ_diff : Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ :=
        fun x U ↦ φ_sc q₁ k x U - φ_sc q₂ k x U
      latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2 ![φ_diff, φ_diff] F₂.1 =
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            (fun i ↦ φ_sc (![q₁, q₁] i) k) F₂.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            (fun i ↦ φ_sc (![q₁, q₂] i) k) F₂.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            (fun i ↦ φ_sc (![q₂, q₁] i) k) F₂.1 +
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            (fun i ↦ φ_sc (![q₂, q₂] i) k) F₂.1 := by
    intro k φ_diff
    simp_rw [latticeMixedSchwinger_apply_siteCorr]
    have hint_sc : ∀ a b : FullChannelIdx4D,
        Integrable (fun x : SpacetimeN 2 ↦
          F₂.1 x * ((latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            (fun i ↦ φ_sc (![a, b] i) k) x : ℝ) : ℂ)) volume := fun a b ↦ by
      have hm := (memLp_latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
        (fun i ↦ φ_sc (![a, b] i) k)).aestronglyMeasurable
      exact (F₂.1.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound s_sc (β_sc k) (cube4 (N_lat k)) 2
          (fun i ↦ φ_sc (![a, b] i) k)) hm
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hpt : ∀ x : SpacetimeN 2,
        latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2 ![φ_diff, φ_diff] x =
          latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
              (fun i ↦ φ_sc (![q₁, q₁] i) k) x -
            latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
              (fun i ↦ φ_sc (![q₁, q₂] i) k) x -
            latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
              (fun i ↦ φ_sc (![q₂, q₁] i) k) x +
            latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
              (fun i ↦ φ_sc (![q₂, q₂] i) k) x := by
      intro x
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      let x₀ := idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 2 x 0)
      let x₁ := idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 2 x 1)
      let f11 : (Link4D (cube4 (N_lat k)) → G_sc) → ℝ := fun U ↦ φ_sc q₁ k x₀ U * φ_sc q₁ k x₁ U
      let f12 : (Link4D (cube4 (N_lat k)) → G_sc) → ℝ := fun U ↦ φ_sc q₁ k x₀ U * φ_sc q₂ k x₁ U
      let f21 : (Link4D (cube4 (N_lat k)) → G_sc) → ℝ := fun U ↦ φ_sc q₂ k x₀ U * φ_sc q₁ k x₁ U
      let f22 : (Link4D (cube4 (N_lat k)) → G_sc) → ℝ := fun U ↦ φ_sc q₂ k x₀ U * φ_sc q₂ k x₁ U
      have hfn : (fun U : Link4D (cube4 (N_lat k)) → G_sc ↦
            ∏ i : Fin 2, (![φ_diff, φ_diff] i) (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 2 x i))
              U) = ((f11 - f12) - f21) + f22 := by
        funext U; rw [Fin.prod_univ_two]; dsimp [φ_diff, x₀, x₁, f11, f12, f21, f22]; ring
      have hc11 : Continuous f11 := (hφ_sc_cont q₁ k x₀).mul (hφ_sc_cont q₁ k x₁)
      have hc12 : Continuous f12 := (hφ_sc_cont q₁ k x₀).mul (hφ_sc_cont q₂ k x₁)
      have hc21 : Continuous f21 := (hφ_sc_cont q₂ k x₀).mul (hφ_sc_cont q₁ k x₁)
      have hc22 : Continuous f22 := (hφ_sc_cont q₂ k x₀).mul (hφ_sc_cont q₂ k x₁)
      have hlin : ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) (((f11 - f12) - f21) + f22) =
          ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f11 -
            ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f12 -
            ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f21 +
            ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f22 := by
        have hA : ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) (((f11 - f12) - f21) + f22) =
            ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) ((f11 - f12) - f21) +
              ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f22 :=
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hs_sc_cont (β_sc k)
            (cube4 (N_lat k)) (F := (f11 - f12) - f21) (F' := f22) ((hc11.sub hc12).sub hc21) hc22
        have hB : ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) ((f11 - f12) - f21) =
            ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) (f11 - f12) -
              ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f21 :=
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_sc_cont (β_sc k)
            (cube4 (N_lat k)) (F := f11 - f12) (F' := f21) (hc11.sub hc12) hc21
        have hC : ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) (f11 - f12) =
            ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f11 -
              ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k)) f12 :=
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_sc_cont (β_sc k)
            (cube4 (N_lat k)) (F := f11) (F' := f12) hc11 hc12
        rw [hA, hB, hC]
      have hpair : ∀ a b : FullChannelIdx4D,
          ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k))
            (fun U ↦ ∏ i : Fin 2, φ_sc (![a, b] i) k
              (idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 2 x i)) U) =
          ymExpect4D G_sc s_sc (β_sc k) (cube4 (N_lat k))
            (fun U ↦ φ_sc a k x₀ U * φ_sc b k x₁ U) := fun a b ↦ by
        congr 1; funext U; rw [Fin.prod_univ_two]; rfl
      rw [hfn, hlin, hpair q₁ q₁, hpair q₁ q₂, hpair q₂ q₁, hpair q₂ q₂]
    let g_sc : FullChannelIdx4D → FullChannelIdx4D → SpacetimeN 2 → ℂ := fun a b x ↦
      F₂.1 x * ((latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
        (fun i ↦ φ_sc (![a, b] i) k) x : ℝ) : ℂ)
    have hsum_int : (∫ x : SpacetimeN 2, (g_sc q₁ q₁ x - g_sc q₁ q₂ x - g_sc q₂ q₁ x +
          g_sc q₂ q₂ x)) =
        (∫ x : SpacetimeN 2, g_sc q₁ q₁ x) - (∫ x : SpacetimeN 2, g_sc q₁ q₂ x) -
          (∫ x : SpacetimeN 2, g_sc q₂ q₁ x) + (∫ x : SpacetimeN 2, g_sc q₂ q₂ x) := by
      have h1 := hint_sc q₁ q₁
      have h2 := hint_sc q₁ q₂
      have h3 := hint_sc q₂ q₁
      have h4 := hint_sc q₂ q₂
      have hA : (∫ x : SpacetimeN 2, (g_sc q₁ q₁ x - g_sc q₁ q₂ x - g_sc q₂ q₁ x + g_sc q₂ q₂ x)) =
          (∫ x : SpacetimeN 2, (g_sc q₁ q₁ x - g_sc q₁ q₂ x - g_sc q₂ q₁ x)) +
            ∫ x : SpacetimeN 2, g_sc q₂ q₂ x :=
        integral_add ((h1.sub h2).sub h3) h4
      have hB : (∫ x : SpacetimeN 2, (g_sc q₁ q₁ x - g_sc q₁ q₂ x - g_sc q₂ q₁ x)) =
          (∫ x : SpacetimeN 2, (g_sc q₁ q₁ x - g_sc q₁ q₂ x)) - ∫ x : SpacetimeN 2, g_sc q₂ q₁ x :=
        integral_sub (h1.sub h2) h3
      have hC : (∫ x : SpacetimeN 2, (g_sc q₁ q₁ x - g_sc q₁ q₂ x)) =
          (∫ x : SpacetimeN 2, g_sc q₁ q₁ x) - ∫ x : SpacetimeN 2, g_sc q₁ q₂ x :=
        integral_sub h1 h2
      rw [hA, hB, hC]
    change _ = (∫ x : SpacetimeN 2, g_sc q₁ q₁ x) - (∫ x : SpacetimeN 2, g_sc q₁ q₂ x) -
      (∫ x : SpacetimeN 2, g_sc q₂ q₁ x) + (∫ x : SpacetimeN 2, g_sc q₂ q₂ x)
    rw [← hsum_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g_sc]; rw [hpt x]; push_cast; ring
  have hlim_sc_pair : ∀ a b : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
          (fun i ↦ φ_sc (![a, b] i) k) F₂.1) atTop (𝓝 (S_mix 2 ![a, b] F₂)) := fun a b ↦ by
    have h := (hLat_mix 2 ![a, b] F₂).sub (hmixed_schwinger_diff 2 ![a, b] F₂)
    rw [sub_zero] at h
    exact h.congr fun k ↦ by ring
  let S_diff_val : ℂ :=
    S_mix 2 ![q₁, q₁] F₂ - S_mix 2 ![q₁, q₂] F₂ - S_mix 2 ![q₂, q₁] F₂ + S_mix 2 ![q₂, q₂] F₂
  have hS_diff_lim : Tendsto (fun k : ℕ ↦
      θ_sign q₁ *
        (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
          ![fun x U ↦ φ_sc q₁ k x U - φ_sc q₂ k x U,
            fun x U ↦ φ_sc q₁ k x U - φ_sc q₂ k x U] F₂.1).re)
      atTop (𝓝 (θ_sign q₁ * S_diff_val.re)) := by
    have h4 := (((hlim_sc_pair q₁ q₁).sub (hlim_sc_pair q₁ q₂)).sub
      (hlim_sc_pair q₂ q₁)).add (hlim_sc_pair q₂ q₂)
    have hre := ((Complex.continuous_re.tendsto _).comp h4).const_mul (θ_sign q₁)
    exact hre.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [hdiff_exp k]
  have hv_le : v_w ≤ θ_sign q₁ * S_diff_val.re := ge_of_tendsto hS_diff_lim hrefl_weyl
  have hS_diff_ne : S_diff_val ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re, mul_zero] at hv_le; linarith
  have hex_n : ∃ n : ℕ,
      ch q₁ (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)) ≠
        ch q₂ (nbump ((1 / 2 : ℝ) ^ n) (pow_half_pos n)) := by
    by_contra hnone
    push Not at hnone
    let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
    have hw_norm : ∀ β, ‖w β‖ = 1 :=
      fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
    have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
      fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
    have hV := mcSpaceOpC_laws sys.hmc_os w
    let V₁ := mcSystemTubeStateKernel0 sys hTimeRefl q₁
    let V₂ := mcSystemTubeStateKernel0 sys hTimeRefl q₂
    have hV_all : ∀ ζ ∈ ForwardTubeSet 1, V₁ ζ = V₂ ζ :=
      tubeStateKernel0_curvQuad_eq_of_nbump_states_eq_mctw sys hTimeRefl hnone
    have hT_diff0 : ∀ z ∈ ForwardTubeSet 1,
        mcSystemTubeKernel sys hTimeRefl 1 ![q₁, q₁] z -
          mcSystemTubeKernel sys hTimeRefl 1 ![q₁, q₂] z -
          mcSystemTubeKernel sys hTimeRefl 1 ![q₂, q₁] z +
          mcSystemTubeKernel sys hTimeRefl 1 ![q₂, q₂] z = 0 := by
      intro z hz
      let ε₀ : ℝ := coneGap4D (imVec4 (z 0)) / 4
      have hgap_z : 0 < coneGap4D (imVec4 (z 0)) := coneGap4D_pos (hz 0)
      have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
      let ζ₁ : Fin 1 → Fin 4 → ℂ := fun _ μ ↦ if μ = 0 then Complex.I * ((ε₀ : ℝ) : ℂ) else 0
      let ζ₂ : Fin 1 → Fin 4 → ℂ :=
        fun _ μ ↦ if μ = 0 then z 0 0 - Complex.I * ((ε₀ : ℝ) : ℂ) else z 0 μ
      have hζ₁ : ζ₁ ∈ ForwardTubeSet 1 := fun _ ↦ by
        have him : imVec4 (ζ₁ 0) = ε₀ • basisVec4 0 := by
          funext μ; fin_cases μ <;> simp [imVec4, ζ₁, basisVec4]
        change imVec4 (ζ₁ 0) ∈ ForwardCone4D; rw [him]
        refine ⟨by simpa [basisVec4] using hε₀, ?_⟩
        have hsq_pos : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀
        unfold minkowskiSq4; simp [basisVec4]; linarith
      have hζ₂ : ζ₂ ∈ ForwardTubeSet 1 := fun _ ↦ by
        change imVec4 (ζ₂ 0) ∈ ForwardCone4D
        have him0 : (ζ₂ 0 0).im = (z 0 0).im - ε₀ := by simp [ζ₂]
        have h1 : (ζ₂ 0 1).im = (z 0 1).im := by simp [ζ₂]
        have h2 : (ζ₂ 0 2).im = (z 0 2).im := by simp [ζ₂]
        have h3 : (ζ₂ 0 3).im = (z 0 3).im := by simp [ζ₂]
        have hsp_lt : Real.sqrt (((z 0 1).im) ^ 2 + ((z 0 2).im) ^ 2 + ((z 0 3).im) ^ 2) <
            (z 0 0).im - ε₀ := by
          dsimp [ε₀]; unfold coneGap4D imVec4 at hgap_z ⊢; linarith
        refine ⟨by simpa [imVec4, him0] using lt_of_le_of_lt (Real.sqrt_nonneg _) hsp_lt, ?_⟩
        unfold minkowskiSq4 imVec4; rw [him0, h1, h2, h3]
        have hsq := pow_lt_pow_left₀ hsp_lt (Real.sqrt_nonneg _) two_ne_zero
        rw [Real.sq_sqrt (by positivity)] at hsq; linarith
      have hjoin : seamJoin 0 0 ζ₁ ζ₂ = z := by
        refine funext fun (j : Fin 1) ↦ funext fun μ ↦ ?_
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have hs : seamJoin 0 0 ζ₁ ζ₂ (0 : Fin 1) μ = ζ₂ 0 μ - star (ζ₁ 0 μ) := rfl
        rw [hs]; by_cases hμ : μ = 0 <;> simp [ζ₁, ζ₂, hμ]
      have hpair_eq : ∀ a b : FullChannelIdx4D,
          mcSystemTubeKernel sys hTimeRefl 1 ![a, b] z =
            ⟪mcSystemTubeStateKernel0 sys hTimeRefl a ζ₁,
              mcSystemTubeStateKernel0 sys hTimeRefl b ζ₂⟫_ℂ := fun a b ↦ by
        have h := inner_mcTubeStateKernel_eq_mcTubeKernel sys.hmc_os sys.hPerm_mix hTimeRefl
          sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
          (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 0 ![a] ![b]
          hζ₁ hζ₂
        have hch : (fun k : Fin 2 ↦
            Fin.append (fun i : Fin 1 ↦ (![a] : Fin 1 → FullChannelIdx4D) (Fin.rev i)) ![b]
              (Fin.cast (Nat.add_assoc 1 0 1) k)) = ![a, b] := by
          funext k; fin_cases k <;> rfl
        rw [hch, hjoin] at h
        exact h.symm
      rw [hpair_eq q₁ q₁, hpair_eq q₁ q₂, hpair_eq q₂ q₁, hpair_eq q₂ q₂]
      change ⟪V₁ ζ₁, V₁ ζ₂⟫_ℂ - ⟪V₁ ζ₁, V₂ ζ₂⟫_ℂ - ⟪V₂ ζ₁, V₁ ζ₂⟫_ℂ + ⟪V₂ ζ₁, V₂ ζ₂⟫_ℂ = 0
      rw [hV_all ζ₁ hζ₁, hV_all ζ₂ hζ₂]; ring
    have hord₂ : ∀ x : SpacetimeN 2, F₂.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro x hx j; fin_cases j
      dsimp only [F₂, reflPairOffDiag] at hx
      rw [schwartzProdOfCpt_apply, Fin.prod_univ_two] at hx
      have hx0 : f_w (timeReflEquiv4 (x 0)) ≠ 0 := by
        intro h0; apply left_ne_zero_of_mul hx
        change star (f_w (timeReflEquiv4 (x 0))) = 0; rw [h0, star_zero]
      have hx1 : f_w (x 1) ≠ 0 := right_ne_zero_of_mul hx
      have ht0 := hf_w_pos _ hx0
      have ht1 := hf_w_pos _ hx1
      have htr0 : timeReflEquiv4 (x 0) 0 = -x 0 0 := rfl
      rw [htr0] at ht0
      change 0 < x 1 0 - x 0 0; linarith
    have hw_eq : w q₁ = w q₂ := by
      change tagWickPhase (.curvQuad 0 1 2 3) = tagWickPhase (.curvQuad 0 2 3 1)
      simp [tagWickPhase]
    have hw_ne : w q₁ * w q₁ ≠ 0 :=
      mul_ne_zero (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) q₁).2
        (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) q₁).2
    have hbr : ∀ a b : FullChannelIdx4D, (w a = w q₁) → (w b = w q₁) →
        (w q₁ * w q₁) * S_mix 2 ![a, b] F₂ =
          ∫ x : SpacetimeN 2,
            F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![a, b] (wickDiff 1 x) := by
      intro a b ha hb
      have hb0 := mcSystemTubeKernel_bridge sys hTimeRefl 1 ![a, b] F₂ hord₂
      rw [Fin.prod_univ_two] at hb0
      simpa [w, ha, hb] using hb0
    have hint_br : ∀ a b : FullChannelIdx4D,
        Integrable (fun x : SpacetimeN 2 ↦
          F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![a, b] (wickDiff 1 x)) volume := fun a b ↦
      (mcTubeKernel_bridge_and_integrable sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w
        hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
        hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 1 ![a, b] F₂ hord₂).1
    have hmul0 : (w q₁ * w q₁) * S_diff_val = 0 := by
      dsimp only [S_diff_val]
      rw [mul_add, mul_sub, mul_sub, hbr q₁ q₁ rfl rfl, hbr q₁ q₂ rfl hw_eq.symm,
        hbr q₂ q₁ hw_eq.symm rfl, hbr q₂ q₂ hw_eq.symm hw_eq.symm]
      let k_br : FullChannelIdx4D → FullChannelIdx4D → SpacetimeN 2 → ℂ := fun a b x ↦
        F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![a, b] (wickDiff 1 x)
      have hsum_br : (∫ x : SpacetimeN 2, (k_br q₁ q₁ x - k_br q₁ q₂ x - k_br q₂ q₁ x +
            k_br q₂ q₂ x)) =
          (∫ x : SpacetimeN 2, k_br q₁ q₁ x) - (∫ x : SpacetimeN 2, k_br q₁ q₂ x) -
            (∫ x : SpacetimeN 2, k_br q₂ q₁ x) + (∫ x : SpacetimeN 2, k_br q₂ q₂ x) := by
        have h1 := hint_br q₁ q₁
        have h2 := hint_br q₁ q₂
        have h3 := hint_br q₂ q₁
        have h4 := hint_br q₂ q₂
        have hA : (∫ x : SpacetimeN 2, (k_br q₁ q₁ x - k_br q₁ q₂ x - k_br q₂ q₁ x +
              k_br q₂ q₂ x)) =
            (∫ x : SpacetimeN 2, (k_br q₁ q₁ x - k_br q₁ q₂ x - k_br q₂ q₁ x)) +
              ∫ x : SpacetimeN 2, k_br q₂ q₂ x :=
          integral_add ((h1.sub h2).sub h3) h4
        have hB : (∫ x : SpacetimeN 2, (k_br q₁ q₁ x - k_br q₁ q₂ x - k_br q₂ q₁ x)) =
            (∫ x : SpacetimeN 2, (k_br q₁ q₁ x - k_br q₁ q₂ x)) -
              ∫ x : SpacetimeN 2, k_br q₂ q₁ x :=
          integral_sub (h1.sub h2) h3
        have hC : (∫ x : SpacetimeN 2, (k_br q₁ q₁ x - k_br q₁ q₂ x)) =
            (∫ x : SpacetimeN 2, k_br q₁ q₁ x) - ∫ x : SpacetimeN 2, k_br q₁ q₂ x :=
          integral_sub h1 h2
        rw [hA, hB, hC]
      change (∫ x : SpacetimeN 2, k_br q₁ q₁ x) - (∫ x : SpacetimeN 2, k_br q₁ q₂ x) -
        (∫ x : SpacetimeN 2, k_br q₂ q₁ x) + (∫ x : SpacetimeN 2, k_br q₂ q₂ x) = 0
      rw [← hsum_br]
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (integral_zero _ _)
      dsimp only [k_br]
      by_cases hx0 : F₂.1 x = 0
      · simp [hx0]
      · have h0 := hT_diff0 (wickDiff 1 x) (wickDiff_mem_forwardTubeSet (hord₂ x hx0))
        calc F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![q₁, q₁] (wickDiff 1 x) -
              F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![q₁, q₂] (wickDiff 1 x) -
              F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![q₂, q₁] (wickDiff 1 x) +
              F₂.1 x * mcSystemTubeKernel sys hTimeRefl 1 ![q₂, q₂] (wickDiff 1 x)
            = F₂.1 x * (mcSystemTubeKernel sys hTimeRefl 1 ![q₁, q₁] (wickDiff 1 x) -
                mcSystemTubeKernel sys hTimeRefl 1 ![q₁, q₂] (wickDiff 1 x) -
                mcSystemTubeKernel sys hTimeRefl 1 ![q₂, q₁] (wickDiff 1 x) +
                mcSystemTubeKernel sys hTimeRefl 1 ![q₂, q₂] (wickDiff 1 x)) := by ring
          _ = 0 := by rw [h0, mul_zero]
    exact hS_diff_ne ((mul_eq_zero.mp hmul0).resolve_left hw_ne)
  obtain ⟨n, hne_n⟩ := hex_n
  let r_n : ℝ := (1 / 2 : ℝ) ^ n
  have hr_n : 0 < r_n := pow_half_pos n
  let f_n := nbump r_n hr_n
  have hf_n_supp : ∀ v : Spacetime4, f_n v ≠ 0 → euclidNormSq4 v ≤ r_n ^ 2 :=
    fun v hv ↦ (lt_of_nbump_ne_zero hr_n hv).le
  have hf_n_o4 : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4),
      f_n (Matrix.mulVec Q.1 v) = f_n v := fun Q v ↦ by
    change (((bumpMass r_n hr_n)⁻¹ : ℝ) : ℂ) * radialRaw r_n 0 (Matrix.mulVec Q.1 v) =
      (((bumpMass r_n hr_n)⁻¹ : ℝ) : ℂ) * radialRaw r_n 0 v
    have hr4 := radialRaw_o4 Q r_n 0 v
    rw [map_zero] at hr4
    exact congrArg _ hr4.symm
  exact (weyl_orthog_all18_of_mcTensorSO4System sys hTimeRefl hCurv_asym_right hr_n f_n hf_n_supp
    (fun k v ↦ hf_n_o4 (spatialReflMat4D k) v)
    (fun v ↦ hf_n_o4 (blockSO3Orthogonal swap12Neg3SO3) v)).2.2.2
    (hvac1 f_n) (hvac2 f_n) hne_n

/-- **`MCTW3` Part 2 (`linearIndependent_of_strictly_diag_dominant_gram` — zero open hypotheses):**
    In any complex Hilbert space `H`, if a finite family `v : ι → H` has strictly diagonally
    dominant Gram matrix `∀ i, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2`, then
    `v` is `ℂ`-linearly independent (`LinearIndependent ℂ v`). -/
theorem linearIndependent_of_strictly_diag_dominant_gram
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hex : ∃ i : ι, c i ≠ 0 := by
    by_contra hall
    exact hne (fun i ↦ Decidable.byContradiction fun hi ↦ hall ⟨i, hi⟩)
  obtain ⟨i₁, hi₁⟩ := hex
  have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ ‖c i‖) hne_univ
  have hci₀_pos : 0 < ‖c i₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi₀_max i₁ (Finset.mem_univ i₁))
  have hinner0 : ⟪v i₀, ∑ j : ι, c j • v j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hinner0
  simp only [inner_smul_right] at hinner0
  have heq : c i₀ * ⟪v i₀, v i₀⟫_ℂ = -∑ j ∈ Finset.univ.erase i₀, c j * ⟪v i₀, v j⟫_ℂ :=
    eq_neg_of_add_eq_zero_left hinner0
  have hnorm_lhs : ‖c i₀ * ⟪v i₀, v i₀⟫_ℂ‖ = ‖c i₀‖ * ‖v i₀‖ ^ 2 := by
    rw [norm_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hle : ‖c i₀‖ * ‖v i₀‖ ^ 2 ≤ ‖c i₀‖ * ∑ j ∈ Finset.univ.erase i₀, ‖⟪v i₀, v j⟫_ℂ‖ := by
    rw [← hnorm_lhs, heq, norm_neg]
    calc ‖∑ j ∈ Finset.univ.erase i₀, c j * ⟪v i₀, v j⟫_ℂ‖
        ≤ ∑ j ∈ Finset.univ.erase i₀, ‖c j * ⟪v i₀, v j⟫_ℂ‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, ‖c j‖ * ‖⟪v i₀, v j⟫_ℂ‖ := by
          simp_rw [norm_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖c i₀‖ * ‖⟪v i₀, v j⟫_ℂ‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = ‖c i₀‖ * ∑ j ∈ Finset.univ.erase i₀, ‖⟪v i₀, v j⟫_ℂ‖ := (Finset.mul_sum _ _ _).symm
  have hlt : ‖c i₀‖ * ∑ j ∈ Finset.univ.erase i₀, ‖⟪v i₀, v j⟫_ℂ‖ < ‖c i₀‖ * ‖v i₀‖ ^ 2 :=
    mul_lt_mul_of_pos_left (hdom i₀) hci₀_pos
  linarith

/-- Sharpness counterexample for `linearIndependent_of_strictly_diag_dominant_gram`:
    weakening `<` to `≤` fails at `v 0 = v 1 = (1 : ℂ)`. -/
theorem nonStrict_diag_dominant_gram_counterexample :
    let v : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
    (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ ≤ ‖v i‖ ^ 2) ∧
    ¬ LinearIndependent ℂ v := by
  intro v
  refine ⟨fun i ↦ by fin_cases i <;> simp [v], fun hli ↦ ?_⟩
  have h := Fintype.linearIndependent_iff.mp hli ![1, -1] (by simp [Fin.sum_univ_two, v]) 0
  simp at h

end MagneticWeylOrthogonalityAndGramDominance


/-!
## Section 5 (`MCTW4`): Master Layer-3B Weld Retiring `hExcited_curvQuad_weyl`, `q_norm`,
`hLoopPoly_norm_upper`, and `hLoopPoly_norm_lower`
-/

section MasterLayer3BWeld

private def fullLoopRescale (α_loop : ClosedLoopPoly4D → ℝ) : FullChannelIdx4D → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl p)) => α_loop p
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

private lemma fullLoopRescale_pos {α_loop : ClosedLoopPoly4D → ℝ}
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) (α : FullChannelIdx4D) :
    0 < fullLoopRescale α_loop α := by
  rcases α with _ | _ | p | _
  · exact one_pos
  · exact one_pos
  · exact hα_pos p
  · exact one_pos

private lemma toBasis_schwinger_of_lat_eq_mctw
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
  symm
  rw [latticeMixedSchwinger_apply_siteCorr]
  simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
  have hint_u : ∀ u ∈ (toBasis (αs k_slot)).support,
      Integrable (fun x : SpacetimeN n ↦
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)))
        volume := fun u _ ↦ by
    have hml := memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
      (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k)
    have hI : Integrable (fun x : SpacetimeN n ↦
        F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
          (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ))
        volume :=
      (F_s.1.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) n
          (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k)) hml.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    exact hI.const_mul _
  rw [← integral_finsetSum _ hint_u]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfac : (∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ))) =
      F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac]; congr 1
  have hcorr_lin :
      latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (αs i) k) x =
        ∑ u ∈ (toBasis (αs k_slot)).support, toBasis (αs k_slot) u *
          latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let σ : Fin n → Site4D (cube4 (N'_lat k)) :=
      fun i ↦ idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)
    have hprod_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦ ∏ i : Fin n, φ'_G (αs i) k (σ i) U) =
        fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support, toBasis (αs k_slot) u *
          ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U := by
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
        hToBasis_eq k (αs k_slot) (σ k_slot) U, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U)
        (Finset.mem_univ k_slot), Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod_sum]
    have hcont_t : ∀ u : Σ s : SectorIdx, Fin (secDim s),
        Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦ toBasis (αs k_slot) u *
          ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) := fun u ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ'_cont _ k (σ i))
    have hexp_sum : ∀ (S_fin : Finset (Σ s : SectorIdx, Fin (secDim s))),
        ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∑ u ∈ S_fin, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) =
          ∑ u ∈ S_fin, toBasis (αs k_slot) u *
            ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (fun U ↦ ∏ i : Fin n,
                φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) := by
      classical
      intro S_fin
      induction S_fin using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq
          (β'_G k) (cube4 (N'_lat k)) 0
      | @insert a S_fin ha ih =>
        have hfn_ins : (fun U ↦ ∑ u ∈ insert a S_fin, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) =
            fun U ↦ (toBasis (αs k_slot) a *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan a) i) k (σ i) U) +
              ∑ u ∈ S_fin, toBasis (αs k_slot) u *
                ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U :=
          funext fun _ ↦ Finset.sum_insert ha
        rw [hfn_ins, Finset.sum_insert ha,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G L.carrier.continuous_wilsonPlaq
            (β'_G k) (cube4 (N'_lat k)) (hcont_t a)
            (continuous_finsetSum _ fun u _ ↦ hcont_t u),
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
    exact hexp_sum _
  rw [hcorr_lin, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Complex.ofReal_mul _ _

private lemma so3_scalar_pseudo_of_tensor_sys_mctw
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
  have hcov := sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
  rw [hus_chan, hblk_eq] at hcov
  rw [hcov]
  let js₀ : ∀ i : Fin 2, Fin (sys.secDim (us i).1) := fun i ↦ (us i).2
  have huniq : ∀ js : (∀ i : Fin 2, Fin (sys.secDim (us i).1)), js = js₀ := by
    intro js; funext i; fin_cases i
    · exact sys.hSecScalar_dim (js 0)
    · exact sys.hSecPseudo_dim (js 1)
  rw [Finset.sum_eq_single js₀ (fun js _ hne ↦ (hne (huniq js)).elim)
    (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
  have hprod1 : (∏ k : Fin 2, sys.D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
    rw [Fin.prod_univ_two]
    change sys.D_so4 sys.secScalar (so4BlockSO3 R) sys.idxScalar sys.idxScalar *
      sys.D_so4 sys.secPseudo (so4BlockSO3 R) sys.idxPseudo sys.idxPseudo = 1
    rw [sys.hD_scalar, sys.hD_pseudo, mul_one]
  rw [hprod1, Complex.ofReal_one, one_mul, hus_chan]

private lemma euclid_ward_of_lat_symDiv_mctw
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

set_option maxHeartbeats 400000 in
-- This one construction takes 226,652 heartbeats (counted with `#count_heartbeats` on 2026-11-27),
-- over the default 200,000. Its cost is spread: the statement about 35 thousand, the set-up 33,
-- the structure literal `I_mc` of 60 fields 101 (41 for the literal, 60 over its 30 field proofs),
-- what follows it 59. No part brings it under the default by being moved out, and the parts
-- share one context of 290 lines. The two other long proofs of this module are under the default.
private theorem buildRescaledClayComplete_mctw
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
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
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
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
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
    (q_norm : ℕ) (α_loop : ClosedLoopPoly4D → ℝ)
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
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
          ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f -
            ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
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
          ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f‖)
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
    ∃ Q : ClayCompleteYangMills4D G L,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) ∧
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) := by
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
  let W_sys := boundaryDistOfTubeMixed tubeFn hHolo hPoly
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn hHolo hPoly
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  let resc : FullChannelIdx4D → ℝ := fullLoopRescale α_loop
  have hresc_tag : ∀ t : CurvatureChannelTag4D, resc (embedTag4D t) = 1 := fun _ ↦ rfl
  have hresc_poly : ∀ w : DisplacedPlaqMonomial4D, resc (embedPoly4D w) = 1 := fun _ ↦ rfl
  have hresc_loop : ∀ p : ClosedLoopPoly4D, resc (embedLoopPoly4D p) = α_loop p := fun _ ↦ rfl
  have hresc_aux : ∀ p : ClosedLoopPoly4D, resc (embedAuxLoopPoly4D p) = 1 := fun _ ↦ rfl
  let cprod : ∀ {n : ℕ}, (Fin n → FullChannelIdx4D) → ℝ := fun αs ↦ ∏ i, resc (αs i)
  have hcprod_pos : ∀ {n : ℕ} (αs : Fin n → FullChannelIdx4D), 0 < cprod αs := fun αs ↦
    Finset.prod_pos fun i _ ↦ fullLoopRescale_pos hα_pos (αs i)
  have hcprod_tag : ∀ {n : ℕ} (ts : Fin n → CurvatureChannelTag4D),
      cprod (fun i ↦ embedTag4D (ts i)) = 1 := fun ts ↦
    Finset.prod_eq_one fun _ _ ↦ rfl
  let renorm_sc : CurvatureRenormTower4D :=
    { renorm with
      Z_loopPoly := fun p k ↦ α_loop p * renorm.Z_loopPoly p k
      hZ_loopPoly_pos := fun p k ↦ mul_pos (hα_pos p) (renorm.hZ_loopPoly_pos p k) }
  let S_mix_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun n αs ↦ ((cprod αs : ℝ) : ℂ) • S_mix n αs
  let tubeFn_sc : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ :=
    fun m αs ζ ↦ ((cprod αs : ℝ) : ℂ) * tubeFn m αs ζ
  have hHolo_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_sc m αs) (ForwardTubeSet m) :=
    fun m αs ↦ (hHolo m αs).const_mul _
  have hPoly_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_sc m αs) := fun m αs R hR ↦ by
    obtain ⟨C, M, p, hC, hB⟩ := hPoly m αs R hR
    refine ⟨cprod αs * C, M, p, mul_nonneg (hcprod_pos αs).le hC, fun ζ hζ him ↦ ?_⟩
    dsimp [tubeFn_sc]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcprod_pos αs).le]
    exact (mul_le_mul_of_nonneg_left (hB ζ hζ him) (hcprod_pos αs).le).trans_eq (by ring)
  let W_sc := boundaryDistOfTubeMixed tubeFn_sc hHolo_sc hPoly_sc
  have hW_sc_eq : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_sc n αs F = ((cprod αs : ℝ) : ℂ) * W_sys n αs F := by
    intro n αs F
    rcases n with _ | m
    · dsimp [cprod]; rw [Fin.prod_univ_zero, Complex.ofReal_one, one_mul]; rfl
    · have hL := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_sc hHolo_sc hPoly_sc).2.1 m αs
        timeAxisEta timeAxisEta_mem_forwardCone4D F
      have hR := (hbdry.2.1 m αs timeAxisEta timeAxisEta_mem_forwardCone4D F).const_mul
        ((cprod αs : ℝ) : ℂ)
      refine tendsto_nhds_unique hL (hR.congr fun ε ↦ ?_)
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [tubeFn_sc]; ring)
  have hW_scal : ∀ n : ℕ, W_sys n (fun _ ↦ embedTag4D .scalar0pp) = core.wightman n := fun n ↦ by
    ext F
    cases n with
    | zero => exact (hbdry.1 _ F).trans (core.hWightman_zero F).symm
    | succ m =>
      have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
        timeAxisEta_mem_forwardCone4D F
      have hk : tubeFn m (fun _ ↦ embedTag4D CurvatureChannelTag4D.scalar0pp) =
          tubeKernel hC₀ hlaws ho4 hreal m := hScalar m
      rw [hk] at h1
      exact tendsto_nhds_unique h1
        (core.hTube_wightman_boundary m timeAxisEta timeAxisEta_mem_forwardCone4D F)
  let H_full : SeparableComplexHilbert := mcSeparableHilbert W_sys hpos_W
  let Ω_full : H_full := mcGNSVacuum W_sys hpos_W
  have hΩ_norm : ‖Ω_full‖ = 1 := mcGNSVacuum_norm W_sys hpos_W hbdry.1
  have hex_iota := exists_mcGNSIotaCore W_sys hpos_W (embedTag4D .scalar0pp)
    hW_scal core.hWightman_shift core.hWightman_lorentz
    core.Ω core.wightmanState core.hState_zero core.hState_dense
    (fun r s F G_fn ↦ wightmanGNSState_inner_general
      (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r s F G_fn)
  let iotaCore : core.H →ₗᵢ[ℂ] H_full := Classical.choose hex_iota
  have hiota_spec := Classical.choose_spec hex_iota
  let U_full := mcGNSPoincare W_sys hpos_W hbdry.2.2 L_alg hL_form
  have hU_laws := mcGNSPoincare_laws W_sys hpos_W hbdry.2.2 L_alg
    hL_one hL_mul hL_vac hL_shift hL_form
  have hU_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
      U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ) := by
    intro g
    let M_L : core.H →L[ℂ] H_full := (U_full g).comp iotaCore.toContinuousLinearMap
    let M_R : core.H →L[ℂ] H_full := iotaCore.toContinuousLinearMap.comp (core.U_poincare g)
    have hgen_eq : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
        M_L (core.wightmanState r F) = M_R (core.wightmanState r F) := fun r F ↦ by
      change U_full g (iotaCore (core.wightmanState r F)) =
        iotaCore (core.U_poincare g (core.wightmanState r F))
      rw [← hiota_spec.2 r F, core.hState_poincare r g.a g.Λ F, ← hiota_spec.2 r _]
      change U_full g (mcGNSEmbed W_sys hpos_W
          (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩ F)) =
        mcGNSEmbed W_sys hpos_W (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩
          (schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)))
      rw [mcGNSPoincare_embed, hL_scalar g.Λ r F, mcBorchersShift_single]
    have hspan : ∀ x ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (core.wightmanState r)),
        M_L x = M_R x := fun x hx ↦
      Submodule.span_induction (p := fun y _ ↦ M_L y = M_R y)
        (fun v hv ↦ by rcases Set.mem_iUnion.mp hv with ⟨r, F, rfl⟩; exact hgen_eq r F)
        (by rw [map_zero, map_zero])
        (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hx
    intro ψ
    exact (isClosed_eq M_L.continuous M_R.continuous).closure_subset_iff.mpr hspan
      (core.hState_dense ψ)
  have hboch := bochnerMomMeasure_cone_and_shell_of_osIsometry
    (mcOSData sys.hmc_os) (mcOS_hcont sys.hmc_os) hgap_mc Ω_full hΩ_norm
    U_full hU_laws.1 hU_laws.2.1 hU_laws.2.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    J_os hJ_vac hJ_time
  let U_tube_full := poincareTubeOp U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
  have htube_laws := poincareTubeOp_laws_and_cp10 Ω_full U_full
    hU_laws.1 hU_laws.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    hΔ_full_pos (fun v ↦ (hboch.1 v).1) hboch.2.1
  have htube_iota : ∀ (x y : Spacetime4) (ψ : core.H),
      U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ) := fun x y ψ ↦
    poincareTubeOp_intertwines_isometry core.U_poincare core.hU_unitary core.hU_trans_cont
      U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2 iotaCore (fun a v ↦ hU_iota ⟨a, 1⟩ v) x y ψ
  have hlor_tags := pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn hHolo hPoly hPseudo hStress hCurv_so4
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
  have hobs_sc_eq : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (U : Link4D (cube4 (N_sub k)) → G),
      latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm_sc α k x U =
        resc α * latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm α k x U := by
    intro α k x U
    rcases α with t | w | p | p
    · change latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm_sc (embedTag4D t) k x U =
        1 * _
      rw [one_mul]; cases t <;> rfl
    · change _ = 1 * _; rw [one_mul]; rfl
    · change (α_loop p * renorm.Z_loopPoly p k) * _ = α_loop p * (renorm.Z_loopPoly p k * _)
      rw [mul_assoc]
    · change _ = 1 * _; rw [one_mul]; rfl
  have hLat_mix_sc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (a_sub k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm_sc (αs i) k) F_s.1)
        atTop (𝓝 (S_mix_sc n αs F_s)) := fun n αs F_s ↦ by
    have ht := (hLat_mix n αs F_s).const_mul ((cprod αs : ℝ) : ℂ)
    simp only [S_mix_sc, LinearMap.smul_apply, smul_eq_mul]
    refine ht.congr fun k ↦ ?_
    have hfn : (fun i : Fin n ↦
          latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm_sc (αs i) k) =
        fun i x U ↦ resc (αs i) *
          latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs i) k x U :=
      funext fun i ↦ funext fun x ↦ funext fun U ↦ hobs_sc_eq (αs i) k x U
    rw [hfn]
    exact (latticeMixedSchwinger_const_mul L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
      (a_sub k) n (fun i ↦ resc (αs i))
      (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs i) k) F_s.1).symm
  have hBridge_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * S_mix_sc (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_sc m αs (wickDiff m x) := by
    intro m αs F_s hord
    simp only [S_mix_sc, tubeFn_sc, LinearMap.smul_apply, smul_eq_mul]
    have hmul : (fun x : SpacetimeN (m + 1) ↦
          F_s.1 x * (((cprod αs : ℝ) : ℂ) * tubeFn m αs (wickDiff m x))) =
        fun x ↦ ((cprod αs : ℝ) : ℂ) * (F_s.1 x * tubeFn m αs (wickDiff m x)) :=
      funext fun _ ↦ by ring
    rw [hmul, integral_const_mul, ← hBridge m αs F_s hord]; ring
  let I_mc : MultiChannelContinuumInput4D L core F_faith.rep :=
    { renorm := renorm_sc
      wickPhase_inr := wickPhase_inr
      hWickPhase_inr_norm := hWick_norm
      H_full := H_full
      Ω_full := Ω_full
      hΩ_full_norm := hΩ_norm
      iotaCore := iotaCore
      hΩ_full_eq := hiota_spec.1
      U_full := U_full
      hU_full_one := hU_laws.1
      hU_full_mul := hU_laws.2.1
      hU_full_vacuum := hU_laws.2.2.1
      hU_full_unitary := hU_laws.2.2.2.1
      hU_full_trans_cont := hU_laws.2.2.2.2.2.2
      hU_full_iota := hU_iota
      Δ_full := Δ_full
      hΔ_full_pos := hΔ_full_pos
      hΔ_full_le_core := hΔ_full_le
      hFourier_spec_all_full := hboch.2.2.1
      hFourier_spec_perp_full := hboch.2.2.2
      U_tube_full := U_tube_full
      hTube_full_real := htube_laws.1
      hTube_full_semigroup := htube_laws.2.1
      hTube_full_lorentz := fun Λ x y _ ↦ htube_laws.2.2.1 Λ x y
      hTube_full_massGap := htube_laws.2.2.2.1
      hTube_full_iota := htube_iota
      schwinger_mixed := S_mix_sc
      hSchwinger_scalar_eq := fun n ↦ by
        dsimp [S_mix_sc]
        rw [hcprod_tag (fun _ ↦ .scalar0pp), one_smul]
        exact sys.hScalar_eq n
      hSchwinger_mixed_shift := fun n αs a F_s ↦ by
        simp only [S_mix_sc, LinearMap.smul_apply, smul_eq_mul, sys.hmc_os.2.2.1]
      hLattice_origin_mixed := hLat_mix_sc
      tubeFn_mixed := tubeFn_sc
      hTube_mixed_holo_on := hHolo_sc
      hTube_mixed_poly := hPoly_sc
      hTube_scalar_eq := fun m ↦ by
        funext ζ
        change ((cprod (fun _ : Fin (m + 1) ↦ embedTag4D .scalar0pp) : ℝ) : ℂ) *
            tubeFn m (fun _ ↦ embedTag4D .scalar0pp) ζ = core.tubeFn m ζ
        rw [hcprod_tag (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_mul]
        exact congrFun (hScalar m) ζ
      hTube_mixed_schwinger_bridge := hBridge_sc
      hLocality_mixed := fun n αs i hi F hF ↦ by
        have hcp : cprod (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩) = cprod αs :=
          Equiv.prod_comp (Equiv.swap i ⟨i.1 + 1, hi⟩) (fun k ↦ resc (αs k))
        rw [hW_sc_eq, hW_sc_eq, hcp, hLoc n αs i hi F hF]
      hPseudoscalar_lorentz := fun n Λ F ↦ by
        rw [hW_sc_eq, hW_sc_eq, hcprod_tag (fun _ ↦ .pseudoscalar0mp), Complex.ofReal_one,
          one_mul, one_mul]
        exact hlor_tags.1 n Λ F
      hStress1_lorentz := fun n γs hγs μ ν Λ F ↦ by
        have hcp : ∀ a b : Fin 4, cprod (Fin.cons (embedTag4D (.stress2pp a b)) γs) = 1 :=
          fun a b ↦ by
            dsimp [cprod]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun i _ ↦ ?_
            rw [Fin.cons_succ]
            rcases hγs i with hi | hi <;> rw [hi] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ α : Fin 4, ∑ β : Fin 4, (Λ.mat α μ : ℂ) * (Λ.mat β ν : ℂ) *
            W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp α β)) γs) F
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.1 n γs hγs μ ν Λ F
      hCurvQuad1_lorentz := fun n γs hγs i j k l Λ F ↦ by
        have hcp : ∀ a b c d' : Fin 4,
            cprod (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) = 1 := fun a b c d' ↦ by
          dsimp [cprod]; rw [Fin.prod_univ_succ, Fin.cons_zero]
          change 1 * _ = 1; rw [one_mul]
          refine Finset.prod_eq_one fun r _ ↦ ?_
          rw [Fin.cons_succ]
          rcases hγs r with hr | hr <;> rw [hr] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d' l : ℂ) *
              W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) F
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.2 n γs hγs i j k l Λ F
      channelState := fun α ↦ ((resc α : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W α
      hState_scalar0pp := fun R hR f hf ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        rw [← mcGNSState_one_eq_channelState W_sys hpos_W (embedTag4D .scalar0pp) R hR f hf]
        have h1 : (![embedTag4D .scalar0pp] : Fin 1 → FullChannelIdx4D) =
            fun _ ↦ embedTag4D .scalar0pp := by funext i; fin_cases i; rfl
        rw [h1]; exact hiota_spec.2 1 _
      hState_chan_trans := fun α a f ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((resc α : ℝ) : ℂ) • v) (hU_laws.2.2.2.2.2.1 α a f)
      hState_chan_vacuum_inner := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_right, mcGNSChannelState_vacuum_inner W_sys hpos_W α R hR f hf, hW_sc_eq]
        dsimp [cprod]; rw [Fin.prod_univ_one]; rfl
      hState_chan_inner := fun α β R hR f g hf hg ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          mcGNSChannelState_inner W_sys hpos_W α β R hR f g hf hg, hW_sc_eq, ← mul_assoc]
        dsimp [cprod]; rw [Fin.prod_univ_two, Complex.ofReal_mul]; rfl
      mixedState := fun n αs ↦ ((cprod αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs
      hMixedState_zero := fun αs F ↦ by
        simp only [cprod, Fin.prod_univ_zero, Complex.ofReal_one, one_smul]
        exact mcGNSState_zero W_sys hpos_W αs F
      hMixedState_scalar := fun n F ↦ by
        simp only [hcprod_tag (fun _ ↦ .scalar0pp),
          Complex.ofReal_one, one_smul]
        exact hiota_spec.2 n F
      hMixedState_one := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [mcGNSState_one_eq_channelState W_sys hpos_W α R hR f hf]
        dsimp [cprod]; rw [Fin.prod_univ_one]; rfl
      hMixedState_dense := by
        have hsub : Submodule.span ℂ
              (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
                Set.range (mcGNSState W_sys hpos_W n αs)) ≤
            Submodule.span ℂ
              (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
                Set.range (((cprod αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs)) := by
          refine Submodule.span_le.mpr ?_
          rintro v hv
          rcases Set.mem_iUnion.mp hv with ⟨n, hv⟩
          rcases Set.mem_iUnion.mp hv with ⟨αs, hv⟩
          rcases hv with ⟨F, rfl⟩
          have hcne : ((cprod αs : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hcprod_pos αs).ne'
          have heq : mcGNSState W_sys hpos_W n αs F =
              (((cprod αs : ℝ) : ℂ)⁻¹) •
                ((((cprod αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs) F) := by
            rw [_root_.smul_apply, smul_smul, inv_mul_cancel₀ hcne, one_smul]
          rw [heq]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨αs, ⟨F, rfl⟩⟩⟩
        exact (mcGNSState_dense W_sys hpos_W).mono (SetLike.coe_subset_coe.mpr hsub)
      hMixedState_trans := fun n αs a F ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((cprod αs : ℝ) : ℂ) • v) (hU_laws.2.2.2.2.1 n αs a F)
      hMixedState_inner := fun r s αs βs R hR f g hf hg ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          mcGNSState_inner W_sys hpos_W r s αs βs R hR f g hf hg, hW_sc_eq, ← mul_assoc]
        have hcp_app : cprod (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs) =
            cprod αs * cprod βs := by
          dsimp [cprod]; rw [Fin.prod_univ_add]; congr 1
          · simpa only [Fin.append_left, Fin.revPerm_apply] using
              Equiv.prod_comp (Fin.revPerm (n := r)) (fun k : Fin r ↦ resc (αs k))
          · exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.append_right]
        rw [hcp_app, Complex.ofReal_mul]
      hCurvQuad_antisymm_left := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact hCurv.1 i j k l
      hCurvQuad_antisymm_right := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact hCurv.2.1 i j k l
      hCurvQuad_pair_symm := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact hCurv.2.2 i j k l
      hExcited_curvQuad_weyl := by
        obtain ⟨i, j, k, l, R, hR, f, hf, hvac, hne⟩ := hExcited_curvQuad_weyl
        refine ⟨i, j, k, l, R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · intro c₀ c₁ c₂
          simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne c₀ c₁ c₂
      hParity_orthog := fun f g ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        exact hPar f g
      hExcited_scalar0pp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExc0pp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne
      hExcited_pseudoscalar0mp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_pseudoscalar0mp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne
      hExcited_stress01 := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_stress01
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]
          exact hne
      hPoly_excited := fun w hw ↦ by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hPoly_excited w hw
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact hvac
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact hne
      q_norm := q_norm
      hLoopPoly_norm_upper := fun p hp f hf ↦ by
        simp only [_root_.smul_apply, hresc_loop p]
        exact hLoopPoly_norm_upper p hp f hf
      hLoopPoly_norm_lower := fun p hp ↦ by
        obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hLoopPoly_norm_lower p hp
        refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
        · simp only [_root_.smul_apply, hresc_loop p]
          exact hvac
        · simp only [_root_.smul_apply, hresc_loop p]
          exact hnorm
      hDim_filtration_unbounded := fun D ↦ by
        obtain ⟨w, p, f, hw, hp, hdim, hvac, hli_w, hli_p, hli_wf⟩ := hDim_filtration_unbounded D
        refine ⟨w, p, f, hw, hp, hdim, ?_, ?_, ?_, ?_⟩
        · intro i
          simp only [hresc_poly, Complex.ofReal_one, one_smul]
          exact hvac i
        · have heq : (fun i : Fin D ↦ ((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_w
        · let u_l : Fin D → ℂˣ := fun i ↦
            Units.mk0 ((α_loop (p i) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (hα_pos (p i)).ne')
          have heq : (fun i : Fin D ↦ ((resc (embedLoopPoly4D (p i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i))) =
              fun i ↦ u_l i • mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i)) :=
            funext fun _ ↦ rfl
          rw [heq]; exact hli_p.units_smul u_l
        · have heq : (fun i : Fin D ↦ (((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) (f i)) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) (f i) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_wf }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap jw1 htube_laws.2.2.2.2.1 htube_laws.2.2.2.2.2
  have hEuclid_ward_sc : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix_sc (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0 := by
    intro m ξ₀ i₀ ν_dir G_s hord
    let c_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, resc (ξ₀ j)
    have hcp : ∀ μ : Fin 4,
        cprod (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir))) = c_rest := fun μ ↦ by
      dsimp [cprod, c_rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      change 1 * _ = _; rw [one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [S_mix_sc, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [hcp, ← Finset.mul_sum, hEuclid_ward m ξ₀ i₀ ν_dir G_s hord, mul_zero]
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    wickPhase_inr S_mix_sc tubeFn_sc hHolo_sc hPoly_sc hBridge_sc hEuclid_ward_sc
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm_sc wickPhase_inr S_mix_sc hLat_mix_sc tubeFn_sc hHolo_sc hPoly_sc hBridge_sc
  have hAnom_sc : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        ((-z_tr : ℝ) : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f := fun f ↦ by
    have hch : ∀ t : CurvatureChannelTag4D, jw1.channelState (jw1.embedTag t) =
        mcGNSChannelState W_sys hpos_W (embedTag4D t) := fun t ↦ by
      change ((resc (embedTag4D t) : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W (embedTag4D t) = _
      rw [hresc_tag, Complex.ofReal_one, one_smul]
    simp only [hch]
    exact hAnom.2 f
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly jw1 hAnom.1 hAnom_sc
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hCons_state : ∀ (ν_dir : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν_dir))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0 :=
    (stressMatrixElem_and_state_conserved_of_borchers jw1
      (stressBorchersOp_conserved_of_wightman jw1 hW_div)).1
  have hNoether_pair := (local_noether_vacuum_edges_discharged jw1 hSchw1_core hCons_state
    hAnom_sc).2.2.2 (fun r s hr hs αs βs _ hR₀ f g hf hg ν_dir ↦ by
      dsimp only
      simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
      have hcp_cons : cprod (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) = cprod βs :=
        (Fin.prod_univ_succ (fun i : Fin (s + 1) ↦
          resc ((Fin.cons (embedTag4D (CurvatureChannelTag4D.stress2pp 0 ν_dir)) βs :
            Fin (s + 1) → FullChannelIdx4D) i))).trans (one_mul _)
      have ht := (hLocal_noether_excited r s hr hs αs βs hR₀ f g hf hg ν_dir).const_mul
        (((cprod αs : ℝ) : ℂ) * ((cprod βs : ℝ) : ℂ))
      have hR_eq : (((cprod αs : ℝ) : ℂ) * ((cprod βs : ℝ) : ℂ)) *
            ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              Complex.I • mcGNSState W_sys hpos_W s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ⟪jw1.mixedState r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • jw1.mixedState s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ := by
        have h2 : ⟪((cprod αs : ℝ) : ℂ) •
                mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              Complex.I • (((cprod βs : ℝ) : ℂ) • mcGNSState W_sys hpos_W s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                  (schwartzProdOfCpt s _ g hR₀ hg)))⟫_ℂ =
            ((cprod αs : ℝ) : ℂ) * (((cprod βs : ℝ) : ℂ) *
              ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
                Complex.I • mcGNSState W_sys hpos_W s βs
                  (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                    (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
          rw [smul_comm, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        exact (mul_assoc _ _ _).trans h2.symm
      rw [hR_eq] at ht
      refine ht.congr fun R_idx ↦ ?_
      have hR2 : ⟪((cprod αs : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            ((cprod (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ((cprod αs : ℝ) : ℂ) * (((cprod βs : ℝ) : ℂ) *
            ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
        rw [hcp_cons, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact (mul_assoc _ _ _).trans hR2.symm)
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder jw1 cp10 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom_sc hStress00_nonzero hNoether_pair
  let wilsonC_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ := fun a b K_ord k z ↦
    (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z
  let ampBound_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℝ := fun a b K_ord k ↦
    (resc (opeBasis a b K_ord k))⁻¹ * ampBound a b K_ord k
  let remConst_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ :=
    fun a b K_ord n γs x₀ δ_spec g ↦ cprod γs * remConst a b K_ord n γs x₀ δ_spec g
  have hWilsonC_sc : ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC_sc a b K_ord k z‖ ≤
        ampBound_sc a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k) := by
    intro a b K_ord k z hz0 hz_le
    have hrp : 0 < resc (opeBasis a b K_ord k) :=
      fullLoopRescale_pos hα_pos (opeBasis a b K_ord k)
    change ‖(((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le)]
    exact (mul_le_mul_of_nonneg_left (hWilsonC_power_log_bound a b K_ord k z hz0 hz_le)
      (inv_nonneg.mpr hrp.le)).trans_eq
      ((mul_assoc _ _ _).symm.trans (congrArg (fun t ↦ t * _) (mul_assoc _ _ _).symm))
  have hOPE_rem_sc :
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
        ‖S_mix_sc (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix_sc n γs F_spec +
            ∑ k : Fin K_ord, wilsonC_sc a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix_sc (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst_sc a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord) := by
    intro a b K_ord n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center hδ hz0 hz_le hρ0 h4ρ
      hρ_pow hfl hfr hgj hgij hFab hFsp hFct cid
    have hrem := hOPE_remainder a b K_ord n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
      hδ hz0 hz_le hρ0 h4ρ hρ_pow hfl hfr hgj hgij hFab hFsp hFct
    have hcp2 : cprod (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) = cprod γs := by
      dsimp [cprod]; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
      change 1 * (1 * _) = _; rw [one_mul, one_mul]
    have hcp1 : ∀ k : Fin K_ord,
        (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) *
          ((cprod (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) =
          ((cprod γs : ℝ) : ℂ) := fun k ↦ by
      dsimp [cprod]
      rw [Fin.prod_univ_succ, Fin.cons_zero, Complex.ofReal_mul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (fullLoopRescale_pos hα_pos _).ne',
        Complex.ofReal_one, one_mul]
      simp_rw [Fin.cons_succ]
    have hdiff_eq :
        S_mix_sc (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix_sc n γs F_spec +
            ∑ k : Fin K_ord, wilsonC_sc a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix_sc (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center) =
        ((cprod γs : ℝ) : ℂ) *
          (S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
            (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
                S_mix n γs F_spec +
              ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)) := by
      simp only [S_mix_sc, LinearMap.smul_apply, smul_eq_mul, wilsonC_sc]
      rw [hcp2]
      have hsum : (∑ k : Fin K_ord,
            ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z) *
              (∫ v : Spacetime4, f_right v) *
              (((cprod (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)) =
          ((cprod γs : ℝ) : ℂ) * ∑ k : Fin K_ord, wilsonC a b K_ord k z *
            (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z) *
              (∫ v : Spacetime4, f_right v) *
              (((cprod (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)
            = ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) *
                ((cprod (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ)) *
              (wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center) := by ring
          _ = _ := by rw [hcp1 k]
      rw [hsum]; ring
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcprod_pos γs).le]
    dsimp [remConst_sc]
    exact (mul_le_mul_of_nonneg_left hrem (hcprod_pos γs).le).trans_eq (by ring)
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := jw1) (jw2 := jw2_af)
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC_sc logPower ampBound_sc
    hWilsonC_sc remConst_sc hOPE_rem_sc
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := jw1
      jw2_asymptotic_freedom := jw2_af
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := cp10 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  have hglob1 := (mcSystemTubeKernel_hasGlobalTubePolyBound1 sys hTimeRefl).2.1
  refine ⟨Q,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm_sc.Z_auxLoop
       hZ_faithfulLoop_pos := renorm_sc.hZ_auxLoop_pos
       faithfulLoopMix := renorm_sc.auxLoopMix
       c_faithfulLoop := renorm_sc.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩,
    fun α β ↦ ?_⟩
  obtain ⟨C, M, p, hC, hB⟩ := hglob1 α β
  refine ⟨cprod ![α, β] * C, M, p, mul_nonneg (hcprod_pos ![α, β]).le hC, fun ζ hζ ↦ ?_⟩
  change ‖((cprod ![α, β] : ℝ) : ℂ) * tubeFn 1 ![α, β] ζ‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcprod_pos ![α, β]).le]
  exact (mul_le_mul_of_nonneg_left (hB ζ hζ) (hcprod_pos ![α, β]).le).trans_eq (by ring)

/-- **`MCTW4` (`layer3B_clayComplete_of_goodEvent_cover_o3Weyl_and_loopExcited`):**
    Master Layer-3B upgrade of `MCTA4b`
    (`layer3B_clayComplete_of_goodEvent_cover_and_excited_noether`): retires **four** further
    continuum hypotheses:
    1. `hExcited_curvQuad_weyl` → retired via `MCTW2`/`MCTW3` (`spatialReflMat4D 0, 1, 2` +
       `swap12Neg3SO3`) to a single cover reflection-pair two-point lower bound `hrefl_weyl`;
    2. `q_norm` → eliminated unconditionally via `MCTW1a`
       (`mcGNSChannelState_universal_seminorm_bound`);
    3. `hLoopPoly_norm_upper` and `hLoopPoly_norm_lower` → retired via `MCTW1b`
       (`mcLoopCenteredRenormTower4D` + `mcLoopPoly_rescaling_discharges_norm_bounds` + positive
       diagonal `Z_loopPoly` rescaling) to bare single-channel loop excitation `hLoop_excited`.
    Delivers `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G F_faith`, global
    2-point `HasTubePolyBound 1`, and `MCTA4a` CFT / trace-anomaly exclusions. -/
theorem layer3B_clayComplete_of_goodEvent_cover_o3Weyl_and_loopExcited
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
        have : NeZero (twoLoopTorusSide M₁ K (ν₀ k)) :=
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
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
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
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))
    (hcov_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_loop := mcLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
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
                      (cube4 (twoLoopTorusSide M₁ K j))) P_loop (αs i) m) y -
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
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_loop := mcLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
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
                    (cube4 (twoLoopTorusSide M₁ K j))) P_loop (αs i) m)) F_s.1 -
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
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_loop := mcLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_loop α m x U =
          ∑ u ∈ (toBasis α).support,
            toBasis α u *
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_loop (basisChan u) m x U)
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
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_loop := mcLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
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
                  (cube4 (twoLoopTorusSide M₁ K r))) P_loop (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_loop a_m m ν_dir)) G_s.1)
          atTop (𝓝 0))
    {R_0mp t_0mp v_0mp : ℝ} (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp) (hv_0mp : 0 < v_0mp)
    (f_0mp : SchwartzMap Spacetime4 ℂ)
    (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
    (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0)
    (hrefl_0mp : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.stress2pp 0 1)) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
      v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    {R_w t_w v_w : ℝ} (hR_w : 0 < R_w) (ht_w : 0 < t_w) (hv_w : 0 < v_w)
    (f_w : SchwartzMap Spacetime4 ℂ)
    (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
    (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0)
    (hrefl_weyl : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ₁ := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.curvQuad 0 1 2 3)) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D (.curvQuad 0 1 2 3))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
      let φ₂ := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.curvQuad 0 2 3 1)) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D (.curvQuad 0 2 3 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
      let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
        fun x U ↦ φ₁ x U - φ₂ x U
      v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
          (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re)
    (hSpec_witnesses_reduced :
      ∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩;
         IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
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
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
            ch (embedLoopPoly4D p) f₀ ≠ 0) ∧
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
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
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
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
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
  let P_loop := mcLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G base_renorm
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
  have hloop_props := mcLoopCenteredRenormTower_expect_eq_zero L.carrier F_faith.rep N_lat β_G
    base_renorm
    (fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)))
    (fun m x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    hφ0_mean0
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    goodEvent_cover_to_quotient_schwinger_and_shell_growth F_sc π_G L F_faith hℓ hβc hδ_lo
      hδ_zero K hK_top hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_AF
      hLat_af_ν₀ P_loop β_sc r_loc_sc r_max_sc hr_le_max hr_sc_zero hκ c_amp C_dip B_ψ hCdip hBψ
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
  let renorm' := subseqRenormTower4D P_loop ν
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
        P_loop α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_loop ν α k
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
  have hToBasis_schwinger := toBasis_schwinger_of_lat_eq_mctw L N'_lat a'_lat β'_G φ'_G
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
  have hSO3_sp := so3_scalar_pseudo_of_tensor_sys_mctw sys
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
      euclid_ward_of_lat_symDiv_mctw F_sc L F_faith N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k))
        ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _ hM_shell_ν hward_ν
        m_ord ξ₀ i₀ ν_dir G_s
  have hmean0_all : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G α k 0)) atTop (𝓝 0) := fun α ↦
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hloop_props.1 α (ν k) 0).symm
  have hφ_sc_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N'_lat k))),
      Continuous (φ'_sc β k x) := fun β k x ↦ by
    unfold φ'_sc centredShiftScale
    exact continuous_const.mul ((hψ_cont β (ν k) x).sub continuous_const)
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp)
    (hmean0_all (embedTag4D .pseudoscalar0mp)) hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos
    (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1))
    (hmean0_all (embedTag4D (.stress2pp 0 1))) hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos
    (hν.tendsto_atTop.eventually hrefl_st)).2
  have hMix_symm' : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      renorm'.curvQuadMix j i k l m b a c d' = renorm'.curvQuadMix i j k l m a b c d' ∧
      renorm'.curvQuadMix i j l k m a b d' c = renorm'.curvQuadMix i j k l m a b c d' ∧
      renorm'.curvQuadMix k l i j m c d' a b = renorm'.curvQuadMix i j k l m a b c d' :=
    fun i j k l m a b c d' ↦ hMix_symm i j k l (ν m) a b c d'
  have hCurv_sym := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N'_lat a'_lat
    β'_G φ'_0pp renorm'
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx)) hMix_symm'
    (fun i j k l k_idx ↦ hloop_props.2.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ (hloop_props.2.2.2.2.2 hZ_curv_symm hMix_symm).1 i j k l (ν k_idx))
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign) S_mix hLat_mix
    (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl)
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
  have hExc_weyl := weyl_excited_of_cover_reflPair_diff_pos L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc hφ_sc_cont F_sc.continuous_wilsonPlaq sys hTimeRefl hLat_mix hdiff_ν
    (hmean0_all (embedTag4D (.curvQuad 0 1 2 3)))
    (hmean0_all (embedTag4D (.curvQuad 0 2 3 1)))
    (hCurv_sym.2.1 0 2 3 1) hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos
    (hν.tendsto_atTop.eventually hrefl_weyl)
  obtain ⟨hPoly_exc, hLoop_exc, hDim_unb, hLoc_noether_exc⟩ :=
    hSpec_witnesses_reduced μ hμ S_mix hLat_mix sys hTimeRefl
  have hLoop_orth :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      ∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ),
        ⟪mcGNSVacuum W_sys hpos_sys,
          mcGNSChannelState W_sys hpos_sys (embedLoopPoly4D p) f⟫_ℂ = 0 := fun p f ↦
    ((mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice L.carrier.wilsonPlaq F_sc.wilsonPlaq
      N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
      φ'_sc (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
      S_mix hLat_mix hdiff_ν
      (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      (mcSystemTubeKernel_bridge sys hTimeRefl)
      (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) θ_sign sys.hmc_os.1).1
      (embedLoopPoly4D p) (hmean0_all (embedLoopPoly4D p))).2.2 f
  obtain ⟨q_norm, α_loop, hα_pos, hLoop_up, hLoop_lo⟩ :=
    mcLoopPoly_rescaling_discharges_norm_bounds L.carrier.rep sys (fun _ ↦ rfl) hTimeRefl
      hLoop_orth hLoop_exc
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
  obtain ⟨Q, hQF, hglob1⟩ := buildRescaledClayComplete_mctw
    L F_faith hℓ hβc hδ_lo hδ_zero K hK_top hν hC₀ S hlaws
    (fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop) ho4 hEuclid hgap
    hUrs hc_AF
    (fun ε hε ↦ by
      obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
      exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
        hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩)
    renorm'
    (fun k ↦ hloop_props.2.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hMix_symm i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hloop_props.2.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ (hloop_props.2.2.2.2.2 hZ_curv_symm hMix_symm).1 i j k l (ν k_idx))
    S_mix hLat_mix hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm α_loop hα_pos
    hLoop_up hLoop_lo hDim_unb hLoc_noether_exc r_base hr_base_pos opeBasis offScalarIdentityC
    wilsonC logPower ampBound hWilsonC_power_log_bound _ hOPE_rem
  have hexcl := clayComplete_excludes_cft_ir_scale_and_maxwell_u1 Q
  exact ⟨Q, hQF, hglob1, hexcl.1.1, hexcl.2.1.2⟩

end MasterLayer3BWeld

end

end Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
