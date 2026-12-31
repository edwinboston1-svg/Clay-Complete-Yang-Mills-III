/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Finite-Torus 4D Transverse Lattice Curvature Propagator, `±B`-Symmetrized `O(1 / β)` Quartic
# Saddle Pinch, and IR-Padded Dyadic Octave Weld
# (`Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D`)

Upgrades the Wave-7 `LCPQ` module for full `§9BY`, `§9CJ.1–9`, and `§9CW` Row 8
compliance on top of `Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`:

1. **`LCPQ1` (`centeredBrillouinCoord`, `torusWavevec4D`, `curvSymDiffVec4D`, `curvPlanePolAmp4D`,
   `contCurvModeMat4D`, `latticeCurvModeMat4D`, `latticeTransverseCurvCovMat4D`, `lcpqCellDisp4D`,
   `torusWavevec_brillouin_and_transverse_mode_identities`,
   `latticeTransverseCurvCovMat4D_symm_even_and_psd`,
   `lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff`,
   `discrete_to_continuum_curvCovMat_convergence`):**
   Constructs `latticeTransverseCurvCovMat4D L_pad a_oct z`, proves longitudinal gauge-mode
   annihilation, `O(a_oct^2)` punctured-Brillouin mode convergence, matrix symmetry, `z ↦ -z`
   parity, and `n`-point Bochner PSD, proves fundamental half-period enclosure
   `2 * |lcpqCellDisp4D a₁ x| ≤ L_pad * a₁` (`3 ≤ q_uv`), and restricts `hprop_disc`
   strictly to **lattice cell displacements** `z ∈ a_oct · ℤ^4` inside the **half-period ball**
   `2 * |z| ≤ L_pad * a_oct` (`§9CJ.1–4`) to establish joint `(q_uv, r)` Gaussian Wick Coulomb
   convergence.

2. **`LCPQ2` (`ymExpect4D_smallField_condExpect_pinch`, `even_cosh_tilt_and_prob_ratio_perturb_le`,
   `lcpqSymBoltzmannHaarWeight`, `lcpqSymTwoPointCellProd`,
   `smallField_ball_even_boltzmann_haar_pinch_bounds`,
   `quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate`):**
   Proves the `2 * B_Φ * p_bad` conditional-expectation pinch on `ymExpect4D`, `±`-symmetrized
   `cosh` & probability-ball ratio perturbation, and pure `O(1 / β)` `±B`-symmetrized
   Boltzmann-Haar weight (`0` `1 / √β` cubic term), composes `LCPQ2b.2` + `LCPQ2c` directly into
   a probability-ball saddle expectation pinch (`§9CJ.6`), and upgrades `LCPQ2d.3` to joint
   `(q_uv, r)` quantification with periodic wrap floor `η_wrap_sad q_uv → 0` (`§9CJ.5`).

3. **`LCPQ3` (`paddedOctaveSide`, `instNeZeroPaddedOctaveSide`, `paddedIrOctaveSteps`,
   `lcpqIrVolumeOctaveCorr`, `lcpqRgStepOctaveCorr`,
   `paddedOctave_dyadic_factorization_and_truncation`,
   `lcpq_paddedOctave_master_hLat_af_sc_and_hv_floor_weld`):**
   Eliminates free `M_lat`, `C_oct`, and `aSeq` binders via concrete `lcpqIrVolumeOctaveCorr` and
   `lcpqRgStepOctaveCorr` (`§9CJ.7`), proves general `r`-independent even-side truncation calling
   `LCPQ2a` (`§9CJ.6,8`), and welds `LCPQ1c` + `LCPQ2d.3` + `LCPQ3a` directly into `FOSC3a`
   (`0 < β_sc m`, `0 < cAFCube`, `hLat_af`, `hLat_af_sc`, `hv_floor`).

4. **`LCPQ4` (`lcpq_su2_propagator_and_saddle_checks`, `lcpq_forged_countermodels`):**
   Concrete `SUNGroup 2` & `SUNGroup 3` `Rule 15.6` checks (including non-constant
   `plaqCubeCellField` in `LCPQ2a` and `R_B = 1` in `LCPQ2c`), the exact `§9CJ.1` torus
   periodicity identity, and four compiled countermodels refuting `Forged1`–`Forged4`.

## Classical Attribution (`W = 0`)

Discrete torus Brillouin Fourier analysis, transverse gauge projection, Bochner positive
semi-definiteness of cosine Fourier sums, symmetric exponential `cosh` Taylor bounds, and
geometric RG telescoping carry `W = 0`.

## What this file does not prove

- Half-period lattice Green discretization (`hprop_disc` on `z ∈ a_oct · ℤ^4` with
  `2 * |z| ≤ L_pad * a_oct`) is an explicit hypothesis of `LCPQ1c` and `LCPQ3b`.
- Gauge-fixed small-field measure pushforward to the quadratic Gaussian measure (`hsaddle_sqrt`)
  is an explicit hypothesis of `LCPQ2d` and `LCPQ3b`.
- Joint `(q_uv, r)` step decay on `lcpqIrVolumeOctaveCorr` and `lcpqRgStepOctaveCorr`
  (`hir_rg_step`) is an explicit hypothesis of `LCPQ3b`.
- `(UNB)` is not proved.
- `hoffB` is not proved.
- `hseq` and `hmgf` are not proved.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

/-!
## Section 1 (`LCPQ1`): Finite-Torus 4D Transverse Lattice Curvature Propagator, Symmetry,
Bochner PSD, and Discretization-to-`hprop_uv` Reduction
-/

/-- Centered integer Brillouin coordinate in `[-⌊L_pad / 2⌋, L_pad - 1 - ⌊L_pad / 2⌋]` for
    `c : ZMod L_pad`, mapping `0 ↦ 0` and bounding
    `|centeredBrillouinCoord L_pad c| ≤ L_pad / 2`. -/
def centeredBrillouinCoord (L_pad : ℕ) (c : ZMod L_pad) : ℤ :=
  if 2 * c.val ≤ L_pad then (c.val : ℤ) else (c.val : ℤ) - (L_pad : ℤ)

/-- Physical 4D torus Brillouin wavevector `p_μ = (2 π / (L_pad * a_oct)) * n_μ` associated to
    discrete mode `m : Site4D (cube4 L_pad)`. -/
def torusWavevec4D (L_pad : ℕ) (a_oct : ℝ) (m : Site4D (cube4 L_pad)) : Spacetime4 :=
  fun μ ↦ (2 * Real.pi / ((L_pad : ℝ) * a_oct)) * (centeredBrillouinCoord L_pad (m μ) : ℝ)

/-- Symmetric central-difference lattice derivative symbol `sin(a_oct * p_μ) / a_oct` (`O(a_oct^2)`
    accurate by `CBPB1a`). -/
def curvSymDiffVec4D (a_oct : ℝ) (p : Spacetime4) : Spacetime4 :=
  fun μ ↦ Real.sin (a_oct * p μ) / a_oct

/-- Linearized curvature polarization amplitude `k_μ δ_{ν,τ} - k_ν δ_{μ,τ}` on
    oriented plane
    `a : Fin 6` (`(μ, ν) = planePair4D a`) for gauge polarization `τ : Fin 4`. -/
def curvPlanePolAmp4D (k_vec : Spacetime4) (τ : Fin 4) (a : Fin 6) : ℝ :=
  (if (planePair4D a).2 = τ then k_vec (planePair4D a).1 else 0) -
    (if (planePair4D a).1 = τ then k_vec (planePair4D a).2 else 0)

/-- Continuum `6 × 6` momentum-space Maxwell curvature mode matrix at wavevector
    `p : Spacetime4`. -/
def contCurvModeMat4D (p : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦
    (∑ τ : Fin 4, curvPlanePolAmp4D p τ a * curvPlanePolAmp4D p τ b) / euclidNormSq4 p

/-- Lattice `6 × 6` momentum-space transverse Maxwell curvature mode matrix at spacing `a_oct`
    and wavevector `p : Spacetime4` (vanishing identically at `p = 0` via `0 / 0 = 0`). -/
def latticeCurvModeMat4D (a_oct : ℝ) (p : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦
    (∑ τ : Fin 4,
      curvPlanePolAmp4D (curvSymDiffVec4D a_oct p) τ a *
        curvPlanePolAmp4D (curvSymDiffVec4D a_oct p) τ b) /
      cbpbLatMomSq4D a_oct p

/-- Finite-torus 4D transverse lattice Maxwell curvature `6 × 6` propagator covariance matrix on
    `(ℤ / L_pad ℤ)^4` at spacing `a_oct` and physical separation `z : Spacetime4` (the `m = 0`
    zero-momentum mode vanishes automatically in `latticeCurvModeMat4D`). -/
def latticeTransverseCurvCovMat4D
    (L_pad : ℕ) [NeZero L_pad] (a_oct : ℝ) (z : Spacetime4) : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) •
    ∑ m : Site4D (cube4 L_pad),
      Real.cos (∑ μ : Fin 4, torusWavevec4D L_pad a_oct m μ * z μ) •
        latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct m)

/-- Physical lattice cell displacement `a_oct · (cellIdx(x 0) - cellIdx(x 1)) ∈ a_oct · ℤ^4`
    read by `siteCorr` and `smallFieldCondSiteCorr` (`§9CJ.4`). -/
def lcpqCellDisp4D (a_oct : ℝ) (x : SpacetimeN 2) : Spacetime4 :=
  fun μ ↦ a_oct * ((cellIdx a_oct 2 x 0 μ - cellIdx a_oct 2 x 1 μ : ℤ) : ℝ)

private def polSignIdx (τ : Fin 4) (a : Fin 6) : ℝ × Fin 4 :=
  if (planePair4D a).2 = τ then (1, (planePair4D a).1)
  else if (planePair4D a).1 = τ then (-1, (planePair4D a).2)
  else (0, 0)

private lemma curvPlanePolAmp4D_eq_polSignIdx (k_vec : Spacetime4) (τ : Fin 4) (a : Fin 6) :
    curvPlanePolAmp4D k_vec τ a = (polSignIdx τ a).1 * k_vec (polSignIdx τ a).2 ∧
    |(polSignIdx τ a).1| ≤ 1 := by
  fin_cases a <;> fin_cases τ <;>
    simp [curvPlanePolAmp4D, polSignIdx, planePair4D]

private lemma centeredBrillouinCoord_props
    {L_pad : ℕ} [NeZero L_pad] (c : ZMod L_pad) :
    (centeredBrillouinCoord L_pad c = 0 ↔ c = 0) ∧
    |(centeredBrillouinCoord L_pad c : ℝ)| ≤ (L_pad : ℝ) / 2 := by
  have hL_pos : 0 < L_pad := Nat.pos_of_ne_zero (NeZero.ne L_pad)
  have hlt : c.val < L_pad := ZMod.val_lt c
  constructor
  · constructor
    · intro hz
      unfold centeredBrillouinCoord at hz
      by_cases h2 : 2 * c.val ≤ L_pad
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2)] at hz
        have hc0 : c.val = 0 := by omega
        rw [← ZMod.natCast_zmod_val c, hc0, Nat.cast_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)] at hz
        omega
    · rintro rfl
      unfold centeredBrillouinCoord
      have h0 : (0 : ZMod L_pad).val = 0 := ZMod.val_zero
      rw [h0]
      simp
  · unfold centeredBrillouinCoord
    by_cases h2 : 2 * c.val ≤ L_pad
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2)]
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg c.val)]
      have h2r : (2 : ℝ) * (c.val : ℝ) ≤ (L_pad : ℝ) := by exact_mod_cast h2
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]
      push_cast
      have hgt : (L_pad : ℝ) < 2 * (c.val : ℝ) := by
        have hlt_nat : L_pad < 2 * c.val := by omega
        exact_mod_cast hlt_nat
      have hlt_r : (c.val : ℝ) < (L_pad : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith

private lemma cbpbLatMomSq4D_nonneg (a_oct : ℝ) (p : Spacetime4) :
    0 ≤ cbpbLatMomSq4D a_oct p := by
  unfold cbpbLatMomSq4D
  exact Finset.sum_nonneg fun μ _ ↦ by positivity

private lemma symDiffPair_resolvent_diff_le
    {a_oct : ℝ} (ha : 0 < a_oct) (μ ρ : Fin 4)
    {p : Spacetime4} (hp_pos : 0 < euclidNormSq4 p)
    (hbz : ∀ τ : Fin 4, |p τ| ≤ Real.pi / a_oct) :
    |(curvSymDiffVec4D a_oct p μ * curvSymDiffVec4D a_oct p ρ) / cbpbLatMomSq4D a_oct p -
        (p μ * p ρ) / euclidNormSq4 p| ≤
      (Real.pi ^ 2 / 6) * a_oct ^ 2 * euclidNormSq4 p := by
  have hup : cbpbLatMomSq4D a_oct p ≤ euclidNormSq4 p := by
    unfold cbpbLatMomSq4D euclidNormSq4
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hsq : Real.sin (a_oct * p τ / 2) ^ 2 ≤ (a_oct * p τ / 2) ^ 2 := Real.sin_sq_le_sq
    have hrhs : (4 / a_oct ^ 2) * (a_oct * p τ / 2) ^ 2 = (p τ) ^ 2 := by
      field_simp [ha.ne']; ring
    rw [← hrhs]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hd_nn : 0 ≤ euclidNormSq4 p - cbpbLatMomSq4D a_oct p := sub_nonneg.mpr hup
  have hsin_q : ∀ θ : ℝ, θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4 ≤ Real.sin θ ^ 2 := by
    intro θ
    have hcos_hi : Real.cos (2 * |θ|) ≤
        1 - (2 * |θ|) ^ 2 / 2 + (2 * |θ|) ^ 4 / 24 :=
      Aperanton.SymanzikImprovedPropagator4D.cos_le_quartic_nonneg (by positivity)
    have hsin_abs : Real.sin θ ^ 2 = Real.sin |θ| ^ 2 := by
      rcases le_total 0 θ with hθ | hθ
      · rw [abs_of_nonneg hθ]
      · rw [abs_of_nonpos hθ, Real.sin_neg, neg_sq]
    have hhalf : Real.sin |θ| ^ 2 = 1 / 2 - Real.cos (2 * |θ|) / 2 :=
      Real.sin_sq_eq_half_sub |θ|
    have habs2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    have hp2 : (2 * |θ|) ^ 2 = 4 * θ ^ 2 := by rw [mul_pow, habs2]; ring
    have hp4 : (2 * |θ|) ^ 4 = 16 * θ ^ 4 := by
      calc (2 * |θ|) ^ 4 = ((2 * |θ|) ^ 2) ^ 2 := by ring
        _ = (4 * θ ^ 2) ^ 2 := by rw [hp2]
        _ = 16 * θ ^ 4 := by ring
    rw [hp2, hp4] at hcos_hi
    rw [hsin_abs, hhalf]
    linarith
  have hd_le : euclidNormSq4 p - cbpbLatMomSq4D a_oct p ≤
      (a_oct ^ 2 / 12) * (euclidNormSq4 p) ^ 2 := by
    have hsum4 : euclidNormSq4 p - cbpbLatMomSq4D a_oct p ≤
        (a_oct ^ 2 / 12) * ∑ τ : Fin 4, (p τ) ^ 4 := by
      unfold euclidNormSq4 cbpbLatMomSq4D
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      have hlo := hsin_q (a_oct * p τ / 2)
      have hm := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 4 / a_oct ^ 2)
      have h1 : (4 / a_oct ^ 2) *
          ((a_oct * p τ / 2) ^ 2 - (1 / 3 : ℝ) * (a_oct * p τ / 2) ^ 4) =
          (p τ) ^ 2 - (a_oct ^ 2 / 12) * (p τ) ^ 4 := by field_simp [ha.ne']; ring
      linarith
    have hp4_le : (∑ τ : Fin 4, (p τ) ^ 4) ≤ (euclidNormSq4 p) ^ 2 := by
      unfold euclidNormSq4
      simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (p 0 * p 1), sq_nonneg (p 0 * p 2), sq_nonneg (p 0 * p 3),
        sq_nonneg (p 1 * p 2), sq_nonneg (p 1 * p 3), sq_nonneg (p 2 * p 3)]
    exact hsum4.trans (mul_le_mul_of_nonneg_left hp4_le (by positivity))
  have hcoerc : (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ cbpbLatMomSq4D a_oct p := by
    unfold cbpbLatMomSq4D euclidNormSq4
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hθ_le : |a_oct * p τ / 2| ≤ Real.pi / 2 := by
      have habs : |a_oct * p τ / 2| = a_oct * |p τ| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      have hm := mul_le_mul_of_nonneg_left (hbz τ) ha.le
      rw [mul_div_cancel₀ Real.pi ha.ne'] at hm
      linarith
    have hjord := Real.mul_abs_le_abs_sin hθ_le
    have hsq := pow_le_pow_left₀
      (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) hjord 2
    rw [sq_abs] at hsq
    have hlhs_eq : (4 / a_oct ^ 2) * (2 / Real.pi * |a_oct * p τ / 2|) ^ 2 =
        (4 / Real.pi ^ 2) * (p τ) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp [ha.ne', Real.pi_pos.ne']
    rw [← hlhs_eq]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hlat_pos : 0 < cbpbLatMomSq4D a_oct p :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hp_pos) hcoerc
  set Np := euclidNorm4 p
  have hNp_nn : 0 ≤ Np := Real.sqrt_nonneg _
  have hNp_sq : Np ^ 2 = euclidNormSq4 p := Real.sq_sqrt hp_pos.le
  have hNp4 : Np ^ 4 = (euclidNormSq4 p) ^ 2 := by
    calc Np ^ 4 = (Np ^ 2) ^ 2 := by ring
      _ = (euclidNormSq4 p) ^ 2 := by rw [hNp_sq]
  have hcoord : ∀ τ : Fin 4, |p τ| ≤ Np := fun τ ↦ by
    unfold Np euclidNorm4
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun κ _ ↦ sq_nonneg (p κ)) (Finset.mem_univ τ))
  set A := curvSymDiffVec4D a_oct p μ
  set B := curvSymDiffVec4D a_oct p ρ
  have hA_diff : |A - p μ| ≤ (a_oct ^ 2 / 6) * Np ^ 3 :=
    (centralDiffSinSym_parity_and_cubic_le ha (p μ)).2.2.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hcoord μ) 3) (by positivity))
  have hB_diff : |B - p ρ| ≤ (a_oct ^ 2 / 6) * Np ^ 3 :=
    (centralDiffSinSym_parity_and_cubic_le ha (p ρ)).2.2.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hcoord ρ) 3) (by positivity))
  have hB_abs : |B| ≤ Np := by
    dsimp only [B, curvSymDiffVec4D]
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    have hs : |Real.sin (a_oct * p ρ)| ≤ |a_oct * p ρ| := Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos ha] at hs
    have hm := mul_le_mul_of_nonneg_left (hcoord ρ) ha.le
    linarith
  have hnum_le : |A * B - p μ * p ρ| ≤
      (1 / 3 : ℝ) * a_oct ^ 2 * (euclidNormSq4 p) ^ 2 := by
    have htel : A * B - p μ * p ρ = (A - p μ) * B + p μ * (B - p ρ) := by ring
    rw [htel]
    have ht1 : |(A - p μ) * B| ≤ (1 / 6 : ℝ) * a_oct ^ 2 * Np ^ 4 := by
      rw [abs_mul]
      calc |A - p μ| * |B| ≤ ((a_oct ^ 2 / 6) * Np ^ 3) * Np :=
            mul_le_mul hA_diff hB_abs (abs_nonneg _) (by positivity)
        _ = (1 / 6 : ℝ) * a_oct ^ 2 * Np ^ 4 := by ring
    have ht2 : |p μ * (B - p ρ)| ≤ (1 / 6 : ℝ) * a_oct ^ 2 * Np ^ 4 := by
      rw [abs_mul]
      calc |p μ| * |B - p ρ| ≤ Np * ((a_oct ^ 2 / 6) * Np ^ 3) :=
            mul_le_mul (hcoord μ) hB_diff (abs_nonneg _) hNp_nn
        _ = (1 / 6 : ℝ) * a_oct ^ 2 * Np ^ 4 := by ring
    have ha1 := abs_add_le ((A - p μ) * B) (p μ * (B - p ρ))
    rw [← hNp4]
    linarith
  have hsplit : A * B / cbpbLatMomSq4D a_oct p - (p μ * p ρ) / euclidNormSq4 p =
      (A * B - p μ * p ρ) / cbpbLatMomSq4D a_oct p +
        (p μ * p ρ) * (euclidNormSq4 p - cbpbLatMomSq4D a_oct p) /
          (cbpbLatMomSq4D a_oct p * euclidNormSq4 p) := by
    field_simp [hlat_pos.ne', hp_pos.ne']
    ring
  rw [hsplit]
  have hq1 : |(A * B - p μ * p ρ) / cbpbLatMomSq4D a_oct p| ≤
      (Real.pi ^ 2 / 12) * a_oct ^ 2 * euclidNormSq4 p := by
    rw [abs_div, abs_of_pos hlat_pos]
    calc |A * B - p μ * p ρ| / cbpbLatMomSq4D a_oct p
        ≤ ((1 / 3 : ℝ) * a_oct ^ 2 * (euclidNormSq4 p) ^ 2) /
            ((4 / Real.pi ^ 2) * euclidNormSq4 p) :=
          div_le_div₀ (by positivity) hnum_le
            (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hp_pos) hcoerc
      _ = (Real.pi ^ 2 / 12) * a_oct ^ 2 * euclidNormSq4 p := by
          field_simp [hp_pos.ne', Real.pi_pos.ne']
          ring
  have hpp_le : |p μ * p ρ| ≤ euclidNormSq4 p := by
    rw [abs_mul, ← hNp_sq]
    calc |p μ| * |p ρ| ≤ Np * Np := mul_le_mul (hcoord μ) (hcoord ρ) (abs_nonneg _) hNp_nn
      _ = Np ^ 2 := (sq Np).symm
  have hq2 : |(p μ * p ρ) * (euclidNormSq4 p - cbpbLatMomSq4D a_oct p) /
        (cbpbLatMomSq4D a_oct p * euclidNormSq4 p)| ≤
      (Real.pi ^ 2 / 48) * a_oct ^ 2 * euclidNormSq4 p := by
    rw [abs_div, abs_mul, abs_of_nonneg hd_nn, abs_of_pos (mul_pos hlat_pos hp_pos)]
    have hnum2 : |p μ * p ρ| * (euclidNormSq4 p - cbpbLatMomSq4D a_oct p) ≤
        (a_oct ^ 2 / 12) * (euclidNormSq4 p) ^ 3 := by
      calc |p μ * p ρ| * (euclidNormSq4 p - cbpbLatMomSq4D a_oct p)
          ≤ euclidNormSq4 p * ((a_oct ^ 2 / 12) * (euclidNormSq4 p) ^ 2) :=
            mul_le_mul hpp_le hd_le hd_nn hp_pos.le
        _ = (a_oct ^ 2 / 12) * (euclidNormSq4 p) ^ 3 := by ring
    have hden2 : (4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2 ≤
        cbpbLatMomSq4D a_oct p * euclidNormSq4 p := by
      have hm := mul_le_mul_of_nonneg_right hcoerc hp_pos.le
      linarith [show (4 / Real.pi ^ 2) * euclidNormSq4 p * euclidNormSq4 p =
        (4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2 by ring]
    calc |p μ * p ρ| * (euclidNormSq4 p - cbpbLatMomSq4D a_oct p) /
            (cbpbLatMomSq4D a_oct p * euclidNormSq4 p)
        ≤ ((a_oct ^ 2 / 12) * (euclidNormSq4 p) ^ 3) /
            ((4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2) :=
          div_le_div₀ (by positivity) hnum2
            (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
              (sq_pos_of_pos hp_pos)) hden2
      _ = (Real.pi ^ 2 / 48) * a_oct ^ 2 * euclidNormSq4 p := by
          field_simp [hp_pos.ne', Real.pi_pos.ne']
          ring
  have ha_tot := abs_add_le
    ((A * B - p μ * p ρ) / cbpbLatMomSq4D a_oct p)
    ((p μ * p ρ) * (euclidNormSq4 p - cbpbLatMomSq4D a_oct p) /
      (cbpbLatMomSq4D a_oct p * euclidNormSq4 p))
  have hpi_nn : 0 ≤ Real.pi ^ 2 * a_oct ^ 2 * euclidNormSq4 p := by positivity
  linarith

/-- **`LCPQ1a` (`torusWavevec_brillouin_and_transverse_mode_identities`):**
    Fundamental finite-torus Brillouin and transverse curvature-mode identities (`0` open
    hypotheses):
    1. For `[NeZero L_pad]` and `0 < a_oct`, `m = 0 ↔ euclidNormSq4 (torusWavevec4D L_pad a_oct m)
       = 0`, `latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct 0) = 0`, and every `m ≠ 0`
       lies in `[-π / a_oct, π / a_oct]^4` with
       `(4 / π^2) * |p_m|^2 ≤ cbpbLatMomSq4D a_oct p_m` (`> 0`).
    2. **Exact Transverse Gauge Projection (`W = 0`):**
       `∑_τ curvPlanePolAmp4D k_vec τ a * k_vec τ
       = 0` identically for every `k_vec : Spacetime4` and `a : Fin 6`.
    3. **Non-Asymptotic `O(a_oct^2)` Mode-Matrix Convergence:** across the punctured Brillouin zone
       (`0 < euclidNormSq4 p`, `∀ τ, |p τ| ≤ π / a_oct`), `(4 / π^2) * |p|^2 ≤
       cbpbLatMomSq4D a_oct p` and every `(a, b) : Fin 6 × Fin 6` entry of
       `latticeCurvModeMat4D a_oct p` approximates `contCurvModeMat4D p` within
       `(2 * π^2 / 3) * a_oct^2 * euclidNormSq4 p`. -/
theorem torusWavevec_brillouin_and_transverse_mode_identities :
    (∀ {L_pad : ℕ} [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct 0) = 0 ∧
      (∀ m : Site4D (cube4 L_pad),
        (m = 0 ↔ euclidNormSq4 (torusWavevec4D L_pad a_oct m) = 0) ∧
        (∀ τ : Fin 4, |torusWavevec4D L_pad a_oct m τ| ≤ Real.pi / a_oct) ∧
        (m ≠ 0 → 0 < cbpbLatMomSq4D a_oct (torusWavevec4D L_pad a_oct m)))) ∧
    (∀ (k_vec : Spacetime4) (a : Fin 6),
      ∑ τ : Fin 4, curvPlanePolAmp4D k_vec τ a * k_vec τ = 0) ∧
    (∀ {a_oct : ℝ}, 0 < a_oct → ∀ {p : Spacetime4},
      0 < euclidNormSq4 p →
      (∀ τ : Fin 4, |p τ| ≤ Real.pi / a_oct) →
      (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ cbpbLatMomSq4D a_oct p ∧
      ∀ a b : Fin 6,
        |latticeCurvModeMat4D a_oct p a b - contCurvModeMat4D p a b| ≤
          (2 * Real.pi ^ 2 / 3) * a_oct ^ 2 * euclidNormSq4 p) := by
  refine ⟨fun {L_pad} _ {a_oct} ha ↦ ?_, fun k_vec a ↦ ?_,
    fun {a_oct} ha {p} hp_pos hbz ↦ ?_⟩
  · have hL_pos : (0 : ℝ) < (L_pad : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L_pad))
    have hpref_pos : 0 < 2 * Real.pi / ((L_pad : ℝ) * a_oct) := by positivity
    have hw0 : torusWavevec4D L_pad a_oct 0 = 0 := by
      funext μ
      unfold torusWavevec4D
      have hc0 : centeredBrillouinCoord L_pad ((0 : Site4D (cube4 L_pad)) μ) = 0 :=
        (centeredBrillouinCoord_props (0 : ZMod L_pad)).1.mpr rfl
      rw [hc0, Int.cast_zero, mul_zero]
      rfl
    have hmat0 : latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct 0) = 0 := by
      rw [hw0]
      ext a b
      unfold latticeCurvModeMat4D cbpbLatMomSq4D curvSymDiffVec4D curvPlanePolAmp4D
      simp
    refine ⟨hmat0, fun m ↦ ?_⟩
    have hbz_m : ∀ τ : Fin 4, |torusWavevec4D L_pad a_oct m τ| ≤ Real.pi / a_oct := by
      intro τ
      unfold torusWavevec4D
      rw [abs_mul, abs_of_pos hpref_pos]
      have hb := (centeredBrillouinCoord_props (m τ)).2
      calc (2 * Real.pi / ((L_pad : ℝ) * a_oct)) * |(centeredBrillouinCoord L_pad (m τ) : ℝ)|
          ≤ (2 * Real.pi / ((L_pad : ℝ) * a_oct)) * ((L_pad : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hb hpref_pos.le
        _ = Real.pi / a_oct := by field_simp [hL_pos.ne', ha.ne']
    have hiff : m = 0 ↔ euclidNormSq4 (torusWavevec4D L_pad a_oct m) = 0 := by
      constructor
      · rintro rfl
        rw [hw0]
        unfold euclidNormSq4
        simp
      · intro hsq0
        funext μ
        have hterm0 : (torusWavevec4D L_pad a_oct m μ) ^ 2 = 0 :=
          le_antisymm
            ((Finset.single_le_sum (fun τ _ ↦ sq_nonneg _) (Finset.mem_univ μ)).trans_eq hsq0)
            (sq_nonneg _)
        have hwμ : torusWavevec4D L_pad a_oct m μ = 0 := sq_eq_zero_iff.mp hterm0
        unfold torusWavevec4D at hwμ
        have hc_real : (centeredBrillouinCoord L_pad (m μ) : ℝ) = 0 :=
          (mul_eq_zero.mp hwμ).resolve_left hpref_pos.ne'
        have hc_int : centeredBrillouinCoord L_pad (m μ) = 0 := by exact_mod_cast hc_real
        exact (centeredBrillouinCoord_props (m μ)).1.mp hc_int
    refine ⟨hiff, hbz_m, fun hm_ne ↦ ?_⟩
    have hp_pos : 0 < euclidNormSq4 (torusWavevec4D L_pad a_oct m) := by
      have hnn : 0 ≤ euclidNormSq4 (torusWavevec4D L_pad a_oct m) :=
        Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
      exact lt_of_le_of_ne hnn fun h0 ↦ hm_ne (hiff.mpr h0.symm)
    have hcoerc : (4 / Real.pi ^ 2) * euclidNormSq4 (torusWavevec4D L_pad a_oct m) ≤
        cbpbLatMomSq4D a_oct (torusWavevec4D L_pad a_oct m) := by
      unfold cbpbLatMomSq4D euclidNormSq4
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      have hθ_le : |a_oct * torusWavevec4D L_pad a_oct m μ / 2| ≤ Real.pi / 2 := by
        have habs : |a_oct * torusWavevec4D L_pad a_oct m μ / 2| =
            a_oct * |torusWavevec4D L_pad a_oct m μ| / 2 := by
          rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [habs]
        have hm := mul_le_mul_of_nonneg_left (hbz_m μ) ha.le
        rw [mul_div_cancel₀ Real.pi ha.ne'] at hm
        linarith
      have hjord := Real.mul_abs_le_abs_sin hθ_le
      have hsq := pow_le_pow_left₀
        (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) hjord 2
      rw [sq_abs] at hsq
      have hlhs_eq : (4 / a_oct ^ 2) *
          (2 / Real.pi * |a_oct * torusWavevec4D L_pad a_oct m μ / 2|) ^ 2 =
          (4 / Real.pi ^ 2) * (torusWavevec4D L_pad a_oct m μ) ^ 2 := by
        rw [mul_pow, sq_abs]
        field_simp [ha.ne', Real.pi_pos.ne']
      rw [← hlhs_eq]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact lt_of_lt_of_le
      (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hp_pos) hcoerc
  · rw [Fin.sum_univ_four]
    fin_cases a <;>
      (unfold curvPlanePolAmp4D planePair4D; norm_num; ring)
  · have hcoerc : (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ cbpbLatMomSq4D a_oct p := by
      unfold cbpbLatMomSq4D euclidNormSq4
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      have hθ_le : |a_oct * p τ / 2| ≤ Real.pi / 2 := by
        have habs : |a_oct * p τ / 2| = a_oct * |p τ| / 2 := by
          rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [habs]
        have hm := mul_le_mul_of_nonneg_left (hbz τ) ha.le
        rw [mul_div_cancel₀ Real.pi ha.ne'] at hm
        linarith
      have hjord := Real.mul_abs_le_abs_sin hθ_le
      have hsq := pow_le_pow_left₀
        (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) hjord 2
      rw [sq_abs] at hsq
      have hlhs_eq : (4 / a_oct ^ 2) * (2 / Real.pi * |a_oct * p τ / 2|) ^ 2 =
          (4 / Real.pi ^ 2) * (p τ) ^ 2 := by
        rw [mul_pow, sq_abs]
        field_simp [ha.ne', Real.pi_pos.ne']
      rw [← hlhs_eq]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    refine ⟨hcoerc, fun a b ↦ ?_⟩
    unfold latticeCurvModeMat4D contCurvModeMat4D
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    set g_τ : Fin 4 → ℝ := fun τ ↦
      curvPlanePolAmp4D (curvSymDiffVec4D a_oct p) τ a *
          curvPlanePolAmp4D (curvSymDiffVec4D a_oct p) τ b /
          cbpbLatMomSq4D a_oct p -
        curvPlanePolAmp4D p τ a * curvPlanePolAmp4D p τ b / euclidNormSq4 p
    calc |∑ τ : Fin 4, g_τ τ|
        ≤ ∑ τ : Fin 4, |g_τ τ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ : Fin 4, (Real.pi ^ 2 / 6) * a_oct ^ 2 * euclidNormSq4 p := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          dsimp only [g_τ]
          obtain ⟨h1a, hsa⟩ := curvPlanePolAmp4D_eq_polSignIdx
            (curvSymDiffVec4D a_oct p) τ a
          obtain ⟨h1b, hsb⟩ := curvPlanePolAmp4D_eq_polSignIdx
            (curvSymDiffVec4D a_oct p) τ b
          obtain ⟨h2a, _⟩ := curvPlanePolAmp4D_eq_polSignIdx p τ a
          obtain ⟨h2b, _⟩ := curvPlanePolAmp4D_eq_polSignIdx p τ b
          rw [h1a, h1b, h2a, h2b]
          set s_ab := (polSignIdx τ a).1 * (polSignIdx τ b).1
          set μ := (polSignIdx τ a).2
          set ρ := (polSignIdx τ b).2
          have hrew : (polSignIdx τ a).1 * curvSymDiffVec4D a_oct p μ *
                ((polSignIdx τ b).1 * curvSymDiffVec4D a_oct p ρ) /
                cbpbLatMomSq4D a_oct p -
              (polSignIdx τ a).1 * p μ * ((polSignIdx τ b).1 * p ρ) /
                euclidNormSq4 p =
              s_ab *
                ((curvSymDiffVec4D a_oct p μ * curvSymDiffVec4D a_oct p ρ) /
                    cbpbLatMomSq4D a_oct p -
                  (p μ * p ρ) / euclidNormSq4 p) := by
            dsimp only [s_ab]; ring
          rw [hrew, abs_mul]
          have hs_le1 : |s_ab| ≤ 1 := by
            dsimp only [s_ab]
            rw [abs_mul]
            calc |(polSignIdx τ a).1| * |(polSignIdx τ b).1|
                ≤ 1 * 1 := mul_le_mul hsa hsb (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hpair := symDiffPair_resolvent_diff_le ha μ ρ hp_pos hbz
          calc |s_ab| *
                |(curvSymDiffVec4D a_oct p μ * curvSymDiffVec4D a_oct p ρ) /
                    cbpbLatMomSq4D a_oct p -
                  (p μ * p ρ) / euclidNormSq4 p|
              ≤ 1 * ((Real.pi ^ 2 / 6) * a_oct ^ 2 * euclidNormSq4 p) :=
                mul_le_mul hs_le1 hpair (abs_nonneg _) zero_le_one
            _ = (Real.pi ^ 2 / 6) * a_oct ^ 2 * euclidNormSq4 p := one_mul _
      _ = (2 * Real.pi ^ 2 / 3) * a_oct ^ 2 * euclidNormSq4 p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **`LCPQ1b` (`latticeTransverseCurvCovMat4D_symm_even_and_psd`):**
    Exact matrix symmetry, reflection parity `z ↦ -z`, coincidence non-negativity, and `n`-point
    Bochner positive semi-definiteness of `latticeTransverseCurvCovMat4D` (`0` open hypotheses). -/
theorem latticeTransverseCurvCovMat4D_symm_even_and_psd
    (L_pad : ℕ) [NeZero L_pad] (a_oct : ℝ) :
    (∀ z : Spacetime4,
      (latticeTransverseCurvCovMat4D L_pad a_oct z).transpose =
        latticeTransverseCurvCovMat4D L_pad a_oct z ∧
      latticeTransverseCurvCovMat4D L_pad a_oct (-z) =
        latticeTransverseCurvCovMat4D L_pad a_oct z) ∧
    (∀ v : Fin 6 → ℝ,
      0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
        v a * latticeTransverseCurvCovMat4D L_pad a_oct 0 a b * v b) ∧
    (∀ (n : ℕ) (pts : Fin n → Spacetime4) (weights : Fin n → Fin 6 → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 6, ∑ b : Fin 6,
        weights i a *
          latticeTransverseCurvCovMat4D L_pad a_oct (pts i - pts j) a b *
          weights j b) := by
  have hboch : ∀ (n : ℕ) (pts : Fin n → Spacetime4) (weights : Fin n → Fin 6 → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 6, ∑ b : Fin 6,
        weights i a *
          latticeTransverseCurvCovMat4D L_pad a_oct (pts i - pts j) a b *
          weights j b := by
    intro n pts weights
    have hpref_nn : 0 ≤ (1 / ((L_pad : ℝ) * a_oct)) ^ 4 := by
      have hsq : (1 / ((L_pad : ℝ) * a_oct)) ^ 4 =
          ((1 / ((L_pad : ℝ) * a_oct)) ^ 2) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
    have hexp_sum :
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 6, ∑ b : Fin 6,
          weights i a *
            latticeTransverseCurvCovMat4D L_pad a_oct (pts i - pts j) a b *
            weights j b) =
        ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
          ∑ m : Site4D (cube4 L_pad),
            (∑ τ : Fin 4,
              ((∑ i : Fin n,
                  (∑ a : Fin 6,
                    weights i a *
                      curvPlanePolAmp4D
                        (curvSymDiffVec4D a_oct (torusWavevec4D L_pad a_oct m)) τ a) *
                    Real.cos (∑ μ : Fin 4, torusWavevec4D L_pad a_oct m μ * pts i μ)) ^ 2 +
                (∑ i : Fin n,
                  (∑ a : Fin 6,
                    weights i a *
                      curvPlanePolAmp4D
                        (curvSymDiffVec4D a_oct (torusWavevec4D L_pad a_oct m)) τ a) *
                    Real.sin (∑ μ : Fin 4, torusWavevec4D L_pad a_oct m μ * pts i μ)) ^ 2)) /
              cbpbLatMomSq4D a_oct (torusWavevec4D L_pad a_oct m) := by
      have h1 : ∀ (i j : Fin n) (a b : Fin 6),
          weights i a *
              latticeTransverseCurvCovMat4D L_pad a_oct (pts i - pts j) a b *
              weights j b =
            ((1 / ((L_pad : ℝ) * a_oct)) ^ 4) *
              ∑ m : Site4D (cube4 L_pad),
                (weights i a * weights j b *
                  Real.cos
                    (∑ μ : Fin 4,
                      torusWavevec4D L_pad a_oct m μ * (pts i - pts j) μ) *
                  latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct m) a b) := by
        intro i j a b
        unfold latticeTransverseCurvCovMat4D
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hswap2 : ∀ f : Fin n → Fin n → Site4D (cube4 L_pad) → ℝ,
          (∑ j : Fin n, ∑ i : Fin n, ∑ m : Site4D (cube4 L_pad), f i j m) =
            ∑ m : Site4D (cube4 L_pad), ∑ i : Fin n, ∑ j : Fin n, f i j m := by
        intro f
        calc (∑ j : Fin n, ∑ i : Fin n, ∑ m : Site4D (cube4 L_pad), f i j m)
            = ∑ j : Fin n, ∑ m : Site4D (cube4 L_pad), ∑ i : Fin n, f i j m :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ m : Site4D (cube4 L_pad), ∑ j : Fin n, ∑ i : Fin n, f i j m :=
              Finset.sum_comm
          _ = ∑ m : Site4D (cube4 L_pad), ∑ i : Fin n, ∑ j : Fin n, f i j m :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hpush_m : ∀ (i j : Fin n),
          (∑ a : Fin 6, ∑ b : Fin 6, ∑ m : Site4D (cube4 L_pad),
            weights i a * weights j b *
              Real.cos (∑ μ : Fin 4, torusWavevec4D L_pad a_oct m μ * (pts i - pts j) μ) *
              latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct m) a b) =
          ∑ m : Site4D (cube4 L_pad), ∑ a : Fin 6, ∑ b : Fin 6,
            weights i a * weights j b *
              Real.cos (∑ μ : Fin 4, torusWavevec4D L_pad a_oct m μ * (pts i - pts j) μ) *
              latticeCurvModeMat4D a_oct (torusWavevec4D L_pad a_oct m) a b := by
        intro i j
        calc (∑ a : Fin 6, ∑ b : Fin 6, ∑ m : Site4D (cube4 L_pad), _)
            = ∑ a : Fin 6, ∑ m : Site4D (cube4 L_pad), ∑ b : Fin 6, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ m : Site4D (cube4 L_pad), ∑ a : Fin 6, ∑ b : Fin 6, _ :=
              Finset.sum_comm
      simp_rw [hpush_m]
      rw [hswap2]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      set p_m := torusWavevec4D L_pad a_oct m
      set k_m := curvSymDiffVec4D a_oct p_m
      set D_m := cbpbLatMomSq4D a_oct p_m
      set θ : Fin n → ℝ := fun i ↦ ∑ μ : Fin 4, p_m μ * pts i μ
      set A : Fin 4 → Fin n → ℝ := fun τ i ↦
        ∑ a : Fin 6, weights i a * curvPlanePolAmp4D k_m τ a
      have hcos_ij : ∀ i j : Fin n,
          Real.cos (∑ μ : Fin 4, p_m μ * (pts i - pts j) μ) =
            Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) := by
        intro i j
        have hsub : (∑ μ : Fin 4, p_m μ * (pts i - pts j) μ) = θ i - θ j := by
          dsimp only [θ]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun μ _ ↦ by
            simp only [Pi.sub_apply]; ring
        rw [hsub, Real.cos_sub]
      have hab_sum : ∀ i j : Fin n,
          (∑ a : Fin 6, ∑ b : Fin 6,
            weights i a * weights j b *
              Real.cos (∑ μ : Fin 4, p_m μ * (pts i - pts j) μ) *
              latticeCurvModeMat4D a_oct p_m a b) =
          (∑ τ : Fin 4,
            A τ i * A τ j *
              (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j))) / D_m := by
        intro i j
        rw [hcos_ij i j]
        unfold latticeCurvModeMat4D
        change (∑ a : Fin 6, ∑ b : Fin 6,
          weights i a * weights j b *
            (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) *
            ((∑ τ : Fin 4, curvPlanePolAmp4D k_m τ a * curvPlanePolAmp4D k_m τ b) / D_m)) = _
        have hdiv_pull : ∀ a b : Fin 6,
            weights i a * weights j b *
              (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) *
              ((∑ τ : Fin 4, curvPlanePolAmp4D k_m τ a * curvPlanePolAmp4D k_m τ b) / D_m) =
            (∑ τ : Fin 4,
              (weights i a * curvPlanePolAmp4D k_m τ a) *
                (weights j b * curvPlanePolAmp4D k_m τ b) *
                (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j))) / D_m := by
          intro a b
          rw [← mul_div_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun τ _ ↦ by ring
        simp_rw [hdiv_pull, ← Finset.sum_div]
        congr 1
        have hcomm_ab :
            (∑ a : Fin 6, ∑ b : Fin 6, ∑ τ : Fin 4,
              (weights i a * curvPlanePolAmp4D k_m τ a) *
                (weights j b * curvPlanePolAmp4D k_m τ b) *
                (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j))) =
            ∑ τ : Fin 4, ∑ a : Fin 6, ∑ b : Fin 6,
              (weights i a * curvPlanePolAmp4D k_m τ a) *
                (weights j b * curvPlanePolAmp4D k_m τ b) *
                (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) := by
          calc (∑ a : Fin 6, ∑ b : Fin 6, ∑ τ : Fin 4, _)
              = ∑ a : Fin 6, ∑ τ : Fin 4, ∑ b : Fin 6, _ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ τ : Fin 4, ∑ a : Fin 6, ∑ b : Fin 6, _ :=
                Finset.sum_comm
        rw [hcomm_ab]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only [A]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hab_sum, ← Finset.sum_div]
      congr 1
      have hcomm_ij :
          (∑ i : Fin n, ∑ j : Fin n, ∑ τ : Fin 4,
            A τ i * A τ j *
              (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j))) =
          ∑ τ : Fin 4, ∑ i : Fin n, ∑ j : Fin n,
            A τ i * A τ j *
              (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) := by
        calc (∑ i : Fin n, ∑ j : Fin n, ∑ τ : Fin 4, _)
            = ∑ i : Fin n, ∑ τ : Fin 4, ∑ j : Fin n, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ τ : Fin 4, ∑ i : Fin n, ∑ j : Fin n, _ :=
              Finset.sum_comm
      rw [hcomm_ij]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hsq_split : ∀ i j : Fin n,
          A τ i * A τ j *
            (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) =
            (A τ i * Real.cos (θ i)) * (A τ j * Real.cos (θ j)) +
              (A τ i * Real.sin (θ i)) * (A τ j * Real.sin (θ j)) := fun _ _ ↦ by ring
      simp_rw [hsq_split, Finset.sum_add_distrib]
      have hprod_sq : ∀ g : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n, g i * g j) = (∑ i : Fin n, g i) ^ 2 := by
        intro g
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hprod_sq (fun i ↦ A τ i * Real.cos (θ i)),
        hprod_sq (fun i ↦ A τ i * Real.sin (θ i))]
    rw [hexp_sum]
    refine mul_nonneg hpref_nn (Finset.sum_nonneg fun m _ ↦ ?_)
    exact div_nonneg
      (Finset.sum_nonneg fun τ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (cbpbLatMomSq4D_nonneg a_oct _)
  refine ⟨fun z ↦ ⟨?_, ?_⟩, fun v ↦ ?_, hboch⟩
  · ext a b
    unfold latticeTransverseCurvCovMat4D
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    unfold latticeCurvModeMat4D
    congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
  · ext a b
    unfold latticeTransverseCurvCovMat4D
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, Real.cos_neg]
  · have h1 := hboch 1 (fun _ ↦ 0) (fun _ ↦ v)
    simpa only [Fin.sum_univ_one, sub_self] using h1

private lemma tendsto_const_div_pow_atTop
    {γ : ℝ} (hγ : 1 < γ) (C : ℝ) :
    Tendsto (fun q : ℕ ↦ C / γ ^ q) atTop (𝓝 0) := by
  have hinv_lt : |1 / γ| < 1 := by
    have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
    rw [abs_of_pos (one_div_pos.mpr hγ_pos), div_lt_one hγ_pos]
    exact hγ
  have hpow0 : Tendsto (fun q : ℕ ↦ (1 / γ) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt
  have hmul := hpow0.const_mul C
  rw [mul_zero] at hmul
  refine hmul.congr fun q ↦ ?_
  rw [_root_.one_div_pow, mul_one_div]

private lemma lcpq_euclidNorm4_triangle (u v : Spacetime4) :
    euclidNorm4 (u + v) ≤ euclidNorm4 u + euclidNorm4 v ∧
    |euclidNorm4 u - euclidNorm4 v| ≤ euclidNorm4 (u - v) := by
  have htri : ∀ a b : Spacetime4, euclidNorm4 (a + b) ≤ euclidNorm4 a + euclidNorm4 b := by
    intro a b
    have hdot : ∑ μ : Fin 4, a μ * b μ ≤ euclidNorm4 a * euclidNorm4 b := by
      have h1 : ∑ μ : Fin 4, a μ * b μ ≤ ∑ μ : Fin 4, |a μ| * |b μ| :=
        Finset.sum_le_sum fun μ _ ↦ by
          rw [← abs_mul]; exact le_abs_self (a μ * b μ)
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun μ : Fin 4 ↦ |a μ|) (fun μ : Fin 4 ↦ |b μ|)
      simp_rw [sq_abs] at hsq
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrt
      exact h1.trans hrt
    have hexp : euclidNormSq4 (a + b) =
        euclidNormSq4 a + 2 * (∑ μ : Fin 4, a μ * b μ) + euclidNormSq4 b := by
      unfold euclidNormSq4
      simp only [Pi.add_apply]
      have hlin : (∑ μ : Fin 4, (a μ + b μ) ^ 2) =
          ∑ μ : Fin 4, ((a μ) ^ 2 + 2 * (a μ * b μ) + (b μ) ^ 2) :=
        Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [hlin, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha2 : (euclidNorm4 a) ^ 2 = euclidNormSq4 a :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hb2 : (euclidNorm4 b) ^ 2 = euclidNormSq4 b :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_nn : 0 ≤ euclidNorm4 a + euclidNorm4 b :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_le : euclidNormSq4 (a + b) ≤ (euclidNorm4 a + euclidNorm4 b) ^ 2 := by
      nlinarith [hexp, hdot, ha2, hb2]
    unfold euclidNorm4
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hsum_nn)
  refine ⟨htri u v, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := htri v (u - v)
    have hveq : v + (u - v) = u := funext fun μ ↦ by simp
    have hneg : euclidNorm4 (v - u) = euclidNorm4 (u - v) := by
      unfold euclidNorm4 euclidNormSq4
      congr 1
      exact Finset.sum_congr rfl fun μ _ ↦ by simp only [Pi.sub_apply]; ring
    rw [hveq] at h
    have h2 := htri u (v - u)
    have hueq : u + (v - u) = v := funext fun μ ↦ by simp
    rw [hueq, hneg] at h2
    linarith
  · have h := htri v (u - v)
    have hveq : v + (u - v) = u := funext fun μ ↦ by simp
    rw [hveq] at h
    linarith

/-- **`LCPQ1c-0` (`lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff`):**
    Exact cell-displacement discretization properties (`§9CJ.1–4`, `0` open hypotheses):
    1. `lcpqCellDisp4D a_oct x` lies in `a_oct · ℤ^4`, with coordinate error `≤ a_oct` and
       Euclidean error `≤ 2 * a_oct` from `x 0 - x 1`.
    2. Along `s₁ = movingOctaveSel ℓ_conf M₁ q_uv r` for `3 ≤ q_uv`, `4 * δ ≤ r`, and
       **every** IR padding `k_ir : ℕ` on `L_pad = fixedOctaveSide M₁ (q_uv + k_ir)`,
       `z_lat := lcpqCellDisp4D a₁ x` satisfies `0 < euclidNormSq4 z_lat`,
       `r / 4 ≤ |z_lat| ≤ 2 * r`, fundamental half-period enclosure
       `2 * euclidNorm4 z_lat ≤ L_pad * a₁` (`∀ μ, |z_lat μ| ≤ L_pad * a₁ / 2`), and
       `r ^ 8 * |1 / |z_lat| ^ 8 - 1 / |x 0 - x 1| ^ 8| ≤ (2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv`. -/
theorem lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff :
    (∀ (a_oct : ℝ) (x : SpacetimeN 2),
      ∃ n : Fin 4 → ℤ, lcpqCellDisp4D a_oct x = fun μ ↦ a_oct * (n μ : ℝ)) ∧
    (∀ {a_oct : ℝ}, 0 < a_oct → ∀ x : SpacetimeN 2,
      (∀ μ : Fin 4, |lcpqCellDisp4D a_oct x μ - (x 0 - x 1) μ| ≤ a_oct) ∧
      euclidNorm4 (lcpqCellDisp4D a_oct x - (x 0 - x 1)) ≤ 2 * a_oct) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁] {q_uv : ℕ}, 3 ≤ q_uv → ∀ (k_ir : ℕ),
      ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        0 < euclidNormSq4
            (lcpqCellDisp4D
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ∧
          r / 4 ≤ euclidNorm4
            (lcpqCellDisp4D
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ∧
          euclidNorm4
            (lcpqCellDisp4D
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ≤
              2 * r ∧
          2 * euclidNorm4
              (lcpqCellDisp4D
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) ≤
            (fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
              twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r) ∧
          (∀ μ : Fin 4,
            |lcpqCellDisp4D
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x μ| ≤
              (fixedOctaveSide M₁ (q_uv + k_ir) : ℝ) *
                twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r) / 2) ∧
          r ^ 8 *
              |1 / (euclidNorm4
                  (lcpqCellDisp4D
                    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) ^ 8 -
                1 / (euclidNorm4 (x 0 - x 1)) ^ 8| ≤
            (2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv) := by
  have hcell_err : ∀ {a_oct : ℝ}, 0 < a_oct → ∀ x : SpacetimeN 2,
      (∀ μ : Fin 4, |lcpqCellDisp4D a_oct x μ - (x 0 - x 1) μ| ≤ a_oct) ∧
      euclidNorm4 (lcpqCellDisp4D a_oct x - (x 0 - x 1)) ≤ 2 * a_oct := by
    intro a_oct ha x
    have hcoord : ∀ μ : Fin 4, |lcpqCellDisp4D a_oct x μ - (x 0 - x 1) μ| ≤ a_oct := by
      intro μ
      set u₀ := x 0 μ / a_oct
      set u₁ := x 1 μ / a_oct
      have h0_le : (⌊u₀⌋ : ℝ) ≤ u₀ := Int.floor_le u₀
      have h0_gt : u₀ - 1 < (⌊u₀⌋ : ℝ) := Int.sub_one_lt_floor u₀
      have h1_le : (⌊u₁⌋ : ℝ) ≤ u₁ := Int.floor_le u₁
      have h1_gt : u₁ - 1 < (⌊u₁⌋ : ℝ) := Int.sub_one_lt_floor u₁
      set q := ((⌊u₀⌋ : ℝ) - (⌊u₁⌋ : ℝ)) - (u₀ - u₁)
      have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : lcpqCellDisp4D a_oct x μ - (x 0 - x 1) μ = a_oct * q := by
        unfold lcpqCellDisp4D cellIdx
        dsimp only [q, u₀, u₁, Pi.sub_apply]
        push_cast
        field_simp [ha.ne']
      rw [heq, abs_mul, abs_of_pos ha]
      calc a_oct * |q| ≤ a_oct * 1 := mul_le_mul_of_nonneg_left hq_abs ha.le
        _ = a_oct := mul_one a_oct
    refine ⟨hcoord, ?_⟩
    have hsq_le : euclidNormSq4 (lcpqCellDisp4D a_oct x - (x 0 - x 1)) ≤ (2 * a_oct) ^ 2 := by
      unfold euclidNormSq4
      calc (∑ μ : Fin 4, (lcpqCellDisp4D a_oct x - (x 0 - x 1)) μ ^ 2)
          ≤ ∑ _μ : Fin 4, a_oct ^ 2 := by
            refine Finset.sum_le_sum fun μ _ ↦ ?_
            simp only [Pi.sub_apply]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord μ) 2
        _ = (2 * a_oct) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    unfold euclidNorm4
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨fun a_oct x ↦ ⟨fun μ ↦ cellIdx a_oct 2 x 0 μ - cellIdx a_oct 2 x 1 μ, rfl⟩,
    hcell_err,
    fun {ℓ_conf} hℓ {M₁} _ {q_uv} hq3 k_ir {r} hr_pos hr_cap {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  set L_pad := fixedOctaveSide M₁ (q_uv + k_ir)
  set z_lat := lcpqCellDisp4D a₁ x
  set z_real := x 0 - x 1
  have ha₁_pos : 0 < a₁ := by unfold a₁ twoLoopSpacing dyadicConfBase; positivity
  have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap
  have ha₁_hi : a₁ ≤ r / (2 : ℝ) ^ q_uv := hwin.2.2.1
  have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ q_uv := by
    have hnat : 2 ^ 3 ≤ 2 ^ q_uv := Nat.pow_le_pow_right zero_lt_two hq3
    have hcast : ((2 ^ 3 : ℕ) : ℝ) ≤ ((2 ^ q_uv : ℕ) : ℝ) := by exact_mod_cast hnat
    norm_num at hcast
    exact hcast
  have h2a₁_le : 2 * a₁ ≤ r / 4 := by
    have h1 : a₁ ≤ r / 8 :=
      ha₁_hi.trans (div_le_div_of_nonneg_left hr_pos.le (by norm_num) hpow8)
    linarith
  have herr := (hcell_err ha₁_pos x).2
  have hrev := (lcpq_euclidNorm4_triangle z_lat z_real).2
  have hdiff_norm : |euclidNorm4 z_lat - euclidNorm4 z_real| ≤ 2 * a₁ := hrev.trans herr
  have hbox := fixedOctave_physicalBox_and_torusImage_bounds
    (M₁ := M₁) hℓ q_uv k_ir hr_pos hr_cap
  have hL_lo : 4 * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r < (L_pad : ℝ) * a₁ := hbox.2.1
  obtain ⟨hzr_lo, hzr_hi⟩ := (hbox.2.2.2 hδ h4δ x hx0 hx1).1
  have hzl_lo : r / 4 ≤ euclidNorm4 z_lat := by
    linarith [(abs_le.mp hdiff_norm).1, h2a₁_le, hzr_lo]
  have hzl_hi : euclidNorm4 z_lat ≤ 2 * r := by
    linarith [(abs_le.mp hdiff_norm).2, h2a₁_le, hzr_hi]
  have hzl_pos : 0 < euclidNorm4 z_lat := lt_of_lt_of_le (by positivity) hzl_lo
  have hzl_sq_pos : 0 < euclidNormSq4 z_lat := by
    by_contra hnot
    have h0 : euclidNormSq4 z_lat = 0 :=
      le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun μ _ ↦ sq_nonneg _)
    unfold euclidNorm4 at hzl_pos
    rw [h0, Real.sqrt_zero] at hzl_pos
    exact lt_irrefl 0 hzl_pos
  have hhalf_per : 2 * euclidNorm4 z_lat ≤ (L_pad : ℝ) * a₁ := by
    have hM₁_r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have hk_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k_ir := one_le_pow₀ one_le_two
    have hm1 : 4 * 1 * 1 * r ≤ 4 * (2 : ℝ) ^ k_ir * (M₁ : ℝ) * r :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hk_ge1 (by norm_num)) hM₁_r
          zero_le_one (by positivity)) hr_pos.le
    linarith
  have hcoord_half : ∀ μ : Fin 4, |z_lat μ| ≤ (L_pad : ℝ) * a₁ / 2 := by
    intro μ
    have hc : |z_lat μ| ≤ euclidNorm4 z_lat := by
      unfold euclidNorm4
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun κ _ ↦ sq_nonneg _) (Finset.mem_univ μ))
    linarith
  refine ⟨hzl_sq_pos, hzl_lo, hzl_hi, hhalf_per, hcoord_half, ?_⟩
  set u := euclidNorm4 z_lat
  set v := euclidNorm4 z_real
  have hv_lo : r / 2 ≤ v := by linarith [hzr_lo]
  have hv_hi : v ≤ 2 * r := by linarith [hzr_hi]
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lo
  have hpow8_diff : |v ^ 8 - u ^ 8| ≤ 2048 * a₁ * r ^ 7 := by
    have hfac : v ^ 8 - u ^ 8 = (v - u) * ((v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4)) := by
      ring
    rw [hfac, abs_mul]
    have hvu_abs : |v - u| ≤ 2 * a₁ := by rw [abs_sub_comm]; exact hdiff_norm
    have hf1 : v + u ≤ 4 * r := by linarith
    have hu2 : u ^ 2 ≤ 4 * r ^ 2 := by
      calc u ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hzl_pos.le hzl_hi 2
        _ = 4 * r ^ 2 := by ring
    have hv2 : v ^ 2 ≤ 4 * r ^ 2 := by
      calc v ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_hi 2
        _ = 4 * r ^ 2 := by ring
    have hf2 : v ^ 2 + u ^ 2 ≤ 8 * r ^ 2 := by linarith
    have hu4 : u ^ 4 ≤ 16 * r ^ 4 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ ≤ (4 * r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg u) hu2 2
        _ = 16 * r ^ 4 := by ring
    have hv4 : v ^ 4 ≤ 16 * r ^ 4 := by
      calc v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ ≤ (4 * r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg v) hv2 2
        _ = 16 * r ^ 4 := by ring
    have hf3 : v ^ 4 + u ^ 4 ≤ 32 * r ^ 4 := by linarith
    have hprod_nn : 0 ≤ (v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4) := by positivity
    rw [abs_of_nonneg hprod_nn]
    have hprod_hi : (v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4) ≤ 1024 * r ^ 7 := by
      have hm12 : (v + u) * (v ^ 2 + u ^ 2) ≤ (4 * r) * (8 * r ^ 2) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
      have hm123 : (v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4) ≤
          ((4 * r) * (8 * r ^ 2)) * (32 * r ^ 4) :=
        mul_le_mul hm12 hf3 (by positivity) (by positivity)
      exact hm123.trans_eq (by ring)
    calc |v - u| * ((v + u) * (v ^ 2 + u ^ 2) * (v ^ 4 + u ^ 4))
        ≤ (2 * a₁) * (1024 * r ^ 7) :=
          mul_le_mul hvu_abs hprod_hi hprod_nn (by positivity)
      _ = 2048 * a₁ * r ^ 7 := by ring
  have hden_lo : r ^ 16 / (2 ^ 24 : ℝ) ≤ u ^ 8 * v ^ 8 := by
    have hu8 : (r / 4) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by positivity) hzl_lo 8
    have hv8 : (r / 2) ^ 8 ≤ v ^ 8 := pow_le_pow_left₀ (by positivity) hv_lo 8
    calc r ^ 16 / (2 ^ 24 : ℝ)
        = (r / 4) ^ 8 * (r / 2) ^ 8 := by ring
      _ ≤ u ^ 8 * v ^ 8 := mul_le_mul hu8 hv8 (by positivity) (by positivity)
  have hsub_inv : 1 / u ^ 8 - 1 / v ^ 8 = (v ^ 8 - u ^ 8) / (u ^ 8 * v ^ 8) := by
    field_simp [hzl_pos.ne', hv_pos.ne']
  rw [hsub_inv, abs_div, abs_of_pos (mul_pos (pow_pos hzl_pos 8) (pow_pos hv_pos 8))]
  calc r ^ 8 * (|v ^ 8 - u ^ 8| / (u ^ 8 * v ^ 8))
      = (r ^ 8 * |v ^ 8 - u ^ 8|) / (u ^ 8 * v ^ 8) := (mul_div_assoc _ _ _).symm
    _ ≤ (r ^ 8 * (2048 * a₁ * r ^ 7)) / (r ^ 16 / (2 ^ 24 : ℝ)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hpow8_diff (by positivity))
          (by positivity) hden_lo
    _ = (2 ^ 35 : ℝ) * (a₁ / r) := by field_simp [hr_pos.ne']; ring
    _ ≤ (2 ^ 35 : ℝ) * (1 / (2 : ℝ) ^ q_uv) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [div_le_iff₀ hr_pos]
        calc a₁ ≤ r / (2 : ℝ) ^ q_uv := ha₁_hi
          _ = 1 / (2 : ℝ) ^ q_uv * r := by ring
    _ = (2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv := by ring

/-- **`LCPQ1c` (`discrete_to_continuum_curvCovMat_convergence`):**
    Upgraded for `§9CJ.1–4`: restricts `hprop_disc` strictly to **lattice cell displacements**
    `z = fun μ ↦ a_oct * (n μ : ℝ)` (`n : Fin 4 → ℤ`) inside the **fundamental
    half-period ball** `2 * euclidNorm4 z ≤ (L_pad : ℝ) * a_oct`, proving:
    1. `η_uv q_uv := 4096 * C_prop / 4^q_uv + C_wrap / (256 * M₁^4 * 16^(k_ir q_uv)) → 0`
       along any `Tendsto k_ir atTop atTop`,
    2. Entrywise `≤ η_uv q_uv / r^4` convergence at `lcpqCellDisp4D` for all `3 ≤ q_uv`, and
    3. Joint `(q_uv, r)` Gaussian Wick Coulomb convergence along `faithfulTwoLoopBetaSchedule`. -/
theorem discrete_to_continuum_curvCovMat_convergence
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {k_ir : ℕ → ℕ} (hk_top : Tendsto k_ir atTop atTop)
    {C_prop C_wrap : ℝ} (hCp_nn : 0 ≤ C_prop) (hCw_nn : 0 ≤ C_wrap)
    (hprop_disc : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ α γ : Fin 6,
          |(latticeTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            C_prop * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 /
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4 +
              C_wrap / ((L_pad : ℝ) * a_oct) ^ 4) :
    (∀ q_uv : ℕ,
      0 ≤ 4096 * C_prop / (4 : ℝ) ^ q_uv +
        C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv))) ∧
    Tendsto
      (fun q_uv : ℕ ↦
        4096 * C_prop / (4 : ℝ) ^ q_uv +
          C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv)))
      atTop (𝓝 0) ∧
    (∀ {q_uv : ℕ}, 3 ≤ q_uv →
      ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6,
          |(latticeTransverseCurvCovMat4D
                (fixedOctaveSide M₁ (q_uv + k_ir q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (lcpqCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) -
              cbpbContCurvCovMat
                (lcpqCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) α γ| ≤
            (4096 * C_prop / (4 : ℝ) ^ q_uv +
              C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv))) / r ^ 4) ∧
    (∀ {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) (N_g : ℕ)
      {β_cross : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ} {B_δ : ℝ}, 0 ≤ B_δ →
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) →
      (∀ m : ℕ, |δβ m| ≤ B_δ) →
      ∀ (ε : ℝ), 0 < ε → ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
        ∃ r_w : ℝ, 0 < r_w ∧
          ∀ (r : ℝ), 0 < r → r ≤ r_w → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (latticeTransverseCurvCovMat4D
                      (fixedOctaveSide M₁ (q_uv + k_ir q_uv))
                      (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                      (lcpqCellDisp4D
                        (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) -
                  (faithfulOneLoopSlope F_sc /
                    faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                    cAFCube d_sc F_sc.c_R N_g /
                    (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set η_disc : ℕ → ℝ := fun q_uv ↦
    4096 * C_prop / (4 : ℝ) ^ q_uv +
      C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv))
  have hη_nn : ∀ q_uv : ℕ, 0 ≤ η_disc q_uv := fun q_uv ↦ by
    dsimp only [η_disc]; positivity
  have hη_zero : Tendsto η_disc atTop (𝓝 0) := by
    have ht1 : Tendsto (fun q_uv : ℕ ↦ 4096 * C_prop / (4 : ℝ) ^ q_uv) atTop (𝓝 0) :=
      tendsto_const_div_pow_atTop (by norm_num : (1 : ℝ) < 4) (4096 * C_prop)
    have ht2_base : Tendsto
        (fun k : ℕ ↦ (C_wrap / (256 * (M₁ : ℝ) ^ 4)) / (16 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_div_pow_atTop (by norm_num : (1 : ℝ) < 16)
        (C_wrap / (256 * (M₁ : ℝ) ^ 4))
    have ht2 : Tendsto
        (fun q_uv : ℕ ↦ C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv)))
        atTop (𝓝 0) := by
      refine (ht2_base.comp hk_top).congr fun q_uv ↦ ?_
      dsimp only [Function.comp_apply]
      rw [div_div]
    simpa only [add_zero] using ht1.add ht2
  have hcell_disc : ∀ {q_uv : ℕ}, 3 ≤ q_uv →
      ∀ {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6,
          |(latticeTransverseCurvCovMat4D
                (fixedOctaveSide M₁ (q_uv + k_ir q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (lcpqCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x) -
              cbpbContCurvCovMat
                (lcpqCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) x)) α γ| ≤
            η_disc q_uv / r ^ 4 := by
    intro q_uv hq3 r hr_pos hr_cap δ hδ h4δ x hx0 hx1 α γ
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    set L_pad := fixedOctaveSide M₁ (q_uv + k_ir q_uv)
    set z_lat := lcpqCellDisp4D a₁ x
    have ha₁_pos : 0 < a₁ := by unfold a₁ twoLoopSpacing dyadicConfBase; positivity
    have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap
    have ha₁_hi : a₁ ≤ r / (2 : ℝ) ^ q_uv := hwin.2.2.1
    obtain ⟨hz_sq_pos, hz_lo, _, hhalf_per, _, _⟩ :=
      lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff.2.2 hℓ hq3 (k_ir q_uv)
        hr_pos hr_cap hδ h4δ x hx0 hx1
    obtain ⟨n_lat, hn_eq⟩ := lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff.1 a₁ x
    have hz_pos : 0 < euclidNorm4 z_lat := lt_of_lt_of_le (by positivity) hz_lo
    have hdisc : |(latticeTransverseCurvCovMat4D L_pad a₁ z_lat -
          cbpbContCurvCovMat z_lat) α γ| ≤
        C_prop * (a₁ / euclidNorm4 z_lat) ^ 2 / (euclidNorm4 z_lat) ^ 4 +
          C_wrap / ((L_pad : ℝ) * a₁) ^ 4 := by
      have hz_sq_n : 0 < euclidNormSq4 (fun μ ↦ a₁ * (n_lat μ : ℝ)) := by
        rwa [← hn_eq]
      have hhalf_n :
          2 * euclidNorm4 (fun μ ↦ a₁ * (n_lat μ : ℝ)) ≤ (L_pad : ℝ) * a₁ := by
        rwa [← hn_eq]
      have h := hprop_disc L_pad ha₁_pos n_lat hz_sq_n hhalf_n α γ
      rwa [← hn_eq] at h
    have haz_le : a₁ / euclidNorm4 z_lat ≤ 4 / (2 : ℝ) ^ q_uv := by
      calc a₁ / euclidNorm4 z_lat
          ≤ (r / (2 : ℝ) ^ q_uv) / (r / 4) :=
            div_le_div₀ (by positivity) ha₁_hi (by positivity) hz_lo
        _ = 4 / (2 : ℝ) ^ q_uv := by field_simp [hr_pos.ne']
    have haz_sq : (a₁ / euclidNorm4 z_lat) ^ 2 ≤ 16 / (4 : ℝ) ^ q_uv := by
      calc (a₁ / euclidNorm4 z_lat) ^ 2
          ≤ (4 / (2 : ℝ) ^ q_uv) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg ha₁_pos.le hz_pos.le) haz_le 2
        _ = 16 / (4 : ℝ) ^ q_uv := by
            rw [div_pow]
            have h4 : ((2 : ℝ) ^ q_uv) ^ 2 = (4 : ℝ) ^ q_uv := by
              calc ((2 : ℝ) ^ q_uv) ^ 2
                  = ((2 : ℝ) ^ 2) ^ q_uv := by rw [← pow_mul, mul_comm, pow_mul]
                _ = (4 : ℝ) ^ q_uv := by norm_num
            rw [h4]
            norm_num
    have hz4_lo : (r / 4) ^ 4 ≤ (euclidNorm4 z_lat) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hz_lo 4
    have hterm1 : C_prop * (a₁ / euclidNorm4 z_lat) ^ 2 / (euclidNorm4 z_lat) ^ 4 ≤
        (4096 * C_prop / (4 : ℝ) ^ q_uv) / r ^ 4 := by
      calc C_prop * (a₁ / euclidNorm4 z_lat) ^ 2 / (euclidNorm4 z_lat) ^ 4
          ≤ (C_prop * (16 / (4 : ℝ) ^ q_uv)) / (r / 4) ^ 4 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left haz_sq hCp_nn)
              (by positivity) hz4_lo
        _ = (4096 * C_prop / (4 : ℝ) ^ q_uv) / r ^ 4 := by
            rw [div_pow]
            field_simp [hr_pos.ne']
            ring
    have hbox := fixedOctave_physicalBox_and_torusImage_bounds
      (M₁ := M₁) hℓ q_uv (k_ir q_uv) hr_pos hr_cap
    have hL_lo : 4 * (2 : ℝ) ^ (k_ir q_uv) * (M₁ : ℝ) * r < (L_pad : ℝ) * a₁ := hbox.2.1
    have hL4_lo : 256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv) * r ^ 4 ≤
        ((L_pad : ℝ) * a₁) ^ 4 := by
      have hp4 := pow_le_pow_left₀ (by positivity) hL_lo.le 4
      have hid : (4 * (2 : ℝ) ^ (k_ir q_uv) * (M₁ : ℝ) * r) ^ 4 =
          256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv) * r ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow]
        have h16 : ((2 : ℝ) ^ (k_ir q_uv)) ^ 4 = (16 : ℝ) ^ (k_ir q_uv) := by
          calc ((2 : ℝ) ^ (k_ir q_uv)) ^ 4
              = ((2 : ℝ) ^ 4) ^ (k_ir q_uv) := by rw [← pow_mul, mul_comm, pow_mul]
            _ = (16 : ℝ) ^ (k_ir q_uv) := by norm_num
        rw [h16]
        ring
      rwa [hid] at hp4
    have hterm2 : C_wrap / ((L_pad : ℝ) * a₁) ^ 4 ≤
        (C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv))) / r ^ 4 := by
      calc C_wrap / ((L_pad : ℝ) * a₁) ^ 4
          ≤ C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv) * r ^ 4) :=
            div_le_div_of_nonneg_left hCw_nn (by positivity) hL4_lo
        _ = (C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv))) / r ^ 4 := by
            rw [div_div]
    calc |(latticeTransverseCurvCovMat4D L_pad a₁ z_lat - cbpbContCurvCovMat z_lat) α γ|
        ≤ C_prop * (a₁ / euclidNorm4 z_lat) ^ 2 / (euclidNorm4 z_lat) ^ 4 +
            C_wrap / ((L_pad : ℝ) * a₁) ^ 4 := hdisc
      _ ≤ (4096 * C_prop / (4 : ℝ) ^ q_uv) / r ^ 4 +
            (C_wrap / (256 * (M₁ : ℝ) ^ 4 * (16 : ℝ) ^ (k_ir q_uv))) / r ^ 4 :=
          add_le_add hterm1 hterm2
      _ = η_disc q_uv / r ^ 4 := by dsimp only [η_disc]; rw [add_div]
  refine ⟨hη_nn, hη_zero, hcell_disc, ?_⟩
  intro G_sc _ _ _ _ _ _ _ _ d_sc F_sc N_g β_cross hβc δβ B_δ hB_nn
    hδ_lo hδ_abs ε hε
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by unfold faithfulOneLoopSlope; positivity
  set C_tr : ℝ := (2 / (faithfulOneLoopSlope F_sc) ^ 2) *
    ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36
  set C_sh : ℝ := 2 * cAFCube d_sc F_sc.c_R N_g * (2 ^ 35 : ℝ)
  have htr_zero : Tendsto
      (fun q : ℕ ↦ C_tr * (1024 / Real.pi ^ 2 + η_disc q) * η_disc q) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ ↦ 1024 / Real.pi ^ 2 + η_disc q)
        atTop (𝓝 (1024 / Real.pi ^ 2 + 0)) := hη_zero.const_add _
    have h2 := (h1.const_mul C_tr).mul hη_zero
    simpa using h2
  have hsh_zero : Tendsto (fun q : ℕ ↦ C_sh / (2 : ℝ) ^ q) atTop (𝓝 0) :=
    tendsto_const_div_pow_atTop one_lt_two C_sh
  obtain ⟨q₁, hq₁⟩ := Filter.eventually_atTop.mp
    (htr_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨q₂, hq₂⟩ := Filter.eventually_atTop.mp
    (hsh_zero.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max 3 (max q₁ q₂), fun {q_uv} hq_ge ↦ ?_⟩
  have hq3 : 3 ≤ q_uv := le_trans (le_max_left _ _) hq_ge
  have htr_lt : C_tr * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv < ε / 2 :=
    hq₁ q_uv (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge)
  have hsh_lt : C_sh / (2 : ℝ) ^ q_uv < ε / 2 :=
    hq₂ q_uv (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge)
  have hbsq := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
    hβc hB_nn hδ_lo hδ_abs
  obtain ⟨δ_rat, hδ_rat_pos, hδ_rat_lt⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hbsq.2.2.2.2.2 1 zero_lt_one
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  let r_w : ℝ := min (movingOctaveRadiusCap ℓ_conf M₁) (δ_rat / 2)
  refine ⟨r_w, lt_min hcap_pos (half_pos hδ_rat_pos),
    fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ := le_trans hr_le (min_le_left _ _)
  have hr_dist : dist r 0 < δ_rat := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    have h1 : r ≤ δ_rat / 2 := le_trans hr_le (min_le_right _ _)
    linarith
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  set β₁ := faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁
  set z_lat := lcpqCellDisp4D a₁ x
  have hβ₁_pos : 0 < β₁ := hbsq.2.2.1 s₁
  have hrat_sq2 : (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 ≤ 2 := by
    have hlt2 := hδ_rat_lt hr_pos hr_dist
    rw [Real.dist_eq] at hlt2
    linarith [(abs_lt.mp hlt2).2]
  have hrat_sq : (Real.log (1 / r) / β₁) ^ 2 ≤ 2 / (faithfulOneLoopSlope F_sc) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc₁_pos)]
    linarith [show (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 =
      (faithfulOneLoopSlope F_sc) ^ 2 * (Real.log (1 / r) / β₁) ^ 2 by ring]
  obtain ⟨hz_sq_pos, hz_lo, _, _, _, hinv8⟩ :=
    lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff.2.2 hℓ hq3 (k_ir q_uv)
      hr_pos hr_cap hδ h4δ x hx0 hx1
  change 0 < euclidNormSq4 z_lat at hz_sq_pos
  set M_lat := latticeTransverseCurvCovMat4D (fixedOctaveSide M₁ (q_uv + k_ir q_uv)) a₁ z_lat
  have hd_ent : ∀ α γ : Fin 6,
      |(M_lat - cbpbContCurvCovMat z_lat) α γ| ≤ η_disc q_uv / r ^ 4 :=
    hcell_disc hq3 hr_pos hr_cap hδ h4δ x hx0 hx1
  have hpert := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz_sq_pos).2
    (div_nonneg (hη_nn q_uv) (by positivity)) hd_ent
  have hz_sq_ge : r ^ 2 / 16 ≤ euclidNormSq4 z_lat := by
    change r / 4 ≤ euclidNorm4 z_lat at hz_lo
    have h1 := pow_le_pow_left₀ (by positivity) hz_lo 2
    have h2 : (euclidNorm4 z_lat) ^ 2 = euclidNormSq4 z_lat :=
      Real.sq_sqrt hz_sq_pos.le
    rw [h2] at h1
    linarith
  have hz4_ge : r ^ 4 / 256 ≤ (euclidNormSq4 z_lat) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hz_sq_ge 2
    linarith
  have hcov_le :
      4 / (Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2) ≤ 1024 / (Real.pi ^ 2 * r ^ 4) := by
    have hden_le : Real.pi ^ 2 * (r ^ 4 / 256) ≤ Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2 :=
      mul_le_mul_of_nonneg_left hz4_ge (sq_nonneg Real.pi)
    calc 4 / (Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2)
        ≤ 4 / (Real.pi ^ 2 * (r ^ 4 / 256)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
      _ = 1024 / (Real.pi ^ 2 * r ^ 4) := by field_simp [Real.pi_pos.ne', hr_pos.ne']; ring
  have hcont_lat := (gaussianCurvWick_cAFCube_identity_and_perturb_bound F_sc N_g).1
    hβ₁_pos.ne' hz_sq_pos
  set G_lat := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β₁ M_lat
  set G_cont_lat := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R N_g β₁ (cbpbContCurvCovMat z_lat)
  set K_lat := (faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g /
    (euclidNorm4 z_lat) ^ 8
  set K_real := (faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g /
    (euclidNorm4 (x 0 - x 1)) ^ 8
  have hG_eq : G_cont_lat = K_lat := hcont_lat
  have hpart1 : r ^ 8 * (Real.log (1 / r)) ^ 2 * |G_lat - G_cont_lat| ≤
      C_tr * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv := by
    dsimp only [G_lat, G_cont_lat]
    unfold gaussianCurvWickSiteCorr4D
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ)))]
    have htr0 := (contCurvCov_entry_bound_and_twoPoint_trace_perturb hz_sq_pos).2
      le_rfl (M_lat := cbpbContCurvCovMat z_lat) (fun _ _ ↦ by simp)
    rw [mul_zero] at htr0
    have htr_eq : (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace =
        6 / (Real.pi ^ 4 * (euclidNorm4 z_lat) ^ 8) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp htr0)
    have htr_r : |(M_lat * M_lat.transpose).trace -
          (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace| ≤
        36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8 := by
      rw [htr_eq]
      change |(M_lat * M_lat.transpose).trace -
          6 / (Real.pi ^ 4 * (euclidNorm4 z_lat) ^ 8)| ≤ _ at hpert
      calc |(M_lat * M_lat.transpose).trace -
              6 / (Real.pi ^ 4 * (euclidNorm4 z_lat) ^ 8)|
          ≤ 36 * (4 / (Real.pi ^ 2 * (euclidNormSq4 z_lat) ^ 2) + η_disc q_uv / r ^ 4) *
              (η_disc q_uv / r ^ 4) := hpert
        _ ≤ 36 * (1024 / (Real.pi ^ 2 * r ^ 4) + η_disc q_uv / r ^ 4) *
              (η_disc q_uv / r ^ 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (add_le_add hcov_le le_rfl) (by norm_num)
        _ = 36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8 := by
            field_simp [Real.pi_pos.ne', hr_pos.ne']
    have hm1 := mul_le_mul_of_nonneg_left htr_r
      (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))))
    have hlhs : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
            |(M_lat * M_lat.transpose).trace -
              (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace|) =
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
          |(M_lat * M_lat.transpose).trace -
            (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace| := by
      ring
    have hsimp1 : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
          (36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8) =
        ((Real.log (1 / r) / β₁) ^ 2 *
          ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36) *
          ((1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv) := by
      field_simp [hr_pos.ne', hd_pos.ne', hcR_pos.ne', hβ₁_pos.ne', Real.pi_pos.ne']
      ring
    have hm2 : ((Real.log (1 / r) / β₁) ^ 2 *
          ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36) ≤ C_tr := by
      dsimp only [C_tr]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hrat_sq (by positivity)) (by norm_num)
    have hprod_nn : 0 ≤ (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv :=
      mul_nonneg (add_nonneg (by positivity) (hη_nn q_uv)) (hη_nn q_uv)
    rw [hlhs]
    calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
            ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
            |(M_lat * M_lat.transpose).trace -
              (cbpbContCurvCovMat z_lat * (cbpbContCurvCovMat z_lat).transpose).trace|
        ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 *
            ((1 / (12 * (d_sc : ℝ) * F_sc.c_R * β₁)) ^ 2 * (2 * (N_g : ℝ))) *
            (36 * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv / r ^ 8) := hm1
      _ = ((Real.log (1 / r) / β₁) ^ 2 *
            ((N_g : ℝ) / (72 * (d_sc : ℝ) ^ 2 * F_sc.c_R ^ 2)) * 36) *
            ((1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv) := hsimp1
      _ ≤ C_tr * ((1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv) :=
          mul_le_mul_of_nonneg_right hm2 hprod_nn
      _ = C_tr * (1024 / Real.pi ^ 2 + η_disc q_uv) * η_disc q_uv := by ring
  have hpart2 : r ^ 8 * (Real.log (1 / r)) ^ 2 * |K_lat - K_real| ≤ C_sh / (2 : ℝ) ^ q_uv := by
    have hcAF_nn : 0 ≤ cAFCube d_sc F_sc.c_R N_g := by unfold cAFCube; positivity
    have hk_eq : K_lat - K_real =
        (faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g *
          (1 / (euclidNorm4 z_lat) ^ 8 - 1 / (euclidNorm4 (x 0 - x 1)) ^ 8) := by
      dsimp only [K_lat, K_real]; ring
    rw [hk_eq, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hcAF_nn)]
    have hcoef : (Real.log (1 / r)) ^ 2 *
        ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g) ≤
        2 * cAFCube d_sc F_sc.c_R N_g := by
      have hid : (Real.log (1 / r)) ^ 2 * (faithfulOneLoopSlope F_sc / β₁) ^ 2 =
          (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 := by ring
      calc (Real.log (1 / r)) ^ 2 *
              ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g)
          = ((Real.log (1 / r)) ^ 2 * (faithfulOneLoopSlope F_sc / β₁) ^ 2) *
              cAFCube d_sc F_sc.c_R N_g := by ring
        _ = (faithfulOneLoopSlope F_sc * Real.log (1 / r) / β₁) ^ 2 *
              cAFCube d_sc F_sc.c_R N_g := by rw [hid]
        _ ≤ 2 * cAFCube d_sc F_sc.c_R N_g := mul_le_mul_of_nonneg_right hrat_sq2 hcAF_nn
    calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
            ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g *
              |1 / (euclidNorm4 z_lat) ^ 8 - 1 / (euclidNorm4 (x 0 - x 1)) ^ 8|)
        = ((Real.log (1 / r)) ^ 2 *
            ((faithfulOneLoopSlope F_sc / β₁) ^ 2 * cAFCube d_sc F_sc.c_R N_g)) *
            (r ^ 8 * |1 / (euclidNorm4 z_lat) ^ 8 - 1 / (euclidNorm4 (x 0 - x 1)) ^ 8|) := by
            ring
      _ ≤ (2 * cAFCube d_sc F_sc.c_R N_g) * ((2 ^ 35 : ℝ) / (2 : ℝ) ^ q_uv) :=
          mul_le_mul hcoef hinv8 (by positivity) (by positivity)
      _ = C_sh / (2 : ℝ) ^ q_uv := by dsimp only [C_sh]; ring
  rw [← hG_eq] at hpart2
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le G_lat G_cont_lat K_real)
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2)
  rw [mul_add] at htri
  linarith

/-!
## Section 2 (`LCPQ2`): `ymExpect4D` Small-Field Pinch, `±`-Symmetrized Exponential `cosh`
Perturbation, Pure `O(1 / β)` Boltzmann-Haar Weight, and `hquartic_pinch` Reduction
-/

/-- **`LCPQ2a` (`ymExpect4D_smallField_condExpect_pinch`):**
    Under `p_bad := ymExpect4D ... ((globalPlaqSmallFieldEvent F ε M)ᶜ.indicator 1) ≤ 1 / 2`,
    the small-field event carries `ymExpect4D` probability `≥ 1 / 2` and `smallFieldCondExpect`
    approximates bare `ymExpect4D` on any continuous bounded observable `|Φ| ≤ B_Φ` within the
    cancellation-sharp bound `2 * B_Φ * p_bad` (`0` open hypotheses). -/
theorem ymExpect4D_smallField_condExpect_pinch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε β : ℝ) {M : ℕ} [NeZero M]
    (hp_bad : ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (globalPlaqSmallFieldEvent F ε M) (fun _ ↦ (1 : ℝ))) ∧
    ∀ {Φ : (Link4D (cube4 M) → G) → ℝ}, Continuous Φ →
      ∀ {B_Φ : ℝ}, 0 ≤ B_Φ → (∀ U, |Φ U| ≤ B_Φ) →
        |smallFieldCondExpect G F ε β M Φ -
            ymExpect4D G F.wilsonPlaq β (cube4 M) Φ| ≤
          2 * B_Φ * ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  have htop := (globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F).1 ε M
  set E := globalPlaqSmallFieldEvent F ε M
  have hE_meas : MeasurableSet E := htop.2.2.1
  have hEc_meas : MeasurableSet Eᶜ := htop.2.2.2.1
  have hsplit_any : ∀ {Ψ : (Link4D (cube4 M) → G) → ℝ} (hΨ : Continuous Ψ)
      {B_Ψ : ℝ} (_hB : 0 ≤ B_Ψ) (hbdd : ∀ U, |Ψ U| ≤ B_Ψ),
      ymExpect4D G F.wilsonPlaq β (cube4 M) Ψ =
        ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Ψ) +
          ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Ψ) ∧
      |ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Ψ)| ≤
        B_Ψ * ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator (fun _ ↦ (1 : ℝ))) ∧
      |ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Ψ)| ≤
        B_Ψ * ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
    intro Ψ hΨ B_Ψ _hB hbdd
    have hBΨ_int : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * Ψ U)
        (linkHaar4D G (cube4 M)) :=
      (hB_cont.mul hΨ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_E : Integrable
        (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator Ψ U)
        (linkHaar4D G (cube4 M)) :=
      (hBΨ_int.indicator hE_meas).congr (Eventually.of_forall fun U ↦ by
        by_cases hU : U ∈ E <;> simp [hU])
    have hint_Ec : Integrable
        (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * Eᶜ.indicator Ψ U)
        (linkHaar4D G (cube4 M)) :=
      (hBΨ_int.indicator hEc_meas).congr (Eventually.of_forall fun U ↦ by
        by_cases hU : U ∈ Eᶜ <;> simp [hU])
    have hsp : ymExpect4D G F.wilsonPlaq β (cube4 M) Ψ =
        ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Ψ) +
          ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Ψ) := by
      have hpt : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * Ψ U) =
          fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator Ψ U +
            wilsonBoltzmann4D F.wilsonPlaq β U * Eᶜ.indicator Ψ U := by
        funext U
        by_cases hU : U ∈ E
        · have hnot : U ∉ Eᶜ := fun hc ↦ hc hU
          simp [Set.indicator_of_mem hU, Set.indicator_of_notMem hnot]
        · simp [Set.indicator_of_notMem hU, Set.indicator_of_mem (Set.mem_compl hU)]
      unfold ymExpect4D
      rw [hpt, MeasureTheory.integral_add hint_E hint_Ec, add_div]
    have hB_const : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * B_Ψ)
        (linkHaar4D G (cube4 M)) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hb_set : ∀ {S : Set (Link4D (cube4 M) → G)} (hS : MeasurableSet S)
        (hintS : Integrable
          (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * S.indicator Ψ U)
          (linkHaar4D G (cube4 M))),
        |ymExpect4D G F.wilsonPlaq β (cube4 M) (S.indicator Ψ)| ≤
          B_Ψ * ymExpect4D G F.wilsonPlaq β (cube4 M) (S.indicator (fun _ ↦ (1 : ℝ))) := by
      intro S hS hintS
      have hint1S : Integrable
          (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
            (B_Ψ * S.indicator (fun _ ↦ (1 : ℝ)) U))
          (linkHaar4D G (cube4 M)) :=
        (hB_const.indicator hS).congr (Eventually.of_forall fun U ↦ by
          by_cases hU : U ∈ S <;> simp [hU])
      unfold ymExpect4D
      rw [abs_div, abs_of_pos hZ_pos]
      have hm : |∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * S.indicator Ψ U
            ∂linkHaar4D G (cube4 M)| ≤
          ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
            (B_Ψ * S.indicator (fun _ ↦ (1 : ℝ)) U)
            ∂linkHaar4D G (cube4 M) := by
        refine abs_integral_le_integral_abs.trans
          (MeasureTheory.integral_mono hintS.abs hint1S fun U ↦ ?_)
        dsimp only
        have hW_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq β U := Real.exp_pos _
        rw [abs_mul, abs_of_pos hW_pos]
        refine mul_le_mul_of_nonneg_left ?_ hW_pos.le
        by_cases hU : U ∈ S
        · simp [Set.indicator_of_mem hU, hbdd U]
        · simp [Set.indicator_of_notMem hU]
      have heq_int : (∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
            (B_Ψ * S.indicator (fun _ ↦ (1 : ℝ)) U) ∂linkHaar4D G (cube4 M)) =
          B_Ψ * ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
            S.indicator (fun _ ↦ (1 : ℝ)) U ∂linkHaar4D G (cube4 M) := by
        have hrw : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
              (B_Ψ * S.indicator (fun _ ↦ (1 : ℝ)) U)) =
            fun U ↦ B_Ψ * (wilsonBoltzmann4D F.wilsonPlaq β U *
              S.indicator (fun _ ↦ (1 : ℝ)) U) := by
          funext U; ring
        rw [hrw, MeasureTheory.integral_const_mul]
      calc |∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * S.indicator Ψ U
              ∂linkHaar4D G (cube4 M)| / wilsonPartition4D G F.wilsonPlaq β (cube4 M)
          ≤ (B_Ψ * ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
              S.indicator (fun _ ↦ (1 : ℝ)) U ∂linkHaar4D G (cube4 M)) /
              wilsonPartition4D G F.wilsonPlaq β (cube4 M) :=
            div_le_div_of_nonneg_right (hm.trans_eq heq_int) hZ_pos.le
        _ = B_Ψ * ((∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
              S.indicator (fun _ ↦ (1 : ℝ)) U ∂linkHaar4D G (cube4 M)) /
              wilsonPartition4D G F.wilsonPlaq β (cube4 M)) :=
            mul_div_assoc _ _ _
    exact ⟨hsp, hb_set hE_meas hint_E, hb_set hEc_meas hint_Ec⟩
  have h1_eq : ymExpect4D G F.wilsonPlaq β (cube4 M) (fun _ ↦ (1 : ℝ)) = 1 := by
    unfold ymExpect4D
    have hrw : (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq β U * (1 : ℝ)) =
        fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U := by funext U; ring
    rw [hrw]
    exact div_self hZ_pos.ne'
  have hsp1 := (hsplit_any (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
    zero_le_one (fun _ ↦ by norm_num)).1
  rw [h1_eq] at hsp1
  set p_good := ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator (fun _ ↦ (1 : ℝ)))
  set p_bad := ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator (fun _ ↦ (1 : ℝ)))
  have hpg_half : (1 / 2 : ℝ) ≤ p_good := by linarith
  have hpg_pos : 0 < p_good := lt_of_lt_of_le (by norm_num) hpg_half
  have hpb_nn : 0 ≤ p_bad :=
    ymExpect4D_nonneg G hs_cont β (cube4 M)
      (fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)
  refine ⟨hpg_half, fun {Φ} hΦ {B_Φ} hB hbdd ↦ ?_⟩
  obtain ⟨hspΦ, hbE, hbEc⟩ := hsplit_any hΦ hB hbdd
  unfold smallFieldCondExpect
  change |ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Φ) / p_good -
      ymExpect4D G F.wilsonPlaq β (cube4 M) Φ| ≤ 2 * B_Φ * p_bad
  set IE := ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Φ)
  set IEc := ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Φ)
  have hrew : IE / p_good - ymExpect4D G F.wilsonPlaq β (cube4 M) Φ =
      (IE * p_bad - p_good * IEc) / p_good := by
    rw [hspΦ]
    have h1_sub : 1 - p_good = p_bad := by linarith
    field_simp [hpg_pos.ne']
    linear_combination IE * hsp1
  rw [hrew, abs_div, abs_of_pos hpg_pos, div_le_iff₀ hpg_pos]
  have hnum : |IE * p_bad - p_good * IEc| ≤ 2 * B_Φ * p_bad * p_good := by
    have ht := abs_sub (IE * p_bad) (p_good * IEc)
    rw [abs_mul, abs_of_nonneg hpb_nn, abs_mul, abs_of_pos hpg_pos] at ht
    have hm1 : |IE| * p_bad ≤ (B_Φ * p_good) * p_bad :=
      mul_le_mul_of_nonneg_right hbE hpb_nn
    have hm2 : p_good * |IEc| ≤ p_good * (B_Φ * p_bad) :=
      mul_le_mul_of_nonneg_left hbEc hpg_pos.le
    linarith
  exact hnum

private lemma exp_sub_one_sub_id_le_two_sq {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1 - u| ≤ 2 * u ^ 2 := by
  have hmvt : ∀ {f f' : ℝ → ℝ} {t : ℝ}, 0 ≤ t → f 0 = 0 →
      (∀ s : ℝ, HasDerivAt f (f' s) s) →
      (∀ s : ℝ, 0 ≤ s → s ≤ t → 0 ≤ f' s) → 0 ≤ f t := by
    intro f f' t ht hf0 hderiv hnn
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hf0]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpos
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hderiv s)
      rw [hf0, sub_zero, sub_zero] at hslope
      have hfc : 0 ≤ f' c := hnn c hc.1.le hc.2.le
      have hdiv : 0 ≤ f t / t := hslope ▸ hfc
      exact (div_nonneg_iff.mp hdiv).resolve_right
        (fun h ↦ absurd h.2 (not_le_of_gt hpos)) |>.1
  have hlo : 0 ≤ Real.exp u - 1 - u := by
    have h := Real.add_one_le_exp u
    linarith
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := (abs_le.mp hu).2
    have hexp4 : ∀ s : ℝ, s ≤ 1 → Real.exp s ≤ 4 := by
      intro s hs
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := exp_le_two_of_le_half le_rfl
      have h1 : Real.exp 1 ≤ 4 := by
        calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
          _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
          _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
          _ = 4 := by norm_num
      exact (Real.exp_le_exp.mpr hs).trans h1
    have hf1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.exp t - 1 ≤ 4 * t := by
      intro t ht0 ht1
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ 4 * x - (Real.exp x - 1))
          (4 - Real.exp s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
          have hp := (hasDerivAt_id s).const_mul (4 : ℝ)
          exact hp.congr_deriv (by ring)
        have hex : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) (Real.exp s) s := by
          simpa only [sub_zero] using (Real.hasDerivAt_exp s).sub_const 1
        exact hlin.sub hex
      have h := hmvt ht0 (by simp) hd
        (fun s _ hs_t ↦ sub_nonneg.mpr (hexp4 s (hs_t.trans ht1)))
      linarith
    have hf2 : Real.exp u - 1 - u ≤ 2 * u ^ 2 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ 2 * x ^ 2 - (Real.exp x - 1 - x))
          (4 * s - (Real.exp s - 1)) s := fun s ↦ by
        have hq : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s := by
          have hp := (hasDerivAt_pow 2 s).const_mul (2 : ℝ)
          exact hp.congr_deriv (by ring)
        have hr : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp s - 1) s := by
          have he := (Real.hasDerivAt_exp s).sub_const 1
          exact (he.sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact hq.sub hr
      have h := hmvt hu0 (by norm_num) hd
        (fun s hs0 hs_u ↦ sub_nonneg.mpr (hf1 s hs0 (hs_u.trans hu1)))
      linarith
    rw [abs_of_nonneg hlo]
    exact hf2
  · set t := -u
    have ht0 : 0 ≤ t := neg_nonneg.mpr hu0
    have hf_neg : Real.exp (-t) - 1 + t ≤ 2 * t ^ 2 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ 2 * x ^ 2 - (Real.exp (-x) - 1 + x))
          (4 * s + Real.exp (-s) - 1) s := fun s ↦ by
        have hq : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s := by
          have hp := (hasDerivAt_pow 2 s).const_mul (2 : ℝ)
          exact hp.congr_deriv (by ring)
        have hneg_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          have hn := (hasDerivAt_id s).neg
          exact (Real.hasDerivAt_exp (-s)).comp s hn |>.congr_deriv (by ring)
        have hr : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1 + x)
            (-Real.exp (-s) + 1) s := by
          exact ((hneg_exp.sub_const 1).add (hasDerivAt_id s)).congr_deriv (by ring)
        exact (hq.sub hr).congr_deriv (by ring)
      have h := hmvt ht0 (by norm_num) hd fun s hs0 _ ↦ by
        have he := Real.add_one_le_exp (-s)
        linarith
      linarith
    have hu_eq : Real.exp u - 1 - u = Real.exp (-t) - 1 + t := by
      dsimp only [t]; ring_nf
    have hsq_eq : 2 * t ^ 2 = 2 * u ^ 2 := by dsimp only [t]; ring
    rw [abs_of_nonneg hlo, hu_eq, ← hsq_eq]
    exact hf_neg

/-- **`LCPQ2b` (`even_cosh_tilt_and_prob_ratio_perturb_le`):**
    1. **`±`-Symmetrized Exponential `cosh` Bound (`0` open hypotheses):** for all
       `u₊, u₋ ∈ [-1, 1]`,
       `|(1 / 2) * (Real.exp u₊ + Real.exp u₋) - 1| ≤
       |(u₊ + u₋) / 2| + u₊ ^ 2 + u₋ ^ 2`.
    2. **Normalized Probability-Ball Ratio Perturbation (`0` open hypotheses):**
       for any probability measure `μ`, measurable ball `Ω_B`
       (`(μ Ω_Bᶜ).toReal ≤ η_tail ≤ 1 / 4`), integrable weight `W`
       (`|W b - 1| ≤ η_W ≤ 1 / 4` on `Ω_B`), and integrable `Φ, Φ_quad`
       (`|Φ b - Φ_quad b| ≤ η_obs` on `Ω_B`, `|Φ_quad| ≤ B_quad` everywhere),
       the normalized `W`-tilted expectation on `Ω_B` approximates `∫ Φ_quad dμ` within
       `2 * η_obs + 4 * B_quad * η_W + 4 * B_quad * η_tail`. -/
theorem even_cosh_tilt_and_prob_ratio_perturb_le :
    (∀ {u_pos u_neg : ℝ}, |u_pos| ≤ 1 → |u_neg| ≤ 1 →
      |(1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1| ≤
        |(u_pos + u_neg) / 2| + u_pos ^ 2 + u_neg ^ 2) ∧
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      {Ω_B : Set α}, MeasurableSet Ω_B →
      ∀ {W Φ Φ_quad : α → ℝ},
      Integrable (Ω_B.indicator W) μ →
      Integrable (Ω_B.indicator (fun b ↦ Φ b * W b)) μ →
      Integrable Φ_quad μ →
      ∀ {η_tail η_W η_obs B_quad : ℝ},
      0 ≤ η_tail → η_tail ≤ 1 / 4 →
      0 ≤ η_W → η_W ≤ 1 / 4 →
      0 ≤ η_obs → 0 ≤ B_quad →
      (μ Ω_Bᶜ).toReal ≤ η_tail →
      (∀ b ∈ Ω_B, |W b - 1| ≤ η_W) →
      (∀ b ∈ Ω_B, |Φ b - Φ_quad b| ≤ η_obs) →
      (∀ b : α, |Φ_quad b| ≤ B_quad) →
      (1 / 2 : ℝ) ≤ ∫ b, Ω_B.indicator W b ∂μ ∧
      |(∫ b, Ω_B.indicator (fun x ↦ Φ x * W x) b ∂μ) /
          (∫ b, Ω_B.indicator W b ∂μ) -
        ∫ b, Φ_quad b ∂μ| ≤
        2 * η_obs + 4 * B_quad * η_W + 4 * B_quad * η_tail) := by
  refine ⟨fun {u_pos u_neg} h1 h2 ↦ ?_,
    fun {α} _ μ _ {Ω_B} hΩ {W Φ Φ_quad} hW_int hΦW_int hΦq_int
      {η_tail η_W η_obs B_quad} hη_t_nn hη_t_hi hη_W_nn hη_W_hi hη_o_nn hBq_nn
      htail hW_bdd hobs_diff hBq ↦ ?_⟩
  · have hb1 := exp_sub_one_sub_id_le_two_sq h1
    have hb2 := exp_sub_one_sub_id_le_two_sq h2
    have hid : (1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1 =
        (u_pos + u_neg) / 2 +
          ((1 / 2 : ℝ) * (Real.exp u_pos - 1 - u_pos) +
            (1 / 2 : ℝ) * (Real.exp u_neg - 1 - u_neg)) := by ring
    rw [hid]
    have ha1 := abs_add_le ((u_pos + u_neg) / 2)
      ((1 / 2 : ℝ) * (Real.exp u_pos - 1 - u_pos) +
        (1 / 2 : ℝ) * (Real.exp u_neg - 1 - u_neg))
    have ha2 := abs_add_le
      ((1 / 2 : ℝ) * (Real.exp u_pos - 1 - u_pos))
      ((1 / 2 : ℝ) * (Real.exp u_neg - 1 - u_neg))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha2
    linarith
  · have h1_int : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const 1
    have h1Ω_int : Integrable (Ω_B.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      h1_int.indicator hΩ
    have h1Ωc_int : Integrable (Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      h1_int.indicator hΩ.compl
    have hp_Ωc :
        ∫ b, Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ = (μ Ω_Bᶜ).toReal := by
      rw [MeasureTheory.integral_indicator_const _ hΩ.compl, smul_eq_mul, mul_one]
      rfl
    have hp_sum : (∫ b, Ω_B.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ) +
        (∫ b, Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ) = 1 := by
      rw [← MeasureTheory.integral_add h1Ω_int h1Ωc_int]
      have hpt : ∀ a : α,
          Ω_B.indicator (fun _ : α ↦ (1 : ℝ)) a +
            Ω_Bᶜ.indicator (fun _ : α ↦ (1 : ℝ)) a = 1 :=
        fun a ↦ congr_fun (Set.indicator_self_add_compl Ω_B (fun _ ↦ (1 : ℝ))) a
      simp_rw [hpt]
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    set p_Ω := ∫ b, Ω_B.indicator (fun _ : α ↦ (1 : ℝ)) b ∂μ
    have hp_Ω_le1 : p_Ω ≤ 1 := by
      have hnn : 0 ≤ (μ Ω_Bᶜ).toReal := ENNReal.toReal_nonneg
      linarith [hp_sum, hp_Ωc]
    have hp_Ω_ge : 1 - η_tail ≤ p_Ω := by linarith [hp_sum, hp_Ωc, htail]
    have hZ_diff : |(∫ b, Ω_B.indicator W b ∂μ) - p_Ω| ≤ η_W := by
      dsimp only [p_Ω]
      rw [← MeasureTheory.integral_sub hW_int h1Ω_int]
      have hle : ∀ b : α,
          |Ω_B.indicator W b - Ω_B.indicator (fun _ ↦ (1 : ℝ)) b| ≤
            Ω_B.indicator (fun _ ↦ η_W) b := by
        intro b
        by_cases hb : b ∈ Ω_B
        · simp [Set.indicator_of_mem hb, hW_bdd b hb]
        · simp [Set.indicator_of_notMem hb]
      calc |∫ b, (Ω_B.indicator W b - Ω_B.indicator (fun _ ↦ (1 : ℝ)) b) ∂μ|
          ≤ ∫ b, |Ω_B.indicator W b - Ω_B.indicator (fun _ ↦ (1 : ℝ)) b| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ b, Ω_B.indicator (fun _ ↦ η_W) b ∂μ :=
            MeasureTheory.integral_mono (hW_int.sub h1Ω_int).abs
              ((integrable_const η_W).indicator hΩ) hle
        _ ≤ ∫ _b, η_W ∂μ :=
            MeasureTheory.integral_mono ((integrable_const η_W).indicator hΩ)
              (integrable_const η_W) fun b ↦ by
                by_cases hb : b ∈ Ω_B <;> simp [hb, hη_W_nn]
        _ = η_W := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    set Z_W := ∫ b, Ω_B.indicator W b ∂μ
    have hZ_half : (1 / 2 : ℝ) ≤ Z_W := by
      have hlo := (abs_le.mp hZ_diff).1
      linarith
    have hZ_pos : 0 < Z_W := lt_of_lt_of_le (by norm_num) hZ_half
    refine ⟨hZ_half, ?_⟩
    have hΦqΩ_int : Integrable (Ω_B.indicator Φ_quad) μ := hΦq_int.indicator hΩ
    have hΦqΩc_int : Integrable (Ω_Bᶜ.indicator Φ_quad) μ := hΦq_int.indicator hΩ.compl
    have hΦqW_int : Integrable (Ω_B.indicator (fun b ↦ Φ_quad b * W b)) μ := by
      have hprod_bdd : ∀ b : α,
          ‖Ω_B.indicator (fun x ↦ Φ_quad x * W x) b‖ ≤ B_quad * (1 + η_W) := by
        intro b
        by_cases hb : b ∈ Ω_B
        · rw [Set.indicator_of_mem hb, Real.norm_eq_abs, abs_mul]
          have hWb : |W b| ≤ 1 + η_W := by
            have ht := abs_add_le (W b - 1) 1
            rw [sub_add_cancel, abs_one] at ht
            linarith [hW_bdd b hb]
          exact mul_le_mul (hBq b) hWb (abs_nonneg _) hBq_nn
        · rw [Set.indicator_of_notMem hb, norm_zero]
          positivity
      have hm_qW : AEStronglyMeasurable
          (Ω_B.indicator (fun x ↦ Φ_quad x * W x)) μ := by
        refine (hΦq_int.aestronglyMeasurable.mul
          hW_int.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ω_B <;> simp [hx]
      exact Integrable.of_bound hm_qW (B_quad * (1 + η_W)) (Eventually.of_forall hprod_bdd)
    set N_Φ := ∫ b, Ω_B.indicator (fun x ↦ Φ x * W x) b ∂μ
    set N_qW := ∫ b, Ω_B.indicator (fun x ↦ Φ_quad x * W x) b ∂μ
    set N_q := ∫ b, Ω_B.indicator Φ_quad b ∂μ
    have hN_obs : |N_Φ - N_qW| ≤ η_obs * Z_W := by
      dsimp only [N_Φ, N_qW, Z_W]
      rw [← MeasureTheory.integral_sub hΦW_int hΦqW_int]
      have hW_nn_on : ∀ b ∈ Ω_B, 0 ≤ W b := by
        intro b hb
        have hlo := (abs_le.mp (hW_bdd b hb)).1
        linarith
      have hle : ∀ b : α,
          |Ω_B.indicator (fun x ↦ Φ x * W x) b -
              Ω_B.indicator (fun x ↦ Φ_quad x * W x) b| ≤
            η_obs * Ω_B.indicator W b := by
        intro b
        by_cases hb : b ∈ Ω_B
        · simp only [Set.indicator_of_mem hb]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hW_nn_on b hb)]
          exact mul_le_mul_of_nonneg_right (hobs_diff b hb) (hW_nn_on b hb)
        · simp [Set.indicator_of_notMem hb]
      calc |∫ b, (Ω_B.indicator (fun x ↦ Φ x * W x) b -
              Ω_B.indicator (fun x ↦ Φ_quad x * W x) b) ∂μ|
          ≤ ∫ b, |Ω_B.indicator (fun x ↦ Φ x * W x) b -
              Ω_B.indicator (fun x ↦ Φ_quad x * W x) b| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ b, η_obs * Ω_B.indicator W b ∂μ :=
            MeasureTheory.integral_mono (hΦW_int.sub hΦqW_int).abs
              (hW_int.const_mul η_obs) hle
        _ = η_obs * ∫ b, Ω_B.indicator W b ∂μ := MeasureTheory.integral_const_mul _ _
    have hN_W : |N_qW - N_q| ≤ B_quad * η_W := by
      dsimp only [N_qW, N_q]
      rw [← MeasureTheory.integral_sub hΦqW_int hΦqΩ_int]
      have hle : ∀ b : α,
          |Ω_B.indicator (fun x ↦ Φ_quad x * W x) b - Ω_B.indicator Φ_quad b| ≤
            B_quad * η_W := by
        intro b
        by_cases hb : b ∈ Ω_B
        · simp only [Set.indicator_of_mem hb]
          have hrew : Φ_quad b * W b - Φ_quad b = Φ_quad b * (W b - 1) := by ring
          rw [hrew, abs_mul]
          exact mul_le_mul (hBq b) (hW_bdd b hb) (abs_nonneg _) hBq_nn
        · simp only [Set.indicator_of_notMem hb, sub_zero, abs_zero]
          positivity
      calc |∫ b, (Ω_B.indicator (fun x ↦ Φ_quad x * W x) b - Ω_B.indicator Φ_quad b) ∂μ|
          ≤ ∫ b, |Ω_B.indicator (fun x ↦ Φ_quad x * W x) b -
              Ω_B.indicator Φ_quad b| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _b, B_quad * η_W ∂μ :=
            MeasureTheory.integral_mono (hΦqW_int.sub hΦqΩ_int).abs
              (integrable_const (B_quad * η_W)) hle
        _ = B_quad * η_W := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    have hN_q_abs : |N_q| ≤ B_quad := by
      dsimp only [N_q]
      calc |∫ b, Ω_B.indicator Φ_quad b ∂μ|
          ≤ ∫ b, |Ω_B.indicator Φ_quad b| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _b, B_quad ∂μ :=
            MeasureTheory.integral_mono hΦqΩ_int.abs (integrable_const B_quad) fun b ↦ by
              by_cases hb : b ∈ Ω_B <;> simp [hb, hBq b, hBq_nn]
        _ = B_quad := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    have hN_tail : |N_q - ∫ b, Φ_quad b ∂μ| ≤ B_quad * η_tail := by
      have hsp_q : ∫ b, Φ_quad b ∂μ = N_q + ∫ b, Ω_Bᶜ.indicator Φ_quad b ∂μ := by
        dsimp only [N_q]
        rw [← MeasureTheory.integral_add hΦqΩ_int hΦqΩc_int]
        have hpt : ∀ a : α,
            Ω_B.indicator Φ_quad a + Ω_Bᶜ.indicator Φ_quad a = Φ_quad a :=
          fun a ↦ congr_fun (Set.indicator_self_add_compl Ω_B Φ_quad) a
        simp_rw [hpt]
      have hsub_eq :
          N_q - ∫ b, Φ_quad b ∂μ = -(∫ b, Ω_Bᶜ.indicator Φ_quad b ∂μ) := by
        linarith
      rw [hsub_eq, abs_neg]
      calc |∫ b, Ω_Bᶜ.indicator Φ_quad b ∂μ|
          ≤ ∫ b, |Ω_Bᶜ.indicator Φ_quad b| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ b, B_quad * Ω_Bᶜ.indicator (fun _ ↦ (1 : ℝ)) b ∂μ :=
            MeasureTheory.integral_mono hΦqΩc_int.abs (h1Ωc_int.const_mul B_quad) fun b ↦ by
              by_cases hb : b ∈ Ω_Bᶜ
              · simp [Set.indicator_of_mem hb, hBq b]
              · simp [Set.indicator_of_notMem hb]
        _ = B_quad * (μ Ω_Bᶜ).toReal := by
            rw [MeasureTheory.integral_const_mul, hp_Ωc]
        _ ≤ B_quad * η_tail := mul_le_mul_of_nonneg_left htail hBq_nn
    have hZ_sub1 : |Z_W - 1| ≤ η_W + η_tail := by
      have ht := abs_add_le (Z_W - p_Ω) (p_Ω - 1)
      rw [sub_add_sub_cancel] at ht
      have hp1 : |p_Ω - 1| ≤ η_tail := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hrat_q : |N_qW / Z_W - N_q| ≤ 4 * B_quad * η_W + 2 * B_quad * η_tail := by
      have hrew : N_qW / Z_W - N_q = ((N_qW - N_q) - N_q * (Z_W - 1)) / Z_W := by
        field_simp [hZ_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      have ht := abs_sub (N_qW - N_q) (N_q * (Z_W - 1))
      rw [abs_mul] at ht
      have hm : |N_q| * |Z_W - 1| ≤ B_quad * (η_W + η_tail) :=
        mul_le_mul hN_q_abs hZ_sub1 (abs_nonneg _) hBq_nn
      have hnum : |N_qW - N_q - N_q * (Z_W - 1)| ≤ 2 * B_quad * η_W + B_quad * η_tail := by
        linarith
      have h2Z : 1 ≤ 2 * Z_W := by linarith
      have hrhs_ge : 2 * B_quad * η_W + B_quad * η_tail ≤
          (4 * B_quad * η_W + 2 * B_quad * η_tail) * Z_W := by
        have hnn : 0 ≤ 2 * B_quad * η_W + B_quad * η_tail := by positivity
        nlinarith
      exact hnum.trans hrhs_ge
    have hrat_obs : |N_Φ / Z_W - N_qW / Z_W| ≤ η_obs := by
      rw [← sub_div, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      exact hN_obs
    have htel : N_Φ / Z_W - ∫ b, Φ_quad b ∂μ =
        (N_Φ / Z_W - N_qW / Z_W) + ((N_qW / Z_W - N_q) + (N_q - ∫ b, Φ_quad b ∂μ)) := by
      ring
    rw [htel]
    have ha1 := abs_add_le (N_Φ / Z_W - N_qW / Z_W)
      ((N_qW / Z_W - N_q) + (N_q - ∫ b, Φ_quad b ∂μ))
    have ha2 := abs_add_le (N_qW / Z_W - N_q) (N_q - ∫ b, Φ_quad b ∂μ)
    have hBt_nn : 0 ≤ B_quad * η_tail := mul_nonneg hBq_nn hη_t_nn
    linarith

private lemma quadCubeCurvField_and_prod_rem_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M : ℕ} [NeZero M]
    (B : Link4D (cube4 M) → F.lieAlg)
    {R_B β : ℝ} (hRB : 0 ≤ R_B) (hβ_max : max 1 ((2 * R_B) ^ 2) ≤ β)
    (hB : ∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ R_B)
    (z₀ z₁ : Site4D (cube4 M)) :
    |quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B e)| ≤
      (8 / (d : ℝ)) * R_B ^ 2 / β ∧
    |(1 - plaqCubeCellField F.wilsonPlaq z₀
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) *
        (1 - plaqCubeCellField F.wilsonPlaq z₁
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) -
      quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B e) *
        quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B e)| ≤
      (16320 / (d : ℝ) ^ 2) * R_B ^ 5 / (β ^ 2 * Real.sqrt β) := by
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ_max
  have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ1
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  let δ_A : ℝ := R_B / Real.sqrt β
  have hδ0 : 0 ≤ δ_A := div_nonneg hRB hsq_pos.le
  have h2RB : (2 * R_B) ^ 2 ≤ β := le_trans (le_max_right _ _) hβ_max
  have hδ_half : δ_A ≤ 1 / 2 := by
    dsimp only [δ_A]
    rw [div_le_div_iff₀ hsq_pos zero_lt_two, one_mul]
    have h1 := Real.sqrt_le_sqrt h2RB
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith
  have hδ1 : δ_A ≤ 1 := hδ_half.trans (by norm_num)
  have hX_le : ∀ e : Link4D (cube4 M), frobNorm ((1 / Real.sqrt β) • B e).1 ≤ δ_A := by
    intro e
    rw [Submodule.coe_smul_of_tower, frobNorm_smul, abs_of_pos (one_div_pos.mpr hsq_pos)]
    calc (1 / Real.sqrt β) * frobNorm (B e).1
        ≤ (1 / Real.sqrt β) * R_B := mul_le_mul_of_nonneg_left (hB e) (by positivity)
      _ = δ_A := one_div_mul_eq_div _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have hquad_bdd : ∀ z : Site4D (cube4 M),
      |quadCubeCurvField F z (fun e ↦ (1 / Real.sqrt β) • B e)| ≤
        (8 / (d : ℝ)) * δ_A ^ 2 := by
    intro z
    unfold quadCubeCurvField
    have hnn : 0 ≤ (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
        frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1)
          (cubeShiftSite z f.1.1, f.1.2)) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [abs_of_nonneg hnn]
    have hcurl_le : ∀ p : Plaquette4D (cube4 M),
        frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p) ^ 2 ≤
          16 * δ_A ^ 2 := by
      intro p
      have hc :
          frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p) ≤ 4 * δ_A := by
        unfold linPlaqCurl
        have s1 := frobNorm_sub_le
          (((1 / Real.sqrt β) • B (p.1, p.2.1.1)).1 +
            ((1 / Real.sqrt β) • B (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 -
            ((1 / Real.sqrt β) • B (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1)
          ((1 / Real.sqrt β) • B (p.1, p.2.1.2)).1
        have s2 := frobNorm_sub_le
          (((1 / Real.sqrt β) • B (p.1, p.2.1.1)).1 +
            ((1 / Real.sqrt β) • B (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1)
          ((1 / Real.sqrt β) • B (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1
        have s3 := frobNorm_add_le
          ((1 / Real.sqrt β) • B (p.1, p.2.1.1)).1
          ((1 / Real.sqrt β) • B (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1
        linarith [hX_le (p.1, p.2.1.1), hX_le (shiftSite4D p.1 p.2.1.1, p.2.1.2),
          hX_le (shiftSite4D p.1 p.2.1.2, p.2.1.1), hX_le (p.1, p.2.1.2)]
      calc frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1) p) ^ 2
          ≤ (4 * δ_A) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hc 2
        _ = 16 * δ_A ^ 2 := by ring
    set g_curl : CubeFace4D → ℝ := fun f ↦
      frobNorm (linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B e).1)
        (cubeShiftSite z f.1.1, f.1.2)) ^ 2
    have hsum_le : (∑ f : CubeFace4D, g_curl f) ≤ 24 * (16 * δ_A ^ 2) := by
      calc (∑ f : CubeFace4D, g_curl f)
          ≤ ∑ _f : CubeFace4D, 16 * δ_A ^ 2 :=
            Finset.sum_le_sum fun f _ ↦ hcurl_le (cubeShiftSite z f.1.1, f.1.2)
        _ = 24 * (16 * δ_A ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
            ring
    calc (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D, g_curl f
        ≤ (1 / (48 * (d : ℝ))) * (24 * (16 * δ_A ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (8 / (d : ℝ)) * δ_A ^ 2 := by
          have h48 : (48 : ℝ)⁻¹ * (24 * 16) = 8 := by norm_num
          rw [one_div, _root_.mul_inv_rev, div_eq_mul_inv]
          linear_combination ((d : ℝ)⁻¹ * δ_A ^ 2) * h48
  have hexp_cell := (faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
    F (fun e ↦ (1 / Real.sqrt β) • B e) hδ0 hδ1 hX_le).2.2
  have hq0 := hquad_bdd z₀
  have hq1 := hquad_bdd z₁
  have hd0 := (hexp_cell z₀).1
  have hd1 := (hexp_cell z₁).1
  have hq0_rew : (8 / (d : ℝ)) * δ_A ^ 2 = (8 / (d : ℝ)) * R_B ^ 2 / β := by
    dsimp only [δ_A]
    rw [div_pow, Real.sq_sqrt hβ_pos.le, mul_div_assoc]
  refine ⟨hq0.trans_eq hq0_rew, ?_⟩
  set φ₀ := 1 - plaqCubeCellField F.wilsonPlaq z₀
    (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))
  set φ₁ := 1 - plaqCubeCellField F.wilsonPlaq z₁
    (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))
  set Q₀ := quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B e)
  set Q₁ := quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B e)
  have hid : φ₀ * φ₁ - Q₀ * Q₁ =
      (φ₀ - Q₀) * Q₁ + Q₀ * (φ₁ - Q₁) + (φ₀ - Q₀) * (φ₁ - Q₁) := by ring
  rw [hid]
  have ht1 : |(φ₀ - Q₀) * Q₁| ≤ (960 / (d : ℝ) ^ 2) * δ_A ^ 5 := by
    rw [abs_mul]
    calc |φ₀ - Q₀| * |Q₁|
        ≤ ((120 / (d : ℝ)) * δ_A ^ 3) * ((8 / (d : ℝ)) * δ_A ^ 2) :=
          mul_le_mul hd0 hq1 (abs_nonneg _) (by positivity)
      _ = (960 / (d : ℝ) ^ 2) * δ_A ^ 5 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
  have ht2 : |Q₀ * (φ₁ - Q₁)| ≤ (960 / (d : ℝ) ^ 2) * δ_A ^ 5 := by
    rw [abs_mul]
    calc |Q₀| * |φ₁ - Q₁|
        ≤ ((8 / (d : ℝ)) * δ_A ^ 2) * ((120 / (d : ℝ)) * δ_A ^ 3) :=
          mul_le_mul hq0 hd1 (abs_nonneg _) (by positivity)
      _ = (960 / (d : ℝ) ^ 2) * δ_A ^ 5 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
  have hδ6_le5 : δ_A ^ 6 ≤ δ_A ^ 5 := by
    calc δ_A ^ 6 = δ_A ^ 5 * δ_A := by ring
      _ ≤ δ_A ^ 5 * 1 := mul_le_mul_of_nonneg_left hδ1 (pow_nonneg hδ0 5)
      _ = δ_A ^ 5 := mul_one _
  have ht3 : |(φ₀ - Q₀) * (φ₁ - Q₁)| ≤ (14400 / (d : ℝ) ^ 2) * δ_A ^ 5 := by
    rw [abs_mul]
    calc |φ₀ - Q₀| * |φ₁ - Q₁|
        ≤ ((120 / (d : ℝ)) * δ_A ^ 3) * ((120 / (d : ℝ)) * δ_A ^ 3) :=
          mul_le_mul hd0 hd1 (abs_nonneg _) (by positivity)
      _ = (14400 / (d : ℝ) ^ 2) * δ_A ^ 6 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
      _ ≤ (14400 / (d : ℝ) ^ 2) * δ_A ^ 5 :=
          mul_le_mul_of_nonneg_left hδ6_le5 (by positivity)
  have hδ5_eq : (16320 / (d : ℝ) ^ 2) * δ_A ^ 5 =
      (16320 / (d : ℝ) ^ 2) * R_B ^ 5 / (β ^ 2 * Real.sqrt β) := by
    dsimp only [δ_A]
    have hsq5 : (Real.sqrt β) ^ 5 = β ^ 2 * Real.sqrt β := by
      calc (Real.sqrt β) ^ 5 = ((Real.sqrt β) ^ 2) ^ 2 * Real.sqrt β := by ring
        _ = β ^ 2 * Real.sqrt β := by rw [Real.sq_sqrt hβ_pos.le]
    rw [div_pow, hsq5, mul_div_assoc]
  have ha1 :=
    abs_add_le ((φ₀ - Q₀) * Q₁ + Q₀ * (φ₁ - Q₁)) ((φ₀ - Q₀) * (φ₁ - Q₁))
  have ha2 := abs_add_le ((φ₀ - Q₀) * Q₁) (Q₀ * (φ₁ - Q₁))
  have hsum_c : (960 / (d : ℝ) ^ 2) * δ_A ^ 5 + (960 / (d : ℝ) ^ 2) * δ_A ^ 5 +
      (14400 / (d : ℝ) ^ 2) * δ_A ^ 5 = (16320 / (d : ℝ) ^ 2) * δ_A ^ 5 := by ring
  linarith

/-- `±B`-symmetrized non-abelian Boltzmann-Haar saddle tilt weight on `cube4 M` around the
    quadratic curl action `(1 / 2) ∑_p ‖linPlaqCurl B p‖_F^2` (`LCPQ2c`, `§9CJ.6`). -/
def lcpqSymBoltzmannHaarWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] (β : ℝ)
    (B : Link4D (cube4 M) → F.lieAlg)
    (B_L : Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.exp
        (-((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β
                (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) -
            (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
              frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2)) *
        (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B_L e)) +
      Real.exp
        (-((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
              wilsonAction4D F.wilsonPlaq β
                (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e)))) -
            (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
              frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2)) *
        (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • (-B_L e))))

/-- `±B`-symmetrized 2-point `1 - plaqCubeCellField` product at `X_β = ±(1 / √β) • B`. -/
def lcpqSymTwoPointCellProd
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M : ℕ} (β : ℝ) (z₀ z₁ : Site4D (cube4 M))
    (B : Link4D (cube4 M) → F.lieAlg) : ℝ :=
  (1 / 2 : ℝ) *
    ((1 - plaqCubeCellField F.wilsonPlaq z₀
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) *
        (1 - plaqCubeCellField F.wilsonPlaq z₁
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) +
      (1 - plaqCubeCellField F.wilsonPlaq z₀
          (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e)))) *
        (1 - plaqCubeCellField F.wilsonPlaq z₁
          (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e)))))

/-- **`LCPQ2c` (`smallField_ball_even_boltzmann_haar_pinch_bounds`):**
    Concrete non-abelian weak-coupling ball bounds (`0` open hypotheses) on
    `{B | ∀ e, frobNorm (B e).1 ≤ R_B}` (`X_β = (1 / √β) • B`):
    1. **Even Curved-Haar Link Product (`haarExpJacobian_neg`):**
       `∏_e haarExpJacobian` is strictly even under `B ↦ -B` and obeys
       `0 ≤ 1 - ∏_e haarExpJacobian ≤ (killingRatio L / 4) * M^4 * R_B^2 / β`.
    2. **Pure `O(1 / β)` `±B`-Symmetrized Boltzmann-Haar Weight (`0` `1 / √β`):**
       averaging `B` and `-B` cancels the `O(1 / √β)` 3-gluon cubic term identically, leaving
       `|(1 / 2) * (exp(-ΔS(B)) * J(B) + exp(-ΔS(-B)) * J(-B)) - 1| ≤
       (624 * M^4 * R_B^4 + 1036800 * M^8 * R_B^6 + (killingRatio L / 4) * M^4 * R_B^2) / β`.
    3. **2-Point Curvature Observable Product Remainder (`O(R_B^5 / (β^2 * √β))`):**
       `|quadCubeCurvField F z X_β| ≤ (8 / d) * R_B^2 / β` and
       `|(1 - plaqCubeCellField z₀) * (1 - plaqCubeCellField z₁) -
       quadCubeCurvField z₀ * quadCubeCurvField z₁| ≤
       (16320 / d^2) * R_B^5 / (β^2 * √β)`. -/
theorem smallField_ball_even_boltzmann_haar_pinch_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_haar : ℝ, 0 < r_haar ∧
      (∀ {M : ℕ} [NeZero M]
        (B : Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L))
        {R_B β : ℝ},
        0 ≤ R_B → 0 < β → (R_B / r_haar) ^ 2 ≤ β →
        (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ R_B) →
        (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • (-B e))) =
          (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ∧
        0 ≤ 1 - ∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e) ∧
        1 - (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ≤
          (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β) ∧
      (∀ {M : ℕ} [NeZero M]
        (B : Link4D (cube4 M) → F.lieAlg)
        (B_L : Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L))
        {R_B β : ℝ},
        0 ≤ R_B →
        max 1 ((2 * R_B) ^ 2) ≤ β →
        (32 * R_B ^ 2) ^ 2 < β →
        (R_B / r_haar) ^ 2 ≤ β →
        720 * (M : ℝ) ^ 4 * R_B ^ 3 ≤ Real.sqrt β →
        (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ R_B) →
        (∀ e : Link4D (cube4 M), frobNorm (B_L e).1 ≤ R_B) →
        |(1 / 2 : ℝ) *
            (Real.exp
                (-((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
                      wilsonAction4D F.wilsonPlaq β
                        (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) -
                    (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
                      frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2)) *
                (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B_L e)) +
              Real.exp
                (-((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
                      wilsonAction4D F.wilsonPlaq β
                        (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e)))) -
                    (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
                      frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2)) *
                (∏ e : Link4D (cube4 M),
                  haarExpJacobian ((1 / Real.sqrt β) • (-B_L e)))) - 1| ≤
          (624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
            (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) / β ∧
        ∀ z₀ z₁ : Site4D (cube4 M),
          |quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B e)| ≤
            (8 / (d : ℝ)) * R_B ^ 2 / β ∧
          |(1 - plaqCubeCellField F.wilsonPlaq z₀
                (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) *
              (1 - plaqCubeCellField F.wilsonPlaq z₁
                (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) -
            quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B e) *
              quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B e)| ≤
            (16320 / (d : ℝ) ^ 2) * R_B ^ 5 / (β ^ 2 * Real.sqrt β)) := by
  obtain ⟨r_haar, _, hr_pos, _, hhaar⟩ :=
    (scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds F L).2
  let r_h : ℝ := min r_haar (1 / 10)
  have hrh_pos : 0 < r_h := lt_min hr_pos (by norm_num)
  have hrh_le1 : r_h ≤ r_haar := min_le_left _ _
  have hrh_le10 : r_h ≤ 1 / 10 := min_le_right _ _
  have hJ_props : ∀ {M : ℕ} [NeZero M]
      (B : Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L))
      {R_B β : ℝ},
      0 ≤ R_B → 0 < β → (R_B / r_h) ^ 2 ≤ β →
      (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ R_B) →
      (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • (-B e))) =
        (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ∧
      0 < (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ∧
      0 ≤ 1 - ∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e) ∧
      1 - (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ≤
        (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β := by
    intro M _ B R_B β hRB hβ_pos hβ_rh hB
    have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hβ_haar : (R_B / r_haar) ^ 2 ≤ β := by
      have hdiv : R_B / r_haar ≤ R_B / r_h :=
        div_le_div_of_nonneg_left hRB hrh_pos hrh_le1
      exact (pow_le_pow_left₀ (div_nonneg hRB hr_pos.le) hdiv 2).trans hβ_rh
    have hprod_even :
        (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • (-B e))) =
          (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [smul_neg, haarExpJacobian_neg]
    obtain ⟨hlog_nn, hlog_hi, _⟩ := hhaar B hRB hβ_pos hβ_haar hB
    set J := ∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)
    have hRB_le : R_B / Real.sqrt β ≤ r_h := by
      have h1 := Real.sqrt_le_sqrt hβ_rh
      rw [Real.sqrt_sq (div_nonneg hRB hrh_pos.le), div_le_iff₀ hrh_pos] at h1
      rw [div_le_iff₀ hsq_pos]
      linarith
    have hJ_pos : 0 < J := by
      refine Finset.prod_pos fun e _ ↦ haarExpJacobian_pos ?_
      rw [Submodule.coe_smul_of_tower, frobNorm_smul, abs_of_pos (one_div_pos.mpr hsq_pos)]
      calc (1 / Real.sqrt β) * frobNorm (B e).1
          ≤ (1 / Real.sqrt β) * R_B := mul_le_mul_of_nonneg_left (hB e) (by positivity)
        _ = R_B / Real.sqrt β := one_div_mul_eq_div _ _
        _ ≤ r_h := hRB_le
        _ ≤ 1 / 10 := hrh_le10
    have hJ_le1 : J ≤ 1 := by
      rw [← Real.exp_log hJ_pos]
      have hl0 : Real.log J ≤ 0 := by linarith
      exact (Real.exp_le_exp.mpr hl0).trans_eq Real.exp_zero
    have h1_sub_J : 1 - J ≤ -Real.log J := by
      have he := Real.add_one_le_exp (Real.log J)
      rw [Real.exp_log hJ_pos] at he
      linarith
    exact ⟨hprod_even, hJ_pos, sub_nonneg.mpr hJ_le1, h1_sub_J.trans hlog_hi⟩
  refine ⟨r_h, hrh_pos,
    fun {M} _ B {R_B β} hRB hβ_pos hβ_rh hB ↦ ?_,
    fun {M} _ B B_L {R_B β} hRB hβ_max hβ_sf hβ_rh h720 hB hB_L ↦ ?_⟩
  · obtain ⟨heven, _, hnn, hhi⟩ := hJ_props B hRB hβ_pos hβ_rh hB
    exact ⟨heven, hnn, hhi⟩
  · have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ_max
    have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ1
    have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    obtain ⟨heven_J, hJ_pos, h1J_nn, h1J_hi⟩ := hJ_props B_L hRB hβ_pos hβ_rh hB_L
    have hsc := (scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds F L).1
      B hRB hB hβ_max hβ_sf
    have hneg_B : ∀ e : Link4D (cube4 M), frobNorm ((-B) e).1 ≤ R_B := by
      intro e
      change frobNorm (-(B e).1) ≤ R_B
      rw [frobNorm_neg]
      exact hB e
    have hsc_neg := (scaled_sqrtBeta_action_and_curvedHaar_linkProd_bounds F L).1
      (-B) hRB hneg_B hβ_max hβ_sf
    set Q_sum := (1 / 2 : ℝ) * ∑ p : Plaquette4D (cube4 M),
      frobNorm (linPlaqCurl (fun e ↦ (B e).1) p) ^ 2
    set u_pos := -((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
        wilsonAction4D F.wilsonPlaq β
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) - Q_sum)
    set u_neg := -((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
        wilsonAction4D F.wilsonPlaq β
          (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e)))) - Q_sum)
    have hfun_neg : (fun e : Link4D (cube4 M) ↦ (1 / Real.sqrt β) • ((-B) e)) =
        fun e ↦ -((1 / Real.sqrt β) • B e) := by
      funext e; simp [Pi.neg_apply, smul_neg]
    have hQ_neg : (1 / 2 : ℝ) * (∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (fun e ↦ ((-B) e).1) p) ^ 2) = Q_sum := by
      dsimp only [Q_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hc : linPlaqCurl (fun e ↦ ((-B) e).1) p = -linPlaqCurl (fun e ↦ (B e).1) p := by
        unfold linPlaqCurl
        have hn : ∀ e : Link4D (cube4 M), ((-B) e).1 = -(B e).1 := fun _ ↦ rfl
        simp_rw [hn]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
        ring
      rw [hc, frobNorm_neg]
    have hu_pos_abs : |u_pos| ≤ 720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β := by
      dsimp only [u_pos]
      rw [abs_neg]
      exact hsc.2.2.1
    have hu_neg_abs : |u_neg| ≤ 720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β := by
      dsimp only [u_neg]
      rw [abs_neg]
      have h := hsc_neg.2.2.1
      rwa [hfun_neg, hQ_neg] at h
    have h720_le1 : 720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β ≤ 1 :=
      (div_le_one hsq_pos).mpr h720
    have hu_sym_abs : |(u_pos + u_neg) / 2| ≤ 624 * (M : ℝ) ^ 4 * R_B ^ 4 / β := by
      have hid : (u_pos + u_neg) / 2 =
          -(((1 / 2 : ℝ) *
              ((wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
                  wilsonAction4D F.wilsonPlaq β
                    (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B e))) +
                (wilsonAction4D F.wilsonPlaq β (fun _ : Link4D (cube4 M) ↦ 1) -
                  wilsonAction4D F.wilsonPlaq β
                    (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B e)))))) -
            Q_sum) := by
        dsimp only [u_pos, u_neg]; ring
      rw [hid, abs_neg]
      exact hsc.2.2.2
    have hcosh := even_cosh_tilt_and_prob_ratio_perturb_le.{0}.1
      (hu_pos_abs.trans h720_le1) (hu_neg_abs.trans h720_le1)
    have hup_sq : u_pos ^ 2 ≤ 518400 * (M : ℝ) ^ 8 * R_B ^ 6 / β := by
      rw [← sq_abs]
      calc |u_pos| ^ 2 ≤ (720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hu_pos_abs 2
        _ = 518400 * (M : ℝ) ^ 8 * R_B ^ 6 / β := by
            rw [div_pow, Real.sq_sqrt hβ_pos.le]
            ring
    have hun_sq : u_neg ^ 2 ≤ 518400 * (M : ℝ) ^ 8 * R_B ^ 6 / β := by
      rw [← sq_abs]
      calc |u_neg| ^ 2 ≤ (720 * (M : ℝ) ^ 4 * R_B ^ 3 / Real.sqrt β) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hu_neg_abs 2
        _ = 518400 * (M : ℝ) ^ 8 * R_B ^ 6 / β := by
            rw [div_pow, Real.sq_sqrt hβ_pos.le]
            ring
    set J := ∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B_L e)
    have hJ_le1 : J ≤ 1 := by linarith
    have hw_bound : |(1 / 2 : ℝ) * (Real.exp u_pos * J + Real.exp u_neg * J) - 1| ≤
        (624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
          (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) / β := by
      have hid : (1 / 2 : ℝ) * (Real.exp u_pos * J + Real.exp u_neg * J) - 1 =
          ((1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1) * J - (1 - J) := by ring
      rw [hid]
      have ht := abs_sub
        (((1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1) * J) (1 - J)
      rw [abs_mul, abs_of_pos hJ_pos, abs_of_nonneg h1J_nn] at ht
      have hmJ : |(1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1| * J ≤
          |(1 / 2 : ℝ) * (Real.exp u_pos + Real.exp u_neg) - 1| * 1 :=
        mul_le_mul_of_nonneg_left hJ_le1 (abs_nonneg _)
      have hsum_e : |(u_pos + u_neg) / 2| + u_pos ^ 2 + u_neg ^ 2 +
            (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β ≤
          (624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
            (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) / β := by
        have h1 : 624 * (M : ℝ) ^ 4 * R_B ^ 4 / β +
              518400 * (M : ℝ) ^ 8 * R_B ^ 6 / β +
              518400 * (M : ℝ) ^ 8 * R_B ^ 6 / β +
              (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2 / β =
            (624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
              (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) / β := by ring
        linarith
      linarith
    rw [heven_J]
    exact ⟨hw_bound, fun z₀ z₁ ↦
      quadCubeCurvField_and_prod_rem_bounds F B hRB hβ_max hB z₀ z₁⟩

/-- **`LCPQ2d` (`quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate`):**
    Upgraded for `§9CJ.5–6`:
    1. For `1 ≤ α_pinch` and `β_seq → +∞`, `C / (β_seq s)^α_pinch → 0`
       (`0` open hypotheses).
    2. **Direct Composition of `LCPQ2b.2` + `LCPQ2c` (`§9CJ.6`, `0` open hypotheses):** on any
       probability space `(α, μ)` with measurable ball `Ω_B`, the normalized expectation of
       `lcpqSymTwoPointCellProd` tilted by `lcpqSymBoltzmannHaarWeight` on `Ω_B` approximates
       `∫ quadCubeCurvField z₀ * quadCubeCurvField z₁ ∂μ` within explicit
       `O(1 / (β^2 √β)) + O(1 / β) + 4 B_quad η_tail`.
    3. **Joint `(q_uv, r)` Saddle Pinch Reduction (`§9CJ.5`):** reduces joint `(q_uv, r)` saddle
       convergence on `M_oct q_uv` to `C_sad q_uv / √β_{s₁} + η_wrap_sad q_uv` with
       `Tendsto η_wrap_sad atTop (𝓝 0)`. -/
theorem quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate :
    (∀ {α_pinch : ℕ}, 1 ≤ α_pinch → ∀ {β_seq : ℕ → ℝ},
      Tendsto β_seq atTop atTop → ∀ C : ℝ,
        Tendsto (fun s : ℕ ↦ C / (β_seq s) ^ α_pinch) atTop (𝓝 0)) ∧
    (∀ {G α : Type*}
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ r_haar : ℝ, 0 < r_haar ∧
        ∀ [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
          {M : ℕ} [NeZero M] (z₀ z₁ : Site4D (cube4 M))
          (B_coord : α → Link4D (cube4 M) → F.lieAlg)
          (B_L : α → Link4D (cube4 M) → lieTangent (carrierRange L) (isClosed_carrierRange L))
          {Ω_B : Set α}, MeasurableSet Ω_B →
          ∀ {R_B β η_tail B_quad : ℝ},
            0 ≤ R_B → 0 ≤ η_tail → η_tail ≤ 1 / 4 → 0 ≤ B_quad →
            max 1 ((2 * R_B) ^ 2) ≤ β →
            (32 * R_B ^ 2) ^ 2 < β →
            (R_B / r_haar) ^ 2 ≤ β →
            720 * (M : ℝ) ^ 4 * R_B ^ 3 ≤ Real.sqrt β →
            4 * (624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
              (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) ≤ β →
            Integrable (Ω_B.indicator
              (fun ω ↦ lcpqSymBoltzmannHaarWeight F L β (B_coord ω) (B_L ω))) μ →
            Integrable (Ω_B.indicator
              (fun ω ↦ lcpqSymTwoPointCellProd F β z₀ z₁ (B_coord ω) *
                lcpqSymBoltzmannHaarWeight F L β (B_coord ω) (B_L ω))) μ →
            Integrable
              (fun ω ↦ quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) *
                quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e)) μ →
            (μ Ω_Bᶜ).toReal ≤ η_tail →
            (∀ ω ∈ Ω_B,
              (∀ e : Link4D (cube4 M), frobNorm (B_coord ω e).1 ≤ R_B) ∧
              (∀ e : Link4D (cube4 M), frobNorm (B_L ω e).1 ≤ R_B)) →
            (∀ ω : α,
              |quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) *
                  quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e)| ≤
                B_quad) →
            |(∫ ω, Ω_B.indicator
                  (fun x ↦ lcpqSymTwoPointCellProd F β z₀ z₁ (B_coord x) *
                    lcpqSymBoltzmannHaarWeight F L β (B_coord x) (B_L x)) ω ∂μ) /
                (∫ ω, Ω_B.indicator
                  (fun x ↦ lcpqSymBoltzmannHaarWeight F L β (B_coord x) (B_L x)) ω ∂μ) -
              ∫ ω, quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) *
                quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) ∂μ| ≤
              2 * ((16320 / (d : ℝ) ^ 2) * R_B ^ 5 / (β ^ 2 * Real.sqrt β)) +
                4 * B_quad *
                  ((624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
                    (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) / β) +
                4 * B_quad * η_tail) ∧
    (∀ {G_sc G : Type*}
      [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
      [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
      [MeasurableSpace G_sc] [BorelSpace G_sc]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ} {B_δ : ℝ}, 0 ≤ B_δ →
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) →
      (∀ m : ℕ, |δβ m| ≤ B_δ) →
      ∀ (M_oct : ℕ → ℕ) [∀ q_uv, NeZero (M_oct q_uv)]
      (M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ)
      {C_sad η_wrap_sad : ℕ → ℝ},
      (∀ q_uv : ℕ, 0 ≤ C_sad q_uv) →
      (∀ q_uv : ℕ, 0 ≤ η_wrap_sad q_uv) →
      Tendsto η_wrap_sad atTop (𝓝 0) →
      (∀ (q_uv : ℕ) {r : ℝ},
        0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
        1 ≤ faithfulTwoLoopBetaSchedule F_sc β_cross δβ
          (movingOctaveSel ℓ_conf M₁ q_uv r) →
        ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 *
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_oct q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (M_oct q_uv)))
                2 x -
              gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_lat q_uv r x)| ≤
            C_sad q_uv / Real.sqrt
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv r)) +
              η_wrap_sad q_uv) →
      ∀ (ε : ℝ), 0 < ε → ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
        ∃ r_q : ℝ, 0 < r_q ∧
          ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |smallFieldCondSiteCorr G_sc F_sc
                    (1 / Real.sqrt
                      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                        (movingOctaveSel ℓ_conf M₁ q_uv r)))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (M_oct q_uv)
                    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulRescaledCubeField F_sc
                      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                        (movingOctaveSel ℓ_conf M₁ q_uv r))
                      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                        (movingOctaveSel ℓ_conf M₁ q_uv r))
                      (cube4 (M_oct q_uv)))
                    2 x -
                  gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (M_lat q_uv r x)| ≤ ε) := by
  refine ⟨fun {α_pinch} hα {β_seq} hβ_top C ↦ ?_,
    fun {G α} _ _ _ _ _ _ _ _ {d} F L ↦ ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := max 1 (|C| / ε + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hβ_top.eventually_ge_atTop B)
    refine ⟨S, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hBs : B ≤ β_seq s := hS s hs
    have hβ1 : 1 ≤ β_seq s := le_trans hB1 hBs
    have hβ_pos : 0 < β_seq s := lt_of_lt_of_le one_pos hβ1
    have hpow_ge : β_seq s ≤ (β_seq s) ^ α_pinch := by
      simpa only [pow_one] using pow_le_pow_right₀ hβ1 hα
    have hpow_pos : 0 < (β_seq s) ^ α_pinch := pow_pos hβ_pos α_pinch
    rw [abs_div, abs_of_pos hpow_pos, div_lt_iff₀ hpow_pos]
    have hC_lt : |C| < B * ε := by
      have hgt : |C| / ε + 1 ≤ B := le_max_right _ _
      have hm := mul_le_mul_of_nonneg_right hgt hε.le
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hm
      linarith
    have hBe : B * ε ≤ (β_seq s) ^ α_pinch * ε :=
      mul_le_mul_of_nonneg_right (hBs.trans hpow_ge) hε.le
    linarith
  · obtain ⟨r_haar, hr_pos, _, h2c⟩ := smallField_ball_even_boltzmann_haar_pinch_bounds F L
    refine ⟨r_haar, hr_pos,
      fun _ μ _ {M} _ z₀ z₁ B_coord B_L {Ω_B} hΩ {R_B β η_tail B_quad}
        hRB hη_t_nn hη_t_hi hBq_nn hβ_max hβ_sf hβ_rh h720 hβ_q4
        hW_int hΦW_int hΦq_int htail hball hBq ↦ ?_⟩
    have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ_max
    have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ1
    have hk_pos : 0 < killingRatio L := killingRatio_pos L
    set η_W : ℝ := (624 * (M : ℝ) ^ 4 * R_B ^ 4 + 1036800 * (M : ℝ) ^ 8 * R_B ^ 6 +
      (killingRatio L / 4) * (M : ℝ) ^ 4 * R_B ^ 2) / β
    set η_obs : ℝ := (16320 / (d : ℝ) ^ 2) * R_B ^ 5 / (β ^ 2 * Real.sqrt β)
    have hη_W_nn : 0 ≤ η_W := by dsimp only [η_W]; positivity
    have hη_W_hi : η_W ≤ 1 / 4 := by
      dsimp only [η_W]
      rw [div_le_div_iff₀ hβ_pos (by norm_num)]
      linarith
    have hη_o_nn : 0 ≤ η_obs := by dsimp only [η_obs]; positivity
    have hW_bdd : ∀ ω ∈ Ω_B,
        |lcpqSymBoltzmannHaarWeight F L β (B_coord ω) (B_L ω) - 1| ≤ η_W := by
      intro ω hω
      exact (h2c (B_coord ω) (B_L ω) hRB hβ_max hβ_sf hβ_rh h720
        (hball ω hω).1 (hball ω hω).2).1
    have hobs_diff : ∀ ω ∈ Ω_B,
        |lcpqSymTwoPointCellProd F β z₀ z₁ (B_coord ω) -
            quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) *
              quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e)| ≤
          η_obs := by
      intro ω hω
      obtain ⟨hBc, hBL⟩ := hball ω hω
      have hd_p :=
        ((h2c (B_coord ω) (B_L ω) hRB hβ_max hβ_sf hβ_rh h720 hBc hBL).2 z₀ z₁).2
      have hBc_neg : ∀ e : Link4D (cube4 M), frobNorm ((-B_coord ω) e).1 ≤ R_B := fun e ↦ by
        change frobNorm (-(B_coord ω e).1) ≤ R_B
        rw [frobNorm_neg]
        exact hBc e
      have hd_n0 :=
        ((h2c (-B_coord ω) (B_L ω) hRB hβ_max hβ_sf hβ_rh h720 hBc_neg hBL).2 z₀ z₁).2
      have hsmul_neg :
          (fun e : Link4D (cube4 M) ↦ (1 / Real.sqrt β) • ((-B_coord ω) e)) =
            fun e ↦ -((1 / Real.sqrt β) • B_coord ω e) := by
        funext e; simp [Pi.neg_apply, smul_neg]
      have hq_even : ∀ z : Site4D (cube4 M),
          quadCubeCurvField F z (fun e ↦ -((1 / Real.sqrt β) • B_coord ω e)) =
            quadCubeCurvField F z (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) := fun z ↦ by
        unfold quadCubeCurvField
        congr 1
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hc : linPlaqCurl (fun e ↦ (-((1 / Real.sqrt β) • B_coord ω e)).1)
              (cubeShiftSite z f.1.1, f.1.2) =
            -linPlaqCurl (fun e ↦ ((1 / Real.sqrt β) • B_coord ω e).1)
              (cubeShiftSite z f.1.1, f.1.2) := by
          unfold linPlaqCurl
          have hn : ∀ e : Link4D (cube4 M),
              (-((1 / Real.sqrt β) • B_coord ω e)).1 =
                -((1 / Real.sqrt β) • B_coord ω e).1 := fun _ ↦ rfl
          simp_rw [hn]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [hc, frobNorm_neg]
      rw [hsmul_neg, hq_even z₀, hq_even z₁] at hd_n0
      set P_pos := (1 - plaqCubeCellField F.wilsonPlaq z₀
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B_coord ω e))) *
        (1 - plaqCubeCellField F.wilsonPlaq z₁
          (faithfulExpConfig F (fun e ↦ (1 / Real.sqrt β) • B_coord ω e)))
      set P_neg := (1 - plaqCubeCellField F.wilsonPlaq z₀
          (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B_coord ω e)))) *
        (1 - plaqCubeCellField F.wilsonPlaq z₁
          (faithfulExpConfig F (fun e ↦ -((1 / Real.sqrt β) • B_coord ω e))))
      set Q_prod := quadCubeCurvField F z₀ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e) *
        quadCubeCurvField F z₁ (fun e ↦ (1 / Real.sqrt β) • B_coord ω e)
      have hsplit : lcpqSymTwoPointCellProd F β z₀ z₁ (B_coord ω) - Q_prod =
          (1 / 2 : ℝ) * (P_pos - Q_prod) + (1 / 2 : ℝ) * (P_neg - Q_prod) := by
        unfold lcpqSymTwoPointCellProd
        dsimp only [P_pos, P_neg, Q_prod]
        ring
      rw [hsplit]
      have ha := abs_add_le ((1 / 2 : ℝ) * (P_pos - Q_prod)) ((1 / 2 : ℝ) * (P_neg - Q_prod))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
      linarith [ha, hd_p, hd_n0]
    exact (even_cosh_tilt_and_prob_ratio_perturb_le.2 μ hΩ hW_int hΦW_int hΦq_int
      hη_t_nn hη_t_hi hη_W_nn hη_W_hi hη_o_nn hBq_nn htail hW_bdd hobs_diff hBq).2
  · intro G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_sc F_sc L ℓ_conf hℓ M₁ _
      β_cross hβc δβ B_δ hB_nn hδ_lo hδ_abs M_oct _ M_lat C_sad η_wrap_sad
      hCsad_nn _hwrap_nn hwrap_zero hsaddle_sqrt ε hε
    have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    set c₁ := faithfulOneLoopSlope F_sc
    have hc₁_pos : 0 < c₁ :=
      (movingOctaveSel_twoLoopBeta_squeeze_and_tendsto
        F_sc hℓ hM₁_pos 0 hβc hB_nn hδ_lo hδ_abs).1
    let K_mult : ℝ := (2 / c₁) ^ 2
    have hK_pos : 0 < K_mult := by dsimp only [K_mult]; positivity
    have hwrap_sc : Tendsto (fun q : ℕ ↦ K_mult * η_wrap_sad q) atTop (𝓝 0) := by
      simpa using hwrap_zero.const_mul K_mult
    obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp
      (hwrap_sc.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨q₀, fun {q_uv} hq_ge ↦ ?_⟩
    have hwrap_lt : K_mult * η_wrap_sad q_uv < ε / 2 := hq₀ q_uv hq_ge
    have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto
      F_sc hℓ hM₁_pos q_uv hβc hB_nn hδ_lo hδ_abs
    obtain ⟨r_rat, hr_rat_pos, hr_rat_spec⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp h2l.2.2.2.2.1 (1 / 2) (by norm_num)
    let B_req : ℝ := max 1 ((2 * K_mult * C_sad q_uv / ε + 1) ^ 2)
    have hB1 : 1 ≤ B_req := le_max_left _ _
    let L_req : ℝ := 2 * B_req / c₁ + 1
    have hL_pos : 0 < L_req := by dsimp only [L_req]; positivity
    have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
      lt_min (by norm_num) (div_pos hℓ (by positivity))
    let r_q : ℝ :=
      min (min (movingOctaveRadiusCap ℓ_conf M₁) (r_rat / 2)) (Real.exp (-L_req) / 2)
    have hr_q_pos : 0 < r_q :=
      lt_min (lt_min hcap_pos (half_pos hr_rat_pos)) (half_pos (Real.exp_pos _))
    refine ⟨r_q, hr_q_pos, fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
    have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ :=
      le_trans hr_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr_dist : dist r 0 < r_rat := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      have hle2 : r ≤ r_rat / 2 :=
        le_trans hr_le (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hr_lt_exp : r < Real.exp (-L_req) := by
      have h1 : r ≤ Real.exp (-L_req) / 2 := le_trans hr_le (min_le_right _ _)
      linarith [Real.exp_pos (-L_req)]
    have hinv_gt : Real.exp L_req < 1 / r := by
      rw [Real.exp_neg] at hr_lt_exp
      have h1 := one_div_lt_one_div_of_lt hr_pos hr_lt_exp
      conv at h1 => lhs; rw [one_div, inv_inv]
      exact h1
    have hLr_gt : L_req < Real.log (1 / r) := by
      have h := Real.log_lt_log (Real.exp_pos L_req) hinv_gt
      rwa [Real.log_exp] at h
    have hLr_pos : 0 < Real.log (1 / r) := lt_trans hL_pos hLr_gt
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set β₁ := faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁
    have hrat_half : |β₁ / (c₁ * Real.log (1 / r)) - 1| < 1 / 2 := by
      have h := hr_rat_spec hr_pos hr_dist
      rwa [Real.dist_eq] at h
    have hrat_lo : 1 / 2 ≤ β₁ / (c₁ * Real.log (1 / r)) := by
      linarith [(abs_lt.mp hrat_half).1]
    have hcL_pos : 0 < c₁ * Real.log (1 / r) := mul_pos hc₁_pos hLr_pos
    have hβ₁_lo_L : (c₁ / 2) * Real.log (1 / r) ≤ β₁ := by
      have hm := mul_le_mul_of_nonneg_right hrat_lo hcL_pos.le
      rw [div_mul_cancel₀ _ hcL_pos.ne'] at hm
      linarith
    have hβ₁_ge_B : B_req ≤ β₁ := by
      have hm : (c₁ / 2) * L_req < (c₁ / 2) * Real.log (1 / r) :=
        mul_lt_mul_of_pos_left hLr_gt (half_pos hc₁_pos)
      have heq : (c₁ / 2) * L_req = B_req + c₁ / 2 := by
        dsimp only [L_req]; field_simp [hc₁_pos.ne']
      linarith
    have hβ₁_ge1 : 1 ≤ β₁ := le_trans hB1 hβ₁_ge_B
    have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le one_pos hβ₁_ge1
    have hsq_pos : 0 < Real.sqrt β₁ := Real.sqrt_pos.mpr hβ₁_pos
    have hLr_le_β : Real.log (1 / r) ≤ (2 / c₁) * β₁ := by
      have hm := mul_le_mul_of_nonneg_left hβ₁_lo_L (by positivity : 0 ≤ 2 / c₁)
      have hid : (2 / c₁) * ((c₁ / 2) * Real.log (1 / r)) = Real.log (1 / r) := by
        field_simp [hc₁_pos.ne']
      rwa [hid] at hm
    have hLr2_le : (Real.log (1 / r)) ^ 2 ≤ K_mult * β₁ ^ 2 := by
      calc (Real.log (1 / r)) ^ 2 ≤ ((2 / c₁) * β₁) ^ 2 :=
            pow_le_pow_left₀ hLr_pos.le hLr_le_β 2
        _ = K_mult * β₁ ^ 2 := by dsimp only [K_mult]; ring
    have hsad := hsaddle_sqrt q_uv hr_pos hr_cap hβ₁_ge1 hδ h4δ x hx0 hx1
    set D_corr := |smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ (M_oct q_uv)
        (twoLoopSpacing ℓ_conf M₁ s₁)
        (faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁) β₁
          (cube4 (M_oct q_uv))) 2 x -
      gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L) β₁ (M_lat q_uv r x)|
    have hD_nn : 0 ≤ D_corr := abs_nonneg _
    have h1 : r ^ 8 * (Real.log (1 / r)) ^ 2 * D_corr ≤
        K_mult * (r ^ 8 * β₁ ^ 2 * D_corr) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLr2_le (by positivity : 0 ≤ r ^ 8))
        hD_nn
      linarith
    have h2 : K_mult * (r ^ 8 * β₁ ^ 2 * D_corr) ≤
        K_mult * (C_sad q_uv / Real.sqrt β₁) + K_mult * η_wrap_sad q_uv := by
      have hm := mul_le_mul_of_nonneg_left hsad hK_pos.le
      linarith
    have hsq_ge : 2 * K_mult * C_sad q_uv / ε + 1 ≤ Real.sqrt β₁ := by
      have hb2 : (2 * K_mult * C_sad q_uv / ε + 1) ^ 2 ≤ β₁ :=
        le_trans (le_max_right _ _) hβ₁_ge_B
      have hr1 := Real.sqrt_le_sqrt hb2
      have hnn : 0 ≤ 2 * K_mult * C_sad q_uv / ε + 1 := by
        have hCs := hCsad_nn q_uv; positivity
      rwa [Real.sqrt_sq hnn] at hr1
    have h3 : K_mult * (C_sad q_uv / Real.sqrt β₁) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hsq_pos]
      have hm := mul_le_mul_of_nonneg_right hsq_ge (half_pos hε).le
      have halg : (2 * K_mult * C_sad q_uv / ε + 1) * (ε / 2) =
          K_mult * C_sad q_uv + ε / 2 := by
        field_simp [hε.ne']
      linarith [hm, halg]
    linarith [h1, h2, h3, hwrap_lt]

/-!
## Section 3 (`LCPQ3`): Concrete IR-Padded Octave Correlator Chains, Even-Side Truncation, and
Master `FOSC` Weld
-/

/-- Simultaneously UV-refining and IR-expanding intermediate torus side
    `fixedOctaveSide M₁ (2 * q_uv) = 8 * 4 ^ q_uv * M₁`. -/
def paddedOctaveSide (M₁ q_uv : ℕ) : ℕ :=
  fixedOctaveSide M₁ (2 * q_uv)

/-- Automatic `NeZero` instance for `paddedOctaveSide M₁ q_uv` whenever `[NeZero M₁]`. -/
instance instNeZeroPaddedOctaveSide (M₁ q_uv : ℕ) [NeZero M₁] :
    NeZero (paddedOctaveSide M₁ q_uv) := by
  unfold paddedOctaveSide
  infer_instance

/-- Number of dyadic IR coarse-blocking steps `K m + s₁ - (2 * q_uv + 2)` from
    `cube4 (paddedOctaveSide M₁ q_uv)` to `cube4 (uvCoarseSide M₁ K s₁ m)`. -/
def paddedIrOctaveSteps (K : ℕ → ℕ) (s₁ q_uv m : ℕ) : ℕ :=
  irOctaveSteps K s₁ (2 * q_uv) m

/-- Concrete IR volume-doubling Wilson `siteCorr` sequence on
    `scaleBox4D k (cube4 (paddedOctaveSide M₁ q_uv))` at fixed spacing `a_{s₁}` and coupling
    `β_{s₁}` (eliminating free `C_oct` per `§9CJ.7`). -/
def lcpqIrVolumeOctaveCorr
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (s₁ q_uv k : ℕ) (x : SpacetimeN 2) : ℝ :=
  siteCorr F_sc.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
    (scaleBox4D k (cube4 (paddedOctaveSide M₁ q_uv)))
    (twoLoopSpacing ℓ_conf M₁ s₁)
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (scaleBox4D k (cube4 (paddedOctaveSide M₁ q_uv)))) 2 x

/-- Concrete RG step-refinement Wilson `siteCorr` sequence on
    `scaleBox4D j (cube4 (uvCoarseSide M₁ K s₁ m))` along rungs `s₁ + j` at fixed physical box
    volume (eliminating free `C_oct` and `aSeq` per `§9CJ.7`). -/
def lcpqRgStepOctaveCorr
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (s₁ m j : ℕ) (x : SpacetimeN 2) : ℝ :=
  siteCorr F_sc.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (s₁ + j))
    (scaleBox4D j (cube4 (uvCoarseSide M₁ K s₁ m)))
    (twoLoopSpacing ℓ_conf M₁ (s₁ + j))
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) (s₁ + j))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (s₁ + j))
      (scaleBox4D j (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x

private lemma lcpq_siteCorr_rescaled_congr_box
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (Z β a : ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [i₁ : ∀ μ, NeZero (N₁ μ)] [i₂ : ∀ μ, NeZero (N₂ μ)]
    (hN : N₁ = N₂) (x : SpacetimeN 2) :
    siteCorr F_sc.wilsonPlaq β N₁ a (faithfulRescaledCubeField F_sc Z β N₁) 2 x =
      siteCorr F_sc.wilsonPlaq β N₂ a (faithfulRescaledCubeField F_sc Z β N₂) 2 x := by
  subst hN
  have hi : i₁ = i₂ := funext fun μ ↦ Subsingleton.elim (i₁ μ) (i₂ μ)
  subst hi
  rfl

/-- **`LCPQ3a` (`paddedOctave_dyadic_factorization_and_truncation`):**
    Upgraded for `§9CJ.6–8`:
    1. Exact dyadic factorization & concrete correlator endpoint bridges (`0` open hypotheses) for
       `lcpqIrVolumeOctaveCorr`, `lcpqRgStepOctaveCorr`, and `iterCoarseSiteCorr`.
    2. General `r`-independent even-side `FOSC` truncation (`§9CJ.8`, `0` open hypotheses) for any
       `M_even = 2 * n_even` (`[NeZero M_even]`), proving both `(1 / 2 : ℝ) ≤ p_good`
       via `LCPQ2a` (`§9CJ.6`) and rescaled `siteCorr` pinch `≤ ε`, specialized to
       `paddedOctaveSide M₁ q_uv`.
    3. Geometric `1 < γ_ir` step telescoping across `T : ℕ` octaves (`0` open hypotheses). -/
theorem paddedOctave_dyadic_factorization_and_truncation
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ) :
    (∀ {s₁ q_uv m : ℕ}, 2 * q_uv + 2 ≤ K m + s₁ →
      scaleBox4D (paddedIrOctaveSteps K s₁ q_uv m) (cube4 (paddedOctaveSide M₁ q_uv)) =
        cube4 (uvCoarseSide M₁ K s₁ m) ∧
      ∀ x : SpacetimeN 2,
        lcpqIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ s₁ q_uv 0 x =
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
            (cube4 (paddedOctaveSide M₁ q_uv))
            (twoLoopSpacing ℓ_conf M₁ s₁)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
              (cube4 (paddedOctaveSide M₁ q_uv))) 2 x ∧
        lcpqIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ s₁ q_uv
            (paddedIrOctaveSteps K s₁ q_uv m) x =
          lcpqRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m 0 x ∧
        (s₁ ≤ m →
          lcpqRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m (m - s₁) x =
            iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (uvCoarseSide M₁ K s₁ m))
              (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x)) ∧
    (∀ {M_even n_even : ℕ} [NeZero M_even], M_even = 2 * n_even →
      ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
          (1 / 2 : ℝ) ≤
            ymExpect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv r))
              (cube4 M_even)
              (Set.indicator
                (globalPlaqSmallFieldEvent F_sc
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)))
                  M_even)
                (fun _ ↦ (1 : ℝ))) ∧
          ∀ x : SpacetimeN 2,
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 M_even)
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x -
                smallFieldCondSiteCorr G_sc F_sc
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  M_even
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x| ≤ ε) ∧
    (∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
        ∀ x : SpacetimeN 2,
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (paddedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (paddedOctaveSide M₁ q_uv)))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (paddedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (paddedOctaveSide M₁ q_uv)))
                2 x| ≤ ε) ∧
    (∀ (f : ℕ → ℝ) {C_step γ_ir : ℝ}, 0 ≤ C_step → 1 < γ_ir →
      (∀ k : ℕ, |f (k + 1) - f k| ≤ C_step / γ_ir ^ k) →
      ∀ T : ℕ, |f T - f 0| ≤ C_step * γ_ir / (γ_ir - 1)) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have htrunc_even : ∀ {M_even n_even : ℕ} [NeZero M_even], M_even = 2 * n_even →
      ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
          (1 / 2 : ℝ) ≤
            ymExpect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv r))
              (cube4 M_even)
              (Set.indicator
                (globalPlaqSmallFieldEvent F_sc
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)))
                  M_even)
                (fun _ ↦ (1 : ℝ))) ∧
          ∀ x : SpacetimeN 2,
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 M_even)
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x -
                smallFieldCondSiteCorr G_sc F_sc
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r)))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  M_even
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 M_even))
                  2 x| ≤ ε := by
    intro M_pad n_even _ hM_even q_uv ε hε
    have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    set c₁ := faithfulOneLoopSlope F_sc
    set β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
    have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
      hβc hB_nn hδ_lo hδ_abs
    have hc₁_pos : 0 < c₁ := h2l.1
    obtain ⟨r_rat, hr_rat_pos, hr_rat_spec⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp h2l.2.2.2.2.1 (1 / 2) (by norm_num)
    let N_exp : ℕ := 2 + 16 * d_sc ^ 2
    let C_tail : ℝ := 6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc *
      (((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1)
    let C_res : ℝ := 16 * F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8 * (2 / c₁) ^ 2
    have hC_tail_pos : 0 < C_tail := by
      dsimp only [C_tail]
      have hM_pos : (0 : ℝ) < (M_pad : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M_pad))
      have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
      unfold carrierRateConst
      positivity
    have hC_res_pos : 0 < C_res := by dsimp only [C_res]; positivity
    let B_req : ℝ := max 1 (max ((2 * C_tail + 1) ^ 2) ((C_res * C_tail / ε + 1) ^ 2))
    have hB_ge1 : 1 ≤ B_req := le_max_left _ _
    let L_req : ℝ := 2 * B_req / c₁ + 1
    have hL_pos : 0 < L_req := by dsimp only [L_req]; positivity
    let r_trunc : ℝ :=
      min (min (movingOctaveRadiusCap ℓ_conf M₁) (r_rat / 2)) (Real.exp (-L_req) / 2)
    have hr_trunc_pos : 0 < r_trunc :=
      lt_min (lt_min (lt_min (by norm_num) (div_pos hℓ (by positivity))) (half_pos hr_rat_pos))
        (half_pos (Real.exp_pos _))
    refine ⟨r_trunc, hr_trunc_pos, fun r hr_pos hr_le ↦ ?_⟩
    have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ :=
      le_trans hr_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr_dist : dist r 0 < r_rat := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      have h1 : r ≤ r_rat / 2 := le_trans hr_le (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hr_lt_exp : r < Real.exp (-L_req) := by
      have h1 : r ≤ Real.exp (-L_req) / 2 := le_trans hr_le (min_le_right _ _)
      linarith [Real.exp_pos (-L_req)]
    have hinv_gt : Real.exp L_req < 1 / r := by
      rw [Real.exp_neg] at hr_lt_exp
      have h1 := one_div_lt_one_div_of_lt hr_pos hr_lt_exp
      conv at h1 => lhs; rw [one_div, inv_inv]
      exact h1
    have hLr_gt : L_req < Real.log (1 / r) := by
      have h := Real.log_lt_log (Real.exp_pos L_req) hinv_gt
      rwa [Real.log_exp] at h
    have hLr_pos : 0 < Real.log (1 / r) := lt_trans hL_pos hLr_gt
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    set β₁ := β_sc s₁
    have hrat_half : |β₁ / (c₁ * Real.log (1 / r)) - 1| < 1 / 2 := by
      have h := hr_rat_spec hr_pos hr_dist
      rwa [Real.dist_eq] at h
    have hrat_lo : 1 / 2 ≤ β₁ / (c₁ * Real.log (1 / r)) := by
      linarith [(abs_lt.mp hrat_half).1]
    have hcL_pos : 0 < c₁ * Real.log (1 / r) := mul_pos hc₁_pos hLr_pos
    have hβ₁_lo_L : (c₁ / 2) * Real.log (1 / r) ≤ β₁ := by
      have hm := mul_le_mul_of_nonneg_right hrat_lo hcL_pos.le
      rw [div_mul_cancel₀ _ hcL_pos.ne'] at hm
      linarith
    have hβ₁_ge_B : B_req ≤ β₁ := by
      have hm : (c₁ / 2) * L_req < (c₁ / 2) * Real.log (1 / r) :=
        mul_lt_mul_of_pos_left hLr_gt (half_pos hc₁_pos)
      have heq : (c₁ / 2) * L_req = B_req + c₁ / 2 := by
        dsimp only [L_req]; field_simp [hc₁_pos.ne']
      linarith
    have hβ₁_ge1 : 1 ≤ β₁ := le_trans hB_ge1 hβ₁_ge_B
    have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le one_pos hβ₁_ge1
    have hsq_pos : 0 < Real.sqrt β₁ := Real.sqrt_pos.mpr hβ₁_pos
    have htail := ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F_sc).2.1
      hM_even hβ₁_ge1 (1 / Real.sqrt β₁)).1
    have hmul_sq : β₁ * (1 / Real.sqrt β₁) = Real.sqrt β₁ := by
      calc β₁ * (1 / Real.sqrt β₁)
          = (Real.sqrt β₁ * Real.sqrt β₁) / Real.sqrt β₁ := by
            rw [Real.mul_self_sqrt hβ₁_pos.le, mul_one_div]
        _ = Real.sqrt β₁ := mul_div_cancel_right₀ _ hsq_pos.ne'
    rw [hmul_sq] at htail
    set p_bad := ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
      (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)ᶜ
        (fun _ ↦ (1 : ℝ)))
    have hexp_dom : β₁ ^ N_exp * Real.exp (-Real.sqrt β₁) ≤
        (((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1) / Real.sqrt β₁ := by
      set u := Real.sqrt β₁
      have hβ_u : β₁ ^ N_exp = u ^ (2 * N_exp) := by
        have hu2 : β₁ = u ^ 2 := (Real.sq_sqrt hβ₁_pos.le).symm
        rw [hu2, ← pow_mul]
      rw [hβ_u, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hsq_pos]
      have hpow_u : u ^ (2 * N_exp) * u = u ^ (2 * N_exp + 1) := (pow_succ u (2 * N_exp)).symm
      rw [hpow_u]
      let K_n : ℕ := 2 * N_exp + 1
      have hterm := Real.pow_div_factorial_le_exp u hsq_pos.le K_n
      have hfact_pos : (0 : ℝ) < (Nat.factorial K_n : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos K_n)
      rw [div_le_iff₀ hfact_pos] at hterm
      have hfact_le : (Nat.factorial K_n : ℝ) ≤ (((2 * N_exp : ℕ) : ℝ) + 1) ^ K_n := by
        have hnat : Nat.factorial K_n ≤ K_n ^ K_n := Nat.factorial_le_pow K_n
        have hcast : (Nat.factorial K_n : ℝ) ≤ (K_n : ℝ) ^ K_n := by exact_mod_cast hnat
        have hK_eq : (K_n : ℝ) = ((2 * N_exp : ℕ) : ℝ) + 1 := by
          dsimp only [K_n]; push_cast; ring
        rwa [hK_eq] at hcast
      calc u ^ K_n ≤ Real.exp u * (Nat.factorial K_n : ℝ) := hterm
        _ ≤ Real.exp u * (((2 * N_exp : ℕ) : ℝ) + 1) ^ K_n :=
            mul_le_mul_of_nonneg_left hfact_le (Real.exp_pos u).le
        _ = (((2 * N_exp : ℕ) : ℝ) + 1) ^ K_n * Real.exp u := mul_comm _ _
    have hβ2_pbad : β₁ ^ 2 * p_bad ≤ C_tail / Real.sqrt β₁ := by
      have hm := mul_le_mul_of_nonneg_left htail (pow_nonneg hβ₁_pos.le 2)
      have hrew : β₁ ^ 2 *
          (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc *
            β₁ ^ (16 * d_sc ^ 2) * Real.exp (-Real.sqrt β₁)) =
          (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc) *
            (β₁ ^ N_exp * Real.exp (-Real.sqrt β₁)) := by
        dsimp only [N_exp]
        rw [pow_add]
        ring
      have hrc_nn : 0 ≤ 6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc := by
        unfold carrierRateConst; positivity
      calc β₁ ^ 2 * p_bad
          ≤ (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc) *
              (β₁ ^ N_exp * Real.exp (-Real.sqrt β₁)) := hm.trans_eq hrew
        _ ≤ (6 * (M_pad : ℝ) ^ 4 * carrierRateConst d_sc) *
              ((((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1) / Real.sqrt β₁) :=
            mul_le_mul_of_nonneg_left hexp_dom hrc_nn
        _ = C_tail / Real.sqrt β₁ := by dsimp only [C_tail]; ring
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    have hp_nn : 0 ≤ p_bad :=
      ymExpect4D_nonneg G_sc hs_cont β₁ (cube4 M_pad)
        (fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)
    have hp_half : p_bad ≤ 1 / 2 := by
      have h1_le_β2 : 1 ≤ β₁ ^ 2 := one_le_pow₀ hβ₁_ge1
      have hp_le_β2 : p_bad ≤ β₁ ^ 2 * p_bad := le_mul_of_one_le_left hp_nn h1_le_β2
      have hB_sq1 : (2 * C_tail + 1) ^ 2 ≤ β₁ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₁_ge_B
      have hsq_ge1 : 2 * C_tail + 1 ≤ Real.sqrt β₁ := by
        have h1 := Real.sqrt_le_sqrt hB_sq1
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hdiv_le : C_tail / Real.sqrt β₁ ≤ 1 / 2 := by
        rw [div_le_iff₀ hsq_pos]; linarith
      linarith
    have hp_good := (ymExpect4D_smallField_condExpect_pinch F_sc
      (1 / Real.sqrt β₁) β₁ hp_half).1
    refine ⟨hp_good, fun x ↦ ?_⟩
    have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap
    have ha₁_pos : 0 < a₁ := by unfold a₁ twoLoopSpacing dyadicConfBase; positivity
    have hra_le : r / a₁ ≤ 2 * (2 : ℝ) ^ q_uv := by
      have hlt : r / (2 : ℝ) ^ q_uv < 2 * a₁ := hw.2.2.2.1
      rw [div_lt_iff₀ (by positivity)] at hlt
      rw [div_le_iff₀ ha₁_pos]; linarith
    have hra8_le : (r / a₁) ^ 8 ≤ (2 * (2 : ℝ) ^ q_uv) ^ 8 :=
      pow_le_pow_left₀ (div_nonneg hr_pos.le ha₁_pos.le) hra_le 8
    have hLr_le_β : Real.log (1 / r) ≤ (2 / c₁) * β₁ := by
      have hm := mul_le_mul_of_nonneg_left hβ₁_lo_L (by positivity : 0 ≤ 2 / c₁)
      have hid : (2 / c₁) * ((c₁ / 2) * Real.log (1 / r)) = Real.log (1 / r) := by
        field_simp [hc₁_pos.ne']
      rwa [hid] at hm
    have hLr2_le : (Real.log (1 / r)) ^ 2 ≤ (2 / c₁) ^ 2 * β₁ ^ 2 := by
      calc (Real.log (1 / r)) ^ 2 ≤ ((2 / c₁) * β₁) ^ 2 :=
            pow_le_pow_left₀ hLr_pos.le hLr_le_β 2
        _ = (2 / c₁) ^ 2 * β₁ ^ 2 := by ring
    set Z₁ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁
    have hZ_eq : r ^ 8 * Z₁ ^ 2 = F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8 := by
      dsimp only [Z₁, canonicalCubeScale, a₁]
      rw [div_pow]; field_simp [hcR_pos.ne', ha₁_pos.ne']
    set P₀ : (Link4D (cube4 M_pad) → G_sc) → ℝ :=
      fun U ↦ ∏ i : Fin 2,
        centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq)
          (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U
    have hZ_pull :
        siteCorr F_sc.wilsonPlaq β₁ (cube4 M_pad) a₁
            (faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)) 2 x -
          smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_pad a₁
            (faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)) 2 x =
        Z₁ ^ 2 *
          (siteCorr F_sc.wilsonPlaq β₁ (cube4 M_pad) a₁
              (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
              2 x -
            smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_pad a₁
              (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
              2 x) := by
      have hprod : (fun U : Link4D (cube4 M_pad) → G_sc ↦
            ∏ i : Fin 2,
              faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)
                (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U) =
          fun U ↦ Z₁ ^ 2 * P₀ U := by
        funext U
        simp only [P₀, Fin.prod_univ_two, faithfulRescaledCubeField, aff, centred]
        ring
      unfold siteCorr siteCorrSites smallFieldCondSiteCorr smallFieldCondExpect
      change ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
          (fun U ↦ ∏ i : Fin 2,
            faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)
              (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U) -
        ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
            (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
              (fun U ↦ ∏ i : Fin 2,
                faithfulRescaledCubeField F_sc Z₁ β₁ (cube4 M_pad)
                  (idxSite (cube4 M_pad) (cellIdx a₁ 2 x i)) U)) /
          ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
            (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
              (fun _ ↦ (1 : ℝ))) =
        Z₁ ^ 2 *
          (ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad) P₀ -
            ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
                (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad) P₀) /
              ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_pad)
                (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
                  (fun _ ↦ (1 : ℝ))))
      rw [hprod,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β₁
          (cube4 M_pad) (Z₁ ^ 2) P₀]
      have hind : Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad)
            (fun U ↦ Z₁ ^ 2 * P₀ U) =
          fun U ↦ Z₁ ^ 2 *
            Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad) P₀ U := by
        funext U
        by_cases hU : U ∈ globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_pad
        · simp only [Set.indicator_of_mem hU]
        · simp only [Set.indicator_of_notMem hU, mul_zero]
      rw [hind,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β₁
          (cube4 M_pad) (Z₁ ^ 2)]
      ring
    rw [hZ_pull, abs_mul, abs_of_nonneg (sq_nonneg Z₁)]
    have hb2 := (smallField_truncation_siteCorr24_and_cov2_bound F_sc
      (1 / Real.sqrt β₁) β₁ a₁ hp_half).2.2.1 x
    have hm1 := mul_le_mul_of_nonneg_left hb2
      (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2)
    have hm2 : 16 * (F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8) * (Real.log (1 / r)) ^ 2 ≤
        16 * (F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8) * ((2 / c₁) ^ 2 * β₁ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hra8_le (by positivity)) (by norm_num))
        hLr2_le (sq_nonneg _) (by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2 hp_nn
    have hprod_le :
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (Z₁ ^ 2 *
            |siteCorr F_sc.wilsonPlaq β₁ (cube4 M_pad) a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_pad a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_pad) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x|) ≤
        C_res * (β₁ ^ 2 * p_bad) := by
      calc r ^ 8 * (Real.log (1 / r)) ^ 2 * (Z₁ ^ 2 * _)
          = r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 * _ := by ring
        _ ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 * (16 * p_bad) := hm1
        _ = 16 * (F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8) * (Real.log (1 / r)) ^ 2 * p_bad := by
            rw [← hZ_eq]; ring
        _ ≤ 16 * (F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8) *
              ((2 / c₁) ^ 2 * β₁ ^ 2) * p_bad := hm3
        _ = C_res * (β₁ ^ 2 * p_bad) := by dsimp only [C_res]; ring
    have hB_sq2 : (C_res * C_tail / ε + 1) ^ 2 ≤ β₁ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₁_ge_B
    have hsq_ge2 : C_res * C_tail / ε + 1 ≤ Real.sqrt β₁ := by
      have h1 := Real.sqrt_le_sqrt hB_sq2
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hfin : C_res * (C_tail / Real.sqrt β₁) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hsq_pos]
      have hm := mul_le_mul_of_nonneg_right hsq_ge2 hε.le
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hm
      linarith
    exact hprod_le.trans ((mul_le_mul_of_nonneg_left hβ2_pbad hC_res_pos.le).trans hfin)
  refine ⟨fun {s₁ q_uv m} hle ↦ ?_,
    fun {M_even n_even} _ hMe ↦ htrunc_even hMe,
    fun q_uv ε hε ↦ ?_,
    fun f {C_step γ_ir} hC hγ hstep T ↦ ?_⟩
  · have hscale :
        scaleBox4D (paddedIrOctaveSteps K s₁ q_uv m) (cube4 (paddedOctaveSide M₁ q_uv)) =
          cube4 (uvCoarseSide M₁ K s₁ m) := by
      unfold paddedIrOctaveSteps paddedOctaveSide
      exact ((dyadic_uvCoarseSide_eq_scaleBox4D_fixedOctaveSide M₁ K).1 hle).2
    refine ⟨hscale, fun x ↦ ⟨rfl, ?_, fun hsm ↦ ?_⟩⟩
    · unfold lcpqIrVolumeOctaveCorr lcpqRgStepOctaveCorr
      simp only [Nat.add_zero, scaleBox4D_zero]
      exact lcpq_siteCorr_rescaled_congr_box F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
        (twoLoopSpacing ℓ_conf M₁ s₁) hscale x
    · unfold lcpqRgStepOctaveCorr
      rw [Nat.add_sub_of_le hsm]
      have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
      have hφ_cont : ∀ z : Site4D (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))),
          Continuous (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))) z) := fun z ↦
        continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
      exact (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G_sc hs_cont
        (fun _ ↦ 0) (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
        (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
          (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
          (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))))
        hφ_cont 2 0).1 x
  · obtain ⟨r_tr, hr_pos, htr⟩ := htrunc_even
      (show paddedOctaveSide M₁ q_uv = 2 * (4 * 2 ^ (2 * q_uv) * M₁) by
        unfold paddedOctaveSide fixedOctaveSide; ring) q_uv ε hε
    exact ⟨r_tr, hr_pos, fun r hr1 hr2 ↦ (htr r hr1 hr2).2⟩
  · have htel := dyadic_octave_geom_telescoping f hC hγ hstep 0 T
    simpa only [zero_add, pow_zero, div_one] using htel

private lemma lcpq_curvCovMat4D_congr_side
    {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (hL : L₁ = L₂)
    (a_oct : ℝ) (z : Spacetime4) :
    latticeTransverseCurvCovMat4D L₁ a_oct z =
      latticeTransverseCurvCovMat4D L₂ a_oct z := by
  subst hL
  congr

/-- **`LCPQ3b` (`lcpq_paddedOctave_master_hLat_af_sc_and_hv_floor_weld`):**
    Full Wave-9 synthesis (`§9BY`, `§9CJ.1–8`, `0` free `M_lat`/`C_oct`/`aSeq` binders)
    composing `LCPQ1c` (half-period lattice `lcpqCellDisp4D` discretization), `LCPQ2d.3`
    (joint `(q_uv, r)` saddle pinch with `η_wrap_sad q_uv → 0`), and `LCPQ3a` (unconditional
    `FOSC` truncation + concrete `lcpqIrVolumeOctaveCorr` / `lcpqRgStepOctaveCorr` chains +
    `1 < γ_ir` telescoping) directly into `FOSC3a`
    (`hLat_af_sc_and_hv_floor_of_movingOctave_coulomb`) to establish `0 < β_sc m`,
    `0 < cAFCube`, `hLat_af`, `hLat_af_sc`, and `hv_floor`. -/
theorem lcpq_paddedOctave_master_hLat_af_sc_and_hv_floor_weld
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hdim : simpleLieDim L_sc = simpleLieDim L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    {C_prop C_wrap : ℝ} (hCp_nn : 0 ≤ C_prop) (hCw_nn : 0 ≤ C_wrap)
    (hprop_disc : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ α γ : Fin 6,
          |(latticeTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            C_prop * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 /
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4 +
              C_wrap / ((L_pad : ℝ) * a_oct) ^ 4)
    {C_sad η_wrap_sad : ℕ → ℝ}
    (hCsad_nn : ∀ q_uv : ℕ, 0 ≤ C_sad q_uv)
    (hwrap_nn : ∀ q_uv : ℕ, 0 ≤ η_wrap_sad q_uv)
    (hwrap_zero : Tendsto η_wrap_sad atTop (𝓝 0))
    (hsaddle_sqrt : ∀ (q_uv : ℕ) {r : ℝ},
      0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      1 ≤ faithfulTwoLoopBetaSchedule F_sc β_cross δβ
        (movingOctaveSel ℓ_conf M₁ q_uv r) →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 *
          (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
            (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
          |smallFieldCondSiteCorr G_sc F_sc
              (1 / Real.sqrt
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)))
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv r))
              (paddedOctaveSide M₁ q_uv)
              (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (paddedOctaveSide M₁ q_uv)))
              2 x -
            gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                (movingOctaveSel ℓ_conf M₁ q_uv r))
              (latticeTransverseCurvCovMat4D (paddedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (lcpqCellDisp4D
                  (twoLoopSpacing ℓ_conf M₁
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) x))| ≤
          C_sad q_uv / Real.sqrt
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
              (movingOctaveSel ℓ_conf M₁ q_uv r)) +
            η_wrap_sad q_uv)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    (hir_rg_step : ∀ (ε_step : ℝ), 0 < ε_step →
      ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
      ∃ r_ir : ℝ, 0 < r_ir ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_ir → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop,
            ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              (∀ k : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lcpqIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv (k + 1) x -
                    lcpqIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv k x| ≤
                  ε_step / γ_ir ^ k) ∧
              (∀ j : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lcpqRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) m (j + 1) x -
                    lcpqRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r) m j x| ≤
                  ε_step / γ_ir ^ j)) :
    (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m) ∧
    0 < cAFCube d_sc F_sc.c_R (simpleLieDim L) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D ℓ_conf hℓ s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          deepUVBumpLatVar4D F_sc
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (twoLoopTorusSide M₁ K m)
            (twoLoopSpacing ℓ_conf M₁ m)
            ℓ_conf hℓ s₀)) := by
  have hconv := discrete_to_continuum_curvCovMat_convergence
    (M₁ := M₁) hℓ (k_ir := id) tendsto_id hCp_nn hCw_nn hprop_disc
  let M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ :=
    fun q_uv r x ↦
      latticeTransverseCurvCovMat4D (paddedOctaveSide M₁ q_uv)
        (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
        (lcpqCellDisp4D (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r)) x)
  have hsaddle_joint := quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate.{0, 0, _, _}.2.2
    F_sc L hℓ (M₁ := M₁) hβc hB_nn hδ_lo hδ_abs (paddedOctaveSide M₁) M_lat
    hCsad_nn hwrap_nn hwrap_zero hsaddle_sqrt
  have hlcpq3a := paddedOctave_dyadic_factorization_and_truncation
    F_sc hℓ (M₁ := M₁) K hβc hB_nn hδ_lo hδ_abs
  have hpad_eq : ∀ q_uv : ℕ,
      fixedOctaveSide M₁ (q_uv + id q_uv) = paddedOctaveSide M₁ q_uv := fun q_uv ↦ by
    unfold paddedOctaveSide
    dsimp only [id]
    rw [two_mul]
  have hγ_pos : 0 < γ_ir := lt_trans zero_lt_one hγ
  have hsub_pos : 0 < γ_ir - 1 := sub_pos.mpr hγ
  have hiter_coulomb : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_c : ℝ), 0 < r_c ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_c → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                  (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                      (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                  2 x -
                (faithfulOneLoopSlope F_sc /
                  faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                  cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                  (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε := by
    intro ε hε
    let ε₅ : ℝ := ε / 5
    have hε₅_pos : 0 < ε₅ := by dsimp only [ε₅]; positivity
    let ε_st : ℝ := ε₅ * (γ_ir - 1) / γ_ir
    have hε_st_pos : 0 < ε_st := by dsimp only [ε_st]; positivity
    obtain ⟨q₁, hq₁⟩ :=
      hconv.2.2.2 F_sc (simpleLieDim L) hβc hB_nn hδ_lo hδ_abs ε₅ hε₅_pos
    obtain ⟨q₂, hq₂⟩ := hsaddle_joint ε₅ hε₅_pos
    obtain ⟨q₃, hq₃⟩ := hir_rg_step ε_st hε_st_pos
    let q_uv : ℕ := max (max q₁ q₂) q₃
    obtain ⟨r_w, hr_w_pos, hwick⟩ :=
      hq₁ (q_uv := q_uv) (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨r_q, hr_q_pos, hsad⟩ :=
      hq₂ (q_uv := q_uv) (le_trans (le_max_right _ _) (le_max_left _ _))
    obtain ⟨r_ir, hr_ir_pos, hir⟩ := hq₃ (q_uv := q_uv) (le_max_right _ _)
    obtain ⟨r_tr, hr_tr_pos, htr⟩ := hlcpq3a.2.2.1 q_uv ε₅ hε₅_pos
    let r_c : ℝ := min (min r_w r_q) (min r_ir r_tr)
    have hr_c_pos : 0 < r_c :=
      lt_min (lt_min hr_w_pos hr_q_pos) (lt_min hr_ir_pos hr_tr_pos)
    refine ⟨q_uv, r_c, hr_c_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    have hr_w : r ≤ r_w := le_trans (le_trans hr_le (min_le_left _ _)) (min_le_left _ _)
    have hr_q : r ≤ r_q := le_trans (le_trans hr_le (min_le_left _ _)) (min_le_right _ _)
    have hr_ir : r ≤ r_ir := le_trans (le_trans hr_le (min_le_right _ _)) (min_le_left _ _)
    have hr_tr : r ≤ r_tr := le_trans (le_trans hr_le (min_le_right _ _)) (min_le_right _ _)
    filter_upwards [hK_top.eventually_ge_atTop (2 * q_uv + 2),
      hir r hr_pos hr_ir hδ h4δ] with m hKm hm_ir hsm x hx0 hx1
    obtain ⟨hstep_vol, hstep_rg⟩ := hm_ir hsm x hx0 hx1
    set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    obtain ⟨h0_vol, hT_vol, hT_rg⟩ :=
      (hlcpq3a.1 (s₁ := s₁) (q_uv := q_uv) (m := m) (by omega)).2 x
    have hrg_end := hT_rg hsm
    set w : ℝ := r ^ 8 * (Real.log (1 / r)) ^ 2
    have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
    let f_vol : ℕ → ℝ := fun k ↦
      w * lcpqIrVolumeOctaveCorr F_sc ℓ_conf M₁ β_cross δβ s₁ q_uv k x
    let f_rg : ℕ → ℝ := fun j ↦
      w * lcpqRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m j x
    have hf_vol_step : ∀ k : ℕ, |f_vol (k + 1) - f_vol k| ≤ ε_st / γ_ir ^ k := fun k ↦ by
      dsimp only [f_vol]
      rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
      exact hstep_vol k
    have hf_rg_step : ∀ j : ℕ, |f_rg (j + 1) - f_rg j| ≤ ε_st / γ_ir ^ j := fun j ↦ by
      dsimp only [f_rg]
      rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
      exact hstep_rg j
    have hε_st_cancel : ε_st * γ_ir / (γ_ir - 1) = ε₅ := by
      dsimp only [ε_st]
      field_simp [hγ_pos.ne', hsub_pos.ne']
    have htel_vol := (hlcpq3a.2.2.2 f_vol hε_st_pos.le hγ hf_vol_step
      (paddedIrOctaveSteps K s₁ q_uv m)).trans_eq hε_st_cancel
    have htel_rg := (hlcpq3a.2.2.2 f_rg hε_st_pos.le hγ hf_rg_step
      (m - s₁)).trans_eq hε_st_cancel
    dsimp only [f_vol] at htel_vol
    rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn, hT_vol, h0_vol] at htel_vol
    dsimp only [f_rg] at htel_rg
    rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn, hrg_end] at htel_rg
    have htr_bd := htr r hr_pos hr_tr x
    have hsad_bd := hsad r hr_pos hr_q hδ h4δ x hx0 hx1
    have hwick_bd0 := hwick r hr_pos hr_w hδ h4δ x hx0 hx1
    have hcov_eq :
        latticeTransverseCurvCovMat4D (fixedOctaveSide M₁ (q_uv + id q_uv))
            (twoLoopSpacing ℓ_conf M₁ s₁)
            (lcpqCellDisp4D (twoLoopSpacing ℓ_conf M₁ s₁) x) =
          M_lat q_uv r x :=
      lcpq_curvCovMat4D_congr_side (hpad_eq q_uv) _ _
    have hwick_bd :
        w * |gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁) (M_lat q_uv r x) -
            (faithfulOneLoopSlope F_sc /
              faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁) ^ 2 *
              cAFCube d_sc F_sc.c_R (simpleLieDim L) /
              (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε₅ := by
      rwa [hcov_eq] at hwick_bd0
    set I_m := iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (fun _ ↦ 0)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
      (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
        (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x
    set R_0 := lcpqRgStepOctaveCorr F_sc ℓ_conf M₁ K β_cross δβ s₁ m 0 x
    set S_b := siteCorr F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (cube4 (paddedOctaveSide M₁ q_uv)) (twoLoopSpacing ℓ_conf M₁ s₁)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
        (cube4 (paddedOctaveSide M₁ q_uv))) 2 x
    set S_sf := smallFieldCondSiteCorr G_sc F_sc
      (1 / Real.sqrt (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
      (paddedOctaveSide M₁ q_uv) (twoLoopSpacing ℓ_conf M₁ s₁)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁)
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁)
        (cube4 (paddedOctaveSide M₁ q_uv))) 2 x
    set G_lat := gaussianCurvWickSiteCorr4D d_sc F_sc.c_R (simpleLieDim L)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁) (M_lat q_uv r x)
    set K_c := (faithfulOneLoopSlope F_sc /
        faithfulTwoLoopBetaSchedule F_sc β_cross δβ s₁) ^ 2 *
      cAFCube d_sc F_sc.c_R (simpleLieDim L) / (euclidNorm4 (x 0 - x 1)) ^ 8
    change w * |I_m - R_0| ≤ ε₅ at htel_rg
    change w * |R_0 - S_b| ≤ ε₅ at htel_vol
    change w * |S_b - S_sf| ≤ ε₅ at htr_bd
    change w * |S_sf - G_lat| ≤ ε₅ at hsad_bd
    change w * |G_lat - K_c| ≤ ε₅ at hwick_bd
    change w * |I_m - K_c| ≤ ε
    have h5 : |I_m - K_c| ≤
        |I_m - R_0| + |R_0 - S_b| + |S_b - S_sf| + |S_sf - G_lat| + |G_lat - K_c| := by
      have t1 := abs_sub_le I_m R_0 K_c
      have t2 := abs_sub_le R_0 S_b K_c
      have t3 := abs_sub_le S_b S_sf K_c
      have t4 := abs_sub_le S_sf G_lat K_c
      linarith
    have hm5 := mul_le_mul_of_nonneg_left h5 hw_nn
    dsimp only [ε₅] at htel_rg htel_vol htr_bd hsad_bd hwick_bd
    linarith
  exact hLat_af_sc_and_hv_floor_of_movingOctave_coulomb
    L_sc F_sc L hdim hℓ K (fun _ _ ↦ 0) hβc hB_nn hδ_lo hδ_abs hiter_coulomb

/-!
## Section 4 (`LCPQ4`): Concrete `SUNGroup 2` & `SUNGroup 3` Checks, `§9CJ.1` Torus Periodicity,
and Compiled Sharpness Countermodels Refuting All Four `Forged1`–`Forged4` Controls
-/

/-- **`LCPQ4a` (`lcpq_su2_propagator_and_saddle_checks`):**
    Unconditional `SUNGroup 2` and `SUNGroup 3` verification (`0` open hypotheses) exercising
    `LCPQ1a`–`LCPQ1b`, `LCPQ2a` on the non-constant physical observable
    `plaqCubeCellField su2F.wilsonPlaq 0` (`§9CJ.9`), `LCPQ2c` at `R_B = 1` (`§9CJ.9`), `LCPQ3a`,
    and `SUNGroup 3` `cAFCube > 0`. -/
theorem lcpq_su2_propagator_and_saddle_checks :
    latticeCurvModeMat4D 1 (torusWavevec4D 4 1 0) = 0 ∧
    (∀ (k_vec : Spacetime4) (a : Fin 6),
      ∑ τ : Fin 4, curvPlanePolAmp4D k_vec τ a * k_vec τ = 0) ∧
    (∀ v : Fin 6 → ℝ,
      0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
        v a * latticeTransverseCurvCovMat4D 4 1 0 a b * v b) ∧
    scaleBox4D (paddedIrOctaveSteps id 4 1 2) (cube4 (paddedOctaveSide 2 1)) =
      cube4 (uvCoarseSide 2 id 4 2) ∧
    (∀ {β : ℝ},
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
          (Set.indicator
            (globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) (1 / 2) 4)ᶜ
            (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 →
        |smallFieldCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl) (1 / 2) β 4
            (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 0) -
          ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
            (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 0)| ≤
          2 * 1 *
            ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
              (Set.indicator
                (globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) (1 / 2) 4)ᶜ
                (fun _ ↦ (1 : ℝ)))) ∧
    (∃ r_haar : ℝ, 0 < r_haar ∧
      ∀ {M : ℕ} [NeZero M]
        (B : Link4D (cube4 M) →
          lieTangent (carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl))
            (isClosed_carrierRange (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)))
        {β : ℝ}, 0 < β → (1 / r_haar) ^ 2 ≤ β →
        (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ 1) →
        1 - (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ≤
          (killingRatio (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) / 4) *
            (M : ℝ) ^ 4 * (1 : ℝ) ^ 2 / β) ∧
    0 < cAFCube 3 (sunFaithfulGaugeCarrier 3 (by omega)).c_R
      (simpleLieDim (sunIsCompactConnectedSimpleLieGroup 3 (by omega))) := by
  set F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  set L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
  set F₃ := sunFaithfulGaugeCarrier 3 (by omega)
  set L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by omega)
  have hs₂_cont : Continuous F₂.wilsonPlaq := continuous_charPlaq (SUNGroup 2) F₂.rep
  have hcell_cont : Continuous (plaqCubeCellField F₂.wilsonPlaq (0 : Site4D (cube4 4))) :=
    continuous_plaqCubeCellField hs₂_cont 0
  have hcell_bdd : ∀ U : Link4D (cube4 4) → SUNGroup 2,
      |plaqCubeCellField F₂.wilsonPlaq 0 U| ≤ 1 := by
    intro U
    refine abs_plaqCubeCellField_le (charPlaq (SUNGroup 2) F₂.rep) (fun u ↦ ?_) ?_ 0 U
    · rw [charPlaq_one_dim F₂.rep]
      exact abs_charPlaq_le_dim (SUNGroup 2) F₂.rep u
    · rw [charPlaq_one_dim F₂.rep]
      norm_num
  obtain ⟨r_h, hr_pos, hJ, _⟩ := smallField_ball_even_boltzmann_haar_pinch_bounds F₂ L₂
  have hcAF₃ : 0 < cAFCube 3 F₃.c_R (simpleLieDim L₃) := by
    have hcR : 0 < F₃.c_R := F₃.hc_R_pos
    have hdL : (0 : ℝ) < (simpleLieDim L₃ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < 3) (three_le_finrank_lieTangent L₃))
    unfold cAFCube
    positivity
  have hd := (paddedOctave_dyadic_factorization_and_truncation
    F₂ one_pos (M₁ := 2) id
    (β_cross := 2 * faithfulOneLoopSlope F₂) le_rfl
    (δβ := fun _ ↦ 0) (B_δ := 0) le_rfl
    (fun _ ↦ neg_nonpos.mpr (by
      have hcR := F₂.hc_R_pos
      unfold faithfulOneLoopSlope; positivity))
    (fun _ ↦ by simp)).1 (s₁ := 4) (q_uv := 1) (m := 2) (by norm_num [id])
  exact ⟨(torusWavevec_brillouin_and_transverse_mode_identities.1 (L_pad := 4) one_pos).1,
    torusWavevec_brillouin_and_transverse_mode_identities.2.1,
    (latticeTransverseCurvCovMat4D_symm_even_and_psd 4 1).2.1,
    hd.1,
    fun {β} hp ↦ (ymExpect4D_smallField_condExpect_pinch F₂ (1 / 2) β hp).2
      hcell_cont zero_le_one hcell_bdd,
    ⟨r_h, hr_pos, fun {M} _ B {β} hβ hrh hB ↦ (hJ B zero_le_one hβ hrh hB).2.2⟩,
    hcAF₃⟩

/-- **`LCPQ4b` (`lcpq_forged_countermodels`):**
    Exact `§9CJ.1` torus periodicity identity and four compiled sharpness countermodels (`0` open
    hypotheses) refuting `Forged1`–`Forged4`:
    1. **`§9CJ.1` Torus Periodicity:** `latticeTransverseCurvCovMat4D L_pad a_oct ![L_pad * a_oct,
       0, 0, 0] = latticeTransverseCurvCovMat4D L_pad a_oct 0`.
    2. **`Forged1` (`Rule 15.6` `ymExpect4D`):** at `ε = 0, β = 2, M = 4`, `p_bad = 1 ≤ 1` yet
       `p_good = 0 < 1 / 2`.
    3. **`Forged2` (dropping `(a_oct / |z|)^2` in `hprop_disc`):** along `a_q = 1 / 2^q` at
       `z = ![1, 0, 0, 0]`, `(a_q / |z|)^2 = 1 / 4^q → 0` while `(a_q / |z|)^0 = 1 ↛ 0`.
    4. **`Forged3` (dropping `/ √β_{s₁}` in `hsaddle_sqrt`):** on
       `Δ(r) = 1 / (r^8 * (log(1/r))^2)`, `r^8 * (log(1/r))^2 * |Δ(r)| = 1` stays bounded
       below `≤ 1`, yet never pinches below `1 / 2` as `r → 0+`.
    5. **`Forged4` (relaxing `1 < γ_ir` to `1 ≤ γ_ir` at `γ_ir = 1`):** on `f k = (k : ℝ)`,
       `|f (k + 1) - f k| = 1 ≤ 1 / 1^k`, yet `∀ B, ∃ T, B < |f T - f 0|`. -/
theorem lcpq_forged_countermodels :
    (∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      latticeTransverseCurvCovMat4D L_pad a_oct ![(L_pad : ℝ) * a_oct, 0, 0, 0] =
        latticeTransverseCurvCovMat4D L_pad a_oct 0) ∧
    (ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 2 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) 0 4)ᶜ
          (fun _ ↦ (1 : ℝ))) = 1 ∧
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 2 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) 0 4)
          (fun _ ↦ (1 : ℝ))) = 0) ∧
    (Tendsto (fun q : ℕ ↦ ((1 / (2 : ℝ) ^ q) / euclidNorm4 (![1, 0, 0, 0] : Spacetime4)) ^ 2)
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun _q : ℕ ↦ (1 : ℝ) / (euclidNorm4 (![1, 0, 0, 0] : Spacetime4)) ^ 4)
        atTop (𝓝 0)) ∧
    ((∀ {r : ℝ}, 0 < r → r < 1 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 * |1 / (r ^ 8 * (Real.log (1 / r)) ^ 2)| = 1) ∧
      ¬ (∃ r_q : ℝ, 0 < r_q ∧ ∀ (r : ℝ), 0 < r → r ≤ r_q →
          r ^ 8 * (Real.log (1 / r)) ^ 2 * |1 / (r ^ 8 * (Real.log (1 / r)) ^ 2)| ≤ 1 / 2)) ∧
    ((∀ k : ℕ, |((k + 1 : ℕ) : ℝ) - (k : ℝ)| ≤ (1 : ℝ) / (1 : ℝ) ^ k) ∧
      ∀ B : ℝ, ∃ T : ℕ, B < |(T : ℝ) - ((0 : ℕ) : ℝ)|) := by
  have he1 : euclidNorm4 (![1, 0, 0, 0] : Spacetime4) = 1 := by
    unfold euclidNorm4 euclidNormSq4
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  refine ⟨fun L_pad _ {a_oct} ha ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hL_pos : (0 : ℝ) < (L_pad : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L_pad))
    unfold latticeTransverseCurvCovMat4D
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hdot_per : (∑ μ : Fin 4,
          torusWavevec4D L_pad a_oct m μ *
            (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) μ) =
        0 + (centeredBrillouinCoord L_pad (m 0) : ℝ) * (2 * Real.pi) := by
      rw [Fin.sum_univ_four]
      have h0 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 0 = (L_pad : ℝ) * a_oct := rfl
      have h1 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
      have h2 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
      have h3 : (![(L_pad : ℝ) * a_oct, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
      rw [h0, h1, h2, h3]
      unfold torusWavevec4D
      field_simp [hL_pos.ne', ha.ne']
      ring
    have hdot_zero : (∑ μ : Fin 4,
          torusWavevec4D L_pad a_oct m μ * (0 : Spacetime4) μ) = 0 := by
      simp
    rw [hdot_per, hdot_zero]
    exact Real.cos_add_int_mul_two_pi 0 (centeredBrillouinCoord L_pad (m 0))
  · set su2F := sunFaithfulGaugeCarrier 2 le_rfl
    have hs_cont : Continuous su2F.wilsonPlaq := continuous_charPlaq (SUNGroup 2) su2F.rep
    have hZ_pos := wilsonPartition4D_pos (SUNGroup 2) hs_cont 2 (cube4 4)
    have hempty := (su2_smallField_empty_nonpos_and_zero_beta_foils.1 su2F (M := 4) le_rfl 2).1
    rw [hempty, Set.compl_empty]
    have hc1 : ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (Set.indicator Set.univ (fun _ ↦ (1 : ℝ))) = 1 := by
      unfold ymExpect4D
      have hrw : (fun U : Link4D (cube4 4) → SUNGroup 2 ↦
          wilsonBoltzmann4D su2F.wilsonPlaq 2 U *
            Set.indicator Set.univ (fun _ ↦ (1 : ℝ)) U) =
          fun U ↦ wilsonBoltzmann4D su2F.wilsonPlaq 2 U := by
        funext U; simp
      rw [hrw]
      exact div_self hZ_pos.ne'
    have hc0 : ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (Set.indicator (∅ : Set (Link4D (cube4 4) → SUNGroup 2))
          (fun _ ↦ (1 : ℝ))) = 0 := by
      unfold ymExpect4D
      simp
    exact ⟨hc1, hc0⟩
  · rw [he1]
    refine ⟨?_, ?_⟩
    · have ht := tendsto_const_div_pow_atTop (by norm_num : (1 : ℝ) < 4) 1
      refine ht.congr fun q ↦ ?_
      rw [div_one, div_pow]
      have h4 : ((2 : ℝ) ^ q) ^ 2 = (4 : ℝ) ^ q := by
        calc ((2 : ℝ) ^ q) ^ 2 = ((2 : ℝ) ^ 2) ^ q := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (4 : ℝ) ^ q := by norm_num
      rw [h4]
      norm_num
    · intro ht
      have hconst : (fun _q : ℕ ↦ (1 : ℝ) / (1 : ℝ) ^ 4) = fun _ ↦ (1 : ℝ) := by
        funext _q; norm_num
      rw [hconst] at ht
      have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
      norm_num at heq
  · have hid_one : ∀ {r : ℝ}, 0 < r → r < 1 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 * |1 / (r ^ 8 * (Real.log (1 / r)) ^ 2)| = 1 := by
      intro r hr_pos hr_lt1
      have hinv_gt1 : 1 < 1 / r := (one_lt_div hr_pos).mpr hr_lt1
      have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos hinv_gt1
      rw [abs_of_pos (by positivity)]
      field_simp [hr_pos.ne', hlog_pos.ne']
    refine ⟨hid_one, ?_⟩
    rintro ⟨r_q, hr_q_pos, hbd⟩
    let r : ℝ := min (r_q / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr_q_pos) (by norm_num)
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hr_le : r ≤ r_q := le_trans (min_le_left _ _) (by linarith)
    have hle := hbd r hr_pos hr_le
    rw [hid_one hr_pos hr_lt1] at hle
    norm_num at hle
  · refine ⟨fun k ↦ ?_, fun B ↦ ?_⟩
    · push_cast
      rw [add_sub_cancel_left, abs_one, one_pow, div_one]
    · obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B)
      refine ⟨N, ?_⟩
      push_cast
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg N)]
      exact lt_of_le_of_lt (le_max_right 0 B) hN

end

end Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D
