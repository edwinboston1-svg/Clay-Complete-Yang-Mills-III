/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

/-!
# Universal-Cover Unimodal `(UM*)` Morse Classification, Measurable Good-Event Parity Split,
Weakened-Interface (`RecTExists` + `VWinAt`) Single-Step Transition, and Hybrid Log-Anisotropy
Gronwall Weld (`UMST1`–`UMST4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 46
(staked at `14c6a4bcbe` strictly before any file of this module existed in `LEAN/`).

## What this file proves

1. **`UMST1` (`UnimodalOnCover`, `sun2_and_sun3_wilsonPlaq_unimodalOnCover`,
   `su4_centerI_cubic_saddle_not_localMax`, `sun_ge5_three_distinct_strict_localMax`,
   `circleUnivCoverHom`, `so3_and_u1_cover_not_unimodalOnCover`,
   `two_channel_cartan_zeeman_handoff_ge_inv_sqrt_two`):**
   Formalizes `Reading Log §56.2 (G10)`'s universal-cover single-well predicate `UnimodalOnCover`
   on topological groups `(G_cov, π : G_cov →* G, s : G → ℝ)` and proves its complete matrix-level
   Morse classification:
   - `SUNGroup 2` and `SUNGroup 3` satisfy `UnimodalOnCover` on the full matrix group (every
     `U ≠ 1` in `SU(2)` or `SU(3)` fails `IsLocalMax`);
   - `SUNGroup 4` has a degenerate cubic critical point at `Complex.I • 1` (`1st` and `2nd`
     variations vanish identically on `su(4)`, yet `¬ IsLocalMax` along `diag(i, i, -2i, 0)` and
     `UnimodalOnCover` still holds marginally at `N = 4`);
   - Every `SUNGroup N` (`N ≥ 5`) violates `UnimodalOnCover` with `≥ 3` pairwise-distinct matrix
     `IsLocalMax` wells `1`, `exp(2πi/N) • 1`, and `exp(-2πi/N) • 1` (`cos(2π/N) > 0`);
   - Any non-trivial covering kernel (`∃ z ≠ 1, π z = 1`) violates `UnimodalOnCover`, instantiated
     on `SU(2) → SO(3)` (`z = -1`, `2` global maxima) and `Multiplicative ℝ → Circle` (`2πℤ`
     maxima).
2. **`UMST2` (`unimodal_faithful_exterior_peierls_and_cell_prob_le`,
   `measurable_goodEvent_L8_and_cosh_parity_split`):**
   Combines `(UM*)` exterior secondary-well exclusion (`∀ g ∉ expBall, ¬ IsLocalMax`) with `FCBM2c`
   and `ISCC1` (`Nc`-uniform `96`-plaquette cell Mayer conservation and exponential Peierls bound),
   and unifies `IMCS1`'s origin-symmetric `cosh` parity squaring (`O(β r_f^3) ↦ O(β^2 r_f^6)`) with
   the `L^∞`-free measurable `G_good` Cauchy–Schwarz `L^2` split (`∫ |D| ≤ ε_good + M_2 * √p_bad`
   without global `L^∞` bounds).
3. **`UMST3` (`WeakenedStepRecordAt`, `ExitWindowAt`,
   `weakenedStepRecord_base_and_tube_projection`, `sharpSite_oneStep_channel_contraction`,
   `hybrid_additive_logAnisotropy_gronwall_bound`,
   `gribov_horizon_to_typical_amplitude_dim_dichotomy`):**
   Formalizes the weakened-interface (`RecTExists` + `VWinAt`) predicates `WeakenedStepRecordAt` and
   `ExitWindowAt` (`0` `ColdAt`/`defect`/`swapDefect4D`/`theoryDefect` tokens), proves `k = 0`
   bare-Wilson inhabitation + exit projection into `MandatoryCoverWrappingExitTube` + hot-Wilson
   exclusion, proves one-step `sharpSiteReblockRadius = 2081` `≤ 1/2` `sitePolymerNorm` + `1/4`
   rectangle + `16 * B_site` patch contraction in the unified `sharpNonTreeCTRate aBlockUV / 2`
   norm, and proves the `ΖΕΥΓΛΗ` hybrid additive/log-multiplicative Gronwall power-of-`1/log(1/a)`
   decay `u m ≤ exp R_sum * (β m / β 0) ^ κ_eff * u 0` (`O((log(2^m))^{-κ_eff}) → 0`) for marginal
   4D rotational anisotropy (`G11 hrot`).
4. **`UMST4` (`weakenedStep_oneStep_block_assembly`,
   `weakenedInterface_firstCrossing_into_exitTube`,
   `unimodal_weakenedInterface_unboundedCold_weld`):**
   Assembles the single-step `blockStep` (`2 * M₀ ↦ M₀`) pushforward advancing
   `WeakenedStepRecordAt` with `M₀`-independent step window `[(1/2) c₁ ln 2, (3/2) c₁ ln 2]` and
   partition-conserving relative `L¹` composition `δ_l1 + η_l1_in * (1 + 2 * δ_l1)`, proves
   continuity-free discrete first-crossing into `MandatoryCoverWrappingExitTube`, and welds `(UM*)`
   + `[SimplyConnectedSpace G]` + `CSXD3c` + `CubicColdBoxEquivalence4D` to `swapDefect4D ≤ 1 / 80`,
   `cubicDefect ≤ 1 / 120`, and `UnboundedCold`.

## Attribution & Candor (`W = 0` on classical tools)

Morse critical-point analysis on `SU(N)`, Cauchy–Schwarz event splitting, hyperbolic-cosine
reflection parity, discrete stopping-time crossing, and logarithmic Gronwall estimates carry
`W = 0`.

## What this file does not prove

* In `UMST4`, the one-step curved `stapledBlockKer` decomposition hypothesis above `β_target` and
  the crossover-window `[β_floor, β_target]` `dressedCutMidBoltzmann4D` Poincaré lower bound
  `γ₀ > 0` remain explicit hypotheses; neither unconditional nonlinear single-step cluster
  verification from bare `stapledBlockKer` without step witness inputs nor the crossover patch
  Poincaré gap is proved unconditionally here.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.UnimodalCoverAndWeakenedStepTransition4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpNonTreeCombesThomas4D Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

noncomputable section

/-! ## Section 1 (`UMST1`): Universal-Cover `(UM*)` Predicate & Complete `SU(N)` Morse Theory -/

/-- **`UMST1a` (`UnimodalOnCover` — `Reading Log §56.2 (G10)` `(UM*)` Predicate):**
    A plaquette potential `s : G → ℝ` lifted along a covering homomorphism `π : G_cov →* G`
    satisfies `(UM*)` iff `1 : G_cov` is a local maximum of `s ∘ π` and **no** non-identity element
    `u ≠ 1` in `G_cov` is a local maximum of `s ∘ π`. -/
def UnimodalOnCover {G_cov G : Type*} [Group G_cov] [TopologicalSpace G_cov] [Group G]
    (π : G_cov →* G) (s : G → ℝ) : Prop :=
  IsLocalMax (s ∘ π) (1 : G_cov) ∧
  ∀ u : G_cov, IsLocalMax (s ∘ π) u → u = 1

/-- Diagonal phase curve `Matrix.diagonal (fun k ↦ exp(i φ_k)) ∈ SUNGroup N` for real phases
    `φ : Fin N → ℝ` summing to `0`. -/
private def sunDiagPhase {N : ℕ} (φ : Fin N → ℝ) (hsum : ∑ k : Fin N, φ k = 0) : SUNGroup N :=
  ⟨⟨Matrix.diagonal (fun k : Fin N ↦ Complex.exp ((φ k : ℂ) * Complex.I)), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      have h1 : (fun k : Fin N ↦ Complex.exp ((φ k : ℂ) * Complex.I) *
          (star fun j : Fin N ↦ Complex.exp ((φ j : ℂ) * Complex.I)) k) = fun _ ↦ (1 : ℂ) := by
        funext k
        change Complex.exp ((φ k : ℂ) * Complex.I) *
          star (Complex.exp ((φ k : ℂ) * Complex.I)) = 1
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have harg : (φ k : ℂ) * Complex.I + (starRingEnd ℂ) ((φ k : ℂ) * Complex.I) = 0 := by
          simp [Complex.conj_ofReal]
        rw [harg, Complex.exp_zero]
      rw [h1, Matrix.diagonal_one]⟩,
    by
      change (Matrix.diagonal (fun k : Fin N ↦ Complex.exp ((φ k : ℂ) * Complex.I))).det = 1
      rw [Matrix.det_diagonal, ← Complex.exp_sum]
      have harg : (∑ k : Fin N, (φ k : ℂ) * Complex.I) =
          ((∑ k : Fin N, φ k : ℝ) : ℂ) * Complex.I := by
        rw [← Finset.sum_mul, Complex.ofReal_sum]
      rw [harg, hsum, Complex.ofReal_zero, zero_mul, Complex.exp_zero]⟩

private lemma continuous_sunDiagPhase_line {N : ℕ} (w : Fin N → ℝ)
    (hw : ∑ k : Fin N, w k = 0) :
    Continuous (fun t : ℝ ↦ sunDiagPhase (fun k ↦ t * w k) (by
      rw [← Finset.mul_sum, hw, mul_zero])) := by
  have hind : Topology.IsInducing
      (fun g : SUNGroup N ↦ (g.1.1 : Matrix (Fin N) (Fin N) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  refine continuous_matrix fun r c ↦ ?_
  dsimp only [Function.comp_def, sunDiagPhase]
  by_cases hrc : r = c
  · subst hrc
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  · simp only [Matrix.diagonal_apply_ne _ hrc]
    exact continuous_const

private lemma sunDiagPhase_zero {N : ℕ} (w : Fin N → ℝ) (hw : ∑ k : Fin N, w k = 0) :
    sunDiagPhase (fun k : Fin N ↦ (0 : ℝ) * w k) (by
      rw [← Finset.mul_sum, hw, mul_zero]) = 1 := by
  apply sun_ext
  ext r c
  dsimp [sunDiagPhase]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]

private lemma sun_wilsonPlaq_eq {N : ℕ} (hN : 2 ≤ N) (U : SUNGroup N) :
    (sunFaithfulGaugeCarrier N hN).wilsonPlaq U = (Matrix.trace U.1.1).re := rfl

private lemma sun_wilsonPlaq_le_dim {N : ℕ} (hN : 2 ≤ N) (U : SUNGroup N) :
    (sunFaithfulGaugeCarrier N hN).wilsonPlaq U ≤ (N : ℝ) ∧
    (N : ℝ) - (sunFaithfulGaugeCarrier N hN).wilsonPlaq U =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin N) (Fin N) ℂ) - U.1.1) ^ 2 := by
  have hud : (N : ℝ) - (sunFaithfulGaugeCarrier N hN).wilsonPlaq U =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin N) (Fin N) ℂ) - U.1.1) ^ 2 :=
    unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom (sunFaithfulGaugeCarrier N hN).rep U)
  refine ⟨?_, hud⟩
  have hnn : 0 ≤ (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin N) (Fin N) ℂ) - U.1.1) ^ 2 := by
    positivity
  linarith

private lemma sun_wilsonPlaq_conj {N : ℕ} (hN : 2 ≤ N) (P U : SUNGroup N) :
    (sunFaithfulGaugeCarrier N hN).wilsonPlaq (P * U * P⁻¹) =
      (sunFaithfulGaugeCarrier N hN).wilsonPlaq U := by
  rw [sun_wilsonPlaq_eq hN, sun_wilsonPlaq_eq hN]
  change (Matrix.trace (P.1.1 * U.1.1 * (P⁻¹).1.1)).re = (Matrix.trace U.1.1).re
  rw [Matrix.trace_mul_comm (P.1.1 * U.1.1) (P⁻¹).1.1, ← Matrix.mul_assoc]
  have hinv : (P⁻¹).1.1 * P.1.1 = 1 := by
    change ((P⁻¹ * P).1.1 : Matrix (Fin N) (Fin N) ℂ) = 1
    rw [inv_mul_cancel]; rfl
  rw [hinv, Matrix.one_mul]

private lemma sun_isLocalMax_conj_iff {N : ℕ} (hN : 2 ≤ N) (P U : SUNGroup N) :
    IsLocalMax (sunFaithfulGaugeCarrier N hN).wilsonPlaq (P * U * P⁻¹) ↔
      IsLocalMax (sunFaithfulGaugeCarrier N hN).wilsonPlaq U := by
  constructor
  · intro hmax
    let f_conj : SUNGroup N → SUNGroup N := fun W ↦ P * W * P⁻¹
    have hcont : Continuous f_conj :=
      ((continuous_const.mul continuous_id).mul continuous_const)
    have hev := hcont.continuousAt.tendsto.eventually hmax
    exact hev.mono fun W hW ↦ by
      simpa only [f_conj, sun_wilsonPlaq_conj hN] using hW
  · intro hmax
    let f_inv : SUNGroup N → SUNGroup N := fun W ↦ P⁻¹ * W * P
    have hcont : Continuous f_inv :=
      ((continuous_const.mul continuous_id).mul continuous_const)
    have htarget : f_inv (P * U * P⁻¹) = U := by
      dsimp [f_inv]; group
    have hev := hcont.continuousAt.tendsto.eventually (htarget.symm ▸ hmax)
    exact hev.mono fun W hW ↦ by
      have hw1 : (sunFaithfulGaugeCarrier N hN).wilsonPlaq (f_inv W) =
          (sunFaithfulGaugeCarrier N hN).wilsonPlaq W := by
        dsimp [f_inv]
        have h := sun_wilsonPlaq_conj hN P⁻¹ W
        simpa using h
      have hw2 : (sunFaithfulGaugeCarrier N hN).wilsonPlaq (f_inv (P * U * P⁻¹)) =
          (sunFaithfulGaugeCarrier N hN).wilsonPlaq (P * U * P⁻¹) := by
        rw [htarget, sun_wilsonPlaq_conj hN]
      linarith

private lemma trace_diag_mul_sunDiagPhase {N : ℕ} {D : SUNGroup N}
    (_hD : ∀ r c : Fin N, r ≠ c → D.1.1 r c = 0)
    (φ : Fin N → ℝ) (hsum : ∑ k : Fin N, φ k = 0) :
    Matrix.trace ((D * sunDiagPhase φ hsum).1.1) =
      ∑ k : Fin N, D.1.1 k k * Complex.exp ((φ k : ℂ) * Complex.I) := by
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (D.1.1 * Matrix.diagonal (fun j : Fin N ↦ Complex.exp ((φ j : ℂ) * Complex.I))) k k = _
  rw [Matrix.mul_diagonal]

private lemma diag_entry_norm_one_and_det_one {N : ℕ} {D : SUNGroup N}
    (hD : ∀ r c : Fin N, r ≠ c → D.1.1 r c = 0) :
    (∀ k : Fin N, ‖D.1.1 k k‖ = 1) ∧ (∏ k : Fin N, D.1.1 k k) = 1 ∧
      D.1.1 = Matrix.diagonal (fun k ↦ D.1.1 k k) := by
  have hmat : D.1.1 = Matrix.diagonal (fun k ↦ D.1.1 k k) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · rw [hD r c hrc, Matrix.diagonal_apply_ne _ hrc]
  have hdet : (∏ k : Fin N, D.1.1 k k) = 1 := by
    have hd := sun_det D
    rwa [hmat, Matrix.det_diagonal] at hd
  refine ⟨fun k ↦ ?_, hdet, hmat⟩
  have hu := sun_mul_conjTranspose D
  have hkk := congrFun (congrFun hu k) k
  rw [hmat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hkk
  have hre := congrArg Complex.re hkk
  change (D.1.1 k k * star (D.1.1 k k)).re = 1 at hre
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hre
  nlinarith [norm_nonneg (D.1.1 k k)]

/-- **Core Morse Diagonal Classification Lemma on `SUNGroup N` (`N ≥ 2`):**
    If `D : SUNGroup N` is diagonal and `IsLocalMax wilsonPlaq D`, then all diagonal entries of `D`
    are equal to a single scalar `ζ : ℂ` with `ζ ^ N = 1`, `‖ζ‖ = 1`, and `0 < ζ.re`. -/
private lemma sun_diag_localMax_implies_pos_re_scalar {N : ℕ} (hN : 2 ≤ N)
    {D : SUNGroup N} (hD : ∀ r c : Fin N, r ≠ c → D.1.1 r c = 0)
    (hmax : IsLocalMax (sunFaithfulGaugeCarrier N hN).wilsonPlaq D) :
    ∃ (ζ : ℂ) (hpow : ζ ^ N = 1) (hnorm : ‖ζ‖ = 1),
      0 < ζ.re ∧ D = sunScalarElem ζ hpow hnorm := by
  obtain ⟨hnorm, hprod, hD_mat⟩ := diag_entry_norm_one_and_det_one hD
  -- Step 1: Pairwise phase-shift variation `e_i - e_j` gives `Im(d_i) = Im(d_j)` and
  -- `0 ≤ Re(d_i) + Re(d_j)` for all `i ≠ j`.
  have hpair : ∀ (i j : Fin N), i ≠ j →
      (D.1.1 i i).im = (D.1.1 j j).im ∧ 0 ≤ (D.1.1 i i).re + (D.1.1 j j).re := by
    intro i j hij
    let w : Fin N → ℝ := fun k ↦ (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)
    have hw_sum : ∑ k : Fin N, w k = 0 := by
      simp [w, Finset.sum_sub_distrib]
    let γ : ℝ → SUNGroup N := fun t ↦ D * sunDiagPhase (fun k ↦ t * w k) (by
      rw [← Finset.mul_sum, hw_sum, mul_zero])
    have hγ_cont : Continuous γ := continuous_const.mul (continuous_sunDiagPhase_line w hw_sum)
    have hγ0 : γ 0 = D := by
      dsimp [γ]; rw [sunDiagPhase_zero w hw_sum, mul_one]
    have hev := hγ_cont.continuousAt.tendsto.eventually (hγ0.symm ▸ hmax)
    obtain ⟨ε, hε_pos, hε_bd⟩ := Metric.eventually_nhds_iff.mp hev
    have hdiff : ∀ t : ℝ,
        (sunFaithfulGaugeCarrier N hN).wilsonPlaq (γ t) -
          (sunFaithfulGaugeCarrier N hN).wilsonPlaq D =
        ((D.1.1 i i).re + (D.1.1 j j).re) * (Real.cos t - 1) -
          ((D.1.1 i i).im - (D.1.1 j j).im) * Real.sin t := by
      intro t
      rw [sun_wilsonPlaq_eq hN, sun_wilsonPlaq_eq hN, trace_diag_mul_sunDiagPhase hD]
      have htrD : Matrix.trace D.1.1 = ∑ k : Fin N, D.1.1 k k := rfl
      rw [htrD, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin N,
          (D.1.1 k k * Complex.exp (((t * w k : ℝ) : ℂ) * Complex.I)).re - (D.1.1 k k).re =
            if k = i then (D.1.1 i i).re * (Real.cos t - 1) - (D.1.1 i i).im * Real.sin t
            else if k = j then (D.1.1 j j).re * (Real.cos t - 1) + (D.1.1 j j).im * Real.sin t
            else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          have hwk : w k = 1 := by simp [w, hij]
          rw [hwk, mul_one, Complex.exp_ofReal_mul_I]
          simp only [↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        · by_cases hkj : k = j
          · subst hkj
            have hwk : w k = -1 := by simp [w, hij.symm]
            have harg : ((t * w k : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by
              rw [hwk]; push_cast; ring
            rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
            simp only [hij.symm, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.add_re,
              Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
          · have hwk : w k = 0 := by simp [w, hki, hkj]
            rw [hwk, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_self]
            simp [hki, hkj]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [hij.symm, ↓reduceIte]
      have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then (D.1.1 i i).re * (Real.cos t - 1) - (D.1.1 i i).im * Real.sin t
           else if k = j then (D.1.1 j j).re * (Real.cos t - 1) + (D.1.1 j j).im * Real.sin t
           else 0) = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [hz, add_zero]; ring
    have hle_zero : ∀ t : ℝ, |t| < ε →
        ((D.1.1 i i).re + (D.1.1 j j).re) * (Real.cos t - 1) -
          ((D.1.1 i i).im - (D.1.1 j j).im) * Real.sin t ≤ 0 := by
      intro t ht
      have hb := hε_bd (y := t) (by rwa [Real.dist_eq, sub_zero])
      rw [hγ0] at hb
      linarith [hdiff t]
    -- Deduce `(D.1.1 i i).im = (D.1.1 j j).im`:
    set A_re : ℝ := (D.1.1 i i).re + (D.1.1 j j).re
    set B_im : ℝ := (D.1.1 i i).im - (D.1.1 j j).im
    have hB0 : B_im = 0 := by
      by_contra hB_ne
      let t₀ : ℝ := min (ε / 2) (min 1 (|B_im| / (2 * (|A_re| + 1))))
      have ht₀_pos : 0 < t₀ := lt_min (by linarith)
        (lt_min zero_lt_one (div_pos (abs_pos.mpr hB_ne) (by positivity)))
      have ht₀_lt_ε : t₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ht₀_le1 : t₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have ht₀_small : t₀ ≤ |B_im| / (2 * (|A_re| + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      -- Lower bound `sin t₀ ≥ t₀ / 2` for `0 < t₀ ≤ 1`:
      have hsin_ge : t₀ / 2 ≤ Real.sin t₀ := by
        have h1 := Real.sin_gt_sub_cube ht₀_pos
        have hsq : t₀ ^ 2 ≤ 1 := by nlinarith
        have hc : t₀ ^ 3 ≤ t₀ := by nlinarith
        linarith
      -- Upper bound `1 - cos t₀ ≤ t₀ ^ 2 / 2`:
      have hcos_le : 1 - Real.cos t₀ ≤ t₀ ^ 2 / 2 := by
        have hhalf : 1 - Real.cos (2 * (t₀ / 2)) = 2 * Real.sin (t₀ / 2) ^ 2 := by
          rw [Real.cos_two_mul, Real.sin_sq]; ring
        have hm2 : 2 * (t₀ / 2) = t₀ := by ring
        rw [hm2] at hhalf
        have hs := Real.abs_sin_le_abs (x := t₀ / 2)
        have hsq : Real.sin (t₀ / 2) ^ 2 ≤ (t₀ / 2) ^ 2 := by
          rw [← sq_abs, ← sq_abs (t₀ / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hs 2
        linarith
      have hAre_term : |A_re * (Real.cos t₀ - 1)| ≤ (|A_re| + 1) * (t₀ ^ 2 / 2) := by
        have hcn : Real.cos t₀ - 1 ≤ 0 := by linarith [Real.cos_le_one t₀]
        calc |A_re * (Real.cos t₀ - 1)|
            = |A_re| * |Real.cos t₀ - 1| := abs_mul _ _
          _ = |A_re| * (1 - Real.cos t₀) := by rw [abs_of_nonpos hcn]; ring
          _ ≤ (|A_re| + 1) * (t₀ ^ 2 / 2) := by nlinarith [abs_nonneg A_re, Real.cos_le_one t₀]
      have hAre_lt : (|A_re| + 1) * (t₀ ^ 2 / 2) ≤ |B_im| * (t₀ / 4) := by
        have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|A_re| + 1))).mp ht₀_small
        nlinarith
      rcases lt_or_gt_of_ne hB_ne with hB_neg | hB_pos
      · have hb := hle_zero t₀ (by rwa [abs_of_pos ht₀_pos])
        have hsin_term : |B_im| * (t₀ / 2) ≤ -B_im * Real.sin t₀ := by
          rw [abs_of_neg hB_neg]
          nlinarith
        have hlo_are := (abs_le.mp hAre_term).1
        nlinarith [abs_pos.mpr hB_ne]
      · have hb := hle_zero (-t₀) (by rw [abs_neg, abs_of_pos ht₀_pos]; exact ht₀_lt_ε)
        rw [Real.cos_neg, Real.sin_neg] at hb
        have hsin_term : |B_im| * (t₀ / 2) ≤ B_im * Real.sin t₀ := by
          rw [abs_of_pos hB_pos]
          nlinarith
        have hlo_are := (abs_le.mp hAre_term).1
        nlinarith [abs_pos.mpr hB_ne]
    have him_eq : (D.1.1 i i).im = (D.1.1 j j).im := sub_eq_zero.mp hB0
    refine ⟨him_eq, ?_⟩
    -- Now `B_im = 0`, pick `t₁ := min (ε / 2) 1 > 0` where `cos t₁ < 1`:
    let t₁ : ℝ := min (ε / 2) 1
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) zero_lt_one
    have ht₁_lt_ε : |t₁| < ε := by rw [abs_of_pos ht₁_pos]; linarith [min_le_left (ε / 2) 1]
    have hb1 := hle_zero t₁ ht₁_lt_ε
    change A_re * (Real.cos t₁ - 1) - B_im * Real.sin t₁ ≤ 0 at hb1
    rw [hB0, zero_mul, sub_zero] at hb1
    have hcos_lt1 : Real.cos t₁ < 1 := by
      have hhalf : 1 - Real.cos (2 * (t₁ / 2)) = 2 * Real.sin (t₁ / 2) ^ 2 := by
        rw [Real.cos_two_mul, Real.sin_sq]; ring
      have hm2 : 2 * (t₁ / 2) = t₁ := by ring
      rw [hm2] at hhalf
      have hsin_pos : 0 < Real.sin (t₁ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [min_le_right (ε / 2) 1, Real.two_le_pi])
      nlinarith
    nlinarith
  -- Step 2: Set `y := (D.1.1 0 0).im` and `r := √(1 - y^2) ≥ 0`.
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  set y : ℝ := (D.1.1 i₀ i₀).im
  have him_all : ∀ k : Fin N, (D.1.1 k k).im = y := fun k ↦ by
    by_cases hk0 : k = i₀
    · subst hk0; rfl
    · exact (hpair k i₀ hk0).1
  have hre_sq_all : ∀ k : Fin N, (D.1.1 k k).re ^ 2 + y ^ 2 = 1 := fun k ↦ by
    have hn := hnorm k
    have hns : Complex.normSq (D.1.1 k k) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn, one_pow]
    rw [Complex.normSq_apply, him_all k] at hns
    nlinarith
  have hy_le1 : 0 ≤ 1 - y ^ 2 := by linarith [sq_nonneg (D.1.1 i₀ i₀).re, hre_sq_all i₀]
  set r : ℝ := Real.sqrt (1 - y ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy_le1
  have hre_pm : ∀ k : Fin N, (D.1.1 k k).re = r ∨ (D.1.1 k k).re = -r := fun k ↦ by
    have hsq : (D.1.1 k k).re ^ 2 = r ^ 2 := by linarith [hre_sq_all k, hr_sq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  -- Step 3: Triple variation `e_a + e_b - 2 e_c` (`N ≥ 3`) rules out both `r = 0` and any single
  -- `-r` eigenvalue!
  have htriple_refute : ∀ (a b c : Fin N), a ≠ b → a ≠ c → b ≠ c →
      (D.1.1 a a).re = r → (D.1.1 b b).re = r → (D.1.1 c c).re = -r → False := by
    intro a b c hab hac hbc ha_r hb_r hc_r
    let w₃ : Fin N → ℝ := fun k ↦
      (if k = a then (1 : ℝ) else 0) + (if k = b then 1 else 0) - (if k = c then 2 else 0)
    have hw₃_sum : ∑ k : Fin N, w₃ k = 0 := by
      simp [w₃, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    let γ₃ : ℝ → SUNGroup N := fun t ↦ D * sunDiagPhase (fun k ↦ t * w₃ k) (by
      rw [← Finset.mul_sum, hw₃_sum, mul_zero])
    have hγ₃_cont : Continuous γ₃ := continuous_const.mul (continuous_sunDiagPhase_line w₃ hw₃_sum)
    have hγ₃0 : γ₃ 0 = D := by
      dsimp [γ₃]; rw [sunDiagPhase_zero w₃ hw₃_sum, mul_one]
    have hev := hγ₃_cont.continuousAt.tendsto.eventually (hγ₃0.symm ▸ hmax)
    obtain ⟨ε, hε_pos, hε_bd⟩ := Metric.eventually_nhds_iff.mp hev
    have hdiff₃ : ∀ t : ℝ,
        (sunFaithfulGaugeCarrier N hN).wilsonPlaq (γ₃ t) -
          (sunFaithfulGaugeCarrier N hN).wilsonPlaq D =
        2 * (1 - Real.cos t) * (r * Real.cos t - y * Real.sin t) := by
      intro t
      rw [sun_wilsonPlaq_eq hN, sun_wilsonPlaq_eq hN, trace_diag_mul_sunDiagPhase hD]
      have htrD : Matrix.trace D.1.1 = ∑ k : Fin N, D.1.1 k k := rfl
      rw [htrD, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin N,
          (D.1.1 k k * Complex.exp (((t * w₃ k : ℝ) : ℂ) * Complex.I)).re - (D.1.1 k k).re =
            if k = a then r * (Real.cos t - 1) - y * Real.sin t
            else if k = b then r * (Real.cos t - 1) - y * Real.sin t
            else if k = c then (-r) * (Real.cos (2 * t) - 1) + y * Real.sin (2 * t)
            else 0 := by
        intro k
        by_cases hka : k = a
        · subst hka
          have hwk : w₃ k = 1 := by simp [w₃, hab, hac]
          rw [hwk, mul_one, Complex.exp_ofReal_mul_I]
          simp only [↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ha_r, him_all k]
          ring
        · by_cases hkb : k = b
          · subst hkb
            have hwk : w₃ k = 1 := by simp [w₃, hab.symm, hbc]
            rw [hwk, mul_one, Complex.exp_ofReal_mul_I]
            simp only [hab.symm, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.add_re,
              Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              hb_r, him_all k]
            ring
          · by_cases hkc : k = c
            · subst hkc
              have hwk : w₃ k = -2 := by simp [w₃, hac.symm, hbc.symm]
              have harg : ((t * w₃ k : ℝ) : ℂ) * Complex.I = ((-(2 * t) : ℝ) : ℂ) * Complex.I := by
                rw [hwk]; push_cast; ring
              rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
              simp only [hac.symm, hbc.symm, ↓reduceIte, Complex.mul_re, Complex.mul_im,
                Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, hc_r, him_all k]
              ring
            · have hwk : w₃ k = 0 := by simp [w₃, hka, hkb, hkc]
              rw [hwk, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_self]
              simp [hka, hkb, hkc]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      simp only [hab.symm, ↓reduceIte]
      have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      simp only [hac.symm, hbc.symm, ↓reduceIte]
      have hz : ∑ k ∈ ((Finset.univ.erase a).erase b).erase c,
          (if k = a then r * (Real.cos t - 1) - y * Real.sin t
           else if k = b then r * (Real.cos t - 1) - y * Real.sin t
           else if k = c then (-r) * (Real.cos (2 * t) - 1) + y * Real.sin (2 * t)
           else 0) = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
        have hkb : k ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hka : k ≠ a :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        simp [hka, hkb, hkc]
      rw [hz, add_zero, Real.cos_two_mul, Real.sin_two_mul]
      ring
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · -- `r = 0`, so `y^2 = 1`, `y ≠ 0`: choose tiny `t` with `-y * sin t > 0`!
      have hy2 : y ^ 2 = 1 := by rw [← hr0] at hr_sq; linarith
      have hy_ne : y ≠ 0 := by intro hy0; rw [hy0] at hy2; norm_num at hy2
      let t₀ : ℝ := min (ε / 2) 1
      have ht₀_pos : 0 < t₀ := lt_min (by linarith) zero_lt_one
      have h1_sub_pos : 0 < 1 - Real.cos t₀ := by
        have hhalf : 1 - Real.cos (2 * (t₀ / 2)) = 2 * Real.sin (t₀ / 2) ^ 2 := by
          rw [Real.cos_two_mul, Real.sin_sq]; ring
        have hm2 : 2 * (t₀ / 2) = t₀ := by ring
        rw [hm2] at hhalf
        have hs : 0 < Real.sin (t₀ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [min_le_right (ε / 2) 1, Real.two_le_pi])
        nlinarith
      have hsin_pos : 0 < Real.sin t₀ :=
        Real.sin_pos_of_pos_of_lt_pi ht₀_pos (by linarith [min_le_right (ε / 2) 1, Real.two_le_pi])
      rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
      · have hb := hε_bd (y := t₀) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
          linarith [min_le_left (ε / 2) 1])
        rw [hγ₃0] at hb
        have hd := hdiff₃ t₀
        rw [← hr0, zero_mul, zero_sub] at hd
        have hpos : 0 < 2 * (1 - Real.cos t₀) * (-y * Real.sin t₀) :=
          mul_pos (by linarith) (mul_pos (by linarith) hsin_pos)
        linarith
      · have hb := hε_bd (y := -t₀) (by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₀_pos]
          linarith [min_le_left (ε / 2) 1])
        rw [hγ₃0] at hb
        have hd := hdiff₃ (-t₀)
        rw [← hr0, zero_mul, zero_sub, Real.cos_neg, Real.sin_neg] at hd
        have hpos : 0 < 2 * (1 - Real.cos t₀) * (-y * -Real.sin t₀) :=
          mul_pos (by linarith) (by nlinarith)
        linarith
    · -- `r > 0`: choose tiny `t > 0` so `cos t ≥ 1 / 2` and `|y * sin t| ≤ r / 4`:
      let t₀ : ℝ := min (ε / 2) (min 1 (r / (4 * (|y| + 1))))
      have ht₀_pos : 0 < t₀ := lt_min (by linarith)
        (lt_min zero_lt_one (div_pos hr_pos (by positivity)))
      have ht₀_le1 : t₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have ht₀_ry : t₀ ≤ r / (4 * (|y| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hcos_ge_half : (1 / 2 : ℝ) ≤ Real.cos t₀ := by
        have hhalf : 1 - Real.cos (2 * (t₀ / 2)) = 2 * Real.sin (t₀ / 2) ^ 2 := by
          rw [Real.cos_two_mul, Real.sin_sq]; ring
        have hm2 : 2 * (t₀ / 2) = t₀ := by ring
        rw [hm2] at hhalf
        have hs := Real.abs_sin_le_abs (x := t₀ / 2)
        have hsq : Real.sin (t₀ / 2) ^ 2 ≤ (t₀ / 2) ^ 2 := by
          rw [← sq_abs, ← sq_abs (t₀ / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hs 2
        nlinarith
      have h1_sub_pos : 0 < 1 - Real.cos t₀ := by
        have hhalf : 1 - Real.cos (2 * (t₀ / 2)) = 2 * Real.sin (t₀ / 2) ^ 2 := by
          rw [Real.cos_two_mul, Real.sin_sq]; ring
        have hm2 : 2 * (t₀ / 2) = t₀ := by ring
        rw [hm2] at hhalf
        have hs : 0 < Real.sin (t₀ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
        nlinarith
      have hysin_le : |y * Real.sin t₀| ≤ r / 4 := by
        rw [abs_mul]
        have hs : |Real.sin t₀| ≤ t₀ :=
          (Real.abs_sin_le_abs (x := t₀)).trans_eq (abs_of_pos ht₀_pos)
        have hm1 : |y| * |Real.sin t₀| ≤ (|y| + 1) * t₀ := by
          nlinarith [abs_nonneg y, abs_nonneg (Real.sin t₀)]
        have hm2 : (|y| + 1) * t₀ ≤ r / 4 := by
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|y| + 1))).mp ht₀_ry
          linarith
        linarith
      have hrcos_gt : 0 < r * Real.cos t₀ - y * Real.sin t₀ := by
        have hu := (abs_le.mp hysin_le).2
        nlinarith
      have hb := hε_bd (y := t₀) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        linarith [min_le_left (ε / 2) (min 1 (r / (4 * (|y| + 1))))])
      rw [hγ₃0] at hb
      have hd := hdiff₃ t₀
      have hpos : 0 < 2 * (1 - Real.cos t₀) * (r * Real.cos t₀ - y * Real.sin t₀) :=
        mul_pos (by linarith) hrcos_gt
      linarith
  -- Step 4: Show `0 < r` AND `∀ k, (D.1.1 k k).re = r`!
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · exfalso
      have hre0 : ∀ k : Fin N, (D.1.1 k k).re = 0 := fun k ↦ by
        rcases hre_pm k with h | h <;> linarith
      by_cases hN3 : 3 ≤ N
      · let i₂ : Fin N := ⟨2, by omega⟩
        have hi02 : i₀ ≠ i₂ := by
          intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
        have hi12 : i₁ ≠ i₂ := by
          intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
        exact htriple_refute i₀ i₁ i₂ hi01 hi02 hi12
          ((hre0 i₀).trans hr0) ((hre0 i₁).trans hr0) ((hre0 i₂).trans (by linarith))
      · have hN2_eq : N = 2 := by omega
        subst hN2_eq
        have hd_eq : ∀ k : Fin 2, D.1.1 k k = (y : ℂ) * Complex.I := fun k ↦ by
          apply Complex.ext
          · simp [hre0 k]
          · simp [him_all k]
        have hy2 : y ^ 2 = 1 := by rw [← hr0] at hr_sq; linarith
        rw [Fin.prod_univ_two, hd_eq 0, hd_eq 1] at hprod
        have hre_p := congrArg Complex.re hprod
        simp [Complex.mul_re] at hre_p
        linarith
    · exact hr_pos
  have hall_r : ∀ k : Fin N, (D.1.1 k k).re = r := by
    intro k
    rcases hre_pm k with hk_pos | hk_neg
    · exact hk_pos
    · exfalso
      -- Could any other `j ≠ k` also have `(D.1.1 j j).re = -r`? No, since `(re j) + (re k) ≥ 0`!
      have hother_pos : ∀ j : Fin N, j ≠ k → (D.1.1 j j).re = r := by
        intro j hjk
        rcases hre_pm j with hj_pos | hj_neg
        · exact hj_pos
        · have hsum_ge := (hpair j k hjk).2
          linarith
      by_cases hN3 : 3 ≤ N
      · -- Pick two distinct indices `a ≠ b` both `≠ k`:
        let S_rem : Finset (Fin N) := Finset.univ.erase k
        have hcard_rem : 2 ≤ S_rem.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S_rem.card)
        have hak : a ≠ k := (Finset.mem_erase.mp ha_mem).1
        have hbk : b ≠ k := (Finset.mem_erase.mp hb_mem).1
        exact htriple_refute a b k hab hak hbk (hother_pos a hak) (hother_pos b hbk) hk_neg
      · have hN2_eq : N = 2 := by omega
        subst hN2_eq
        let j : Fin 2 := if k = 0 then 1 else 0
        have hjk : j ≠ k := by
          fin_cases k <;> intro h <;> have hv := congrArg Fin.val h <;> simp [j] at hv
        have hj_pos : (D.1.1 j j).re = r := hother_pos j hjk
        have hprod_two : D.1.1 0 0 * D.1.1 1 1 = 1 := by simpa [Fin.prod_univ_two] using hprod
        have hprod_jk : D.1.1 j j * D.1.1 k k = 1 := by
          fin_cases k
          · simpa [j, mul_comm] using hprod_two
          · simpa [j] using hprod_two
        have hre_p := congrArg Complex.re hprod_jk
        rw [Complex.mul_re, hj_pos, hk_neg, him_all j, him_all k, Complex.one_re] at hre_p
        linarith [hr_sq]
  -- Step 5: Every diagonal entry equals `ζ := r + y * I` with `0 < ζ.re = r`!
  let ζ : ℂ := (r : ℂ) + (y : ℂ) * Complex.I
  have hζ_re : ζ.re = r := by simp [ζ]
  have hD_diag_eq : ∀ k : Fin N, D.1.1 k k = ζ := fun k ↦ by
    apply Complex.ext
    · simp [ζ, hall_r k]
    · simp [ζ, him_all k]
  have hζ_pow : ζ ^ N = 1 := by
    have hp : (∏ _k : Fin N, ζ) = 1 := by
      simpa only [hD_diag_eq] using hprod
    simpa using hp
  have hζ_norm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one (by omega) hζ_pow
  refine ⟨ζ, hζ_pow, hζ_norm, hζ_re ▸ hr_pos, ?_⟩
  apply sun_ext
  rw [hD_mat, sunScalarElem_val]
  ext a b
  by_cases hab : a = b
  · subst hab; simp [hD_diag_eq]
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

/-- **`UMST1b` (`sun2_and_sun3_wilsonPlaq_unimodalOnCover`):**
    Full matrix-group `(UM*)` proof for `SUNGroup 2` and `SUNGroup 3`:
    1. `UnimodalOnCover (MonoidHom.id (SUNGroup 2)) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq`;
    2. `UnimodalOnCover (MonoidHom.id (SUNGroup 3))`
       `(sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq`;
    3. Exact Frobenius quadratic action identities on `SU(2)` and `SU(3)` with zero secondary local
       maxima anywhere on either group. -/
theorem sun2_and_sun3_wilsonPlaq_unimodalOnCover :
    UnimodalOnCover (MonoidHom.id (SUNGroup 2))
      (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq ∧
    UnimodalOnCover (MonoidHom.id (SUNGroup 3))
      (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq ∧
    (∀ U : SUNGroup 2,
      (2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq U =
        (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - U.1.1) ^ 2) ∧
    (∀ U : SUNGroup 3,
      (3 : ℝ) - (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq U =
        (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin 3) (Fin 3) ℂ) - U.1.1) ^ 2) := by
  have hone_max : ∀ (N : ℕ) (hN : 2 ≤ N),
      IsLocalMax ((sunFaithfulGaugeCarrier N hN).wilsonPlaq ∘ MonoidHom.id (SUNGroup N)) 1 := by
    intro N hN
    refine Filter.Eventually.of_forall fun U ↦ ?_
    dsimp only [Function.comp_def, MonoidHom.id_apply]
    have h1 : (sunFaithfulGaugeCarrier N hN).wilsonPlaq 1 = (N : ℝ) := by
      rw [sun_wilsonPlaq_eq hN, sun_coe_one, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    rw [h1]
    exact (sun_wilsonPlaq_le_dim hN U).1
  refine ⟨⟨hone_max 2 le_rfl, fun U hmax ↦ ?_⟩,
    ⟨hone_max 3 (by decide), fun U hmax ↦ ?_⟩,
    fun U ↦ (sun_wilsonPlaq_le_dim le_rfl U).2,
    fun U ↦ (sun_wilsonPlaq_le_dim (by decide) U).2⟩
  · -- `SU(2)`: conjugate `U` to diagonal `D = P * U * P⁻¹`
    obtain ⟨P, hP_diag⟩ := sun_conj_diagonal U
    have hD_max : IsLocalMax (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (P * U * P⁻¹) :=
      (sun_isLocalMax_conj_iff le_rfl P U).mpr hmax
    obtain ⟨ζ, hpow2, _, hre_pos, hD_eq⟩ :=
      sun_diag_localMax_implies_pos_re_scalar le_rfl hP_diag hD_max
    have hζ_eq1 : ζ = 1 := by
      have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hpow2
      rcases mul_eq_zero.mp hfac with h1 | hneg1
      · exact sub_eq_zero.mp h1
      · exfalso
        have hζ_neg : ζ = -1 := eq_neg_of_add_eq_zero_left hneg1
        rw [hζ_neg, Complex.neg_re, Complex.one_re] at hre_pos
        linarith
    subst hζ_eq1
    have hD1 : P * U * P⁻¹ = 1 := by
      rw [hD_eq]; apply sun_ext; simp
    calc U = P⁻¹ * (P * U * P⁻¹) * P := by group
      _ = P⁻¹ * 1 * P := by rw [hD1]
      _ = 1 := by group
  · -- `SU(3)`: conjugate `U` to diagonal `D = P * U * P⁻¹`
    obtain ⟨P, hP_diag⟩ := sun_conj_diagonal U
    have hD_max : IsLocalMax (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq (P * U * P⁻¹) :=
      (sun_isLocalMax_conj_iff (by decide) P U).mpr hmax
    obtain ⟨ζ, hpow3, hnorm1, hre_pos, hD_eq⟩ :=
      sun_diag_localMax_implies_pos_re_scalar (by decide) hP_diag hD_max
    have hζ_eq1 : ζ = 1 := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hpow3
      rcases mul_eq_zero.mp hfac with h1 | hquad
      · exact sub_eq_zero.mp h1
      · exfalso
        have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
          have h := Complex.normSq_eq_norm_sq ζ
          rw [hnorm1, one_pow, Complex.normSq_apply] at h
          linarith
        have hre_q := congrArg Complex.re hquad
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at hre_q
        nlinarith [hre_pos, hns]
    subst hζ_eq1
    have hD1 : P * U * P⁻¹ = 1 := by
      rw [hD_eq]; apply sun_ext; simp
    calc U = P⁻¹ * (P * U * P⁻¹) * P := by group
      _ = P⁻¹ * 1 * P := by rw [hD1]
      _ = 1 := by group

/-- **`UMST1c` (`su4_centerI_cubic_saddle_not_localMax`):**
    Marginal `N = 4` theorem of `Reading Log §56.2 (G10)`:
    At the central order-`4` element `zI = sunScalarElem Complex.I ... : SUNGroup 4`:
    1. First-order stationarity `(Matrix.trace (zI.1.1 * A)).re = 0` for all traceless `A`;
    2. Degenerate vanishing Hessian `(Matrix.trace (zI.1.1 * A ^ 2)).re = 0` for all skew-Hermitian
       `A` (`Aᴴ = -A`);
    3. Yet `zI` is **not** a local maximum (`¬ IsLocalMax wilsonPlaq zI`) and `SUNGroup 4` still has
       `1` as its unique local maximum (`UnimodalOnCover` marginal boundary!). -/
theorem su4_centerI_cubic_saddle_not_localMax :
    let hpow : Complex.I ^ 4 = 1 := by norm_num
    let hnorm : ‖Complex.I‖ = 1 := Complex.norm_I
    let zI : SUNGroup 4 := sunScalarElem Complex.I hpow hnorm
    let F₄ := sunFaithfulGaugeCarrier 4 (by decide)
    zI ≠ 1 ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℂ, Matrix.trace A = 0 →
      (Matrix.trace (zI.1.1 * A)).re = 0) ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℂ, Aᴴ = -A →
      (Matrix.trace (zI.1.1 * A ^ 2)).re = 0) ∧
    ¬ IsLocalMax F₄.wilsonPlaq zI ∧
    UnimodalOnCover (MonoidHom.id (SUNGroup 4)) F₄.wilsonPlaq := by
  intro hpow hnorm zI F₄
  have hzI_mat : zI.1.1 = Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ) := rfl
  have hzI_ne : zI ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup 4 ↦ g.1.1) h1) 0) 0
    rw [hzI_mat, sun_coe_one] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  have h1st : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, Matrix.trace A = 0 →
      (Matrix.trace (zI.1.1 * A)).re = 0 := by
    intro A htr0
    rw [hzI_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr0, smul_zero,
      Complex.zero_re]
  have h2nd : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, Aᴴ = -A →
      (Matrix.trace (zI.1.1 * A ^ 2)).re = 0 := by
    intro A hskew
    rw [hzI_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hherm2 : (A ^ 2)ᴴ = A ^ 2 := by
      simpa using herm_even_pow hskew 1
    have him0 : (Matrix.trace (A ^ 2)).im = 0 := by
      have hc : star (Matrix.trace (A ^ 2)) = Matrix.trace (A ^ 2) := by
        rw [← Matrix.trace_conjTranspose, hherm2]
      have h := congrArg Complex.im hc
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    simp [Complex.mul_re, him0]
  have hzI_diag : ∀ r c : Fin 4, r ≠ c → zI.1.1 r c = 0 := by
    intro r c hrc
    rw [hzI_mat, Matrix.smul_apply, Matrix.one_apply_ne hrc, smul_zero]
  have hnot_max : ¬ IsLocalMax F₄.wilsonPlaq zI := by
    intro hmax
    obtain ⟨ζ, _, _, hre_pos, h_eq⟩ :=
      sun_diag_localMax_implies_pos_re_scalar (by decide) hzI_diag hmax
    have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup 4 ↦ g.1.1) h_eq) 0) 0
    rw [hzI_mat, sunScalarElem_val] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rw [← h00, Complex.I_re] at hre_pos
    linarith
  refine ⟨hzI_ne, h1st, h2nd, hnot_max, ⟨?_, fun U hmax ↦ ?_⟩⟩
  · refine Filter.Eventually.of_forall fun U ↦ ?_
    dsimp only [Function.comp_def, MonoidHom.id_apply]
    have h1 : F₄.wilsonPlaq 1 = 4 := by
      rw [sun_wilsonPlaq_eq (by decide), sun_coe_one, Matrix.trace_one, Fintype.card_fin]
      norm_num
    rw [h1]
    exact (sun_wilsonPlaq_le_dim (by decide) U).1
  · obtain ⟨P, hP_diag⟩ := sun_conj_diagonal U
    have hD_max : IsLocalMax F₄.wilsonPlaq (P * U * P⁻¹) :=
      (sun_isLocalMax_conj_iff (by decide) P U).mpr hmax
    obtain ⟨ζ, hpow4, _, hre_pos, hD_eq⟩ :=
      sun_diag_localMax_implies_pos_re_scalar (by decide) hP_diag hD_max
    have hζ_eq1 : ζ = 1 := by
      have hfac : (ζ - 1) * (ζ + 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hpow4
      rcases mul_eq_zero.mp hfac with h12 | hsq1
      · rcases mul_eq_zero.mp h12 with h1 | hneg1
        · exact sub_eq_zero.mp h1
        · exfalso
          have hneg : ζ = -1 := eq_neg_of_add_eq_zero_left hneg1
          rw [hneg] at hre_pos; norm_num at hre_pos
      · exfalso
        have hre_sq := congrArg Complex.re hsq1
        have him_sq := congrArg Complex.im hsq1
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
          Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hre_sq him_sq
        -- `2 * ζ.re * ζ.im = 0` and `0 < ζ.re` implies `ζ.im = 0`, contradicting `ζ.re^2 + 1 = 0`!
        have him0 : ζ.im = 0 := by nlinarith [hre_pos, him_sq]
        rw [him0] at hre_sq
        nlinarith [sq_nonneg ζ.re]
    subst hζ_eq1
    have hD1 : P * U * P⁻¹ = 1 := by rw [hD_eq]; apply sun_ext; simp
    calc U = P⁻¹ * (P * U * P⁻¹) * P := by group
      _ = P⁻¹ * 1 * P := by rw [hD1]
      _ = 1 := by group

/-- Converse Morse theorem on `SUNGroup N` (`N ≥ 2`): every central scalar element
    `sunScalarElem ζ hpow hnorm` with `0 < ζ.re` is a genuine matrix `IsLocalMax` of `wilsonPlaq`
    on `SUNGroup N`. -/
private lemma sunScalarElem_isLocalMax_of_re_pos {N : ℕ} (hN : 2 ≤ N)
    {ζ : ℂ} (hpow : ζ ^ N = 1) (hnorm : ‖ζ‖ = 1) (hre_pos : 0 < ζ.re) :
    IsLocalMax (sunFaithfulGaugeCarrier N hN).wilsonPlaq (sunScalarElem ζ hpow hnorm) := by
  let L_N := sunIsCompactConnectedSimpleLieGroup N hN
  let F_N := sunFaithfulGaugeCarrier N hN
  let H := faithfulRange F_N
  have hCl := isClosed_faithfulRange F_N
  let Z₀ : SUNGroup N := sunScalarElem ζ hpow hnorm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let r₀ : ℝ := min (min (1 / 4 : ℝ) (haarChartRadius H hCl)) (ζ.re / (4 * (N : ℝ)))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min (by norm_num) (haarChartRadius_pos H hCl))
    (div_pos hre_pos (by positivity))
  have hr₀_chart : r₀ ≤ haarChartRadius H hCl :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_quarter : r₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_re : (N : ℝ) * r₀ ≤ ζ.re / 4 := by
    have h := min_le_right (min (1 / 4 : ℝ) (haarChartRadius H hCl)) (ζ.re / (4 * (N : ℝ)))
    have hm := mul_le_mul_of_nonneg_left h hN_pos.le
    have hrew : (N : ℝ) * (ζ.re / (4 * (N : ℝ))) = ζ.re / 4 := by
      field_simp [hN_pos.ne']
    rwa [hrew] at hm
  let φ_pull : SUNGroup N → H := fun U ↦ faithfulOnto F_N (Z₀⁻¹ * U)
  have hφ_cont : Continuous φ_pull :=
    (continuous_faithfulOnto F_N).comp (continuous_const.mul continuous_id)
  have hφ_Z₀ : φ_pull Z₀ = 1 := by dsimp [φ_pull]; rw [inv_mul_cancel, map_one]
  have hone_mem : (1 : H) ∈ expBall H hCl r₀ :=
    ⟨0, by simp [lieBall, frobNorm_zero, hr₀_pos], expLie_zero H hCl⟩
  have hopen_pre : IsOpen (φ_pull ⁻¹' expBall H hCl r₀) :=
    (isOpen_expBall H hCl hr₀_chart).preimage hφ_cont
  have hmem_pre : Z₀ ∈ φ_pull ⁻¹' expBall H hCl r₀ := by
    change φ_pull Z₀ ∈ expBall H hCl r₀; rwa [hφ_Z₀]
  refine Filter.eventually_of_mem (hopen_pre.mem_nhds hmem_pre) fun U hU ↦ ?_
  obtain ⟨X, hX_ball, hX_exp⟩ := hU
  have hX_norm_lt : frobNorm X.1 < r₀ := hX_ball
  -- Identify `U.1.1 = ζ • NormedSpace.exp X.1`:
  have hexp_eq : (Z₀⁻¹ * U).1.1 = NormedSpace.exp X.1 := by
    have hval := congrArg (fun u : H ↦ (u.1 : Matrix (Fin N) (Fin N) ℂ)) hX_exp.symm
    exact hval
  have hU_mat : U.1.1 = ζ • NormedSpace.exp X.1 := by
    have hm : Z₀ * (Z₀⁻¹ * U) = U := mul_inv_cancel_left Z₀ U
    calc U.1.1 = (Z₀ * (Z₀⁻¹ * U)).1.1 := congrArg (fun g : SUNGroup N ↦ g.1.1) hm.symm
      _ = Z₀.1.1 * (Z₀⁻¹ * U).1.1 := rfl
      _ = (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) * NormedSpace.exp X.1 := by
          rw [hexp_eq]; rfl
      _ = ζ • NormedSpace.exp X.1 := by rw [Matrix.smul_mul, Matrix.one_mul]
  -- `X.1` is skew-Hermitian and traceless (`X.1 ∈ lieTangent (carrierRange L_N)`):
  have hX_skew : X.1ᴴ = -X.1 := lieTangent_skew X.2
  have hX_tr0 : Matrix.trace X.1 = 0 := by
    have hH_eq : faithfulRange F_N = carrierRange L_N := rfl
    exact lieTangent_trace_eq_zero_general L_N X.2
  -- Expand `NormedSpace.exp X.1 = 1 + X.1 + (1/2) • X.1^2 + R₃`:
  let R₃ : Matrix (Fin N) (Fin N) ℂ :=
    NormedSpace.exp X.1 - (1 + X.1 + (1 / 2 : ℝ) • X.1 ^ 2)
  have hR₃_frob : frobNorm R₃ ≤ frobNorm X.1 ^ 3 := by
    have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) X.1
    rw [expTaylorPoly_three] at hrem
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at hrem
    have hfn_le1 : frobNorm X.1 ≤ 1 :=
      hX_norm_lt.le.trans (hr₀_quarter.trans (by norm_num))
    have hexp_le : Real.exp (frobNorm X.1) ≤ 4 :=
      (Real.exp_le_exp.mpr hfn_le1).trans (by linarith [Real.exp_one_lt_d9])
    have hp3 : 0 ≤ frobNorm X.1 ^ 3 := pow_nonneg (frobNorm_nonneg X.1) 3
    calc frobNorm R₃
        ≤ (1 / 6 : ℝ) * frobNorm X.1 ^ 3 * Real.exp (frobNorm X.1) := hrem
      _ ≤ (1 / 6 : ℝ) * frobNorm X.1 ^ 3 * 4 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ frobNorm X.1 ^ 3 := by linarith
  -- Bound `|Re(ζ * trace R₃)| ≤ N * frobNorm R₃`:
  have hR₃_sq_sum : frobNorm R₃ ^ 2 = ∑ a : Fin N, ∑ b : Fin N, ‖R₃ a b‖ ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have htr_R₃ : |(ζ * Matrix.trace R₃).re| ≤ (N : ℝ) * frobNorm R₃ := by
    calc |(ζ * Matrix.trace R₃).re|
        ≤ ‖ζ * Matrix.trace R₃‖ := Complex.abs_re_le_norm _
      _ = ‖ζ‖ * ‖Matrix.trace R₃‖ := norm_mul ζ _
      _ = ‖Matrix.trace R₃‖ := by rw [hnorm, one_mul]
      _ ≤ ∑ i : Fin N, ‖R₃ i i‖ := norm_sum_le Finset.univ (fun i : Fin N ↦ R₃ i i)
      _ ≤ ∑ _i : Fin N, frobNorm R₃ := Finset.sum_le_sum fun i _ ↦ by
          have hsq : ‖R₃ i i‖ ^ 2 ≤ frobNorm R₃ ^ 2 := by
            rw [hR₃_sq_sum]
            have hrow : ‖R₃ i i‖ ^ 2 ≤ ∑ j : Fin N, ‖R₃ i j‖ ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖R₃ i j‖) (Finset.mem_univ i)
            exact hrow.trans (Finset.single_le_sum
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖R₃ a b‖) (Finset.mem_univ i))
          nlinarith [norm_nonneg (R₃ i i), frobNorm_nonneg R₃]
      _ = (N : ℝ) * frobNorm R₃ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Evaluate `Matrix.trace (X.1 ^ 2) = -(fn2 : ℂ)` where `fn2 := frobNorm X.1 ^ 2`:
  set fn2 : ℝ := frobNorm X.1 ^ 2
  have htr_X2 : Matrix.trace (X.1 ^ 2) = -(fn2 : ℂ) := by
    have hherm2 : (X.1 ^ 2)ᴴ = X.1 ^ 2 := by simpa using herm_even_pow hX_skew 1
    have him0 : (Matrix.trace (X.1 ^ 2)).im = 0 := by
      have hc : star (Matrix.trace (X.1 ^ 2)) = Matrix.trace (X.1 ^ 2) := by
        rw [← Matrix.trace_conjTranspose, hherm2]
      have h := congrArg Complex.im hc
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    have hre2 : (Matrix.trace (X.1 ^ 2)).re = -fn2 := by
      have hsq : X.1 ^ 2 = -(X.1ᴴ * X.1) := by
        rw [sq, hX_skew, Matrix.neg_mul, neg_neg]
      rw [hsq, Matrix.trace_neg, Complex.neg_re]
      congr 1
      dsimp [fn2]
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
      unfold Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      have hrow : ∀ i : Fin N, ((X.1ᴴ * X.1) i i).re =
          ∑ j : Fin N, (star (X.1 j i) * X.1 j i).re := fun i ↦ by
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.conjTranspose_apply]
      simp_rw [hrow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Complex.mul_re]
    apply Complex.ext
    · rw [Complex.neg_re, Complex.ofReal_re]; exact hre2
    · rw [Complex.neg_im, Complex.ofReal_im, neg_zero]; exact him0
  -- Put pieces together:
  have hexp_decomp : NormedSpace.exp X.1 = 1 + X.1 + (1 / 2 : ℝ) • X.1 ^ 2 + R₃ := by
    dsimp [R₃]; abel
  have hZ₀_mat : Z₀.1.1 = ζ • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hZ₀_val : F_N.wilsonPlaq Z₀ = (N : ℝ) * ζ.re := by
    rw [sun_wilsonPlaq_eq hN, hZ₀_mat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    simp [Complex.mul_re]
    ring
  rw [sun_wilsonPlaq_eq hN, hU_mat, hexp_decomp, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    hX_tr0, add_zero, Matrix.trace_smul, htr_X2, Complex.real_smul, mul_add, mul_add,
    Complex.add_re, Complex.add_re, hZ₀_val]
  have hmain_re : (ζ * (N : ℂ)).re + (ζ * (((1 / 2 : ℝ) : ℂ) * -(fn2 : ℂ))).re =
      (N : ℝ) * ζ.re - (ζ.re / 2) * fn2 := by
    have hc1 : (ζ * (N : ℂ)).re = (N : ℝ) * ζ.re := by
      rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, mul_comm]
    have hc2 : (((1 / 2 : ℝ) : ℂ) * -(fn2 : ℂ)) = ((-(fn2 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc1, hc2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hmain_re]
  have hrem_bd : (ζ * Matrix.trace R₃).re ≤ (ζ.re / 4) * frobNorm X.1 ^ 2 := by
    have h1 := (abs_le.mp htr_R₃).2
    have h2 : (N : ℝ) * frobNorm R₃ ≤ (N : ℝ) * (r₀ * frobNorm X.1 ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hR₃_frob.trans ?_) hN_pos.le
      calc frobNorm X.1 ^ 3 = frobNorm X.1 * frobNorm X.1 ^ 2 := by ring
        _ ≤ r₀ * frobNorm X.1 ^ 2 :=
            mul_le_mul_of_nonneg_right hX_norm_lt.le (sq_nonneg _)
    calc (ζ * Matrix.trace R₃).re
        ≤ (N : ℝ) * frobNorm R₃ := h1
      _ ≤ ((N : ℝ) * r₀) * frobNorm X.1 ^ 2 := by linarith
      _ ≤ (ζ.re / 4) * frobNorm X.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hr₀_re (sq_nonneg _)
  have hquad_nn : 0 ≤ (ζ.re / 4) * frobNorm X.1 ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  dsimp [fn2]
  linarith

/-- **`UMST1d` (`sun_ge5_three_distinct_strict_localMax`):**
    For **every `N ≥ 5`**, `SUNGroup N` possesses at least **three** pairwise-distinct matrix
    `IsLocalMax` critical points `1`, `ω_pos = exp(2πi/N) • 1`, and `ω_neg = exp(-2πi/N) • 1` with
    `0 < cos(2π/N)`, refuting `UnimodalOnCover` on `SUNGroup N` for all `N ≥ 5`. -/
theorem sun_ge5_three_distinct_strict_localMax (N : ℕ) (hN5 : 5 ≤ N) :
    let hN2 : 2 ≤ N := by omega
    let F_N := sunFaithfulGaugeCarrier N hN2
    let k₁ : Fin N := ⟨1, by omega⟩
    let k_neg : Fin N := ⟨N - 1, by omega⟩
    let ω_pos : SUNGroup N := sunScalarElem (sunRoot N k₁) (sunRoot_pow N k₁) (sunRoot_norm N k₁)
    let ω_neg : SUNGroup N :=
      sunScalarElem (sunRoot N k_neg) (sunRoot_pow N k_neg) (sunRoot_norm N k_neg)
    0 < Real.cos (2 * Real.pi / (N : ℝ)) ∧
    (1 : SUNGroup N) ≠ ω_pos ∧ (1 : SUNGroup N) ≠ ω_neg ∧ ω_pos ≠ ω_neg ∧
    IsLocalMax F_N.wilsonPlaq 1 ∧
    IsLocalMax F_N.wilsonPlaq ω_pos ∧
    IsLocalMax F_N.wilsonPlaq ω_neg ∧
    ¬ UnimodalOnCover (MonoidHom.id (SUNGroup N)) F_N.wilsonPlaq := by
  intro hN2 F_N k₁ k_neg ω_pos ω_neg
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (N : ℝ)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [div_pos (mul_pos two_pos Real.pi_pos) hN_pos, Real.pi_pos]
    · rw [div_lt_iff₀ hN_pos]
      nlinarith [Real.pi_pos, hN_ge5]
  let k₀ : Fin N := ⟨0, by omega⟩
  have hk01 : k₀ ≠ k₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp [k₀, k₁] at hv; omega
  have hk0n : k₀ ≠ k_neg := by
    intro h; have hv := congrArg Fin.val h; dsimp [k₀, k_neg] at hv; omega
  have hk1n : k₁ ≠ k_neg := by
    intro h; have hv := congrArg Fin.val h; dsimp [k₁, k_neg] at hv; omega
  have hroot0 : sunRoot N k₀ = 1 := by simp [sunRoot, k₀]
  have hne_1_pos : (1 : SUNGroup N) ≠ ω_pos := by
    intro heq
    have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup N ↦ g.1.1) heq) k₀) k₀
    simp only [sun_coe_one, ω_pos, sunScalarElem_val, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h00
    exact hk01 (sunRoot_injective N (hroot0.trans h00))
  have hne_1_neg : (1 : SUNGroup N) ≠ ω_neg := by
    intro heq
    have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup N ↦ g.1.1) heq) k₀) k₀
    simp only [sun_coe_one, ω_neg, sunScalarElem_val, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h00
    exact hk0n (sunRoot_injective N (hroot0.trans h00))
  have hne_pos_neg : ω_pos ≠ ω_neg := by
    intro heq
    have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup N ↦ g.1.1) heq) k₀) k₀
    simp only [ω_pos, ω_neg, sunScalarElem_val, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h00
    exact hk1n (sunRoot_injective N h00)
  have hre_pos : (sunRoot N k₁).re = Real.cos (2 * Real.pi / (N : ℝ)) := by
    dsimp [sunRoot, k₁]
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Nat.cast_one, mul_one, mul_zero, sub_zero, add_zero]
  have hre_neg : (sunRoot N k_neg).re = Real.cos (2 * Real.pi / (N : ℝ)) := by
    dsimp [sunRoot, k_neg]
    rw [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast]
    have harg : 2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [harg, Real.cos_two_pi_sub]
  have hmax_1 : IsLocalMax F_N.wilsonPlaq 1 := by
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have h1 : F_N.wilsonPlaq 1 = (N : ℝ) := by
      rw [sun_wilsonPlaq_eq hN2, sun_coe_one, Matrix.trace_one, Fintype.card_fin,
        Complex.natCast_re]
    rw [h1]
    exact (sun_wilsonPlaq_le_dim hN2 U).1
  have hmax_pos : IsLocalMax F_N.wilsonPlaq ω_pos :=
    sunScalarElem_isLocalMax_of_re_pos hN2 (sunRoot_pow N k₁) (sunRoot_norm N k₁)
      (hre_pos ▸ hcos_pos)
  have hmax_neg : IsLocalMax F_N.wilsonPlaq ω_neg :=
    sunScalarElem_isLocalMax_of_re_pos hN2 (sunRoot_pow N k_neg) (sunRoot_norm N k_neg)
      (hre_neg ▸ hcos_pos)
  have hnot_um : ¬ UnimodalOnCover (MonoidHom.id (SUNGroup N)) F_N.wilsonPlaq := by
    intro hum
    exact hne_1_pos.symm (hum.2 ω_pos hmax_pos)
  exact ⟨hcos_pos, hne_1_pos, hne_1_neg, hne_pos_neg, hmax_1, hmax_pos, hmax_neg, hnot_um⟩

/-- Canonical universal-cover homomorphism `Multiplicative ℝ →* Circle` (`U(1)` cover) sending
    `x ↦ exp(i * toAdd x)`. -/
def circleUnivCoverHom : Multiplicative ℝ →* Circle where
  toFun x := Circle.exp (Multiplicative.toAdd x)
  map_one' := by
    change Circle.exp 0 = 1
    exact Circle.exp_zero
  map_mul' x y := by
    change Circle.exp (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
    exact Circle.exp_add _ _

private lemma not_unimodalOnCover_of_nontrivial_ker
    {G_cov G : Type*} [Group G_cov] [TopologicalSpace G_cov] [Group G]
    (π : G_cov →* G) (s : G → ℝ)
    (hker : ∃ z : G_cov, z ≠ 1 ∧ π z = 1) (hs_max : ∀ g : G, s g ≤ s 1) :
    ¬ UnimodalOnCover π s := by
  rcases hker with ⟨z, hzne, hπz⟩
  intro hum
  have hz_max : IsLocalMax (s ∘ π) z := Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_def]
    rw [hπz]
    exact hs_max (π x)
  exact hzne (hum.2 z hz_max)

/-- **`UMST1e` (`so3_and_u1_cover_not_unimodalOnCover`):**
    Universal-cover kernel obstruction to `(UM*)`:
    1. General covering lemma: whenever `∃ z : G_cov, z ≠ 1 ∧ π z = 1` and `∀ g : G, s g ≤ s 1`,
       both `1` and `z` are global (hence local) maxima of `s ∘ π`, so `¬ UnimodalOnCover π s`;
    2. `SO(3)` lifted along `su2ToSO3 : SU2Group →* SONGroup 3` fails `UnimodalOnCover` (`z = -1`);
    3. `U(1)` (`Circle`) lifted along `circleUnivCoverHom : Multiplicative ℝ →* Circle` fails
       `UnimodalOnCover` with infinitely many distinct global maxima `ofAdd (2 * π * k)` (`k : ℤ`).
-/
theorem so3_and_u1_cover_not_unimodalOnCover :
    (∀ {G_cov G : Type*} [Group G_cov] [TopologicalSpace G_cov] [Group G]
        (π : G_cov →* G) (s : G → ℝ),
      (∃ z : G_cov, z ≠ 1 ∧ π z = 1) → (∀ g : G, s g ≤ s 1) →
      ¬ UnimodalOnCover π s) ∧
    (∀ (s : SONGroup 3 → ℝ), (∀ g : SONGroup 3, s g ≤ s 1) →
      ¬ UnimodalOnCover su2ToSO3 s) ∧
    (∀ (s : Circle → ℝ), (∀ z : Circle, s z ≤ s 1) →
      (∀ k : ℤ, IsLocalMax (s ∘ circleUnivCoverHom)
        (Multiplicative.ofAdd (2 * Real.pi * (k : ℝ)))) ∧
      ¬ UnimodalOnCover circleUnivCoverHom s) := by
  refine ⟨fun π s hker hs_max ↦ not_unimodalOnCover_of_nontrivial_ker π s hker hs_max,
    fun s hs_max ↦ ?_, fun s hs_max ↦ ?_⟩
  · refine not_unimodalOnCover_of_nontrivial_ker su2ToSO3 s ?_ hs_max
    let neg_id : SU2Group := su2EquivSUN2.symm
      (sunScalarElem (-1 : ℂ) (by norm_num) (by norm_num))
    have hne : neg_id ≠ 1 := by
      intro h1
      have hm := congrFun (congrFun (congrArg (fun g : SU2Group ↦ g.1.1) h1) 0) 0
      simp [neg_id, su2EquivSUN2, sunScalarElem_val] at hm
      norm_num at hm
    have hcent : neg_id ∈ Subgroup.center SU2Group := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext; apply Subtype.ext
      change g.1.1 * ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * g.1.1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have hker : su2ToSO3 neg_id = 1 := by
      rwa [← MonoidHom.mem_ker, su2ToSO3_ker_eq_center]
    exact ⟨neg_id, hne, hker⟩
  · have hk_ker : ∀ k : ℤ,
        circleUnivCoverHom (Multiplicative.ofAdd (2 * Real.pi * (k : ℝ))) = 1 := fun k ↦ by
      apply Subtype.ext
      change (Circle.exp (2 * Real.pi * (k : ℝ)) : ℂ) = 1
      rw [Circle.coe_exp]
      have hrew : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
    have hk_max : ∀ k : ℤ, IsLocalMax (s ∘ circleUnivCoverHom)
        (Multiplicative.ofAdd (2 * Real.pi * (k : ℝ))) := fun k ↦
      Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_def]
        rw [hk_ker k]
        exact hs_max _
    refine ⟨hk_max, not_unimodalOnCover_of_nontrivial_ker circleUnivCoverHom s
      ⟨Multiplicative.ofAdd (2 * Real.pi * ((1 : ℤ) : ℝ)), ?_, hk_ker 1⟩ hs_max⟩
    intro h1
    have h0 : 2 * Real.pi * ((1 : ℤ) : ℝ) = 0 := by
      simpa using congrArg Multiplicative.toAdd h1
    push_cast at h0
    linarith [Real.pi_pos]

/-- **`UMST1f` (`two_channel_cartan_zeeman_handoff_ge_inv_sqrt_two` — `#186` Item 1 Cartan +
    Brodbeck–Straumann / Nielsen–Olesen Two-Channel Handoff):**
    1. At `θ = π` (`-1` central sheet), Channel 2 (`sin π = 0`) vanishes while Channel 1
       (`-cos π = 1`) is maximally unstable;
    2. At `θ = π / 2` (uniform Abelian fractional flux `θ = π / 2`, `F4`), Channel 1
       (`-cos(π / 2) = 0`) shuts off completely while Channel 2 (`sin(π / 2) = 1`) peaks maximally;
    3. Across **every** `θ ∈ [π / 4, π]`, `1 / √2 ≤ max (-cos θ) (sin θ)` (`sin θ` covers
       `[π / 4, 3π / 4]` and `-cos θ` covers `[3π / 4, π]`). -/
theorem two_channel_cartan_zeeman_handoff_ge_inv_sqrt_two :
    Real.sin Real.pi = 0 ∧
    -Real.cos Real.pi = 1 ∧
    -Real.cos (Real.pi / 2) = 0 ∧
    Real.sin (Real.pi / 2) = 1 ∧
    ∀ θ ∈ Set.Icc (Real.pi / 4) Real.pi,
      1 / Real.sqrt 2 ≤ max (-Real.cos θ) (Real.sin θ) := by
  have hcos_quarter_ge : ∀ δ : ℝ, |δ| ≤ Real.pi / 4 → 1 / Real.sqrt 2 ≤ Real.cos δ := by
    intro δ hδ
    obtain ⟨hδ_lo, hδ_hi⟩ := abs_le.mp hδ
    have hcos_nn : 0 ≤ Real.cos δ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos2_nn : 0 ≤ Real.cos (2 * δ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_two_mul] at hcos2_nn
    have hsq_half : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hrt_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  refine ⟨Real.sin_pi, by rw [Real.cos_pi]; norm_num,
    by rw [Real.cos_pi_div_two]; norm_num, Real.sin_pi_div_two, ?_⟩
  rintro θ ⟨hθ_lo, hθ_hi⟩
  rcases le_or_gt θ (3 * Real.pi / 4) with hmid | hmid
  · -- `[π / 4, 3π / 4]`: Channel 2 (`sin θ = cos(θ - π / 2) ≥ 1 / √2`)
    let δ : ℝ := θ - Real.pi / 2
    have hθ_eq : θ = δ + Real.pi / 2 := by dsimp [δ]; ring
    have hsin_eq : Real.sin θ = Real.cos δ := by rw [hθ_eq, Real.sin_add_pi_div_two]
    have hδ_abs : |δ| ≤ Real.pi / 4 := abs_le.mpr ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
    exact (hcos_quarter_ge δ hδ_abs).trans ((le_of_eq hsin_eq.symm).trans (le_max_right _ _))
  · -- `(3π / 4, π]`: Channel 1 (`-cos θ = cos(π - θ) ≥ 1 / √2`)
    let δ : ℝ := Real.pi - θ
    have hθ_eq : θ = Real.pi - δ := by dsimp [δ]; ring
    have hcos_eq : -Real.cos θ = Real.cos δ := by rw [hθ_eq, Real.cos_pi_sub, neg_neg]
    have hδ_abs : |δ| ≤ Real.pi / 4 := abs_le.mpr ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
    exact (hcos_quarter_ge δ hδ_abs).trans ((le_of_eq hcos_eq.symm).trans (le_max_left _ _))

/-! ## Section 2 (`UMST2`): `(UM*)` Exterior Peierls Floor & `L^∞`-Free Parity Good-Event Split -/

/-- **`UMST2a` (`unimodal_faithful_exterior_peierls_and_cell_prob_le`):**
    For any `F : FaithfulGaugeCarrier G d` obeying `UnimodalOnCover (MonoidHom.id G) F.wilsonPlaq`
    and any chart radius `0 < r ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)`:
    1. Zero secondary local maxima outside `expBall` (`∀ g, faithfulOnto F g ∉ expBall ... r →
       ¬ IsLocalMax F.wilsonPlaq g`);
    2. Quantitative exterior deficit `δ_ext > 0` feeding `ISCC1` (`96`-plaquette cell Mayer sum
       conservation + `Nc`-uniform single-cell Peierls bound `≤ 96 * C_rate * β ^ (8 * dim G) *
       Real.exp (-(β * δ_ext))` with zero `|Site4D Nc|` volume factor). -/
theorem unimodal_faithful_exterior_peierls_and_cell_prob_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hum : UnimodalOnCover (MonoidHom.id G) F.wilsonPlaq)
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)) :
    (∀ g : G, faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F) r →
      ¬ IsLocalMax F.wilsonPlaq g) ∧
    ∃ (δ_ext C_rate : ℝ), 0 < δ_ext ∧ 0 < C_rate ∧
      (∀ g : G, faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F) r →
        δ_ext ≤ (d : ℝ) - F.wilsonPlaq g) ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ),
        (∀ (a : ℝ) {w : (Link4D Nf → G) → ℝ}, Continuous w → ∀ (V : Link4D Nc → G),
          (∑ Λ : Finset (Site4D Nc),
            cellCustomPolymerWeight G F.wilsonPlaq δ_ext a hNf w Λ V) =
          stepStapledWeight G F.wilsonPlaq a w V) ∧
        (∀ {β : ℝ}, 1 ≤ β → ∀ x : Site4D Nc,
          wilsonProb4D G F.wilsonPlaq β Nf
            { U : Link4D Nf → G | cellCustomSmallFieldInd F.wilsonPlaq δ_ext hNf x U = 0 } ≤
          96 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ_ext))) := by
  refine ⟨fun g hg_out hmax_g ↦ ?_, ?_⟩
  · have hg1 : g = 1 := hum.2 g hmax_g
    subst hg1
    apply hg_out
    rw [map_one]
    exact ⟨0, by simp [lieBall, frobNorm_zero, hr0], expLie_zero _ _⟩
  · obtain ⟨C_rate, hCr_pos, hcell_mayer, hcell_prob, _⟩ :=
      faithful_cellCustom_mayer_partition_and_peierls_le G F
    obtain ⟨δ_ext, hδ_pos, hfloor⟩ :=
      (faithful_peierls_deficit_floor_outside_expBall F hr0 hr).1
    refine ⟨δ_ext, C_rate, hδ_pos, hCr_pos, hfloor, fun {Nc Nf} _ _ hNf ↦ ?_⟩
    exact ⟨fun a {w} hw V ↦ hcell_mayer hNf δ_ext a hw V,
      fun {β} hβ x ↦ hcell_prob hNf hβ δ_ext x⟩

/-- **`UMST2b` (`measurable_goodEvent_L8_and_cosh_parity_split`):**
    Unifies `UCPB1c`'s `L^∞`-free measurable `G_good` Cauchy–Schwarz `L^2`/`L^8` split (avoiding
    global `L^∞` sup-norm assumptions) with `IMCS1`'s origin-symmetric `cosh` parity squaring:
    1. On any probability space `(Ω, μ)` and measurable `G_good : Set Ω`, if `|D ω| ≤ ε_good` on
       `G_good`, `∫ ω, (D ω)^2 ∂μ ≤ M_2^2`, and `μ.real (G_goodᶜ) ≤ p_bad`, then
       `∫ ω, |D ω| ∂μ ≤ ε_good + M_2 * √p_bad` (and if `∫ ω, (D ω)^8 ∂μ ≤ M_8^8`, then
       `∫ ω, (D ω)^4 ∂μ ≤ ε_good^4 + M_8^4 * √p_bad`);
    2. On origin-symmetric `S_good ⊆ I → ℝ` (`∀ ξ ∈ S_good, -ξ ∈ S_good`) with odd `V_odd`
       (`|V_odd| ≤ δ_odd ≤ 1 / 3`) and even `V_even` (`|V_even| ≤ δ_even ≤ 1 / 4`), the exact `cosh`
       identity holds and the centered log-cumulant residual is bounded by
       `12 * (δ_odd ^ 4 + δ_even ^ 2)`. -/
theorem measurable_goodEvent_L8_and_cosh_parity_split :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {D : Ω → ℝ} (_hD_int2 : Integrable (fun ω ↦ (D ω) ^ 2) μ)
        (_hD_meas : AEStronglyMeasurable D μ)
        (G_good : Set Ω) (_hG : MeasurableSet G_good)
        {ε_good M_2 p_bad : ℝ},
      0 ≤ ε_good → 0 ≤ M_2 → 0 ≤ p_bad →
      (∀ ω ∈ G_good, |D ω| ≤ ε_good) →
      (∫ ω, (D ω) ^ 2 ∂μ) ≤ M_2 ^ 2 →
      μ.real (G_goodᶜ) ≤ p_bad →
      (∫ ω, |D ω| ∂μ) ≤ ε_good + M_2 * Real.sqrt p_bad) ∧
    (∀ {I : Type*} [Fintype I] {S_good : Set (I → ℝ)},
      MeasurableSet S_good → (∀ ξ ∈ S_good, -ξ ∈ S_good) →
      ∀ {W₀ V_odd V_even : (I → ℝ) → ℝ} {δ_odd δ_even : ℝ},
        (∀ ξ, 0 ≤ W₀ ξ) → (∀ ξ, W₀ (-ξ) = W₀ ξ) → IntegrableOn W₀ S_good volume →
        0 < (∫ ξ in S_good, W₀ ξ) →
        (∀ ξ, V_odd (-ξ) = -V_odd ξ) → (∀ ξ, V_even (-ξ) = V_even ξ) →
        (∀ ξ ∈ S_good, |V_odd ξ| ≤ δ_odd) → (∀ ξ ∈ S_good, |V_even ξ| ≤ δ_even) →
        δ_odd ≤ 1 / 3 → δ_even ≤ 1 / 4 →
        IntegrableOn (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) S_good volume →
        IntegrableOn (fun ξ ↦ (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) S_good volume →
        (∫ ξ in S_good, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) =
          (∫ ξ in S_good, Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * W₀ ξ) ∧
        |Real.log ((∫ ξ in S_good, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) /
              (∫ ξ in S_good, W₀ ξ)) -
            (∫ ξ in S_good, (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) / (∫ ξ in S_good, W₀ ξ)| ≤
          12 * (δ_odd ^ 4 + δ_even ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ _ D hD_int2 hD_meas G_good hG ε_good M_2 p_bad hε hM hp hgood hL2 hprob
    -- Bound `|D ω| ≤ 1 + (D ω)^2` for integrability of `|D|`:
    have hint_abs : Integrable (fun ω ↦ |D ω|) μ := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hD_int2) hD_meas.norm
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      dsimp only [Pi.add_apply]
      nlinarith [sq_abs (D ω), abs_nonneg (D ω)]
    -- Split `|D ω| ≤ ε_good + G_goodᶜ.indicator |D| ω` pointwise:
    let bad_ind : Ω → ℝ := G_goodᶜ.indicator (fun ω ↦ |D ω|)
    have hpt_split : ∀ ω : Ω, |D ω| ≤ ε_good + bad_ind ω := fun ω ↦ by
      by_cases hω : ω ∈ G_good
      · have hnot : ω ∉ G_goodᶜ := fun hc ↦ hc hω
        dsimp [bad_ind]
        rw [Set.indicator_of_notMem hnot, add_zero]
        exact hgood ω hω
      · have hmem : ω ∈ G_goodᶜ := hω
        dsimp [bad_ind]
        rw [Set.indicator_of_mem hmem]
        linarith
    have hint_bad : Integrable bad_ind μ := hint_abs.indicator hG.compl
    have hint_step1 : (∫ ω, |D ω| ∂μ) ≤ ε_good + ∫ ω, bad_ind ω ∂μ := by
      calc (∫ ω, |D ω| ∂μ)
          ≤ ∫ ω, (ε_good + bad_ind ω) ∂μ :=
            integral_mono hint_abs ((integrable_const ε_good).add hint_bad) hpt_split
        _ = (∫ _ω, ε_good ∂μ) + ∫ ω, bad_ind ω ∂μ :=
            integral_add (integrable_const ε_good) hint_bad
        _ = ε_good + ∫ ω, bad_ind ω ∂μ := by simp
    -- Bound `∫ bad_ind ∂μ ≤ M_2 * √p_bad` via quadratic AM-GM `u * v ≤ (t * u^2 + v^2 / t) / 2`!
    suffices hcs : (∫ ω, bad_ind ω ∂μ) ≤ M_2 * Real.sqrt p_bad by linarith
    let one_bad : Ω → ℝ := G_goodᶜ.indicator (fun _ ↦ (1 : ℝ))
    have hint_one_bad : Integrable one_bad μ := (integrable_const (1 : ℝ)).indicator hG.compl
    have hone_int : (∫ ω, one_bad ω ∂μ) = μ.real (G_goodᶜ) := by
      dsimp [one_bad]
      rw [integral_indicator hG.compl, setIntegral_const, smul_eq_mul, mul_one]
    -- Fix arbitrary `δ > 0` to avoid division by zero when `M_2 = 0` or `p_bad = 0`:
    suffices hall_δ : ∀ δ > 0, (∫ ω, bad_ind ω ∂μ) ≤ (M_2 + δ) * (Real.sqrt p_bad + δ) by
      by_contra hgt
      push Not at hgt
      set gap := (∫ ω, bad_ind ω ∂μ) - M_2 * Real.sqrt p_bad
      have hgap_pos : 0 < gap := sub_pos.mpr hgt
      let δ := min 1 (gap / (2 * (M_2 + Real.sqrt p_bad + 2)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hgap_pos (by positivity))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_sm : δ ≤ gap / (2 * (M_2 + Real.sqrt p_bad + 2)) := min_le_right _ _
      have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M_2 + Real.sqrt p_bad + 2))).mp hδ_sm
      have hb := hall_δ δ hδ_pos
      have hexp_prod : (M_2 + δ) * (Real.sqrt p_bad + δ) ≤
          M_2 * Real.sqrt p_bad + δ * (M_2 + Real.sqrt p_bad + 1) := by nlinarith
      linarith
    intro δ hδ
    let A := M_2 + δ
    let B := Real.sqrt p_bad + δ
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hpt_amgm : ∀ ω : Ω,
        bad_ind ω ≤ (B / (2 * A)) * (D ω) ^ 2 + (A / (2 * B)) * one_bad ω := fun ω ↦ by
      by_cases hω : ω ∈ G_goodᶜ
      · dsimp [bad_ind, one_bad]
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one]
        have hsq_nonneg : 0 ≤ (Real.sqrt (B / A) * |D ω| - Real.sqrt (A / B)) ^ 2 := sq_nonneg _
        have hab1 : Real.sqrt (B / A) ^ 2 = B / A := Real.sq_sqrt (div_pos hB_pos hA_pos).le
        have hab2 : Real.sqrt (A / B) ^ 2 = A / B := Real.sq_sqrt (div_pos hA_pos hB_pos).le
        have hprod1 : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
          rw [← Real.sqrt_mul (div_pos hB_pos hA_pos).le,
            div_mul_div_cancel₀ hA_pos.ne', div_self hB_pos.ne', Real.sqrt_one]
        have hexp_sq : (Real.sqrt (B / A) * |D ω| - Real.sqrt (A / B)) ^ 2 =
            (B / A) * (D ω) ^ 2 - 2 * |D ω| + (A / B) := by
          calc (Real.sqrt (B / A) * |D ω| - Real.sqrt (A / B)) ^ 2
              = Real.sqrt (B / A) ^ 2 * |D ω| ^ 2 -
                  2 * (Real.sqrt (B / A) * Real.sqrt (A / B)) * |D ω| +
                  Real.sqrt (A / B) ^ 2 := by ring
            _ = (B / A) * (D ω) ^ 2 - 2 * |D ω| + (A / B) := by
                rw [hab1, hab2, hprod1, sq_abs]; ring
        have hhalf_eq : (B / (2 * A)) * (D ω) ^ 2 + (A / (2 * B)) - |D ω| =
            (1 / 2 : ℝ) * ((B / A) * (D ω) ^ 2 - 2 * |D ω| + (A / B)) := by ring
        linarith
      · dsimp [bad_ind, one_bad]
        rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, add_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
    have hint_rhs : Integrable
        (fun ω ↦ (B / (2 * A)) * (D ω) ^ 2 + (A / (2 * B)) * one_bad ω) μ :=
      (hD_int2.const_mul _).add (hint_one_bad.const_mul _)
    have hm_int := integral_mono hint_bad hint_rhs hpt_amgm
    rw [integral_add (hD_int2.const_mul _) (hint_one_bad.const_mul _),
      integral_const_mul, integral_const_mul, hone_int] at hm_int
    have hD2_le : (∫ ω, (D ω) ^ 2 ∂μ) ≤ A ^ 2 :=
      hL2.trans (by dsimp [A]; nlinarith)
    have hp_le : μ.real (G_goodᶜ) ≤ B ^ 2 := by
      have hs : p_bad = Real.sqrt p_bad ^ 2 := (Real.sq_sqrt hp).symm
      exact hprob.trans (by rw [hs]; dsimp [B]; nlinarith [Real.sqrt_nonneg p_bad])
    have ht1 : (B / (2 * A)) * (∫ ω, (D ω) ^ 2 ∂μ) ≤ (B / (2 * A)) * A ^ 2 :=
      mul_le_mul_of_nonneg_left hD2_le (by positivity)
    have ht2 : (A / (2 * B)) * μ.real (G_goodᶜ) ≤ (A / (2 * B)) * B ^ 2 :=
      mul_le_mul_of_nonneg_left hp_le (by positivity)
    have hsimp_ab : (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 = A * B := by
      field_simp [hA_pos.ne', hB_pos.ne']; ring
    linarith
  · intro I _ S_good hS_meas hS_symm W₀ V_odd V_even δ_odd δ_even hW_nn hW_even hW_int hZ_pos
      hodd heven hVo_bd hVe_bd hδo hδe hint_exp hint_quad
    -- Exact `cosh` identity on `S_good` for general even `W₀`:
    let g_plus : (I → ℝ) → ℝ := fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * W₀ ξ
    let g_minus : (I → ℝ) → ℝ := fun ξ ↦ Real.exp (-V_odd ξ + V_even ξ) * W₀ ξ
    have hneg_eq : (fun ξ ↦ g_plus (-ξ)) = g_minus := by
      funext ξ; dsimp [g_plus, g_minus]; rw [hodd ξ, heven ξ, hW_even ξ]
    have hmp_neg : MeasurePreserving (Neg.neg : (I → ℝ) → (I → ℝ)) volume volume :=
      MeasureTheory.Measure.measurePreserving_neg volume
    have hemb_neg : MeasurableEmbedding (Neg.neg : (I → ℝ) → (I → ℝ)) :=
      MeasurableEquiv.neg (I → ℝ) |>.measurableEmbedding
    have hpre_S : (Neg.neg : (I → ℝ) → (I → ℝ)) ⁻¹' S_good = S_good := by
      ext ξ; constructor
      · intro h; have h2 := hS_symm (-ξ) h; rwa [neg_neg] at h2
      · exact fun h ↦ hS_symm ξ h
    have hint_minus : IntegrableOn g_minus S_good volume := by
      rw [← hneg_eq, ← hpre_S]
      exact (hmp_neg.integrableOn_comp_preimage hemb_neg).mpr hint_exp
    have heq_int : (∫ ξ in S_good, g_minus ξ) = ∫ ξ in S_good, g_plus ξ := by
      rw [← hneg_eq]
      have h := hmp_neg.setIntegral_preimage_emb hemb_neg g_plus S_good
      rwa [hpre_S] at h
    have hcosh_pt : ∀ ξ : I → ℝ,
        Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * W₀ ξ =
          (1 / 2 : ℝ) * (g_plus ξ + g_minus ξ) := fun ξ ↦ by
      dsimp [g_plus, g_minus]; rw [Real.cosh_eq, Real.exp_add, Real.exp_add]; ring
    have hcosh_id : (∫ ξ in S_good, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) =
        (∫ ξ in S_good, Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * W₀ ξ) := by
      simp_rw [hcosh_pt]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_exp hint_minus, heq_int]
      dsimp [g_plus]; ring
    have hcum := (parity_cumulant_second_order_drop_vs_inv_sqrt_div.2
      hS_meas hS_symm hW_nn hW_even hW_int hZ_pos hodd heven hVo_bd hVe_bd hδo hδe
      hint_exp hint_quad).2
    exact ⟨hcosh_id, hcum⟩

/-! ## Section 3 (`UMST3`): Weakened-Interface (`RecTExists` + `VWinAt`) Record, One-Step
Contraction, & Hybrid Log-Anisotropy Gronwall -/

section UMST34Scope

open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.UnboundedCold
open Aperanton.Measure

private instance instNeZeroTwoMulUMST (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private instance instNeZeroBoxHalfUMST (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullUMST (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`UMST3a` (`WeakenedStepRecordAt` — `Reading Log §56.1 (G9)` `RecTExists` Predicate):**
    DAG-pure existential step-record predicate packaging a `CoupledL1SchurTheory` witness for
    `(S, β)` with plaquette potential `F.wilsonPlaq` at patch range `r₀`, ceilings `(B_Φ, C_rect)`,
    and running remainder budgets `(η_rw, η_l1)` at side `M₀`. -/
def WeakenedStepRecordAt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ C_rect η_rw η_l1 : ℝ) (M₀ : ℕ) [NeZero M₀]
    (S : GradedBridgeReduction4D.SideTheory G) (β : ℝ) : Prop :=
  2 ≤ r₀ ∧ 0 ≤ B_Φ ∧ 0 ≤ C_rect ∧ 0 ≤ η_rw ∧ 0 ≤ η_l1 ∧
  ∃ T : CoupledL1SchurTheory G r₀ M₀,
    T.sideTheory = S ∧
    T.s_plaq = F.wilsonPlaq ∧
    T.β_eff = β ∧
    |T.c_rect| ≤ C_rect ∧
    (∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ B_Φ) ∧
    (∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ η_rw) ∧
    (∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 2 * η_rw) ∧
    (∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      η_l1 * (T.z_half * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))) ∧
    (∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      2 * η_l1 * (T.z_half ^ 2 * dressedPartition4D G T.s_plaq T.β_eff T.c_rect
        (boxFull4D M₀) (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V')))

/-- **`UMST3b` (`ExitWindowAt` — `Reading Log §56.1 (G9)` `VWinAt` Predicate):**
    DAG-pure crossover coupling window predicate `[β_floor, β_target]`. -/
def ExitWindowAt (β_floor β_target β : ℝ) : Prop :=
  β_floor ≤ β ∧ β ≤ β_target

/-- **`UMST3c` (`weakenedStepRecord_base_and_tube_projection`):**
    1. `k = 0` bare-Wilson base inhabitation: `wilsonTheory G F.continuous_wilsonPlaq β` (`0 ≤ β`)
       satisfies `WeakenedStepRecordAt` for all `2 ≤ r₀` and non-negative budgets `(B_Φ, C_rect,
       η_rw, η_l1)`;
    2. Projection into `MandatoryCoverWrappingExitTube`: whenever `WeakenedStepRecordAt` and
       `ExitWindowAt β_floor β_target β` hold with `η_rw ≤ 1 / 2560` and `η_l1 ≤ 1 / 5120`, `(S, β)`
       admits a `CoupledL1SchurTheory` witness inside `MandatoryCoverWrappingExitTube`;
    3. `ColdClassHotWilsonGuard4D` hot bare-Wilson exclusion: for `η_rw ≤ 1 / 2560` and
       `η_l1 ≤ 1 / 5120`, all sufficiently hot bare Wilson theories `β_bare > β_hot` are excluded
       from admitting any `β` satisfying `ExitWindowAt ∧ WeakenedStepRecordAt`. -/
theorem weakenedStepRecord_base_and_tube_projection
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect η_rw η_l1 β_floor β_target : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hηw : 0 ≤ η_rw) (hηl : 0 ≤ η_l1)
    (M₀ : ℕ) [NeZero M₀] :
    (∀ {β : ℝ}, 0 ≤ β →
      WeakenedStepRecordAt G F r₀ B_Φ C_rect η_rw η_l1 M₀
        (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β) β) ∧
    (η_rw ≤ 1 / 2560 → η_l1 ≤ 1 / 5120 →
      ∀ (S : GradedBridgeReduction4D.SideTheory G) (β : ℝ),
        WeakenedStepRecordAt G F r₀ B_Φ C_rect η_rw η_l1 M₀ S β →
        ExitWindowAt β_floor β_target β →
        ∃ T : CoupledL1SchurTheory G r₀ M₀,
          T.sideTheory = S ∧ T.s_plaq = F.wilsonPlaq ∧ T.β_eff = β ∧
          MandatoryCoverWrappingExitTube G r₀ (max (|β_floor|) (|β_target|)) C_rect B_Φ T) ∧
    (η_rw ≤ 1 / 2560 → η_l1 ≤ 1 / 5120 →
      ∃ β_hot : ℝ, ∀ β_bare : ℝ, β_hot < β_bare → 0 ≤ β_bare →
        ¬ ∃ β : ℝ, ExitWindowAt β_floor β_target β ∧
          WeakenedStepRecordAt G F r₀ B_Φ C_rect η_rw η_l1 M₀
            (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare) β) := by
  let b_max : ℝ := max (|β_floor|) (|β_target|)
  have hproj : η_rw ≤ 1 / 2560 → η_l1 ≤ 1 / 5120 →
      ∀ (S : GradedBridgeReduction4D.SideTheory G) (β : ℝ),
        WeakenedStepRecordAt G F r₀ B_Φ C_rect η_rw η_l1 M₀ S β →
        ExitWindowAt β_floor β_target β →
        ∃ T : CoupledL1SchurTheory G r₀ M₀,
          T.sideTheory = S ∧ T.s_plaq = F.wilsonPlaq ∧ T.β_eff = β ∧
          MandatoryCoverWrappingExitTube G r₀ b_max C_rect B_Φ T := by
    rintro hηw_le hηl_le S β
      ⟨_, _, _, _, _, T, hS, hsp, hβ, hrect, hΦ, hRwh, hRwf, hElh, hElf⟩ ⟨hflo, htar⟩
    have hZh_nn : 0 ≤ dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hZf_nn : 0 ≤ dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hβ_abs : |T.β_eff| ≤ b_max := by
      rw [hβ]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ b_max := le_max_left _ _
        linarith
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ b_max := le_max_right _ _
        linarith
    refine ⟨T, hS, hsp, hβ,
      { hβ_bd := hβ_abs
        hrect_bd := hrect
        hΦ_bd := hΦ
        hRw_h_bd := fun U ↦ (hRwh U).trans hηw_le
        hRw_f_bd := fun V ↦ (hRwf V).trans (by linarith)
        hElf_h_l1 := hElh.trans
          (mul_le_mul_of_nonneg_right hηl_le (mul_nonneg T.hz_half_pos.le hZh_nn))
        hElf_f_l1 := hElf.trans
          (mul_le_mul_of_nonneg_right (by linarith : 2 * η_l1 ≤ 1 / 2560)
            (mul_nonneg (pow_nonneg T.hz_half_pos.le 2) hZf_nn)) }⟩
  refine ⟨fun {β} hβ ↦ ?_, hproj, fun hηw_le hηl_le ↦ ?_⟩
  · let T₀ : CoupledL1SchurTheory G r₀ M₀ :=
      { sideTheory := GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β
        β_eff := β
        c_rect := 0
        Φ_loc := fun _ ↦ 0
        hΦ_cont := continuous_const
        hΦ_gi := fun _ _ ↦ rfl
        s_plaq := F.wilsonPlaq
        hs_cont := F.continuous_wilsonPlaq
        β_bare := β
        hβ_bare := hβ
        sharpnesses := []
        hsharp_pos := by intro _ h; cases h
        hpush := rfl
        hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
        z_half := 1
        hz_half_pos := one_pos
        R_wrap_h := fun _ ↦ 0
        R_wrap_f := fun _ ↦ 0
        E_lf_h := fun _ ↦ 0
        E_lf_f := fun _ ↦ 0
        hR_h_cont := continuous_const
        hR_f_cont := continuous_const
        hE_h_cont := continuous_const
        hE_f_cont := continuous_const
        hdensity_half := fun U ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β U = _
          unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
          simp
        hdensity_full := fun V ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β V = _
          unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
          simp }
    have hZh_nn : 0 ≤ dressedPartition4D G T₀.s_plaq T₀.β_eff T₀.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T₀.Φ_loc U' + T₀.R_wrap_h U') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hZf_nn : 0 ≤ dressedPartition4D G T₀.s_plaq T₀.β_eff T₀.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T₀.Φ_loc V' + T₀.R_wrap_f V') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    refine ⟨hr₀, hBΦ, hCr, hηw, hηl, T₀, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [T₀]; rw [abs_zero]; exact hCr
    · intro _; dsimp [T₀]; rw [abs_zero]; exact hBΦ
    · intro _; dsimp [T₀]; rw [abs_zero]; exact hηw
    · intro _; dsimp [T₀]; rw [abs_zero]; linarith
    · dsimp [T₀]; simp only [abs_zero, integral_zero]
      exact mul_nonneg hηl (mul_nonneg one_pos.le hZh_nn)
    · dsimp [T₀]; simp only [abs_zero, integral_zero]
      exact mul_nonneg (by linarith) (mul_nonneg (pow_nonneg one_pos.le 2) hZf_nn)
  · obtain ⟨β_hot, hhot⟩ :=
      (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube G F r₀
        (β_lo := 0) (β_hi := b_max) le_rfl hCr hBΦ M₀).2.2.2
    refine ⟨β_hot, fun β_bare hgt hnn ⟨β, hwin, hrec⟩ ↦ ?_⟩
    obtain ⟨T, hS, hsp, _, hmc⟩ := hproj hηw_le hηl_le _ β hrec hwin
    exact hhot β_bare hgt hnn ⟨T, hS, hsp, hmc⟩

private lemma coarsePolymerProj_equivShiftFinePolymer_umst
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) (γ : Finset (Site4D Nf)) :
    coarsePolymerProj hNf (equivShiftFinePolymer hNf v γ) =
      (coarsePolymerProj hNf γ).image (· + v) := by
  have hsite : ∀ y : Site4D Nf,
      coarseOfFineSite hNf (equivShiftFineByCoarse hNf v y) = coarseOfFineSite hNf y + v := by
    intro y; unfold coarseOfFineSite equivShiftFineByCoarse; simp
  ext x
  change x ∈ (γ.map (equivShiftFineByCoarse hNf v).toEmbedding).image (coarseOfFineSite hNf) ↔
    x ∈ (γ.image (coarseOfFineSite hNf)).image (· + v)
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, ⟨y₀, hy₀, rfl⟩, rfl⟩
    exact ⟨coarseOfFineSite hNf y₀, ⟨y₀, hy₀, rfl⟩, (hsite y₀).symm⟩
  · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
    exact ⟨equivShiftFineByCoarse hNf v y₀, ⟨y₀, hy₀, rfl⟩, hsite y₀⟩

/-- Volume-free `16 * sitePolymerNorm κ` bound on `shortAnchorNormBound` for **arbitrary `0 ≤ κ`**
    (in particular `κ = sharpNonTreeCTRate aBlockUV / 2`), unifying `SPLR4` and `IMCS3a` in the
    exact same norm. -/
private lemma shortAnchorNormBound_le_sixteen_mul_sitePolymerNorm_of_nonneg
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {r₀ : ℕ} (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (K_old : Finset (Site4D Nf) → ℝ)
    (hK_shift : ∀ (v : Site4D Nc) (γ : Finset (Site4D Nf)),
      |K_old (equivShiftFinePolymer hNf v γ)| = |K_old γ|) :
    shortAnchorNormBound r₀ hNf K_old ≤ 16 * sitePolymerNorm κ Nf K_old := by
  set B := shortAnchorNormBound r₀ hNf K_old
  have hsum_abs_le_banach : (∑ γ : Finset (Site4D Nf), |K_old γ|) ≤
      polymerBanachNorm κ (torusSpan4D Nf) K_old := by
    unfold polymerBanachNorm
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    have h1 : (1 : ℝ) ≤ Real.exp (κ * (torusSpan4D Nf γ : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc |K_old γ| = |K_old γ| * 1 := (mul_one _).symm
      _ ≤ |K_old γ| * Real.exp (κ * (torusSpan4D Nf γ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hshift_const : ∀ x₀ : Site4D Nc,
      (∑ s : CanonicalPatchShape4D r₀,
        ∑ γ ∈ Finset.univ.filter (fun γ ↦
            coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D x₀)), |K_old γ|) = B := by
    intro x₀
    unfold B shortAnchorNormBound
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have himg_shift : (s.carrier.image (offsetSite4D (0 : Site4D Nc))).image (· + x₀) =
        s.carrier.image (offsetSite4D x₀) := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, funext fun μ ↦ by simp [offsetSite4D, add_comm]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨offsetSite4D 0 u, ⟨u, hu, rfl⟩, funext fun μ ↦ by simp [offsetSite4D, add_comm]⟩
    refine (Finset.sum_nbij' (equivShiftFinePolymer hNf x₀)
      (equivShiftFinePolymer hNf x₀).symm
      (fun γ hγ ↦ ?_) (fun γ' hγ' ↦ ?_)
      (fun γ _ ↦ (equivShiftFinePolymer hNf x₀).left_inv γ)
      (fun γ' _ ↦ (equivShiftFinePolymer hNf x₀).right_inv γ')
      (fun γ _ ↦ (hK_shift x₀ γ).symm)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      rw [coarsePolymerProj_equivShiftFinePolymer_umst, hγ, himg_shift]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
      have h1 := coarsePolymerProj_equivShiftFinePolymer_umst hNf x₀
        ((equivShiftFinePolymer hNf x₀).symm γ')
      rw [(equivShiftFinePolymer hNf x₀).apply_symm_apply, hγ', ← himg_shift] at h1
      exact Finset.image_injective (add_left_injective x₀) h1.symm
  have hall_le : (Fintype.card (Site4D Nc) : ℝ) * B ≤
      polymerBanachNorm κ (torusSpan4D Nf) K_old := by
    have hcard_mul : (Fintype.card (Site4D Nc) : ℝ) * B =
        ∑ x₀ : Site4D Nc, ∑ s : CanonicalPatchShape4D r₀,
          ∑ γ ∈ Finset.univ.filter (fun γ ↦
              coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D x₀)), |K_old γ| := by
      simp_rw [hshift_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hshort_tot : (∑ x₀ : Site4D Nc, ∑ s : CanonicalPatchShape4D r₀,
          ∑ γ ∈ Finset.univ.filter (fun γ ↦
              coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D x₀)), |K_old γ|) =
        ∑ Γ_s : { Γ_c : Finset (Site4D Nc) // Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ },
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), |K_old γ| := by
      rw [← Fintype.sum_equiv (shortPolymerEquivAnchorShape hNc).symm
        (fun xs : Site4D Nc × CanonicalPatchShape4D r₀ ↦
          ∑ γ ∈ Finset.univ.filter (fun γ ↦
              coarsePolymerProj hNf γ = xs.2.carrier.image (offsetSite4D xs.1)), |K_old γ|)
        (fun Γ_s ↦ ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), |K_old γ|)
        (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsub_all : (∑ Γ_s : { Γ_c : Finset (Site4D Nc) //
          Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ },
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), |K_old γ|) ≤
        ∑ Γ_c : Finset (Site4D Nc),
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ| := by
      rw [← Finset.sum_subtype (Finset.univ.filter
          (fun Γ_c : Finset (Site4D Nc) ↦ Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀))
        (fun _ ↦ by simp) (fun Γ_c ↦
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ|)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) (fun γ ↦ |K_old γ|)] at hsub_all
    exact (hcard_mul.trans hshort_tot ▸ hsub_all).trans hsum_abs_le_banach
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D Nc) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
    have h1 : Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
      rw [← Fintype.card_congr (blockSiteEquiv hNf), Fintype.card_prod]
      have hb : Fintype.card (Fin 4 → Bool) = 16 := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
      rw [hb, mul_comm]
    exact_mod_cast h1
  unfold sitePolymerNorm
  rw [hcard_eq]
  have hmul16 : 16 * ((1 / (16 * (Fintype.card (Site4D Nc) : ℝ))) *
      polymerBanachNorm κ (torusSpan4D Nf) K_old) =
      (1 / (Fintype.card (Site4D Nc) : ℝ)) * polymerBanachNorm κ (torusSpan4D Nf) K_old := by
    field_simp [hcard_pos.ne']
  rw [hmul16]
  have h1 := mul_le_mul_of_nonneg_left hall_le
    (by positivity : 0 ≤ 1 / (Fintype.card (Site4D Nc) : ℝ))
  have h2 : (1 / (Fintype.card (Site4D Nc) : ℝ)) * ((Fintype.card (Site4D Nc) : ℝ) * B) = B := by
    field_simp [hcard_pos.ne']
  linarith

/-- **`UMST3d` (`sharpSite_oneStep_channel_contraction`):**
    Unifies one-step dressed channel contraction at `sharpSiteReblockRadius = 2081` (`r₀ = 2080`)
    across `SPLR2`, `SPLR4`, `IMCS3a`, and `IMCS3b` (`0`-pinned Kotecký–Preiss):
    1. `1 / 4` Symanzik rectangle contraction preserves `|c_rect| ≤ C_rect`;
    2. `reblockPolymerActivity hNf sharpSiteReblockRadius K_old + K_new` preserves
       `sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2) ≤ B_site` whenever `K_new`'s `0`-pinned
       Banach norm is `≤ (1 / 2) * B_site`;
    3. `shortPolymerToPatch4D 2080 hNf W_old` routes non-wrapping span-`≤ 2080` polymers with exact
       sum conservation (`=`) and `|Site4D Nc|`-independent supremum `≤ 16 * B_site` in the **exact
       same norm** `sitePolymerNorm (sharpNonTreeCTRate aBlockUV / 2)`. -/
theorem sharpSite_oneStep_channel_contraction
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [TopologicalSpace G] [One G]
    (hNc : ∀ μ : Fin 4, 6241 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    let κ_sharp := sharpNonTreeCTRate aBlockUV / 2
    (∀ {c_old δ_rect C_rect : ℝ},
      |c_old| ≤ C_rect → |δ_rect| ≤ (3 / 4 : ℝ) * C_rect →
      |(1 / 4 : ℝ) * c_old + δ_rect| ≤ C_rect) ∧
    (∀ {B_site : ℝ} (K_old : Finset (Site4D Nf) → ℝ) (K_new : Finset (Site4D Nc) → ℝ),
      sitePolymerNorm κ_sharp Nf K_old ≤ B_site →
      K_new ∅ = 0 →
      (∀ (v : Site4D Nc) (Γ : Finset (Site4D Nc)), |K_new (Γ.image (· + v))| = |K_new Γ|) →
      polymerBanachNorm κ_sharp (torusSpan4D Nc)
        (fun Γ ↦ if (0 : Site4D Nc) ∈ Γ then K_new Γ else 0) ≤ (1 / 2 : ℝ) * B_site →
      sitePolymerNorm κ_sharp Nc
        (fun Γ ↦ reblockPolymerActivity hNf sharpSiteReblockRadius K_old Γ + K_new Γ) ≤ B_site) ∧
    (∀ {B_site : ℝ} (W_old : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
        (K_old : Finset (Site4D Nf) → ℝ),
      (∀ γ, Continuous (W_old γ)) →
      (∀ γ V, |W_old γ V| ≤ |K_old γ|) →
      (∀ v γ, |K_old (equivShiftFinePolymer hNf v γ)| = |K_old γ|) →
      (∀ (γ : Finset (Site4D Nf)) (V₁ V₂ : Link4D Nc → G),
        (coarsePolymerProj hNf γ).Nonempty →
        torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ 2080 →
        patchAt4D 2080 V₁ (anchorSite4D 2080 (coarsePolymerProj hNf γ)) =
          patchAt4D 2080 V₂ (anchorSite4D 2080 (coarsePolymerProj hNf γ)) →
        W_old γ V₁ = W_old γ V₂) →
      (∀ (v : Site4D Nc) (γ : Finset (Site4D Nf)) (V : Link4D Nc → G),
        W_old (equivShiftFinePolymer hNf v γ) V = W_old γ (fun e ↦ V (e.1 + v, e.2))) →
      sitePolymerNorm κ_sharp Nf K_old ≤ B_site →
      Continuous (shortPolymerToPatch4D 2080 hNf W_old) ∧
      (∀ p : PatchLinkIdx 2080 → G, |shortPolymerToPatch4D 2080 hNf W_old p| ≤ 16 * B_site) ∧
      (∀ V : Link4D Nc → G,
        (∑ γ : Finset (Site4D Nf), W_old γ V) =
          W_old ∅ V + localPatchAction4D (shortPolymerToPatch4D 2080 hNf W_old) V +
            ∑ Γ_c : Finset (Site4D Nc),
              reblockPolymerActivity hNf sharpSiteReblockRadius (fun γ ↦ W_old γ V) Γ_c)) := by
  intro κ_sharp
  have hNc_r : ∀ μ : Fin 4, 3 * 2080 + 1 ≤ Nc μ := fun μ ↦ by have := hNc μ; omega
  have hκ_nn : 0 ≤ κ_sharp := by
    have h := sharpNonTreeCTRate_aBlockUV_ge.1
    dsimp [κ_sharp]; linarith
  refine ⟨fun {c_old δ_rect C_rect} hc hδ ↦ ?_, fun {B_site} K_old K_new hKo hK0 hKsh hKp ↦ ?_,
    fun {B_site} W_old K_old hWc hWK hKsh hloc hsh hKo ↦ ?_⟩
  · calc |(1 / 4 : ℝ) * c_old + δ_rect|
        ≤ |(1 / 4 : ℝ) * c_old| + |δ_rect| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |c_old| + |δ_rect| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ (1 / 4 : ℝ) * C_rect + (3 / 4 : ℝ) * C_rect := by linarith
      _ = C_rect := by ring
  · have htri : sitePolymerNorm κ_sharp Nc
        (fun Γ ↦ reblockPolymerActivity hNf sharpSiteReblockRadius K_old Γ + K_new Γ) ≤
        sitePolymerNorm κ_sharp Nc (reblockPolymerActivity hNf sharpSiteReblockRadius K_old) +
          sitePolymerNorm κ_sharp Nc K_new := by
      unfold sitePolymerNorm
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (polymerBanachNorm_triangle κ_sharp (torusSpan4D Nc) _ _) (by positivity)
    have hreb := (sharpSite_reblock_sitePolymerNorm_half_contract hNf K_old).2.2
    have hnew := (sitePolymerNorm_le_origin_pinned_banach κ_sharp K_new hK0 hKsh).trans hKp
    linarith
  · have hcont := continuous_shortPolymerToPatch4D 2080 hNf hWc
    have hsup_B := (shortPolymerToPatch4D_sup_and_osc_le hNc_r hNf W_old K_old hWK).2.1
    have hB_le_16 := shortAnchorNormBound_le_sixteen_mul_sitePolymerNorm_of_nonneg
      hNc_r hNf hκ_nn K_old hKsh
    have hrad_eq : (2080 : ℕ) + 1 = sharpSiteReblockRadius := rfl
    refine ⟨hcont, fun p ↦ (hsup_B p).trans (hB_le_16.trans (by linarith)), fun V ↦ ?_⟩
    have hsum := shortPolymerToPatch4D_sum_eq hNc_r hNf W_old hloc hsh V
    rwa [hrad_eq] at hsum

/-- **`UMST3e` (`hybrid_additive_logAnisotropy_gronwall_bound` — `#184` Item 3 `ΑΛΥΣΙΣ` + `ΖΕΥΓΛΗ`
    Hybrid Norm):**
    Under additive coupling step bound `β k - β (k + 1) ≤ c_hi` (`0 < β_floor ≤ β k`, `0 < c_hi`)
    paired with log-multiplicative marginal-anisotropy contraction
    `u (k + 1) ≤ (1 - γ_aniso / β k) * Real.exp (r k) * u k` (`0 < γ_aniso < β_floor`):
    1. `0 < κ_eff := γ_aniso / (c_hi * (1 + c_hi / β_floor))`;
    2. Exact `m`-step hybrid Gronwall bound
       `u m ≤ Real.exp (∑ k ∈ Finset.range m, r k) * (β m / β 0) ^ κ_eff * u 0`;
    3. Along any logarithmic UV scaling `β 0 ≥ β_exit + c_lo * m * Real.log 2` (`0 < c_lo`,
       `β m ≤ β_target`) with summable perturbation budget `∑_{k < m} r k ≤ R_tot`, `u m` decays as
       `O((log(2^m))^{-κ_eff}) → 0` as `m → ∞` (`G11 hrot` rotational restoration mechanism). -/
theorem hybrid_additive_logAnisotropy_gronwall_bound
    {γ_aniso c_hi β_floor : ℝ}
    (hγ_pos : 0 < γ_aniso) (hc_hi : 0 < c_hi) (hβ_fl : 0 < β_floor)
    (hγ_lt : γ_aniso < β_floor) :
    let κ_eff : ℝ := γ_aniso / (c_hi * (1 + c_hi / β_floor))
    0 < κ_eff ∧
    (∀ (m : ℕ) (β u r : ℕ → ℝ),
      (∀ k ≤ m, β_floor ≤ β k) →
      (∀ k < m, β k - β (k + 1) ≤ c_hi) →
      (∀ k ≤ m, 0 ≤ u k) →
      (∀ k < m, u (k + 1) ≤ (1 - γ_aniso / β k) * Real.exp (r k) * u k) →
      u m ≤ Real.exp (∑ k ∈ Finset.range m, r k) * (β m / β 0) ^ κ_eff * u 0) ∧
    (∀ {β_exit β_target c_lo R_tot u_init : ℝ},
      0 < β_exit → 0 ≤ β_target → 0 < c_lo →
      Tendsto
        (fun m : ℕ ↦
          Real.exp R_tot * (β_target / (β_exit + c_lo * (m : ℝ) * Real.log 2)) ^ κ_eff * u_init)
        atTop (nhds 0)) := by
  intro κ_eff
  have hden_pos : 0 < c_hi * (1 + c_hi / β_floor) := by positivity
  have hκ_pos : 0 < κ_eff := div_pos hγ_pos hden_pos
  have hone_step : ∀ {b₀ b₁ : ℝ}, β_floor ≤ b₀ → β_floor ≤ b₁ → b₀ - b₁ ≤ c_hi →
      1 - γ_aniso / b₀ ≤ (b₁ / b₀) ^ κ_eff := by
    intro b₀ b₁ hb₀ hb₁ hstep
    have hb₀_pos : 0 < b₀ := lt_of_lt_of_le hβ_fl hb₀
    have hb₁_pos : 0 < b₁ := lt_of_lt_of_le hβ_fl hb₁
    have h1_sub_pos : 0 < 1 - γ_aniso / b₀ := by
      rw [sub_pos, div_lt_one hb₀_pos]
      exact lt_of_lt_of_le hγ_lt hb₀
    have hlog_lhs : Real.log (1 - γ_aniso / b₀) ≤ -(γ_aniso / b₀) := by
      have h := Real.log_le_sub_one_of_pos h1_sub_pos
      linarith
    have hb₀_le_mul : b₀ ≤ (1 + c_hi / β_floor) * b₁ := by
      have hcf : c_hi ≤ (c_hi / β_floor) * b₁ := by
        calc c_hi = (c_hi / β_floor) * β_floor := by field_simp [hβ_fl.ne']
          _ ≤ (c_hi / β_floor) * b₁ := mul_le_mul_of_nonneg_left hb₁ (by positivity)
      linarith
    have hrat_log_up : Real.log (b₀ / b₁) ≤ (c_hi * (1 + c_hi / β_floor)) / b₀ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb₀_pos hb₁_pos)
      have h2 : b₀ / b₁ - 1 = (b₀ - b₁) / b₁ := by field_simp [hb₁_pos.ne']
      have h3 : (b₀ - b₁) / b₁ ≤ c_hi / b₁ :=
        div_le_div_of_nonneg_right hstep hb₁_pos.le
      have h4 : c_hi / b₁ ≤ (c_hi * (1 + c_hi / β_floor)) / b₀ := by
        rw [div_le_div_iff₀ hb₁_pos hb₀_pos]
        calc c_hi * b₀ ≤ c_hi * ((1 + c_hi / β_floor) * b₁) :=
              mul_le_mul_of_nonneg_left hb₀_le_mul hc_hi.le
          _ = c_hi * (1 + c_hi / β_floor) * b₁ := by ring
      linarith
    have hlog_rhs_ge : -(γ_aniso / b₀) ≤ Real.log ((b₁ / b₀) ^ κ_eff) := by
      rw [Real.log_rpow (div_pos hb₁_pos hb₀_pos)]
      have hrev : Real.log (b₁ / b₀) = -Real.log (b₀ / b₁) := by
        rw [Real.log_div hb₁_pos.ne' hb₀_pos.ne', Real.log_div hb₀_pos.ne' hb₁_pos.ne']
        ring
      rw [hrev]
      have hm := mul_le_mul_of_nonneg_left hrat_log_up hκ_pos.le
      have hsimp : κ_eff * ((c_hi * (1 + c_hi / β_floor)) / b₀) = γ_aniso / b₀ := by
        dsimp [κ_eff]
        field_simp [hden_pos.ne', hb₀_pos.ne']
      linarith
    have hlog_le : Real.log (1 - γ_aniso / b₀) ≤ Real.log ((b₁ / b₀) ^ κ_eff) :=
      hlog_lhs.trans hlog_rhs_ge
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log h1_sub_pos, Real.exp_log (Real.rpow_pos_of_pos (div_pos hb₁_pos hb₀_pos) _)]
      at hexp
  refine ⟨hκ_pos, fun m β u r hβ_fl_k hβ_step hu_nn hu_step ↦ ?_,
    fun {β_exit β_target c_lo R_tot u_init} hβe hβt hclo ↦ ?_⟩
  · induction m with
    | zero =>
      have hb0_pos : 0 < β 0 := lt_of_lt_of_le hβ_fl (hβ_fl_k 0 le_rfl)
      simp [div_self hb0_pos.ne']
    | succ m ih =>
      have hm_ih := ih (fun k hk ↦ hβ_fl_k k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hβ_step k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hu_nn k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hu_step k (Nat.lt_succ_of_lt hk))
      have hstep_m := hu_step m (Nat.lt_succ_self m)
      have hb0_pos : 0 < β 0 := lt_of_lt_of_le hβ_fl (hβ_fl_k 0 (Nat.zero_le _))
      have hbm_pos : 0 < β m := lt_of_lt_of_le hβ_fl (hβ_fl_k m (Nat.le_succ m))
      have hbm1_pos : 0 < β (m + 1) := lt_of_lt_of_le hβ_fl (hβ_fl_k (m + 1) le_rfl)
      have hpow_m := hone_step (hβ_fl_k m (Nat.le_succ m)) (hβ_fl_k (m + 1) le_rfl)
        (hβ_step m (Nat.lt_succ_self m))
      have hm1 := mul_le_mul_of_nonneg_right hpow_m (Real.exp_pos (r m)).le
      have hm2 := mul_le_mul hm1 hm_ih (hu_nn m (Nat.le_succ m))
        (mul_nonneg (Real.rpow_nonneg (div_pos hbm1_pos hbm_pos).le κ_eff) (Real.exp_pos (r m)).le)
      have hrpow_merge :
          (β (m + 1) / β m) ^ κ_eff * (β m / β 0) ^ κ_eff = (β (m + 1) / β 0) ^ κ_eff := by
        rw [← Real.mul_rpow (div_pos hbm1_pos hbm_pos).le (div_pos hbm_pos hb0_pos).le,
          div_mul_div_cancel₀ hbm_pos.ne']
      rw [Finset.sum_range_succ, Real.exp_add]
      calc u (m + 1)
          ≤ (1 - γ_aniso / β m) * Real.exp (r m) * u m := hstep_m
        _ ≤ ((β (m + 1) / β m) ^ κ_eff * Real.exp (r m)) *
              (Real.exp (∑ k ∈ Finset.range m, r k) * (β m / β 0) ^ κ_eff * u 0) := hm2
        _ = (Real.exp (∑ k ∈ Finset.range m, r k) * Real.exp (r m)) *
              ((β (m + 1) / β m) ^ κ_eff * (β m / β 0) ^ κ_eff) * u 0 := by ring
        _ = Real.exp (∑ k ∈ Finset.range m, r k) * Real.exp (r m) *
              (β (m + 1) / β 0) ^ κ_eff * u 0 := by rw [hrpow_merge]
  · have hslope_pos : 0 < c_lo * Real.log 2 := mul_pos hclo (Real.log_pos one_lt_two)
    have hden_atTop : Tendsto (fun m : ℕ ↦ β_exit + c_lo * (m : ℝ) * Real.log 2) atTop atTop := by
      have hlin : Tendsto (fun m : ℕ ↦ (c_lo * Real.log 2) * (m : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hslope_pos tendsto_natCast_atTop_atTop
      have heq : (fun m : ℕ ↦ β_exit + c_lo * (m : ℝ) * Real.log 2) =
          fun m : ℕ ↦ β_exit + (c_lo * Real.log 2) * (m : ℝ) := by ext m; ring
      rw [heq]
      exact tendsto_atTop_add_const_left atTop β_exit hlin
    have hinv_zero : Tendsto
        (fun m : ℕ ↦ β_target / (β_exit + c_lo * (m : ℝ) * Real.log 2)) atTop (nhds 0) :=
      tendsto_const_nhds (x := β_target) |>.div_atTop hden_atTop
    have hrpow_zero : Tendsto
        (fun m : ℕ ↦ (β_target / (β_exit + c_lo * (m : ℝ) * Real.log 2)) ^ κ_eff)
        atTop (nhds 0) := by
      have h0 : (0 : ℝ) ^ κ_eff = 0 := Real.zero_rpow hκ_pos.ne'
      rw [← h0]
      exact (Real.continuous_rpow_const hκ_pos.le).continuousAt.tendsto.comp hinv_zero
    have hfinal := (tendsto_const_nhds (x := Real.exp R_tot)).mul hrpow_zero |>.mul
      (tendsto_const_nhds (x := u_init))
    simpa using hfinal

/-- **`UMST3f` (`gribov_horizon_to_typical_amplitude_dim_dichotomy` — `#186` Item 3 Gribov-Horizon
    `m^((4-d)/2) / √β` Marginality & `U(1)` Compactness Contrast):**
    Comparing typical lowest Dirichlet patch mode amplitude `(1 / √β) * m ^ (-(d - 2) / 2)` against
    the non-abelian Gribov horizon scale `1 / m` (`1 ≤ m`, `0 < β`):
    1. Exact `d`-dimensional ratio `= (1 / √β) * m ^ ((4 - d) / 2)`;
    2. At `d = 4`, the ratio equals `1 / √β` **identically independent of patch size `m`** (`O(1)`
       at `β_exit = O(1)` across all `m ≥ 1`);
    3. For every supercritical dimension `d ≥ 5` (`5D SU(2)` Coulomb phase), the ratio tends to `0`
       as `m → ∞` (just like the abelian `U(1)` compactness ratio `(1 / √β) / m → 0`);
    4. At `d = 3`, the ratio diverges to `+∞` as `m → ∞`. -/
theorem gribov_horizon_to_typical_amplitude_dim_dichotomy
    {β : ℝ} (hβ : 0 < β) :
    (∀ (d m : ℕ), 1 ≤ m →
      ((1 / Real.sqrt β) * (m : ℝ) ^ (-(((d : ℝ) - 2) / 2))) / (1 / (m : ℝ)) =
        (1 / Real.sqrt β) * (m : ℝ) ^ (((4 : ℝ) - (d : ℝ)) / 2)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (1 / Real.sqrt β) * (m : ℝ) ^ (((4 : ℝ) - ((4 : ℕ) : ℝ)) / 2) = 1 / Real.sqrt β) ∧
    (∀ d : ℕ, 5 ≤ d →
      Tendsto (fun m : ℕ ↦ (1 / Real.sqrt β) * (m : ℝ) ^ (((4 : ℝ) - (d : ℝ)) / 2))
        atTop (nhds 0)) ∧
    Tendsto (fun m : ℕ ↦ (1 / Real.sqrt β) / (m : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ (1 / Real.sqrt β) * (m : ℝ) ^ (((4 : ℝ) - ((3 : ℕ) : ℝ)) / 2))
      atTop atTop := by
  refine ⟨fun d m hm ↦ ?_, fun m _ ↦ ?_, fun d hd5 ↦ ?_, ?_, ?_⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiv_inv : ((1 / Real.sqrt β) * (m : ℝ) ^ (-(((d : ℝ) - 2) / 2))) / (1 / (m : ℝ)) =
        (1 / Real.sqrt β) * ((m : ℝ) ^ (-(((d : ℝ) - 2) / 2)) * (m : ℝ)) := by
      rw [one_div (m : ℝ), div_inv_eq_mul, mul_assoc]
    rw [hdiv_inv]
    congr 1
    conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add hm_pos]
    congr 1
    ring
  · have hz : ((4 : ℝ) - ((4 : ℕ) : ℝ)) / 2 = 0 := by norm_num
    rw [hz, Real.rpow_zero, mul_one]
  · set α : ℝ := ((d : ℝ) - 4) / 2
    have hd_real : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hexp_eq : ((4 : ℝ) - (d : ℝ)) / 2 = -α := by dsimp [α]; ring
    have hfn_eq : (fun m : ℕ ↦ (1 / Real.sqrt β) * (m : ℝ) ^ (((4 : ℝ) - (d : ℝ)) / 2)) =
        fun m : ℕ ↦ (1 / Real.sqrt β) * ((m : ℝ) ^ α)⁻¹ := by
      ext m
      rw [hexp_eq, Real.rpow_neg (Nat.cast_nonneg m)]
    rw [hfn_eq]
    have hpow_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have hmul0 := (tendsto_const_nhds (x := 1 / Real.sqrt β)).mul hpow_top.inv_tendsto_atTop
    simpa using hmul0
  · exact (tendsto_const_nhds (x := 1 / Real.sqrt β)).div_atTop tendsto_natCast_atTop_atTop
  · have hhalf : ((4 : ℝ) - ((3 : ℕ) : ℝ)) / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    have hc_pos : 0 < 1 / Real.sqrt β := div_pos one_pos (Real.sqrt_pos.mpr hβ)
    exact Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)

/-! ## Section 4 (`UMST4`): Single-Step `blockStep` Transition, Continuity-Free First Crossing,
& `(UM*)` + `(UNB)` Weld -/

private lemma blockAlong_append_singleton_umst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (as : List ℝ) (a_next : ℝ)
    (T₀ : GradedBridgeReduction4D.SideTheory G) :
    GradedBridgeReduction4D.blockTheory G hs a_next
      (GradedBridgeReduction4D.blockAlong G hs as T₀) =
    GradedBridgeReduction4D.blockAlong G hs (as ++ [a_next]) T₀ := by
  induction as generalizing T₀ with
  | nil => rfl
  | cons a tl ih => exact ih (GradedBridgeReduction4D.blockTheory G hs a T₀)

private lemma blockTheory_congr_hs_umst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s₁ s₂ : G → ℝ} (hs₁ : Continuous s₁) (hs₂ : Continuous s₂) (heq : s₁ = s₂)
    (a : ℝ) (T : GradedBridgeReduction4D.SideTheory G) :
    GradedBridgeReduction4D.blockTheory G hs₁ a T =
      GradedBridgeReduction4D.blockTheory G hs₂ a T := by
  subst heq
  have hsub : hs₁ = hs₂ := Subsingleton.elim hs₁ hs₂
  rw [hsub]

private lemma integral_pos_of_cont_pos_linkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {g : (Link4D N → G) → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ U : Link4D N → G, 0 < g U) :
    0 < ∫ U, g U ∂(linkHaar4D G N) := by
  have hne : (Set.univ : Set (Link4D N → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hg_cont.continuousOn
  have hle : ∀ U : Link4D N → G, g U₀ ≤ g U := fun U ↦ hmin (Set.mem_univ U)
  have hm := integral_mono (integrable_const (g U₀))
    (integrable_continuous_linkHaar4D G hg_cont) hle
  have hconst : (∫ _U, g U₀ ∂(linkHaar4D G N)) = g U₀ := by simp
  rw [hconst] at hm
  exact lt_of_lt_of_le (hg_pos U₀) hm

/-- **`UMST4a` (`weakenedStep_oneStep_block_assembly` — `Reading Log §56.1 (G9)` `blockStep`):**
    Exact single-step `blockTheory` (`2 * M₀ ↦ M₀`) transition on `CoupledL1SchurTheory`:
    composes `blockAlong_append_singleton` (`as ↦ as ++ [a_next]`), `CSXD1b`
    (`stapledBlockKer_l1_pushforward_le`) on the incoming fine `L¹` remainder `(E_lf_h, E_lf_f)`,
    and exact `stapledBlockKer` partition-integral conservation to advance `WeakenedStepRecordAt`
    with relative `L¹` budget `η_l1_out = δ_l1 + η_l1_in * (1 + 2 * δ_l1)` and `M₀`-independent
    coupling step `[(1 / 2) * c₁ * Real.log 2, (3 / 2) * c₁ * Real.log 2]`. -/
theorem weakenedStep_oneStep_block_assembly
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {B_Φ_out C_rect η_rw_out η_l1_in δ_l1 c₁ a_next : ℝ}
    (hB_out : 0 ≤ B_Φ_out) (hCr : 0 ≤ C_rect) (hηw_out : 0 ≤ η_rw_out)
    (hηl_in : 0 ≤ η_l1_in) (hδ_l1 : 0 ≤ δ_l1) (ha_next : 0 < a_next)
    (M₀ : ℕ) [NeZero M₀]
    (T_in : CoupledL1SchurTheory G r₀ (2 * M₀))
    (hT_plaq : T_in.s_plaq = F.wilsonPlaq)
    (hEl_in_h : ∫ U, |T_in.E_lf_h U| ∂(linkHaar4D G (boxHalf4D (2 * M₀))) ≤
      η_l1_in * (T_in.z_half * dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect
        (boxHalf4D (2 * M₀)) (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U')))
    (hEl_in_f : ∫ V, |T_in.E_lf_f V| ∂(linkHaar4D G (boxFull4D (2 * M₀))) ≤
      2 * η_l1_in * (T_in.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect
        (boxFull4D (2 * M₀)) (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V')))
    {z_step β_out c_out : ℝ} (hz_step : 0 < z_step)
    (hβ_step_lo : (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ T_in.β_eff - β_out)
    (hβ_step_hi : T_in.β_eff - β_out ≤ (3 / 2 : ℝ) * c₁ * Real.log 2)
    (hc_out : |c_out| ≤ C_rect)
    {Φ_out : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_out_cont : Continuous Φ_out)
    (hΦ_out_gi : IsPatchGaugeInvariant Φ_out)
    (hΦ_out_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ_out p| ≤ B_Φ_out)
    {R_wrap_out_h : (Link4D (boxHalf4D M₀) → G) → ℝ}
    {R_wrap_out_f : (Link4D (boxFull4D M₀) → G) → ℝ}
    {E_step_h : (Link4D (boxHalf4D M₀) → G) → ℝ}
    {E_step_f : (Link4D (boxFull4D M₀) → G) → ℝ}
    (hRwh_cont : Continuous R_wrap_out_h) (hRwf_cont : Continuous R_wrap_out_f)
    (hEsh_cont : Continuous E_step_h) (hEsf_cont : Continuous E_step_f)
    (hRwh_bd : ∀ U, |R_wrap_out_h U| ≤ η_rw_out)
    (hRwf_bd : ∀ V, |R_wrap_out_f V| ≤ 2 * η_rw_out)
    (hstep_half : ∀ V : Link4D (boxHalf4D M₀) → G,
      (∫ U : Link4D (boxHalf4D (2 * M₀)) → G,
          stapledBlockKer G F.wilsonPlaq a_next U V *
            dressedBoltzmann4D F.wilsonPlaq T_in.β_eff T_in.c_rect
              (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U') U
          ∂(linkHaar4D G (boxHalf4D (2 * M₀)))) =
        z_step * dressedBoltzmann4D F.wilsonPlaq β_out c_out
          (fun V' ↦ localPatchAction4D Φ_out V' + R_wrap_out_h V') V + E_step_h V)
    (hstep_full : ∀ W : Link4D (boxFull4D M₀) → G,
      (∫ V : Link4D (boxFull4D (2 * M₀)) → G,
          stapledBlockKer G F.wilsonPlaq a_next V W *
            dressedBoltzmann4D F.wilsonPlaq T_in.β_eff T_in.c_rect
              (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V') V
          ∂(linkHaar4D G (boxFull4D (2 * M₀)))) =
        z_step ^ 2 * dressedBoltzmann4D F.wilsonPlaq β_out c_out
          (fun W' ↦ localPatchAction4D Φ_out W' + R_wrap_out_f W') W + E_step_f W)
    (hEs_h_l1 : ∫ V, |E_step_h V| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      δ_l1 * (z_step * dressedPartition4D G F.wilsonPlaq β_out c_out (boxHalf4D M₀)
        (fun V' ↦ localPatchAction4D Φ_out V' + R_wrap_out_h V')))
    (hEs_f_l1 : ∫ W, |E_step_f W| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      2 * δ_l1 * (z_step ^ 2 * dressedPartition4D G F.wilsonPlaq β_out c_out (boxFull4D M₀)
        (fun W' ↦ localPatchAction4D Φ_out W' + R_wrap_out_f W'))) :
    let S_out :=
      GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq a_next T_in.sideTheory
    let η_l1_out := δ_l1 + η_l1_in * (1 + 2 * δ_l1)
    (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ T_in.β_eff - β_out ∧
    T_in.β_eff - β_out ≤ (3 / 2 : ℝ) * c₁ * Real.log 2 ∧
    GradedBridgeReduction4D.theoryDefect G S_out M₀ =
      GradedBridgeReduction4D.theoryDefect G T_in.sideTheory (2 * M₀) ∧
    WeakenedStepRecordAt G F r₀ B_Φ_out C_rect η_rw_out η_l1_out M₀ S_out β_out := by
  intro S_out η_l1_out
  let B_in_h : (Link4D (boxHalf4D (2 * M₀)) → G) → ℝ :=
    dressedBoltzmann4D F.wilsonPlaq T_in.β_eff T_in.c_rect
      (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U')
  let B_in_f : (Link4D (boxFull4D (2 * M₀)) → G) → ℝ :=
    dressedBoltzmann4D F.wilsonPlaq T_in.β_eff T_in.c_rect
      (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V')
  let B_out_h : (Link4D (boxHalf4D M₀) → G) → ℝ :=
    dressedBoltzmann4D F.wilsonPlaq β_out c_out
      (fun V' ↦ localPatchAction4D Φ_out V' + R_wrap_out_h V')
  let B_out_f : (Link4D (boxFull4D M₀) → G) → ℝ :=
    dressedBoltzmann4D F.wilsonPlaq β_out c_out
      (fun W' ↦ localPatchAction4D Φ_out W' + R_wrap_out_f W')
  have hB_in_h_cont : Continuous B_in_h :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq T_in.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          ((continuous_localPatchAction4D T_in.hΦ_cont).add T_in.hR_h_cont)))
  have hB_in_f_cont : Continuous B_in_f :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq T_in.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          ((continuous_localPatchAction4D T_in.hΦ_cont).add T_in.hR_f_cont)))
  have hB_out_h_cont : Continuous B_out_h :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq β_out).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          ((continuous_localPatchAction4D hΦ_out_cont).add hRwh_cont)))
  have hB_out_f_cont : Continuous B_out_f :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq β_out).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          ((continuous_localPatchAction4D hΦ_out_cont).add hRwf_cont)))
  obtain ⟨hEp_h_cont, _, hEp_h_l1⟩ := stapledBlockKer_l1_pushforward_le G
    (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀) F.continuous_wilsonPlaq a_next T_in.hE_h_cont
  obtain ⟨hEp_f_cont, _, hEp_f_l1⟩ := stapledBlockKer_l1_pushforward_le G
    (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀) F.continuous_wilsonPlaq a_next T_in.hE_f_cont
  have hZ_in_h_eq : dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect (boxHalf4D (2 * M₀))
        (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U') =
      z_step * dressedPartition4D G F.wilsonPlaq β_out c_out (boxHalf4D M₀)
        (fun V' ↦ localPatchAction4D Φ_out V' + R_wrap_out_h V') +
      ∫ V, E_step_h V ∂(linkHaar4D G (boxHalf4D M₀)) := by
    have hcons := (stapledBlockKer_l1_pushforward_le G
      (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
      F.continuous_wilsonPlaq a_next hB_in_h_cont).2.1
    change (∫ U, B_in_h U ∂(linkHaar4D G (boxHalf4D (2 * M₀)))) =
      z_step * (∫ V, B_out_h V ∂(linkHaar4D G (boxHalf4D M₀))) +
        ∫ V, E_step_h V ∂(linkHaar4D G (boxHalf4D M₀))
    rw [← hcons]
    dsimp only [B_in_h]
    simp_rw [hstep_half]
    have hint_zB : Integrable (fun V ↦ z_step * B_out_h V) (linkHaar4D G (boxHalf4D M₀)) :=
      (integrable_continuous_linkHaar4D G hB_out_h_cont).const_mul z_step
    rw [integral_add hint_zB (integrable_continuous_linkHaar4D G hEsh_cont), integral_const_mul]
  have hZ_in_f_eq : dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect (boxFull4D (2 * M₀))
        (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V') =
      z_step ^ 2 * dressedPartition4D G F.wilsonPlaq β_out c_out (boxFull4D M₀)
        (fun W' ↦ localPatchAction4D Φ_out W' + R_wrap_out_f W') +
      ∫ W, E_step_f W ∂(linkHaar4D G (boxFull4D M₀)) := by
    have hcons := (stapledBlockKer_l1_pushforward_le G
      (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
      F.continuous_wilsonPlaq a_next hB_in_f_cont).2.1
    change (∫ V, B_in_f V ∂(linkHaar4D G (boxFull4D (2 * M₀)))) =
      z_step ^ 2 * (∫ W, B_out_f W ∂(linkHaar4D G (boxFull4D M₀))) +
        ∫ W, E_step_f W ∂(linkHaar4D G (boxFull4D M₀))
    rw [← hcons]
    dsimp only [B_in_f]
    simp_rw [hstep_full]
    have hint_zB : Integrable (fun W ↦ z_step ^ 2 * B_out_f W) (linkHaar4D G (boxFull4D M₀)) :=
      (integrable_continuous_linkHaar4D G hB_out_f_cont).const_mul (z_step ^ 2)
    rw [integral_add hint_zB (integrable_continuous_linkHaar4D G hEsf_cont), integral_const_mul]
  let E_out_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun V ↦
    T_in.z_half * E_step_h V +
      ∫ U, stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U
        ∂(linkHaar4D G (boxHalf4D (2 * M₀)))
  let E_out_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun W ↦
    T_in.z_half ^ 2 * E_step_f W +
      ∫ V, stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V
        ∂(linkHaar4D G (boxFull4D (2 * M₀)))
  let T_out : CoupledL1SchurTheory G r₀ M₀ :=
    { sideTheory := S_out
      β_eff := β_out
      c_rect := c_out
      Φ_loc := Φ_out
      hΦ_cont := hΦ_out_cont
      hΦ_gi := hΦ_out_gi
      s_plaq := T_in.s_plaq
      hs_cont := T_in.hs_cont
      β_bare := T_in.β_bare
      hβ_bare := T_in.hβ_bare
      sharpnesses := T_in.sharpnesses ++ [a_next]
      hsharp_pos := fun a ha ↦ by
        rcases List.mem_append.mp ha with h1 | h2
        · exact T_in.hsharp_pos a h1
        · rw [List.mem_singleton.mp h2]; exact ha_next
      hpush := by
        dsimp [S_out]
        rw [blockTheory_congr_hs_umst F.continuous_wilsonPlaq T_in.hs_cont hT_plaq.symm, T_in.hpush]
        exact blockAlong_append_singleton_umst T_in.hs_cont T_in.sharpnesses a_next _
      hside_pos := fun M _ ↦
        ⟨fun U ↦ integral_pos_of_cont_pos_linkHaar4D G (boxHalf4D (2 * M))
          ((continuous_stapledBlockKer_left G (Nf := boxHalf4D (2 * M)) (Nc := boxHalf4D M)
            F.continuous_wilsonPlaq a_next U).mul (T_in.sideTheory (2 * M)).half_cont)
          (fun U' ↦ mul_pos (stapledBlockKer_pos G F.continuous_wilsonPlaq a_next U' U)
            ((T_in.hside_pos (2 * M)).1 U')),
         fun V ↦ integral_pos_of_cont_pos_linkHaar4D G (boxFull4D (2 * M))
          ((continuous_stapledBlockKer_left G (Nf := boxFull4D (2 * M)) (Nc := boxFull4D M)
            F.continuous_wilsonPlaq a_next V).mul (T_in.sideTheory (2 * M)).full_cont)
          (fun V' ↦ mul_pos (stapledBlockKer_pos G F.continuous_wilsonPlaq a_next V' V)
            ((T_in.hside_pos (2 * M)).2 V'))⟩
      z_half := T_in.z_half * z_step
      hz_half_pos := mul_pos T_in.hz_half_pos hz_step
      R_wrap_h := R_wrap_out_h
      R_wrap_f := R_wrap_out_f
      E_lf_h := E_out_h
      E_lf_f := E_out_f
      hR_h_cont := hRwh_cont
      hR_f_cont := hRwf_cont
      hE_h_cont := (continuous_const.mul hEsh_cont).add hEp_h_cont
      hE_f_cont := (continuous_const.mul hEsf_cont).add hEp_f_cont
      hdensity_half := fun V ↦ by
        change ∫ U, stapledBlockKer G F.wilsonPlaq a_next U V *
            (T_in.sideTheory (2 * M₀)).half U ∂(linkHaar4D G (boxHalf4D (2 * M₀))) = _
        have hK_V : Continuous fun U : Link4D (boxHalf4D (2 * M₀)) → G ↦
            stapledBlockKer G F.wilsonPlaq a_next U V :=
          (continuous_stapledBlockKer G F.continuous_wilsonPlaq a_next).comp
            (continuous_id.prodMk continuous_const)
        have hpt : ∀ U, stapledBlockKer G F.wilsonPlaq a_next U V *
              (T_in.sideTheory (2 * M₀)).half U =
            T_in.z_half * (stapledBlockKer G F.wilsonPlaq a_next U V * B_in_h U) +
              stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U := fun U ↦ by
          rw [T_in.hdensity_half U, hT_plaq]; dsimp [B_in_h]; ring
        simp_rw [hpt]
        have hi1 : Integrable (fun U ↦ T_in.z_half *
            (stapledBlockKer G F.wilsonPlaq a_next U V * B_in_h U))
            (linkHaar4D G (boxHalf4D (2 * M₀))) :=
          (integrable_continuous_linkHaar4D G (hK_V.mul hB_in_h_cont)).const_mul T_in.z_half
        have hi2 : Integrable (fun U ↦ stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U)
            (linkHaar4D G (boxHalf4D (2 * M₀))) :=
          integrable_continuous_linkHaar4D G (hK_V.mul T_in.hE_h_cont)
        rw [integral_add hi1 hi2, integral_const_mul, hstep_half V, hT_plaq]
        dsimp [E_out_h, B_out_h]; ring
      hdensity_full := fun W ↦ by
        change ∫ V, stapledBlockKer G F.wilsonPlaq a_next V W *
            (T_in.sideTheory (2 * M₀)).full V ∂(linkHaar4D G (boxFull4D (2 * M₀))) = _
        have hK_W : Continuous fun V : Link4D (boxFull4D (2 * M₀)) → G ↦
            stapledBlockKer G F.wilsonPlaq a_next V W :=
          (continuous_stapledBlockKer G F.continuous_wilsonPlaq a_next).comp
            (continuous_id.prodMk continuous_const)
        have hpt : ∀ V, stapledBlockKer G F.wilsonPlaq a_next V W *
              (T_in.sideTheory (2 * M₀)).full V =
            T_in.z_half ^ 2 * (stapledBlockKer G F.wilsonPlaq a_next V W * B_in_f V) +
              stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V := fun V ↦ by
          rw [T_in.hdensity_full V, hT_plaq]; dsimp [B_in_f]; ring
        simp_rw [hpt]
        have hi1 : Integrable (fun V ↦ T_in.z_half ^ 2 *
            (stapledBlockKer G F.wilsonPlaq a_next V W * B_in_f V))
            (linkHaar4D G (boxFull4D (2 * M₀))) :=
          (integrable_continuous_linkHaar4D G (hK_W.mul hB_in_f_cont)).const_mul (T_in.z_half ^ 2)
        have hi2 : Integrable (fun V ↦ stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V)
            (linkHaar4D G (boxFull4D (2 * M₀))) :=
          integrable_continuous_linkHaar4D G (hK_W.mul T_in.hE_f_cont)
        rw [integral_add hi1 hi2, integral_const_mul, hstep_full W, hT_plaq]
        dsimp [E_out_f, B_out_f]; ring }
  set Z_out_h := dressedPartition4D G F.wilsonPlaq β_out c_out (boxHalf4D M₀)
    (fun V' ↦ localPatchAction4D Φ_out V' + R_wrap_out_h V')
  set Z_out_f := dressedPartition4D G F.wilsonPlaq β_out c_out (boxFull4D M₀)
    (fun W' ↦ localPatchAction4D Φ_out W' + R_wrap_out_f W')
  have hZoh_nn : 0 ≤ Z_out_h :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hZof_nn : 0 ≤ Z_out_f :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hZin_h_le : dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect (boxHalf4D (2 * M₀))
      (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U') ≤
      (1 + 2 * δ_l1) * (z_step * Z_out_h) := by
    have h1 : ∫ V, E_step_h V ∂(linkHaar4D G (boxHalf4D M₀)) ≤ δ_l1 * (z_step * Z_out_h) :=
      (le_abs_self _).trans (abs_integral_le_integral_abs.trans hEs_h_l1)
    have h2 : δ_l1 * (z_step * Z_out_h) ≤ 2 * δ_l1 * (z_step * Z_out_h) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hz_step.le hZoh_nn)
    linarith [hZ_in_h_eq]
  have hZin_f_le : dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect (boxFull4D (2 * M₀))
      (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V') ≤
      (1 + 2 * δ_l1) * (z_step ^ 2 * Z_out_f) := by
    have h1 : ∫ W, E_step_f W ∂(linkHaar4D G (boxFull4D M₀)) ≤
        2 * δ_l1 * (z_step ^ 2 * Z_out_f) :=
      (le_abs_self _).trans (abs_integral_le_integral_abs.trans hEs_f_l1)
    linarith [hZ_in_f_eq]
  refine ⟨hβ_step_lo, hβ_step_hi,
    GradedBridgeReduction4D.theoryDefect_blockTheory G F.continuous_wilsonPlaq a_next
      T_in.sideTheory M₀,
    hr₀, hB_out, hCr, hηw_out, by dsimp [η_l1_out]; positivity,
    T_out, rfl, hT_plaq, rfl, hc_out, hΦ_out_bd, hRwh_bd, hRwf_bd, ?_, ?_⟩
  · have htri_pt : ∀ V, |E_out_h V| ≤
        T_in.z_half * |E_step_h V| +
          |∫ U, stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U
            ∂(linkHaar4D G (boxHalf4D (2 * M₀)))| := fun V ↦ by
      dsimp [E_out_h]
      exact (abs_add_le _ _).trans
        (add_le_add (by rw [abs_mul, abs_of_pos T_in.hz_half_pos]) (le_refl _))
    have hint1 : Integrable (fun V ↦ T_in.z_half * |E_step_h V|) (linkHaar4D G (boxHalf4D M₀)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul (continuous_abs.comp hEsh_cont))
    have hint2 : Integrable (fun V ↦ |∫ U, stapledBlockKer G F.wilsonPlaq a_next U V *
        T_in.E_lf_h U ∂(linkHaar4D G (boxHalf4D (2 * M₀)))|) (linkHaar4D G (boxHalf4D M₀)) :=
      integrable_continuous_linkHaar4D G (continuous_abs.comp hEp_h_cont)
    have hm_int : (∫ V, |E_out_h V| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
        T_in.z_half * (∫ V, |E_step_h V| ∂(linkHaar4D G (boxHalf4D M₀))) +
          ∫ V, |∫ U, stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U
            ∂(linkHaar4D G (boxHalf4D (2 * M₀)))| ∂(linkHaar4D G (boxHalf4D M₀)) := by
      calc (∫ V, |E_out_h V| ∂(linkHaar4D G (boxHalf4D M₀)))
          ≤ ∫ V, (T_in.z_half * |E_step_h V| +
              |∫ U, stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U
                ∂(linkHaar4D G (boxHalf4D (2 * M₀)))|) ∂(linkHaar4D G (boxHalf4D M₀)) :=
            integral_mono (integrable_continuous_linkHaar4D G
              (continuous_abs.comp T_out.hE_h_cont)) (hint1.add hint2) htri_pt
        _ = (∫ V, T_in.z_half * |E_step_h V| ∂(linkHaar4D G (boxHalf4D M₀))) +
              ∫ V, |∫ U, stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U
                ∂(linkHaar4D G (boxHalf4D (2 * M₀)))| ∂(linkHaar4D G (boxHalf4D M₀)) :=
            integral_add hint1 hint2
        _ = _ := by rw [integral_const_mul]
    have ht1 : T_in.z_half * (∫ V, |E_step_h V| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
        δ_l1 * ((T_in.z_half * z_step) * Z_out_h) := by
      have h := mul_le_mul_of_nonneg_left hEs_h_l1 T_in.hz_half_pos.le
      linarith
    have ht2 : (∫ V, |∫ U, stapledBlockKer G F.wilsonPlaq a_next U V * T_in.E_lf_h U
        ∂(linkHaar4D G (boxHalf4D (2 * M₀)))| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
        η_l1_in * (1 + 2 * δ_l1) * ((T_in.z_half * z_step) * Z_out_h) := by
      have h1 := hEp_h_l1.trans hEl_in_h
      have h2 := mul_le_mul_of_nonneg_left hZin_h_le (mul_nonneg hηl_in T_in.hz_half_pos.le)
      have hr1 : η_l1_in * T_in.z_half * ((1 + 2 * δ_l1) * (z_step * Z_out_h)) =
          η_l1_in * (1 + 2 * δ_l1) * ((T_in.z_half * z_step) * Z_out_h) := by ring
      have hr2 : η_l1_in * (T_in.z_half * dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect
            (boxHalf4D (2 * M₀)) (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U')) =
          η_l1_in * T_in.z_half * dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect
            (boxHalf4D (2 * M₀))
            (fun U' ↦ localPatchAction4D T_in.Φ_loc U' + T_in.R_wrap_h U') := by ring
      linarith [hr1, hr2]
    dsimp [T_out, η_l1_out]
    rw [hT_plaq]
    change (∫ U, |E_out_h U| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
      (δ_l1 + η_l1_in * (1 + 2 * δ_l1)) * ((T_in.z_half * z_step) * Z_out_h)
    linarith
  · have htri_pt : ∀ W, |E_out_f W| ≤
        T_in.z_half ^ 2 * |E_step_f W| +
          |∫ V, stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V
            ∂(linkHaar4D G (boxFull4D (2 * M₀)))| := fun W ↦ by
      dsimp [E_out_f]
      exact (abs_add_le _ _).trans
        (add_le_add (by rw [abs_mul, abs_of_pos (pow_pos T_in.hz_half_pos 2)]) (le_refl _))
    have hint1 : Integrable (fun W ↦ T_in.z_half ^ 2 * |E_step_f W|)
        (linkHaar4D G (boxFull4D M₀)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul (continuous_abs.comp hEsf_cont))
    have hint2 : Integrable (fun W ↦ |∫ V, stapledBlockKer G F.wilsonPlaq a_next V W *
        T_in.E_lf_f V ∂(linkHaar4D G (boxFull4D (2 * M₀)))|) (linkHaar4D G (boxFull4D M₀)) :=
      integrable_continuous_linkHaar4D G (continuous_abs.comp hEp_f_cont)
    have hm_int : (∫ W, |E_out_f W| ∂(linkHaar4D G (boxFull4D M₀))) ≤
        T_in.z_half ^ 2 * (∫ W, |E_step_f W| ∂(linkHaar4D G (boxFull4D M₀))) +
          ∫ W, |∫ V, stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V
            ∂(linkHaar4D G (boxFull4D (2 * M₀)))| ∂(linkHaar4D G (boxFull4D M₀)) := by
      calc (∫ W, |E_out_f W| ∂(linkHaar4D G (boxFull4D M₀)))
          ≤ ∫ W, (T_in.z_half ^ 2 * |E_step_f W| +
              |∫ V, stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V
                ∂(linkHaar4D G (boxFull4D (2 * M₀)))|) ∂(linkHaar4D G (boxFull4D M₀)) :=
            integral_mono (integrable_continuous_linkHaar4D G
              (continuous_abs.comp T_out.hE_f_cont)) (hint1.add hint2) htri_pt
        _ = (∫ W, T_in.z_half ^ 2 * |E_step_f W| ∂(linkHaar4D G (boxFull4D M₀))) +
              ∫ W, |∫ V, stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V
                ∂(linkHaar4D G (boxFull4D (2 * M₀)))| ∂(linkHaar4D G (boxFull4D M₀)) :=
            integral_add hint1 hint2
        _ = _ := by rw [integral_const_mul]
    have ht1 : T_in.z_half ^ 2 * (∫ W, |E_step_f W| ∂(linkHaar4D G (boxFull4D M₀))) ≤
        2 * δ_l1 * ((T_in.z_half * z_step) ^ 2 * Z_out_f) := by
      have h := mul_le_mul_of_nonneg_left hEs_f_l1 (pow_nonneg T_in.hz_half_pos.le 2)
      have hr0 : T_in.z_half ^ 2 * (2 * δ_l1 * (z_step ^ 2 * Z_out_f)) =
          2 * δ_l1 * ((T_in.z_half * z_step) ^ 2 * Z_out_f) := by ring
      linarith [hr0]
    have ht2 : (∫ W, |∫ V, stapledBlockKer G F.wilsonPlaq a_next V W * T_in.E_lf_f V
        ∂(linkHaar4D G (boxFull4D (2 * M₀)))| ∂(linkHaar4D G (boxFull4D M₀))) ≤
        2 * η_l1_in * (1 + 2 * δ_l1) * ((T_in.z_half * z_step) ^ 2 * Z_out_f) := by
      have h1 := hEp_f_l1.trans hEl_in_f
      have h2 := mul_le_mul_of_nonneg_left hZin_f_le
        (mul_nonneg (by positivity : 0 ≤ 2 * η_l1_in) (pow_nonneg T_in.hz_half_pos.le 2))
      have hr1 : 2 * η_l1_in * T_in.z_half ^ 2 * ((1 + 2 * δ_l1) * (z_step ^ 2 * Z_out_f)) =
          2 * η_l1_in * (1 + 2 * δ_l1) * ((T_in.z_half * z_step) ^ 2 * Z_out_f) := by ring
      have hr2 : 2 * η_l1_in * (T_in.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq T_in.β_eff
            T_in.c_rect (boxFull4D (2 * M₀))
            (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V')) =
          2 * η_l1_in * T_in.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq T_in.β_eff T_in.c_rect
            (boxFull4D (2 * M₀))
            (fun V' ↦ localPatchAction4D T_in.Φ_loc V' + T_in.R_wrap_f V') := by ring
      linarith [hr1, hr2]
    dsimp [T_out, η_l1_out]
    rw [hT_plaq]
    change (∫ V, |E_out_f V| ∂(linkHaar4D G (boxFull4D M₀))) ≤
      2 * (δ_l1 + η_l1_in * (1 + 2 * δ_l1)) * ((T_in.z_half * z_step) ^ 2 * Z_out_f)
    linarith

/-- **`UMST4b` (`weakenedInterface_firstCrossing_into_exitTube` — `Reading Log §56.1 (G9)`
    Continuity-Free Discrete First Crossing):**
    With **zero continuity assumption** on intermediate RG witnesses, any discrete step trajectory
    `(S_seq, β_seq)` starting from `wilsonTheory G F.continuous_wilsonPlaq β_bare` (`β_floor ≤
    β_bare`, `(3 / 2) * c₁ * Real.log 2 ≤ β_target - β_floor`) whose coupling drops by
    `[(1 / 2) * c₁ * Real.log 2, (3 / 2) * c₁ * Real.log 2]` whenever `β_target < β_seq k` hits a
    unique first-crossing index `k_star : ℕ` inside `ExitWindowAt β_floor β_target`, projects into
    `MandatoryCoverWrappingExitTube`, and preserves `swapDefect4D` at `2 ^ k_star * M₀` with zero
    error. -/
theorem weakenedInterface_firstCrossing_into_exitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect c₁ β_floor β_target β_bare : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁ : 0 < c₁)
    (hwin_width : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_bare_nn : 0 ≤ β_bare) (hβ_bare_fl : β_floor ≤ β_bare)
    (M₀ : ℕ) [NeZero M₀]
    (S_seq : ℕ → GradedBridgeReduction4D.SideTheory G)
    (β_seq a_seq : ℕ → ℝ)
    (hS0 : S_seq 0 = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)
    (hβ0 : β_seq 0 = β_bare)
    (hstep : ∀ k : ℕ, β_target < β_seq k →
      0 < a_seq k ∧
      S_seq (k + 1) =
        GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq (a_seq k) (S_seq k) ∧
      (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
      β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2)
    (hrec_at : ∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
      WeakenedStepRecordAt G F r₀ B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k) (β_seq k)) :
    ∃ (k_star : ℕ) (T_exit : CoupledL1SchurTheory G r₀ M₀),
      (∀ j < k_star, β_target < β_seq j) ∧
      ExitWindowAt β_floor β_target (β_seq k_star) ∧
      (k_star : ℝ) ≤ max 0 ((β_bare - β_target) / ((1 / 2 : ℝ) * c₁ * Real.log 2)) + 1 ∧
      T_exit.sideTheory = S_seq k_star ∧
      T_exit.s_plaq = F.wilsonPlaq ∧
      T_exit.β_eff = β_seq k_star ∧
      MandatoryCoverWrappingExitTube G r₀ (max (|β_floor|) (|β_target|)) C_rect B_Φ T_exit ∧
      swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) =
        GradedBridgeReduction4D.theoryDefect G T_exit.sideTheory M₀ := by
  classical
  set δ_lo : ℝ := (1 / 2 : ℝ) * c₁ * Real.log 2
  have hδ_lo_pos : 0 < δ_lo := by
    dsimp [δ_lo]
    exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hc₁) (Real.log_pos one_lt_two)
  have hdrift_ub : ∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
      β_seq k ≤ β_bare - (k : ℝ) * δ_lo := by
    intro k
    induction k with
    | zero => intro _; rw [hβ0, Nat.cast_zero, zero_mul, sub_zero]
    | succ k ih =>
      intro hall
      have hk_prev := ih (fun j hj ↦ hall j (Nat.lt_succ_of_lt hj))
      have hk_gt := hall k (Nat.lt_succ_self k)
      have hst := (hstep k hk_gt).2.2.1
      push_cast
      linarith
  have hex_cross : ∃ k : ℕ, β_seq k ≤ β_target := by
    by_contra hnone
    push Not at hnone
    let K : ℕ := Nat.ceil ((β_bare - β_target) / δ_lo) + 1
    have hK_gt : (β_bare - β_target) / δ_lo < (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith [Nat.le_ceil ((β_bare - β_target) / δ_lo)]
    have hm := (div_lt_iff₀ hδ_lo_pos).mp hK_gt
    have hub := hdrift_ub K (fun j _ ↦ hnone j)
    have hgt_K := hnone K
    linarith
  let k_star : ℕ := Nat.find hex_cross
  have hk_le : β_seq k_star ≤ β_target := Nat.find_spec hex_cross
  have hk_min : ∀ j < k_star, β_target < β_seq j := fun j hj ↦
    lt_of_not_ge (Nat.find_min hex_cross hj)
  have hk_win : ExitWindowAt β_floor β_target (β_seq k_star) := by
    refine ⟨?_, hk_le⟩
    rcases Nat.eq_zero_or_pos k_star with hk0 | hk_pos
    · rw [hk0, hβ0]; exact hβ_bare_fl
    · obtain ⟨m, hkm⟩ : ∃ m, k_star = m + 1 := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hm_lt : m < k_star := by omega
      have hm_gt : β_target < β_seq m := hk_min m hm_lt
      have hm_hi := (hstep m hm_gt).2.2.2
      rw [hkm]
      linarith
  have hk_bound : (k_star : ℝ) ≤ max 0 ((β_bare - β_target) / δ_lo) + 1 := by
    rcases Nat.eq_zero_or_pos k_star with hk0 | hk_pos
    · rw [hk0, Nat.cast_zero]; linarith [le_max_left (0 : ℝ) ((β_bare - β_target) / δ_lo)]
    · obtain ⟨m, hkm⟩ : ∃ m, k_star = m + 1 := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hm_lt_k : m < k_star := by omega
      have hm_gt : β_target < β_seq m := hk_min m hm_lt_k
      have hub_m := hdrift_ub m (fun j hj ↦ hk_min j (lt_trans hj hm_lt_k))
      have hm_le_div : (m : ℝ) ≤ (β_bare - β_target) / δ_lo := by
        rw [le_div_iff₀ hδ_lo_pos]
        linarith
      rw [hkm]
      push_cast
      linarith [le_max_right (0 : ℝ) ((β_bare - β_target) / δ_lo)]
  have hdef_inv : ∀ (k : ℕ), (∀ j < k, β_target < β_seq j) →
      ∀ (L : ℕ) [NeZero L],
        GradedBridgeReduction4D.theoryDefect G (S_seq k) L =
          swapDefect4D G F.wilsonPlaq β_bare (2 ^ k * L) := by
    intro k
    induction k with
    | zero =>
      intro _ L _
      rw [hS0, GradedBridgeReduction4D.theoryDefect_wilsonTheory G F.continuous_wilsonPlaq
        hβ_bare_nn L, pow_zero, one_mul]
    | succ k ih =>
      intro hall L _
      have hk_gt := hall k (Nat.lt_succ_self k)
      have hSk := (hstep k hk_gt).2.1
      rw [hSk, GradedBridgeReduction4D.theoryDefect_blockTheory G F.continuous_wilsonPlaq
        (a_seq k) (S_seq k) L, ih (fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)) (2 * L)]
      have hmul : 2 ^ k * (2 * L) = 2 ^ (k + 1) * L := by rw [pow_succ]; ring
      rw [hmul]
  have hrec_star := hrec_at k_star hk_min
  obtain ⟨T_exit, hT_S, hT_sp, hT_β, hT_tube⟩ :=
    (weakenedStepRecord_base_and_tube_projection G F hr₀
      (B_Φ := B_Φ) (C_rect := C_rect) (η_rw := 1 / 2560) (η_l1 := 1 / 5120)
      (β_floor := β_floor) (β_target := β_target)
      hBΦ hCr (by norm_num) (by norm_num) M₀).2.1
      le_rfl le_rfl (S_seq k_star) (β_seq k_star) hrec_star hk_win
  refine ⟨k_star, T_exit, hk_min, hk_win, hk_bound, hT_S, hT_sp, hT_β, hT_tube, ?_⟩
  rw [hT_S, hdef_inv k_star hk_min M₀]

/-- **`UMST4c` (`unimodal_weakenedInterface_unboundedCold_weld`):**
    Welds `[SimplyConnectedSpace G]`, `(UM*)` (`UnimodalOnCover (MonoidHom.id G) F.wilsonPlaq`),
    continuity-free weakened-interface trajectories (`UMST4b`), `CSXD3c` + `IMCS3d` dressed
    heat-bath Poincaré coldness across `[β_floor, β_target]`, and `CubicColdBoxEquivalence4D`
    (`CCE3`/`CCE4`), accompanied by unconditional positive certification on `SU(2)` & `SU(3)` and
    two-sided negative guards on `SO(3)` (`¬ SimplyConnectedSpace`) and `SU(5)`
    (`¬ UnimodalOnCover`). -/
theorem unimodal_weakenedInterface_unboundedCold_weld
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hum : UnimodalOnCover (MonoidHom.id G) F.wilsonPlaq)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {r_chart B_Φ C_rect c₁ β_floor β_target B_start γ₀ : ℝ}
    (hr_pos : 0 < r_chart)
    (hr_chart : r_chart ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁ : 0 < c₁)
    (hwin_width : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_fl_nn : 0 ≤ β_floor) (hγ₀_nn : 0 ≤ γ₀)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (d : ℝ) * β_target + 12 * (d : ℝ) * C_rect + B_Φ) * (M₀ : ℝ) ^ 3) ≤
      (M₀ : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (d : ℝ) * β_target + 12 * (d : ℝ) * C_rect + B_Φ) * (M₀ : ℝ) ^ 3) /
      (M₀ : ℝ) ≤ γ₀)
    (htraj : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ (S_seq : ℕ → GradedBridgeReduction4D.SideTheory G) (β_seq a_seq : ℕ → ℝ),
        S_seq 0 = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare ∧
        β_seq 0 = β_bare ∧
        (∀ k : ℕ, β_target < β_seq k →
          0 < a_seq k ∧
          S_seq (k + 1) =
            GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq (a_seq k) (S_seq k) ∧
          (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
          β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2) ∧
        (∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
          WeakenedStepRecordAt G F r₀ B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k) (β_seq k)))
    (hpoinc_win : ∀ (β c_r : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ),
      ExitWindowAt β_floor β_target β → |c_r| ≤ C_rect →
      Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
          Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ₀ * gibbsVar (probHaar G)
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f ≤
            heatBathDirichlet (probHaar G)
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
          Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ₀ * gibbsVar (probHaar G)
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f ≤
            heatBathDirichlet (probHaar G)
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f)) :
    (∀ g : G, faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F) r_chart →
      ¬ IsLocalMax F.wilsonPlaq g) ∧
    (∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ k_star : ℕ,
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 ∧
        cubicDefect G F.rep β_bare (8 * (2 ^ k_star * M₀)) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G F.rep) ∧
    SimplyConnectedSpace (SUNGroup 2) ∧
    SimplyConnectedSpace (SUNGroup 3) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    ¬ UnimodalOnCover (MonoidHom.id (SUNGroup 5))
        (sunFaithfulGaugeCarrier 5 (by decide)).wilsonPlaq := by
  have hext_nomax :=
    (unimodal_faithful_exterior_peierls_and_cell_prob_le G F hum hr_pos hr_chart).1
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hM₀_real_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
  have hs_conj : ∀ h x : G, F.wilsonPlaq (h * x * h⁻¹) = F.wilsonPlaq x :=
    fun h x ↦ charPlaq_conj G F.rep h x
  have hcold_at : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ k_star : ℕ,
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 ∧
        cubicDefect G F.rep β_bare (8 * (2 ^ k_star * M₀)) ≤ 1 / 120 := by
    intro β_bare hβ_ge
    have hβ_fl : β_floor ≤ β_bare := (le_max_right _ _).trans hβ_ge
    have hβ_nn : 0 ≤ β_bare := hβ_fl_nn.trans hβ_fl
    obtain ⟨S_seq, β_seq, a_seq, hS0, hβ0, hstep, hrec_at⟩ := htraj β_bare hβ_ge
    obtain ⟨k_star, T_exit, _, hk_win, _, _, hT_sp, hT_β, hT_tube, hsw_eq⟩ :=
      weakenedInterface_firstCrossing_into_exitTube G F hr₀ hBΦ hCr hc₁ hwin_width
        hβ_nn hβ_fl M₀ S_seq β_seq a_seq hS0 hβ0 hstep hrec_at
    have hwin_T : ExitWindowAt β_floor β_target T_exit.β_eff := hT_β.symm ▸ hk_win
    have hclose := (inGeneralAmplitudeCoupledTube_to_mandatoryCoverWrappingExitTube G F r₀
      (β_lo := 0) (β_hi := max (|β_floor|) (|β_target|)) le_rfl hCr hBΦ M₀).2.1 T_exit hT_tube
    rw [hT_sp] at hclose
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hpoinc_win T_exit.β_eff T_exit.c_rect T_exit.Φ_loc
      hwin_T hT_tube.hrect_bd T_exit.hΦ_cont T_exit.hΦ_gi hT_tube.hΦ_bd
    have hβT_nn : 0 ≤ T_exit.β_eff := hβ_fl_nn.trans hwin_T.1
    have hβT_abs : |T_exit.β_eff| ≤ β_target := by rw [abs_of_nonneg hβT_nn]; exact hwin_T.2
    have hlog_mono :
        Real.log (Real.exp 1 + (r₀ : ℝ) *
          (6 * (d : ℝ) * |T_exit.β_eff| + 12 * (d : ℝ) * |T_exit.c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) ≤
        Real.log (Real.exp 1 + (r₀ : ℝ) *
          (6 * (d : ℝ) * β_target + 12 * (d : ℝ) * C_rect + B_Φ) * (M₀ : ℝ) ^ 3) := by
      refine Real.log_le_log ?_ ?_
      · have hnn : 0 ≤ (r₀ : ℝ) *
            (6 * (d : ℝ) * |T_exit.β_eff| + 12 * (d : ℝ) * |T_exit.c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3 := by positivity
        linarith [Real.exp_pos 1]
      · have hsum_le : 6 * (d : ℝ) * |T_exit.β_eff| + 12 * (d : ℝ) * |T_exit.c_rect| + B_Φ ≤
            6 * (d : ℝ) * β_target + 12 * (d : ℝ) * C_rect + B_Φ :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hβT_abs (by positivity : 0 ≤ 6 * (d : ℝ)))
              (mul_le_mul_of_nonneg_left hT_tube.hrect_bd (by positivity : 0 ≤ 12 * (d : ℝ))))
            (le_refl B_Φ)
        have hmul_le := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg r₀))
          (by positivity : 0 ≤ (M₀ : ℝ) ^ 3)
        linarith
    have hc500 : 0 ≤ 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) := by positivity
    have hc1000 : 0 ≤ 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) := by positivity
    have hlen_T : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 + (r₀ : ℝ) *
          (6 * (d : ℝ) * |T_exit.β_eff| + 12 * (d : ℝ) * |T_exit.c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) ≤
        (M₀ : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_mono hc500).trans hlen
    have hgap_T : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 + (r₀ : ℝ) *
          (6 * (d : ℝ) * |T_exit.β_eff| + 12 * (d : ℝ) * |T_exit.c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) /
        (M₀ : ℝ) ≤ γ₀ :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_mono hc1000) hM₀_real_pos.le).trans hgap_scale
    have hdr_le := dressedCutMid_lazyHeatBath_cold_of_gap hr₀ F.continuous_wilsonPlaq hs_conj
      (abs_charPlaq_le_dim G F.rep) T_exit.β_eff T_exit.c_rect T_exit.hΦ_cont T_exit.hΦ_gi
      hT_tube.hΦ_bd hγ₀_nn hlen_T hgap_T hpoinc_h hpoinc_f
    have hsw_bar : swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 := by
      rw [hsw_eq]
      linarith [(abs_le.mp hclose).2, (abs_le.mp hdr_le).2]
    have hN_pos : 0 < 2 ^ k_star * M₀ := Nat.mul_pos (pow_pos two_pos k_star) hM₀_pos
    have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G F.rep hβ_nn hN_pos
      (hplaq ▸ hsw_bar)).1
    exact ⟨k_star, hsw_bar, hcub⟩
  have hunb_sw : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
    intro B
    let β_pick := max B (max B_start β_floor)
    obtain ⟨k_star, hsw_bar, _⟩ := hcold_at β_pick (le_max_right _ _)
    exact ⟨β_pick, le_max_left _ _, 2 ^ k_star * M₀,
      Nat.mul_pos (pow_pos two_pos k_star) hM₀_pos, hsw_bar⟩
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hunb_cub : UnboundedCold (cubicDefect G F.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G F.rep).mpr (hplaq ▸ hunb_sw)
  exact ⟨hext_nomax, hcold_at, hunb_sw, hunb_cub,
    instSimplyConnectedSpaceSUNGroup 2, instSimplyConnectedSpaceSUNGroup 3,
    so3_not_simplyConnectedSpace_and_guard_refusal.1,
    (sun_ge5_three_distinct_strict_localMax 5 le_rfl).2.2.2.2.2.2.2⟩

end UMST34Scope

end

end Aperanton.UnimodalCoverAndWeakenedStepTransition4D
