/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
import Aperanton.UVTwistedStapledTwoLoopIncrement4D
import Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
import Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.ColdSetStructure4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.AllTwentySimpleFamiliesComplete4D
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

/-!
# Sharpness-Zero Tilt Obstruction, Odd-Seam Fibre Vortex Excess Derivative, Two-Sided First-Weight
# Variance Sandwich, Free-Landing Crossover Carrying, and Two-Phase Bulk Coexistence Foil

Backed by deterministic C micro-PoCs poc5_s2_cold_tilt_commutator_and_beds.c,
poc6_su5_coexistence_foil_exact_vs_freelanding.c, and
poc7_oddseam_casimir_tilt_and_freelanding.c, and staked prior to authoring in STAKES.md Section 6:

1. **Unconditional sharpness-zero tilt identities and t = 1 endpoint obstruction**:
   `remHalf_and_remFull_sharpness_zero_eq`, `tiltDefect_sharpness_zero_eq`, and
   `stapledStepBound_sharpness_zero_forces_fineDefect_le`.
2. **Unconditional odd-seam fine-coupling Leibniz derivative and fibre vortex excess integral**:
   `twCondFluctExpect`, `fibreVortexExcessAction`, `hasDerivAt_twPolymerRem_fineCoupling`, and
   `twPolymerRem_sub_polymerRem_shift_eq_fibreVortexIntegral`.
3. **Unconditional reverse first-weight + full-box variance lower bound and two-sided ymExpect4D
   first-weight discharge of S1**:
   `tiltedExpect4D_slope_ge_of_firstWeight_and_fullVar`,
   `stapledReverseBoundAtCold_of_firstWeight_and_fullVar`, and
   `uvColdTiltTwoLoopSandwichAbove_of_firstWeight_and_singleBoxVar`.
   What the hypotheses of that reduction ask of the single-box variances (Section 3b):
   `swapDefect4D_double_add_halfVar_le_of_firstWeight` (the bound `v` of the variance of the
   half-box remainder is at most the fall of the swap defect from the box at `b` to the
   doubled box at `β`), `swapDefect4D_add_half_fullVar_le_double_of_firstWeight` (half the
   bound of the variance of the full-box remainder is at most the rise of the swap defect),
   `halfVar_le_bar_of_firstWeight_at_lastCold` (at a last cold coupling: at most `1 / 80`) and
   `fullVar_le_two_bar_of_firstWeight_at_lastCold_double` (at most `1 / 40`).  The variance of
   the remainder is the variance of its sum over the whole box: the reduction is met only
   where that sum varies by at most these two numbers; root 955 states the step with the
   difference `2 Var_half - Var_full` (`tiltCurvature`) in its place.
4. **Free-landing S2 crossover carrying across all simply-connected compact simple Lie groups and
   all 20 universal covers**:
   `FreeLandingCompactWindowColdTiltCarryHyp`, `freeLandingCarry_of_exactLandingCarry`,
   `uvEntrance_of_freeLanding_coldTilt_carry`,
   `simplyConnected_twoStage_freeLanding_unboundedCold_hasymp_and_clayComplete4D`,
   `su2_twoStage_241_freeLanding_unboundedCold_hasymp_and_clayComplete4D`, and
   `all20_universalCover_freeLanding_unboundedCold_and_transmutation`.
5. **Two-phase bulk coexistence foil refuting exact-landing S2 while satisfying InterfaceICrit,
   UnboundedCold, ColdGainOn, and free-landing S2, paired with the SU(N) center-trace dichotomy**:
   `twoPhaseCoexistenceDefect`, `interfaceICrit_twoPhaseCoexistenceDefect`,
   `twoPhaseCoexistenceDefect_at_bulk_eq_log_two_gt_bar80`,
   `twoPhaseCoexistence_unboundedCold_coldGainOn_and_refutes_exactLanding`, and
   `sun_center_trace_sign_dichotomy`.

## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/swarm_unb_20261208`,
file `FreeLandingColdCrossoverAndBulkCoexistenceFoil4D.lean`.  Refined in place on 2026-12-14:
the four statements of Section 3b and one import line (root 955's module).
-/

set_option autoImplicit false

namespace Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.Psychrotes
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D (tiltCurvature
  tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature)

noncomputable section

local instance instNeZeroTwoMulFLCF (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMulFLCF (k M : ℕ) [NeZero M] : NeZero (2 ^ k * M) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne M)⟩

/-! ## Section 1. Sharpness-zero tilt identities and t = 1 endpoint obstruction -/

/-- Exact closed-form formulas for `remHalf` and `remFull` at sharpness `a = 0`: the fine lattice
    decouples to its constant partition function logarithm minus the coarse Wilson action at `b`. -/
theorem remHalf_and_remFull_sharpness_zero_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β b : ℝ) (L : ℕ) [NeZero L] :
    (∀ V : Link4D (boxHalf4D L) → G,
      remHalf G s 0 β b L V =
        Real.log (wilsonPartition4D G s β (boxHalf4D (2 * L))) - wilsonAction4D s b V) ∧
    (∀ W : Link4D (boxFull4D L) → G,
      remFull G s 0 β b L W =
        Real.log (wilsonPartition4D G s β (boxFull4D (2 * L))) - wilsonAction4D s b W) := by
  refine ⟨fun V ↦ ?_, fun W ↦ ?_⟩
  · unfold remHalf polymerRem decoration wilsonBoltzmann4D
    rw [coarseBoltzmann4D_stapled_zero G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s β V,
      Real.log_div (wilsonPartition4D_pos G hs β (boxHalf4D (2 * L))).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  · unfold remFull polymerRem decoration wilsonBoltzmann4D
    rw [coarseBoltzmann4D_stapled_zero G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s β W,
      Real.log_div (wilsonPartition4D_pos G hs β (boxFull4D (2 * L))).ne' (Real.exp_pos _).ne',
      Real.log_exp]

private lemma tiltedPartition4D_sharpness_zero_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β b t : ℝ) :
    Real.log (tiltedPartition4D G s b
        (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b) t) =
      t * Real.log (wilsonPartition4D G s β Nf) +
        Real.log (wilsonPartition4D G s ((1 - t) * b) Nc) := by
  have hrem : ∀ V : Link4D Nc → G,
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b V =
        Real.log (wilsonPartition4D G s β Nf) - wilsonAction4D s b V := fun V ↦ by
    unfold polymerRem decoration wilsonBoltzmann4D
    rw [coarseBoltzmann4D_stapled_zero G (Nf := Nf) (Nc := Nc) s β V,
      Real.log_div (wilsonPartition4D_pos G hs β Nf).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hboltz : (fun V : Link4D Nc → G ↦
      tiltedBoltzmann4D G s b
        (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b) t V) =
      fun V ↦ Real.exp (t * Real.log (wilsonPartition4D G s β Nf)) *
        wilsonBoltzmann4D s ((1 - t) * b) V := by
    funext V
    unfold tiltedBoltzmann4D wilsonBoltzmann4D wilsonAction4D
    rw [hrem V, ← Real.exp_add]
    congr 1
    unfold wilsonAction4D
    ring
  have hpart : tiltedPartition4D G s b
        (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b) t =
      Real.exp (t * Real.log (wilsonPartition4D G s β Nf)) *
        wilsonPartition4D G s ((1 - t) * b) Nc := by
    unfold tiltedPartition4D
    rw [hboltz, integral_const_mul]
    rfl
  rw [hpart,
    Real.log_mul (Real.exp_pos _).ne' (wilsonPartition4D_pos G hs ((1 - t) * b) Nc).ne',
    Real.log_exp]

/-- At sharpness `a = 0`, `tiltDefect G s 0 beta b L t` equals the convex-rescaled combination
    `t * swapDefect4D G s beta (2 * L) + swapDefect4D G s ((1 - t) * b) L` for every `t in [0, 1]`
    and nonnegative `beta, b`. -/
theorem tiltDefect_sharpness_zero_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (L : ℕ) [NeZero L] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tiltDefect G s 0 β b L t =
      t * swapDefect4D G s β (2 * L) + swapDefect4D G s ((1 - t) * b) L := by
  have hL : 0 < L := NeZero.pos L
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have h1tb : 0 ≤ (1 - t) * b := mul_nonneg (sub_nonneg.mpr ht.2) hb
  unfold tiltDefect remHalf remFull
  rw [tiltedPartition4D_sharpness_zero_eq (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs β b t,
    tiltedPartition4D_sharpness_zero_eq (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs β b t,
    tiltedPartition4D_sharpness_zero_eq (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs β b 0,
    tiltedPartition4D_sharpness_zero_eq (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs β b 0,
    sub_zero, one_mul,
    swapDefect4D_of_nonneg G s hb hL,
    swapDefect4D_of_nonneg G s hβ h2L,
    swapDefect4D_of_nonneg G s h1tb hL]
  ring

private lemma integral_plaqSum_haar_eq_card_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hgt : ∀ p : Plaquette4D N, 1 < N p.2.1.2)
    {s : G → ℝ} (hs : Continuous s) :
    ∫ V : Link4D N → G, plaqSum s V ∂(linkHaar4D G N) =
      (Fintype.card (Site4D N) : ℝ) *
        (Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} : ℝ) *
        ∫ g : G, s g ∂(probHaar G) := by
  have hsum : (∫ V : Link4D N → G, plaqSum s V ∂(linkHaar4D G N)) =
      ∑ p : Plaquette4D N, ∫ V : Link4D N → G, s (plaquetteHolonomy4D V p) ∂(linkHaar4D G N) := by
    unfold plaqSum
    exact integral_finsetSum Finset.univ fun p _ ↦
      integrable_continuous_linkHaar4D G (hs.comp (continuous_plaquetteHolonomy4D G p))
  rw [hsum]
  have hcongr : (∑ p : Plaquette4D N,
        ∫ V : Link4D N → G, s (plaquetteHolonomy4D V p) ∂(linkHaar4D G N)) =
      ∑ _p : Plaquette4D N, ∫ g : G, s g ∂(probHaar G) :=
    Finset.sum_congr rfl fun p _ ↦ integral_plaquette_eq_integral_haar hs p (hgt p)
  rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (Plaquette4D N) =
      Fintype.card (Site4D N) * Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} :=
    Fintype.card_prod _ _
  rw [hcard]
  push_cast
  ring

/-- Universal sharpness-zero endpoint identity (`poc5` Bed 1): for **every** compact group `G`,
    every continuous `s`, every `0 <= beta`, every `b : R`, and every `L >= 1` (`[NeZero L]`),
    `tiltSlope G s 0 beta b L 1 = swapDefect4D G s beta (2 * L)` (the Haar plaquette means cancel
    via `2 * 8 L^4 - 16 L^4 = 0` without even needing `integral s = 0`), so any global
    `StapledStepBound G s 0 b beta eps L` forces `swapDefect4D G s beta (2 * L) <= eps`. -/
theorem stapledStepBound_sharpness_zero_forces_fineDefect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) (L : ℕ) [NeZero L] :
    tiltSlope G s 0 β b L 1 = swapDefect4D G s β (2 * L) ∧
    (∀ {ε : ℝ}, StapledStepBound G s 0 b β ε L → swapDefect4D G s β (2 * L) ≤ ε) := by
  have hL : 0 < L := NeZero.pos L
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  obtain ⟨hrem_h, hrem_f⟩ := remHalf_and_remFull_sharpness_zero_eq hs β b L
  set Zh := wilsonPartition4D G s β (boxHalf4D (2 * L))
  set Zf := wilsonPartition4D G s β (boxFull4D (2 * L))
  have hZh_pos : 0 < Zh := wilsonPartition4D_pos G hs β (boxHalf4D (2 * L))
  have hZf_pos : 0 < Zf := wilsonPartition4D_pos G hs β (boxFull4D (2 * L))
  have : IsProbabilityMeasure (linkHaar4D G (boxHalf4D L)) := by
    unfold linkHaar4D; infer_instance
  have : IsProbabilityMeasure (linkHaar4D G (boxFull4D L)) := by
    unfold linkHaar4D; infer_instance
  have htb_h : ∀ V : Link4D (boxHalf4D L) → G,
      tiltedBoltzmann4D G s b (remHalf G s 0 β b L) 1 V = Zh := fun V ↦ by
    unfold tiltedBoltzmann4D
    rw [hrem_h V, one_mul, add_sub_cancel, Real.exp_log hZh_pos]
  have htb_f : ∀ W : Link4D (boxFull4D L) → G,
      tiltedBoltzmann4D G s b (remFull G s 0 β b L) 1 W = Zf := fun W ↦ by
    unfold tiltedBoltzmann4D
    rw [hrem_f W, one_mul, add_sub_cancel, Real.exp_log hZf_pos]
  have htp_h : tiltedPartition4D G s b (remHalf G s 0 β b L) 1 = Zh := by
    unfold tiltedPartition4D
    simp only [htb_h, integral_const, probReal_univ, one_smul]
  have htp_f : tiltedPartition4D G s b (remFull G s 0 β b L) 1 = Zf := by
    unfold tiltedPartition4D
    simp only [htb_f, integral_const, probReal_univ, one_smul]
  have hgt_h : ∀ p : Plaquette4D (boxHalf4D L), 1 < boxHalf4D L p.2.1.2 := by
    rintro ⟨_, ⟨⟨μ, ν⟩, hμν⟩⟩
    have hν : ν ≠ 0 := (lt_of_le_of_lt (Fin.zero_le μ) hμν).ne'
    fin_cases ν
    · exact absurd rfl hν
    · simp [boxHalf4D]; omega
    · simp [boxHalf4D]; omega
    · simp [boxHalf4D]; omega
  have hgt_f : ∀ p : Plaquette4D (boxFull4D L), 1 < boxFull4D L p.2.1.2 := by
    rintro ⟨_, ⟨⟨μ, ν⟩, hμν⟩⟩
    fin_cases ν <;> { simp [boxFull4D]; omega }
  have hexp_h : tiltedExpect4D G s b (remHalf G s 0 β b L) 1 (remHalf G s 0 β b L) =
      Real.log Zh -
        b * ∫ V : Link4D (boxHalf4D L) → G, plaqSum s V ∂(linkHaar4D G (boxHalf4D L)) := by
    unfold tiltedExpect4D
    rw [htp_h]
    have hfun : (fun V : Link4D (boxHalf4D L) → G ↦
        tiltedBoltzmann4D G s b (remHalf G s 0 β b L) 1 V * remHalf G s 0 β b L V) =
        fun V ↦ Zh * (Real.log Zh - b * plaqSum s V) := by
      funext V; rw [htb_h V, hrem_h V]; unfold wilsonAction4D; rfl
    rw [hfun, integral_const_mul, mul_div_cancel_left₀ _ hZh_pos.ne']
    have hi1 : Integrable (fun _ : Link4D (boxHalf4D L) → G ↦ Real.log Zh)
        (linkHaar4D G (boxHalf4D L)) :=
      integrable_const (μ := linkHaar4D G (boxHalf4D L)) (Real.log Zh)
    have hi2 : Integrable (fun V : Link4D (boxHalf4D L) → G ↦ b * plaqSum s V)
        (linkHaar4D G (boxHalf4D L)) :=
      integrable_continuous_linkHaar4D G
        (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          hs.comp (continuous_plaquetteHolonomy4D G p)))
    rw [integral_sub hi1 hi2, integral_const, probReal_univ, one_smul, integral_const_mul]
  have hexp_f : tiltedExpect4D G s b (remFull G s 0 β b L) 1 (remFull G s 0 β b L) =
      Real.log Zf -
        b * ∫ W : Link4D (boxFull4D L) → G, plaqSum s W ∂(linkHaar4D G (boxFull4D L)) := by
    unfold tiltedExpect4D
    rw [htp_f]
    have hfun : (fun W : Link4D (boxFull4D L) → G ↦
        tiltedBoltzmann4D G s b (remFull G s 0 β b L) 1 W * remFull G s 0 β b L W) =
        fun W ↦ Zf * (Real.log Zf - b * plaqSum s W) := by
      funext W; rw [htb_f W, hrem_f W]; unfold wilsonAction4D; rfl
    rw [hfun, integral_const_mul, mul_div_cancel_left₀ _ hZf_pos.ne']
    have hi1 : Integrable (fun _ : Link4D (boxFull4D L) → G ↦ Real.log Zf)
        (linkHaar4D G (boxFull4D L)) :=
      integrable_const (μ := linkHaar4D G (boxFull4D L)) (Real.log Zf)
    have hi2 : Integrable (fun W : Link4D (boxFull4D L) → G ↦ b * plaqSum s W)
        (linkHaar4D G (boxFull4D L)) :=
      integrable_continuous_linkHaar4D G
        (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          hs.comp (continuous_plaquetteHolonomy4D G p)))
    rw [integral_sub hi1 hi2, integral_const, probReal_univ, one_smul, integral_const_mul]
  have hsl : tiltSlope G s 0 β b L 1 = swapDefect4D G s β (2 * L) := by
    unfold tiltSlope
    rw [hexp_h, hexp_f,
      integral_plaqSum_haar_eq_card_mul hgt_h hs,
      integral_plaqSum_haar_eq_card_mul hgt_f hs,
      card_site4D_half L, card_site4D_full L,
      swapDefect4D_of_nonneg G s hβ h2L]
    push_cast
    ring
  exact ⟨hsl, fun hsb ↦ hsl ▸ hsb 1 (Set.right_mem_Icc.mpr zero_le_one)⟩

/-! ## Section 2. Odd-seam fine-coupling Leibniz derivative and fibre vortex excess integral -/

/-- Odd-seam twisted conditional fine expectation given coarse field `V` under `stapledBlockKer`. -/
def twCondFluctExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (z : Fin 4 → G) (F : (Link4D Nf → G) → ℝ)
    (V : Link4D Nc → G) : ℝ :=
  (∫ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        twBoltzmann s β (oddSeamTwist z) U * F U ∂(linkHaar4D G Nf)) /
    twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V

/-- Conditional fine-fibre vortex excess action given coarse configuration `V`: the difference
    between the untwisted conditional fine action expectation and the odd-seam twisted conditional
    fine action expectation. -/
def fibreVortexExcessAction
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) : ℝ :=
  condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (plaqSum s) V -
    twCondFluctExpect G (Nf := Nf) (Nc := Nc) s a β z (twPlaqSum s (oddSeamTwist z)) V

private lemma continuous_twPlaqSum_flcf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (ζ : Plaquette4D N → G) :
    Continuous (twPlaqSum s ζ) := by
  unfold twPlaqSum
  exact continuous_finsetSum Finset.univ fun p _ ↦
    hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

private lemma twCoarseBoltzmann4D_pos_flcf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) :
    0 < twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  let f : (Link4D Nf → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β (oddSeamTwist z) U
  have hf_c : Continuous f :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)).mul
      (continuous_twBoltzmann G hs β (oddSeamTwist z))
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
  have hle := integral_mono (μ := linkHaar4D G Nf)
    (integrable_const (μ := linkHaar4D G Nf) _)
    (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun U ↦ hmin (Set.mem_univ U))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le
    (mul_pos (stapledBlockKer_pos G hs a U₀ V) (twBoltzmann_pos s β (oddSeamTwist z) U₀)) hle

/-- Exact Leibniz derivative of `twPolymerRem` with respect to the fine coupling `beta` (`poc7`
    Test A): `(d / d beta) twPolymerRem(a, beta, b, z, V)` equals
    `twCondFluctExpect(a, beta, z, twPlaqSum(s, oddSeamTwist z), V)`. -/
theorem hasDerivAt_twPolymerRem_fineCoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) :
    HasDerivAt (fun β' : ℝ ↦ twPolymerRem G (Nf := Nf) (Nc := Nc) s a β' b z V)
      (twCondFluctExpect G (Nf := Nf) (Nc := Nc) s a β z
        (twPlaqSum s (oddSeamTwist z)) V) β := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  set ζ : Plaquette4D Nf → G := oddSeamTwist z
  have hKc : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)
  have hSc : Continuous (twPlaqSum s ζ) := continuous_twPlaqSum_flcf hs ζ
  obtain ⟨K₀, hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hSc.continuousOn
  set Km : ℝ := max K₀ 0
  set Bm : ℝ := max B₀ 0
  have hK_bd : ∀ U : Link4D Nf → G, |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V| ≤ Km :=
    fun U ↦ by
      have h1 := hK₀ U (Set.mem_univ U)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left K₀ 0)
  have hB_bd : ∀ U : Link4D Nf → G, |twPlaqSum s ζ U| ≤ Bm := fun U ↦ by
    have h1 := hB₀ U (Set.mem_univ U)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left B₀ 0)
  have h_bound : ∀ᵐ U ∂(linkHaar4D G Nf), ∀ β' ∈ Metric.ball β 1,
      ‖stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β' ζ U *
          twPlaqSum s ζ U‖ ≤ Km * Real.exp ((|β| + 1) * Bm) * Bm := by
    refine Eventually.of_forall fun U β' hβ' ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hβ'
    have hβ1 : |β'| ≤ |β| + 1 := by linarith [abs_sub_abs_le_abs_sub β' β]
    have hSU := hB_bd U
    have hKU := hK_bd U
    have hexp : twBoltzmann s β' ζ U ≤ Real.exp ((|β| + 1) * Bm) := by
      unfold twBoltzmann
      apply Real.exp_le_exp.mpr
      change β' * twPlaqSum s ζ U ≤ (|β| + 1) * Bm
      calc β' * twPlaqSum s ζ U ≤ |β' * twPlaqSum s ζ U| := le_abs_self _
        _ = |β'| * |twPlaqSum s ζ U| := abs_mul _ _
        _ ≤ (|β| + 1) * Bm := mul_le_mul hβ1 hSU (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (twBoltzmann_pos s β' ζ U)]
    have h1 : |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V| * twBoltzmann s β' ζ U ≤
        Km * Real.exp ((|β| + 1) * Bm) :=
      mul_le_mul hKU hexp (twBoltzmann_pos s β' ζ U).le (le_max_right K₀ 0)
    exact mul_le_mul h1 hSU (abs_nonneg _) (mul_nonneg (le_max_right K₀ 0) (Real.exp_pos _).le)
  have h_diff : ∀ᵐ U ∂(linkHaar4D G Nf), ∀ β' ∈ Metric.ball β 1,
      HasDerivAt (fun x : ℝ ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s x ζ U)
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β' ζ U *
          twPlaqSum s ζ U) β' := by
    refine Eventually.of_forall fun U β' _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ x * twPlaqSum s ζ U) (twPlaqSum s ζ U) β' := by
      simpa using (hasDerivAt_id β').mul_const (twPlaqSum s ζ U)
    have h2 : HasDerivAt (fun x : ℝ ↦ twBoltzmann s x ζ U)
        (twBoltzmann s β' ζ U * twPlaqSum s ζ U) β' := by
      unfold twBoltzmann twPlaqSum at h1 ⊢
      exact h1.exp
    simpa [mul_assoc] using h2.const_mul (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
  have hcb_deriv : HasDerivAt
      (fun β' : ℝ ↦ twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β' z V)
      (∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β ζ U *
          twPlaqSum s ζ U ∂(linkHaar4D G Nf)) β :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G Nf)
      (F := fun (β' : ℝ) (U : Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β' ζ U)
      (F' := fun (β' : ℝ) (U : Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β' ζ U *
          twPlaqSum s ζ U)
      (x₀ := β) (bound := fun _ ↦ Km * Real.exp ((|β| + 1) * Bm) * Bm)
      (Metric.ball_mem_nhds β one_pos)
      (Eventually.of_forall fun β' ↦
        (hKc.mul (continuous_twBoltzmann G hs β' ζ)).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G (hKc.mul (continuous_twBoltzmann G hs β ζ)))
      ((hKc.mul (continuous_twBoltzmann G hs β ζ)).mul hSc).aestronglyMeasurable
      h_bound (integrable_const (μ := linkHaar4D G Nf) _) h_diff).2
  have hcb_pos := twCoarseBoltzmann4D_pos_flcf (Nf := Nf) (Nc := Nc) hs a β z V
  have hlog := (hcb_deriv.log hcb_pos.ne').sub_const
    (Real.log (twBoltzmann s b (timeTwist (0 : ZMod (Nc 0)) z) V))
  have heq_fn : (fun β' : ℝ ↦
      Real.log (twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β' z V) -
        Real.log (twBoltzmann s b (timeTwist (0 : ZMod (Nc 0)) z) V)) =
      fun β' ↦ twPolymerRem G (Nf := Nf) (Nc := Nc) s a β' b z V := by
    funext β'
    unfold twPolymerRem twDecoration
    rw [Real.log_div (twCoarseBoltzmann4D_pos_flcf hs a β' z V).ne'
      (twBoltzmann_pos s b (timeTwist (0 : ZMod (Nc 0)) z) V).ne']
  rw [heq_fn] at hlog
  exact hlog

/-- Exact `[b, b + delta]` fine-coupling split of `twPolymerRem - polymerRem` (`poc7` Test A) into
    its same-coupling `(b, Nf) -> (b, Nc)` RG decimation value minus the integral of
    `fibreVortexExcessAction`, together with degenerate checks at `z = 1` and `a = 0`. -/
theorem twPolymerRem_sub_polymerRem_shift_eq_fibreVortexIntegral
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a b δ : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) :
    (twPolymerRem G (Nf := Nf) (Nc := Nc) s a (b + δ) b z V -
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s (b + δ) b V) =
      (twPolymerRem G (Nf := Nf) (Nc := Nc) s a b b z V -
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s b b V) -
        ∫ β' in b..(b + δ),
          fibreVortexExcessAction G (Nf := Nf) (Nc := Nc) s a β' z V ∧
    (∀ β' : ℝ, fibreVortexExcessAction G (Nf := Nf) (Nc := Nc) s a β' 1 V = 0) := by
  have hodd1 : (oddSeamTwist (1 : Fin 4 → G) : Plaquette4D Nf → G) = 1 := by
    funext p
    unfold oddSeamTwist
    split_ifs <;> rfl
  have htw1 : (timeTwist (0 : ZMod (Nc 0)) (1 : Fin 4 → G) : Plaquette4D Nc → G) = 1 := by
    funext p
    exact timeTwist_one (0 : ZMod (Nc 0)) p
  have hplaq1 :
      (twPlaqSum s (oddSeamTwist (Nf := Nf) (1 : Fin 4 → G)) : (Link4D Nf → G) → ℝ) =
        plaqSum s := by
    funext U
    rw [hodd1]
    unfold twPlaqSum plaqSum
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.one_apply, one_mul]
  have hcb1 : ∀ β' : ℝ,
      twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β' 1 V =
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' V := fun β' ↦ by
    unfold twCoarseBoltzmann4D coarseBoltzmann4D
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [hodd1, twBoltzmann_one]
  have hcond1 : ∀ β' : ℝ,
      twCondFluctExpect G (Nf := Nf) (Nc := Nc) s a β' 1
          (twPlaqSum s (oddSeamTwist 1)) V =
        condFluctExpect G (Nf := Nf) (Nc := Nc) s a β' (plaqSum s) V := fun β' ↦ by
    unfold twCondFluctExpect condFluctExpect
    rw [hcb1 β', hplaq1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [hodd1, twBoltzmann_one]
  have hrem1 : ∀ β' : ℝ,
      twPolymerRem G (Nf := Nf) (Nc := Nc) s a β' b 1 V =
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V := fun β' ↦ by
    unfold twPolymerRem twDecoration polymerRem decoration
    rw [hcb1 β', htw1, twBoltzmann_one]
  have hderiv_diff : ∀ β' : ℝ,
      HasDerivAt
        (fun x : ℝ ↦ twPolymerRem G (Nf := Nf) (Nc := Nc) s a x b z V -
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s x b V)
        (-fibreVortexExcessAction G (Nf := Nf) (Nc := Nc) s a β' z V) β' := fun β' ↦ by
    have h1 := hasDerivAt_twPolymerRem_fineCoupling (Nf := Nf) (Nc := Nc) hs a β' b z V
    have h2 := hasDerivAt_twPolymerRem_fineCoupling (Nf := Nf) (Nc := Nc) hs a β' b 1 V
    have hrem_eq : (fun x : ℝ ↦ twPolymerRem G (Nf := Nf) (Nc := Nc) s a x b 1 V) =
        fun x ↦ polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s x b V :=
      funext hrem1
    rw [hrem_eq, hcond1 β'] at h2
    have hsub := h1.sub h2
    unfold fibreVortexExcessAction
    exact hsub.congr_deriv (by ring)
  have hcont_fib : Continuous fun β' : ℝ ↦
      fibreVortexExcessAction G (Nf := Nf) (Nc := Nc) s a β' z V := by
    have hKc : Continuous fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
        (continuous_id.prodMk continuous_const)
    have h_tw : ∀ z' : Fin 4 → G,
        Continuous fun β' : ℝ ↦
          twCondFluctExpect G (Nf := Nf) (Nc := Nc) s a β' z'
            (twPlaqSum s (oddSeamTwist z')) V := fun z' ↦ by
      unfold twCondFluctExpect
      have hSc : Continuous (twPlaqSum s (oddSeamTwist (Nf := Nf) z')) :=
        continuous_twPlaqSum_flcf (N := Nf) hs (oddSeamTwist (Nf := Nf) z')
      have hj_num : Continuous fun p : ℝ × (Link4D Nf → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 V *
            twBoltzmann s p.1 (oddSeamTwist z') p.2 *
            twPlaqSum s (oddSeamTwist z') p.2 :=
        ((hKc.comp continuous_snd).mul
          (Real.continuous_exp.comp
            (continuous_fst.mul (hSc.comp continuous_snd)))).mul
          (hSc.comp continuous_snd)
      have hnum : Continuous fun β' : ℝ ↦
          ∫ U : Link4D Nf → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
              twBoltzmann s β' (oddSeamTwist z') U *
              twPlaqSum s (oddSeamTwist z') U ∂(linkHaar4D G Nf) :=
        continuous_iff_continuousAt.mpr fun β₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := β₀ - 1) (b := β₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj_num.continuousOn
          exact continuousAt_of_dominated
            (F := fun (β' : ℝ) (U : Link4D Nf → G) ↦
              stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
                twBoltzmann s β' (oddSeamTwist z') U *
                twPlaqSum s (oddSeamTwist z') U)
            (bound := fun _ ↦ B)
            (Eventually.of_forall fun β' ↦
              (hj_num.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun β' hβ' ↦
              Eventually.of_forall fun U ↦ hB (β', U) ⟨hβ', Set.mem_univ U⟩)
            (integrable_const (μ := linkHaar4D G Nf) B)
            (Eventually.of_forall fun U ↦
              (hj_num.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have hden : Continuous fun β' : ℝ ↦
          twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β' z' V := by
        have hdiff : Differentiable ℝ fun β' : ℝ ↦
            twPolymerRem G (Nf := Nf) (Nc := Nc) s a β' b z' V :=
          fun β' ↦
            (hasDerivAt_twPolymerRem_fineCoupling (Nf := Nf) (Nc := Nc)
              hs a β' b z' V).differentiableAt
        have hexp_eq : (fun β' : ℝ ↦
            Real.exp (twPolymerRem G (Nf := Nf) (Nc := Nc) s a β' b z' V) *
              twBoltzmann s b (timeTwist (0 : ZMod (Nc 0)) z') V) =
            fun β' ↦ twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β' z' V := by
          funext β'
          unfold twPolymerRem twDecoration
          rw [Real.exp_log (div_pos
            (twCoarseBoltzmann4D_pos_flcf (Nf := Nf) (Nc := Nc) hs a β' z' V)
            (twBoltzmann_pos s b (timeTwist (0 : ZMod (Nc 0)) z') V)),
            div_mul_cancel₀ _ (twBoltzmann_pos s b (timeTwist (0 : ZMod (Nc 0)) z') V).ne']
        rw [← hexp_eq]
        exact (Real.continuous_exp.comp hdiff.continuous).mul continuous_const
      exact hnum.div hden fun β' ↦
        (twCoarseBoltzmann4D_pos_flcf (Nf := Nf) (Nc := Nc) hs a β' z' V).ne'
    have hfun_eq : (fun β' : ℝ ↦
        fibreVortexExcessAction G (Nf := Nf) (Nc := Nc) s a β' z V) =
        fun β' ↦ twCondFluctExpect G (Nf := Nf) (Nc := Nc) s a β' 1
            (twPlaqSum s (oddSeamTwist 1)) V -
          twCondFluctExpect G (Nf := Nf) (Nc := Nc) s a β' z
            (twPlaqSum s (oddSeamTwist z)) V := by
      funext β'
      unfold fibreVortexExcessAction
      rw [hcond1 β']
    rw [hfun_eq]
    exact (h_tw 1).sub (h_tw z)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ twPolymerRem G (Nf := Nf) (Nc := Nc) s a x b z V -
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s x b V)
    (f' := fun x : ℝ ↦ -fibreVortexExcessAction G (Nf := Nf) (Nc := Nc) s a x z V)
    (fun x _ ↦ hderiv_diff x)
    (hcont_fib.neg.intervalIntegrable b (b + δ))
  rw [intervalIntegral.integral_neg] at hint
  refine ⟨by linarith, fun β' ↦ ?_⟩
  unfold fibreVortexExcessAction
  rw [hcond1 β', sub_self]

/-! ## Section 3. Reverse first-weight + full-box variance lower bound and S1 discharge -/

/-- Reverse counterpart of `tiltedExpect4D_slope_le_of_firstWeight` (`poc7` Test B): because the
    half-box tilted mean is monotone nondecreasing in `t` (`2 * Var_half >= 0` dropping out
    favourably), bounding the full-box remainder variance by `v_full` along `[0, 1]` bounds the
    tilted slope from below by its `t = 0` (`ymExpect4D`) value minus `v_full`. -/
theorem tiltedExpect4D_slope_ge_of_firstWeight_and_fullVar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] {s : G → ℝ} (hs : Continuous s) (b : ℝ)
    {Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hRh : Continuous Rh) (hRf : Continuous Rf) {ε₀ v_full : ℝ}
    (hslope : -ε₀ ≤ 2 * ymExpect4D G s b (boxHalf4D L) Rh - ymExpect4D G s b (boxFull4D L) Rf)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun W ↦ wilsonAction4D s b W + τ * Rf W) Rf ≤ v_full)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    -(ε₀ + v_full) ≤ 2 * tiltedExpect4D G s b Rh t Rh - tiltedExpect4D G s b Rf t Rf := by
  have hSh : Continuous fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hSf : Continuous fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W :=
    continuous_wilsonAction4D_tilt G hs b
  have hv0 : 0 ≤ v_full :=
    (expVar_nonneg G (hSf.add (continuous_const.mul hRf)) hRf).trans
      (hv 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hmh : ∀ x : ℝ, HasDerivAt
      (fun τ : ℝ ↦ expMean G (fun V ↦ wilsonAction4D s b V + τ * Rh V) Rh)
      (expVar G (fun V ↦ wilsonAction4D s b V + x * Rh V) Rh) x :=
    fun x ↦ hasDerivAt_expMean_tilt G hSh hRh hRh x
  have hmf : ∀ x : ℝ, HasDerivAt
      (fun τ : ℝ ↦ expMean G (fun W ↦ wilsonAction4D s b W + τ * Rf W) Rf)
      (expVar G (fun W ↦ wilsonAction4D s b W + x * Rf W) Rf) x :=
    fun x ↦ hasDerivAt_expMean_tilt G hSf hRf hRf x
  have hmono_h : Monotone fun τ : ℝ ↦ expMean G (fun V ↦ wilsonAction4D s b V + τ * Rh V) Rh :=
    monotone_of_hasDerivAt_nonneg hmh
      (Pi.le_def.mpr fun x ↦ expVar_nonneg G (hSh.add (continuous_const.mul hRh)) hRh)
  have h1 : expMean G (fun V ↦ wilsonAction4D s b V + 0 * Rh V) Rh ≤
      expMean G (fun V ↦ wilsonAction4D s b V + t * Rh V) Rh := hmono_h ht.1
  have h2 : expMean G (fun W ↦ wilsonAction4D s b W + t * Rf W) Rf -
      expMean G (fun W ↦ wilsonAction4D s b W + 0 * Rf W) Rf ≤ v_full * t :=
    sub_le_mul_of_deriv_le hmf hv ht
  have hvt : v_full * t ≤ v_full := by
    nlinarith [mul_nonneg hv0 (sub_nonneg.mpr ht.2)]
  simp only [zero_mul, add_zero] at h1 h2
  have he_h : expMean G (fun V ↦ wilsonAction4D s b V) Rh = ymExpect4D G s b (boxHalf4D L) Rh :=
    rfl
  have he_f : expMean G (fun W ↦ wilsonAction4D s b W) Rf = ymExpect4D G s b (boxFull4D L) Rf :=
    rfl
  have ht_h : expMean G (fun V ↦ wilsonAction4D s b V + t * Rh V) Rh =
      tiltedExpect4D G s b Rh t Rh := rfl
  have ht_f : expMean G (fun W ↦ wilsonAction4D s b W + t * Rf W) Rf =
      tiltedExpect4D G s b Rf t Rf := rfl
  rw [he_h, ht_h] at h1
  rw [he_f, ht_f] at h2
  linarith

/-- Discharges `StapledReverseBoundAtCold` directly from the `t = 0` coarse `ymExpect4D` remainder
    expectation difference and a single full-box remainder variance bound `v_full`. -/
theorem stapledReverseBoundAtCold_of_firstWeight_and_fullVar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a b β : ℝ) (bar : ℝ)
    {L : ℕ} [NeZero L] {ε₀ v_full : ℝ}
    (hslope : -ε₀ ≤ 2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
      ymExpect4D G s b (boxFull4D L) (remFull G s a β b L))
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun W ↦ wilsonAction4D s b W + τ * remFull G s a β b L W)
        (remFull G s a β b L) ≤ v_full) :
    StapledReverseBoundAtCold G s a b β (ε₀ + v_full) bar L := by
  intro t ht _
  exact tiltedExpect4D_slope_ge_of_firstWeight_and_fullVar hs b
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
    hslope hv ⟨ht.1.le, ht.2⟩

/-- Reduces `UVColdTiltTwoLoopSandwichAboveHyp` entirely to `t = 0`
    untwisted coarse `ymExpect4D` remainder means plus single-box remainder variances (`Var_half`
    at `beta_-` and `Var_full` at `b_+`). -/
theorem uvColdTiltTwoLoopSandwichAbove_of_firstWeight_and_singleBoxVar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} (hC_nn : 0 ≤ C_rem)
    (huv : ∀ (N : ℕ) [NeZero N], β_uv ≤ lastColdOf G L N →
      let s := L.carrier.wilsonPlaq
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F b
      let β_lo := b + Δ₂ - C_rem / b ^ (2 : ℕ)
      0 ≤ β_lo ∧
      (∃ (a_lo v_half : ℝ),
        2 * ymExpect4D G s b (boxHalf4D N) (remHalf G s a_lo β_lo b N) -
          ymExpect4D G s b (boxFull4D N) (remFull G s a_lo β_lo b N) + 2 * v_half ≤ 0 ∧
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          expVar G (fun V ↦ wilsonAction4D s b V + τ * remHalf G s a_lo β_lo b N V)
            (remHalf G s a_lo β_lo b N) ≤ v_half) ∧
      (∀ b_plus : ℝ, b < b_plus →
        lastColdOf G L (2 * N) = b_plus + Δ₂ + C_rem / b ^ (2 : ℕ) →
        ∃ (a_hi v_full : ℝ),
          v_full ≤ 2 * ymExpect4D G s b_plus (boxHalf4D N)
              (remHalf G s a_hi (lastColdOf G L (2 * N)) b_plus N) -
            ymExpect4D G s b_plus (boxFull4D N)
              (remFull G s a_hi (lastColdOf G L (2 * N)) b_plus N) ∧
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            expVar G (fun W ↦ wilsonAction4D s b_plus W +
                τ * remFull G s a_hi (lastColdOf G L (2 * N)) b_plus N W)
              (remFull G s a_hi (lastColdOf G L (2 * N)) b_plus N) ≤ v_full)) :
    UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  refine ⟨hC_nn, fun N _ hN_ge ↦ ?_⟩
  obtain ⟨hlo_nn, ⟨a_lo, v_half, hsl_lo, hv_lo⟩, hhi_all⟩ := huv N hN_ge
  refine ⟨hlo_nn, ⟨a_lo, ?_⟩, fun b_plus hbp heq2 ↦ ?_⟩
  · have hsb := stapledStepBound_of_firstWeight G hs a_lo (lastColdOf G L N)
      (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
        C_rem / (lastColdOf G L N) ^ (2 : ℕ))
      (L := N) (ε₀ := -2 * v_half) (v := v_half) (by linarith) hv_lo
    have h0 : (-2 * v_half) + 2 * v_half = 0 := by ring
    rw [h0] at hsb
    exact stapledStepBoundAtCold_of_stapledStepBound G (1 / 75) hsb
  · obtain ⟨a_hi, v_full, hsl_hi, hv_hi⟩ := hhi_all b_plus hbp heq2
    refine ⟨a_hi, ?_⟩
    have hrev := stapledReverseBoundAtCold_of_firstWeight_and_fullVar hs a_hi b_plus
      (lastColdOf G L (2 * N)) (1 / 75) (L := N) (ε₀ := -v_full) (v_full := v_full)
      (by linarith) hv_hi
    have h0 : -v_full + v_full = 0 := by ring
    rwa [h0] at hrev

/-! ## Section 3b. What the hypotheses of the reduction ask of the single-box variances -/

/-- The lower pair of hypotheses of
    `uvColdTiltTwoLoopSandwichAbove_of_firstWeight_and_singleBoxVar` at one box, read back.
    FROM twice the mean of the half-box remainder minus the mean of the full-box remainder,
    plus `2 * v`, at most `0` under Wilson's weight at `b`, and the tilted variance of the
    half-box remainder at most `v` along `[0, 1]`: the swap defect of the doubled box at `β`
    plus `v` is at most the swap defect of the box at `b`. -/
theorem swapDefect4D_double_add_halfVar_le_of_firstWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (L : ℕ) [NeZero L] {v : ℝ}
    (hslope : 2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
      ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) + 2 * v ≤ 0)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun V ↦ wilsonAction4D s b V + τ * remHalf G s a β b L V)
        (remHalf G s a β b L) ≤ v) :
    swapDefect4D G s β (2 * L) + v ≤ swapDefect4D G s b L := by
  obtain ⟨hzero, hhi, _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b L
  have hSf : Continuous fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W :=
    continuous_wilsonAction4D_tilt G hs b
  have hRf : Continuous (remFull G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
  have hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ 2 * v := by
    intro τ hτ
    have h1 := hv τ hτ
    have h2 : 0 ≤ expVar G (fun W ↦ wilsonAction4D s b W + τ * remFull G s a β b L W)
        (remFull G s a β b L) := expVar_nonneg G (hSf.add (continuous_const.mul hRf)) hRf
    unfold tiltCurvature
    linarith
  have h := (hhi hcurv).2 hβ hb
  rw [hzero] at h
  linarith

/-- The upper pair of hypotheses of the same reduction at one box, read back.  FROM `v` at most
    twice the mean of the half-box remainder minus the mean of the full-box remainder under
    Wilson's weight at `b`, and the tilted variance of the full-box remainder at most `v` along
    `[0, 1]`: the swap defect of the box at `b` plus `v / 2` is at most the swap defect of the
    doubled box at `β`. -/
theorem swapDefect4D_add_half_fullVar_le_double_of_firstWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (L : ℕ) [NeZero L] {v : ℝ}
    (hslope : v ≤ 2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
      ymExpect4D G s b (boxFull4D L) (remFull G s a β b L))
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun W ↦ wilsonAction4D s b W + τ * remFull G s a β b L W)
        (remFull G s a β b L) ≤ v) :
    swapDefect4D G s b L + v / 2 ≤ swapDefect4D G s β (2 * L) := by
  obtain ⟨hzero, _, hlo⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b L
  have hSh : Continuous fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hRh : Continuous (remHalf G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
  have hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, -v ≤ tiltCurvature G s a β b L τ := by
    intro τ hτ
    have h1 := hv τ hτ
    have h2 : 0 ≤ expVar G (fun V ↦ wilsonAction4D s b V + τ * remHalf G s a β b L V)
        (remHalf G s a β b L) := expVar_nonneg G (hSh.add (continuous_const.mul hRh)) hRh
    unfold tiltCurvature
    linarith
  have hsl := hlo hcurv
  have hder : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -tiltDefect G s a β b L y)
      (-tiltSlope G s a β b L x) x := fun x ↦ (hasDerivAt_tiltDefect G hs a β b L x).neg
  have haff := le_add_of_deriv_le_affine (a := -v) (v := v / 2) hder (fun x hx ↦ by
    have h1 := hsl x hx
    rw [hzero] at h1
    nlinarith [hx.1, hx.2])
  rw [tiltDefect_one G hs a hβ hb L, tiltDefect_zero G s a β b L] at haff
  linarith

/-- At the last cold coupling of a box of side `N`: every `v` that meets the lower pair of
    hypotheses there, at any sharpness `a` and any fine coupling `β ≥ 0`, is at most `1 / 80`. -/
theorem halfVar_le_bar_of_firstWeight_at_lastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} [NeZero N] (a : ℝ) {β v : ℝ} (hβ : 0 ≤ β)
    (hslope : 2 * ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxHalf4D N)
          (remHalf G L.carrier.wilsonPlaq a β (lastColdOf G L N) N) -
        ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxFull4D N)
          (remFull G L.carrier.wilsonPlaq a β (lastColdOf G L N) N) + 2 * v ≤ 0)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun V ↦ wilsonAction4D L.carrier.wilsonPlaq (lastColdOf G L N) V +
          τ * remHalf G L.carrier.wilsonPlaq a β (lastColdOf G L N) N V)
        (remHalf G L.carrier.wilsonPlaq a β (lastColdOf G L N) N) ≤ v) :
    v ≤ 1 / 80 := by
  have hN : 0 < N := NeZero.pos N
  have h := swapDefect4D_double_add_halfVar_le_of_firstWeight
    L.carrier.continuous_wilsonPlaq a hβ (lastColdOf_pos G L hN).le N hslope hv
  have hbar := lastColdOf_bar G L hN
  have hnn := L.carrier.interfaceICrit_swapDefect4D.hA_nonneg β (2 * N)
  linarith

/-- At the last cold coupling of the doubled box of side `2 * N`: every `v` that meets the upper
    pair of hypotheses there, at any sharpness `a` and any coarse coupling `b ≥ 0`, is at most
    `1 / 40`. -/
theorem fullVar_le_two_bar_of_firstWeight_at_lastCold_double
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} [NeZero N] (a : ℝ) {b v : ℝ} (hb : 0 ≤ b)
    (hslope : v ≤ 2 * ymExpect4D G L.carrier.wilsonPlaq b (boxHalf4D N)
          (remHalf G L.carrier.wilsonPlaq a (lastColdOf G L (2 * N)) b N) -
        ymExpect4D G L.carrier.wilsonPlaq b (boxFull4D N)
          (remFull G L.carrier.wilsonPlaq a (lastColdOf G L (2 * N)) b N))
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun W ↦ wilsonAction4D L.carrier.wilsonPlaq b W +
          τ * remFull G L.carrier.wilsonPlaq a (lastColdOf G L (2 * N)) b N W)
        (remFull G L.carrier.wilsonPlaq a (lastColdOf G L (2 * N)) b N) ≤ v) :
    v ≤ 1 / 40 := by
  have hN : 0 < N := NeZero.pos N
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have h := swapDefect4D_add_half_fullVar_le_double_of_firstWeight
    L.carrier.continuous_wilsonPlaq a (lastColdOf_pos G L h2N).le hb N hslope hv
  have hbar := lastColdOf_bar G L h2N
  have hnn := L.carrier.interfaceICrit_swapDefect4D.hA_nonneg b N
  linarith

/-! ## Section 4. Free-landing S2 crossover carrying across all simply-connected covers -/

/-- Free-landing general-group crossover hypothesis on `[beta_anchor, beta_uv)` (matching Root
    801's `ColdGainOn` landing freedom): asks at each `b in [beta_anchor, beta_uv)` and depth-4
    cold box `N` for SOME target coupling `b' >= b + delta_cross` admitting a cold-tilt stapled
    step with non-summable loss `1 / 90`, enabling clean jumps across isolated bulk coexistence
    points (`SU(N >= 5)`). -/
def FreeLandingCompactWindowColdTiltCarryHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor β_uv : ℝ) : Prop :=
  ∃ δ_cross : ℝ, 0 < δ_cross ∧
    ∀ b : ℝ, β_anchor ≤ b → b < β_uv →
      ∀ (N : ℕ) [NeZero N],
        swapDefect4D G L.carrier.wilsonPlaq b N ≤ W9Walk.aW 4 →
        ∃ b' : ℝ, b + δ_cross ≤ b' ∧
          ∃ a : ℝ,
            StapledStepBoundAtCold G L.carrier.wilsonPlaq a b b'
              (1 / 90) (1 / 80) N

/-- Exact-landing `CompactWindowColdTiltCarryHyp` implies `FreeLandingCompactWindowColdTiltCarryHyp`
    by taking `b' = b + delta_cross`. -/
theorem freeLandingCarry_of_exactLandingCarry
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ}
    (h : CompactWindowColdTiltCarryHyp L β_anchor β_uv) :
    FreeLandingCompactWindowColdTiltCarryHyp L β_anchor β_uv := by
  obtain ⟨δ, hδ, hstep⟩ := h
  exact ⟨δ, hδ, fun b hlo hhi N _ hA ↦ ⟨b + δ, le_rfl, hstep b hlo hhi N hA⟩⟩

/-- Free-landing crossover carrying theorem (`poc7` Test C): carries any cold anchor
    `ColdCoupling ... beta_anchor` (`0 <= beta_anchor`) across `[beta_anchor, beta_uv)` under
    `FreeLandingCompactWindowColdTiltCarryHyp` and absorbs the resulting cold box at `b_top >=
    beta_uv` into `dyadicLastColdSchedule G L M0 m_anchor` via `far_of_laws`. -/
theorem uvEntrance_of_freeLanding_coldTilt_carry
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_anchor : ℝ} (hβ_anc_nn : 0 ≤ β_anchor)
    (hcold_anc : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor)
    (β_uv : ℝ)
    (hcarry : FreeLandingCompactWindowColdTiltCarryHyp L β_anchor β_uv) :
    ∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor := by
  obtain ⟨δ, hδ_pos, hstep⟩ := hcarry
  have hwalk : ∀ n : ℕ,
      (∃ b_top : ℝ, β_uv ≤ b_top ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b_top) ∨
      (∃ b_n : ℝ, β_anchor + (n : ℝ) * δ ≤ b_n ∧ b_n < β_uv ∧
        ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b_n) := by
    intro n
    induction n with
    | zero =>
      rcases le_or_gt β_uv β_anchor with huv_le | hanc_lt
      · exact Or.inl ⟨β_anchor, huv_le, hcold_anc⟩
      · exact Or.inr ⟨β_anchor, by simp, hanc_lt, hcold_anc⟩
    | succ n ih =>
      rcases ih with hdone | ⟨b_n, hbn_ge, hbn_lt, hc_n⟩
      · exact Or.inl hdone
      · have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ_pos.le
        have hbn_anc : β_anchor ≤ b_n := by linarith
        have hbn_nn : 0 ≤ b_n := le_trans hβ_anc_nn hbn_anc
        obtain ⟨M, hM, hA⟩ := hc_n
        set N : ℕ := 2 ^ 4 * M
        have hN_pos : 0 < N := Nat.mul_pos (pow_pos two_pos 4) hM
        let _ : NeZero N := ⟨hN_pos.ne'⟩
        have hA4 : swapDefect4D G L.carrier.wilsonPlaq b_n N ≤ W9Walk.aW 4 :=
          W9Walk.lemma_W1 L.carrier.interfaceICrit_swapDefect4D b_n M hA 4
        have hgap : swapDefect4D G L.carrier.wilsonPlaq b_n N + 1 / 90 < 1 / 80 := by
          linarith [depth_four_loss]
        obtain ⟨b', hb'_ge, a, ha⟩ := hstep b_n hbn_anc hbn_lt N hA4
        have hb'_nn : 0 ≤ b' := by linarith
        have h2N := swapDefect4D_le_of_stapledStepBoundAtCold G L.carrier.continuous_wilsonPlaq a
          hb'_nn hbn_nn (by norm_num : (0 : ℝ) ≤ 1 / 90) N hgap ha
        have hc_next : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b' :=
          ⟨2 * N, Nat.mul_pos two_pos hN_pos, by linarith⟩
        rcases le_or_gt β_uv b' with hhit | hstill
        · exact Or.inl ⟨b', hhit, hc_next⟩
        · refine Or.inr ⟨b', ?_, hstill, hc_next⟩
          push_cast
          linarith
  obtain ⟨n_end, hn_end⟩ := exists_nat_gt ((β_uv - β_anchor) / δ)
  have hgt_end : β_uv < β_anchor + (n_end : ℝ) * δ := by
    have h1 : β_uv - β_anchor < (n_end : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn_end
    linarith
  have hreached :
      ∃ b_top : ℝ, β_uv ≤ b_top ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b_top := by
    rcases hwalk n_end with hdone | ⟨b_n, hbn_ge, hbn_lt, _⟩
    · exact hdone
    · exfalso; linarith
  obtain ⟨b_top, hb_top_ge, N_top, hN_top, hcold_top⟩ := hreached
  set m_anchor : ℕ := 32 * N_top
  have h32_le : 32 * N_top ≤ 2 ^ m_anchor * M₀ := by
    have h1 : m_anchor ≤ 2 ^ m_anchor := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans (Nat.le_mul_of_pos_right _ hM₀)
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcold_top
  have hfar := far_of_laws (interfaceICrit_swapDefect4D_char G L.carrier.rep)
    (enlargementLaws_swapDefect4D_char L.carrier.rep) b_top
    (N := N_top) hN_top hcold_top (M := 2 ^ m_anchor * M₀) h32_le
  have hcold_dyad :
      swapDefect4D G L.carrier.wilsonPlaq b_top (2 ^ m_anchor * M₀) ≤ 1 / 80 := by
    rw [hplaq]
    exact hfar.1.trans hcold_top
  have hle_lc : b_top ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    le_lastColdOf G L (Nat.mul_pos (pow_pos two_pos m_anchor) hM₀) hcold_dyad
  exact ⟨m_anchor, hb_top_ge.trans hle_lc⟩

/-- Full two-stage master theorem across **every** simply-connected compact simple Lie group
    `(G, L)` (`[SimplyConnectedSpace G]`, including `SU(N)` for `N >= 5`!) using free-landing `S2`
    (`FreeLandingCompactWindowColdTiltCarryHyp`) + `S1` (`UVColdTiltTwoLoopSandwichAboveHyp`). -/
theorem simplyConnected_twoStage_freeLanding_unboundedCold_hasymp_and_clayComplete4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀)
    {C_rem : ℝ}
    (hcross :
      FreeLandingCompactWindowColdTiltCarryHyp L (dobrushinColdCeiling L.repDim)
        (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem))
    (huv :
      UVColdTiltTwoLoopSandwichAboveHyp L F_sc
        (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) C_rem) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop ∧
    (∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0)) ∧
    ((∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
      Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf →
      Nonempty (GroundedYangMills4D G L) ∧
      Nonempty (ClayCompleteYangMills4D G L) ∧
      ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
        Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  have hM₀_pos : 0 < M₀ := by omega
  let _ : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  obtain ⟨hdob_pos, hdob_win, _, _⟩ := simple_dobrushin_cold_window G L
  have hcold_dob : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq)
      (dobrushinColdCeiling L.repDim) :=
    ⟨M₀, hM₀_pos, (hdob_win hdob_pos.le le_rfl).2 hM₀_ge⟩
  set β_uv := uvTwoLoopEntranceThreshold F_sc L.repDim C_rem
  obtain ⟨_, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc L.repDim C_rem
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_freeLanding_coldTilt_carry L hM₀_pos hdob_pos.le hcold_dob β_uv hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hm_anchor hc₁_le hrem_le huv
  refine ⟨hunb, htend, hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L F_sc hplaq hcR hℓ
    hm_anchor hc₁_le hrem_le huv hlayer2A hlayer3B

/-- Specialized 4D SU(2) free-landing two-stage weld anchored at `241 / 2000`. -/
theorem su2_twoStage_241_freeLanding_unboundedCold_hasymp_and_clayComplete4D
    (F_su2 : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_su2.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_su2.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem : ℝ}
    (hcross :
      FreeLandingCompactWindowColdTiltCarryHyp su2IsCompactConnectedSimpleLieGroup (241 / 2000)
        (uvTwoLoopEntranceThreshold F_su2 2 C_rem))
    (huv :
      UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup F_su2
        (uvTwoLoopEntranceThreshold F_su2 2 C_rem) C_rem) :
    let L_su2 := su2IsCompactConnectedSimpleLieGroup
    ∃ (M₀ : ℕ) (_ : NeZero M₀), 0 < M₀ ∧
      UnboundedCold (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) ∧
      Tendsto (dyadicLastColdSchedule SU2Group L_su2 M₀) atTop atTop ∧
      (∃! Λ : ℝ, 0 < Λ ∧
        Tendsto
          (fun m : ℕ ↦
            dyadicLastColdSchedule SU2Group L_su2 M₀ m / F_su2.c_R -
              (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
              (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
                Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
          atTop (𝓝 0)) ∧
      ((∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_su2 ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_su2 ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D SU2Group F_su2.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_su2 β_sc₁ δβ_sc₁ m)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L_su2 F_su2 ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_su2 β_sc₁ δβ_sc₁)) →
        Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L_su2 F_su2 ℓ_conf →
        Nonempty (GroundedYangMills4D SU2Group L_su2) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L_su2) ∧
        ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith)) := by
  intro L_su2
  obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
  set M₀ : ℕ := N₁ + 1
  have hM₀ : 0 < M₀ := Nat.succ_pos N₁
  let instM₀ : NeZero M₀ := ⟨hM₀.ne'⟩
  have hcold241 : ColdCoupling (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) (241 / 2000) :=
    ⟨M₀, hM₀, hN₁ M₀ (Nat.le_succ N₁) (241 / 2000) (by norm_num) le_rfl⟩
  set β_uv := uvTwoLoopEntranceThreshold F_su2 2 C_rem
  obtain ⟨_, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_su2 2 C_rem
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_freeLanding_coldTilt_carry L_su2 hM₀ (by norm_num) hcold241 β_uv hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L_su2 F_su2 hℓ
      hm_anchor hc₁_le hrem_le huv
  refine ⟨M₀, instM₀, hM₀, hunb, htend, hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L_su2 F_su2 hplaq hcR hℓ
    hm_anchor hc₁_le hrem_le huv hlayer2A hlayer3B

/-- All-20-family universal-cover free-landing crossover + UV transmutation theorem across all 13
    classical and 7 exceptional `CompactSimpleGaugeFamily` constructors (`SU(N)` for all `N >= 2`,
    `Spin(n)`, `Sp(n)`, `G_2`, `F_4`, `E_6`, `E_7`, `E_8`). -/
theorem all20_universalCover_freeLanding_unboundedCold_and_transmutation
    (fam : CompactSimpleGaugeFamily) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem : ℝ} :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (π : G_sc →* G_F),
      L_F.quotientDatum = fam.toCentralQuotientDatum ∧
      (2 ≤ fam.pi1Order → ¬ SimplyConnectedSpace G_F) ∧
      Continuous π ∧
      Function.Surjective π ∧
      (∀ {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc),
        FreeLandingCompactWindowColdTiltCarryHyp L_sc (dobrushinColdCeiling L_sc.repDim)
          (uvTwoLoopEntranceThreshold F_sc L_sc.repDim C_rem) →
        UVColdTiltTwoLoopSandwichAboveHyp L_sc F_sc
          (uvTwoLoopEntranceThreshold F_sc L_sc.repDim C_rem) C_rem →
        UnboundedCold (swapDefect4D G_sc L_sc.carrier.wilsonPlaq) ∧
        Tendsto (dyadicLastColdSchedule G_sc L_sc 13728) atTop atTop ∧
        ∃! Λ : ℝ, 0 < Λ ∧
          Tendsto
            (fun m : ℕ ↦
              dyadicLastColdSchedule G_sc L_sc 13728 m / F_sc.c_R -
                (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf 13728 m)) -
                (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
                  Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf 13728 m))))
            atTop (𝓝 0)) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π,
    hq, hnot_sc, hcont, hsurj, hdob_pos, _, _⟩ :=
    all20_universalCover_dobrushin_and_quotient_foil fam
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π,
    hq, hnot_sc, hcont, hsurj, fun {d_sc} F_sc hcross huv ↦ ?_⟩
  have hM₀ : (0 : ℕ) < 13728 := by norm_num
  let _ : NeZero (13728 : ℕ) := ⟨by norm_num⟩
  obtain ⟨_, hdob_win, _, _⟩ := simple_dobrushin_cold_window G_sc L_sc
  have hcold_dob : ColdCoupling (swapDefect4D G_sc L_sc.carrier.wilsonPlaq)
      (dobrushinColdCeiling L_sc.repDim) :=
    ⟨13728, hM₀, (hdob_win hdob_pos.le le_rfl).2 le_rfl⟩
  obtain ⟨_, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc L_sc.repDim C_rem
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_freeLanding_coldTilt_carry L_sc hM₀ hdob_pos.le hcold_dob
      (uvTwoLoopEntranceThreshold F_sc L_sc.repDim C_rem) hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L_sc F_sc hℓ
      hm_anchor hc₁_le hrem_le huv
  exact ⟨hunb, htend, hex_Λ⟩

/-! ## Section 5. Two-phase bulk coexistence foil for SU(N >= 5) and SU(N) center-trace sign -/

/-- Exact 4D two-phase confining bulk-coexistence swap defect (`poc6` & `poc7` Test C):
    `2 * log(1 + exp(-8 N^4 |alpha * (beta_bulk - b)|)) -
     log(1 + exp(-16 N^4 |alpha * (beta_bulk - b)|))`,
    obtained by factoring the dominant bulk phase out of `Z_half = e^{-8 N^4 f_1} + e^{-8 N^4 f_2}`
    and `Z_full = e^{-16 N^4 f_1} + e^{-16 N^4 f_2}`. -/
def twoPhaseCoexistenceDefect (β_bulk α : ℝ) (b : ℝ) (N : ℕ) : ℝ :=
  let df := |α * (β_bulk - b)|
  let Vh := (8 : ℝ) * (N : ℝ) ^ (4 : ℕ)
  2 * Real.log (1 + Real.exp (-(Vh * df))) -
    Real.log (1 + Real.exp (-(2 * Vh * df)))

/-- `twoPhaseCoexistenceDefect` satisfies `InterfaceICrit` globally (`0 <= A b N` and
    `A b (2 * N) <= 68 * (A b N)^2`) for all `beta_bulk, alpha : R` (`poc7` Test C). -/
theorem interfaceICrit_twoPhaseCoexistenceDefect (β_bulk α : ℝ) :
    InterfaceICrit (twoPhaseCoexistenceDefect β_bulk α) where
  hA_nonneg := fun b N ↦ by
    unfold twoPhaseCoexistenceDefect
    dsimp only
    set x := Real.exp (-((8 : ℝ) * (N : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)|))
    have hx_pos : 0 < x := Real.exp_pos _
    have h2x : Real.exp (-(2 * ((8 : ℝ) * (N : ℝ) ^ (4 : ℕ)) * |α * (β_bulk - b)|)) =
        x ^ (2 : ℕ) := by
      dsimp [x]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2x]
    have hlog_sq : 2 * Real.log (1 + x) = Real.log ((1 + x) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; ring
    rw [hlog_sq, sub_nonneg]
    exact Real.log_le_log (by linarith [pow_nonneg hx_pos.le 2]) (by nlinarith [hx_pos])
  hdoub := fun b N _ ↦ by
    unfold twoPhaseCoexistenceDefect
    dsimp only
    set u := (8 : ℝ) * (N : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)|
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    set x := Real.exp (-u)
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_le1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx2 : Real.exp (-(2 * ((8 : ℝ) * (N : ℝ) ^ (4 : ℕ)) * |α * (β_bulk - b)|)) =
        x ^ (2 : ℕ) := by
      dsimp [x, u]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hx16 : Real.exp (-((8 : ℝ) * ((2 * N : ℕ) : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)|)) =
        x ^ (16 : ℕ) := by
      dsimp [x, u]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hx32 : Real.exp (-(2 * ((8 : ℝ) * ((2 * N : ℕ) : ℝ) ^ (4 : ℕ)) * |α * (β_bulk - b)|)) =
        x ^ (32 : ℕ) := by
      dsimp [x, u]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hx2, hx16, hx32]
    have hlo_fx : x / 2 ≤ 2 * Real.log (1 + x) - Real.log (1 + x ^ (2 : ℕ)) := by
      have hlog_div : 2 * Real.log (1 + x) - Real.log (1 + x ^ (2 : ℕ)) =
          Real.log ((1 + x) ^ (2 : ℕ) / (1 + x ^ (2 : ℕ))) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
        ring
      rw [hlog_div]
      have hge_1px : 1 + x ≤ (1 + x) ^ (2 : ℕ) / (1 + x ^ (2 : ℕ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hx_pos.le (sub_nonneg.mpr hx_le1)]
      have hexp_le : Real.exp (x / 2) ≤ 1 + x := by
        have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
          linarith [Real.add_one_le_exp (-(x / 2))]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (x / 2)).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos (x / 2)).ne'] at hmul
        have hprod : 1 ≤ (1 + x) * (1 - x / 2) := by
          nlinarith [mul_nonneg hx_pos.le (sub_nonneg.mpr hx_le1)]
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 1 + x)
        have hrew : (1 + x) * ((1 - x / 2) * Real.exp (x / 2)) =
            ((1 + x) * (1 - x / 2)) * Real.exp (x / 2) := by ring
        rw [hrew, mul_one] at hmul2
        have hge_exp : Real.exp (x / 2) ≤ ((1 + x) * (1 - x / 2)) * Real.exp (x / 2) := by
          nlinarith [Real.exp_pos (x / 2)]
        linarith
      have hlog_ge : x / 2 ≤ Real.log (1 + x) := by
        have h := Real.log_le_log (Real.exp_pos (x / 2)) hexp_le
        rwa [Real.log_exp] at h
      exact hlog_ge.trans (Real.log_le_log (by positivity) hge_1px)
    have hhi_fx16 :
        2 * Real.log (1 + x ^ (16 : ℕ)) - Real.log (1 + x ^ (32 : ℕ)) ≤ 2 * x ^ (2 : ℕ) := by
      have hlog32_nn : 0 ≤ Real.log (1 + x ^ (32 : ℕ)) :=
        Real.log_nonneg (by linarith [pow_nonneg hx_pos.le 32])
      have hlog16_le : Real.log (1 + x ^ (16 : ℕ)) ≤ x ^ (16 : ℕ) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ (16 : ℕ))
        linarith
      have hpow_le : x ^ (16 : ℕ) ≤ x ^ (2 : ℕ) :=
        pow_le_pow_of_le_one hx_pos.le hx_le1 (by norm_num)
      linarith
    have hsq : (x / 2) ^ (2 : ℕ) ≤ (2 * Real.log (1 + x) - Real.log (1 + x ^ (2 : ℕ))) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hlo_fx 2
    nlinarith

/-- At the bulk coexistence coupling `b = beta_bulk`, `twoPhaseCoexistenceDefect` equals `log 2`
    (`> 1 / 80`) identically at **every** lattice side `N : Nat`. -/
theorem twoPhaseCoexistenceDefect_at_bulk_eq_log_two_gt_bar80
    (β_bulk α : ℝ) (N : ℕ) :
    twoPhaseCoexistenceDefect β_bulk α β_bulk N = Real.log 2 ∧
    (1 / 80 : ℝ) < twoPhaseCoexistenceDefect β_bulk α β_bulk N := by
  have heq : twoPhaseCoexistenceDefect β_bulk α β_bulk N = Real.log 2 := by
    unfold twoPhaseCoexistenceDefect
    simp only [sub_self, mul_zero, abs_zero, neg_zero, Real.exp_zero]
    norm_num
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hexp_lt : Real.exp (1 / 80 : ℝ) < 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 80 : ℝ))
    rw [Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 80 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 80 : ℝ)).ne'] at hmul
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 80 : ℝ)) hexp_lt
  rwa [Real.log_exp] at hlog

/-- Complete coexistence foil theorem (`poc6` & `poc7` Test C): for any `0 < alpha` and
    `beta_dob < beta_bulk < beta_uv`, `twoPhaseCoexistenceDefect beta_bulk alpha` satisfies
    `UnboundedCold` and `ColdGainOn ... beta_dob`, **refutes** exact-landing `b_* -> b_* +
    delta_cross` for every `0 < delta_cross <= beta_bulk - beta_dob` (at `b_* = beta_bulk -
    delta_cross`, `A(b_*, N_cold) <= aW 4` holds while `A(b_* + delta_cross, M) = log 2 > 1 / 80`
    for ALL `M`), and **satisfies** free-landing depth-4 carrying across `[beta_dob, beta_uv)`! -/
theorem twoPhaseCoexistence_unboundedCold_coldGainOn_and_refutes_exactLanding
    {β_dob β_bulk β_uv α : ℝ} (hα : 0 < α) (_hdob_lt : β_dob < β_bulk)
    (hbulk_lt : β_bulk < β_uv) :
    let A := twoPhaseCoexistenceDefect β_bulk α
    (∀ b : ℝ, b ≠ β_bulk → ∃ N_cold : ℕ, 0 < N_cold ∧ A b N_cold ≤ W9Walk.aW 4) ∧
    UnboundedCold A ∧
    ColdGainOn A β_dob ∧
    (∀ {δ_cross : ℝ}, 0 < δ_cross → δ_cross ≤ β_bulk - β_dob →
      ∃ b_star : ℝ, β_dob ≤ b_star ∧ b_star < β_uv ∧
        (∃ N_cold : ℕ, 0 < N_cold ∧ A b_star N_cold ≤ W9Walk.aW 4) ∧
        ∀ M : ℕ, (1 / 80 : ℝ) < A (b_star + δ_cross) M) ∧
    (∀ {δ_cross : ℝ}, 0 < δ_cross →
      ∀ b : ℝ, β_dob ≤ b → b < β_uv →
        ∃ b' : ℝ, b + δ_cross ≤ b' ∧ b' ≤ b + 2 * δ_cross ∧
          ∃ N' : ℕ, 0 < N' ∧ A b' N' ≤ W9Walk.aW 4) := by
  intro A
  have haW4_pos : 0 < W9Walk.aW 4 := by
    simp only [W9Walk.aW]
    norm_num
  have hoff_bulk : ∀ b : ℝ, b ≠ β_bulk → ∃ N_cold : ℕ, 0 < N_cold ∧ A b N_cold ≤ W9Walk.aW 4 := by
    intro b hb_ne
    have hdf_pos : 0 < |α * (β_bulk - b)| :=
      abs_pos.mpr (mul_ne_zero hα.ne' (sub_ne_zero.mpr hb_ne.symm))
    set target := Real.log (2 / W9Walk.aW 4)
    obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (target / (8 * |α * (β_bulk - b)|)))
    have hK_gt1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have hK_pos : 0 < K := by
      by_contra h0
      have hk0 : K = 0 := Nat.eq_zero_of_not_pos h0
      subst hk0
      norm_num at hK_gt1
    have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ (4 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) := hK_gt1.le
      have h2a : (1 : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by nlinarith [h1]
      have h2b : (K : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by nlinarith [h1]
      have h4 : (K : ℝ) ^ (4 : ℕ) = (K : ℝ) ^ (2 : ℕ) * (K : ℝ) ^ (2 : ℕ) := by ring
      rw [h4]
      nlinarith [h2a, h2b]
    have hbig : target < 8 * (K : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)| := by
      have h1 : target / (8 * |α * (β_bulk - b)|) < (K : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hK
      have h2 : target < (K : ℝ) * (8 * |α * (β_bulk - b)|) :=
        (div_lt_iff₀ (mul_pos (by norm_num) hdf_pos)).mp h1
      have h3 : (K : ℝ) * (8 * |α * (β_bulk - b)|) ≤
          8 * (K : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)| := by
        nlinarith [hK_pow, hdf_pos]
      linarith
    refine ⟨K, hK_pos, ?_⟩
    dsimp [A]
    unfold twoPhaseCoexistenceDefect
    dsimp only
    set x := Real.exp (-((8 : ℝ) * (K : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)|))
    set y := Real.exp (-(2 * ((8 : ℝ) * (K : ℝ) ^ (4 : ℕ)) * |α * (β_bulk - b)|))
    have hx_pos : 0 < x := Real.exp_pos _
    have hy_pos : 0 < y := Real.exp_pos _
    have hlog2_nn : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith [hy_pos])
    have hlog1_le : Real.log (1 + x) ≤ x := by
      have h := Real.log_le_sub_one_of_pos (by linarith [hx_pos] : 0 < 1 + x)
      linarith
    have hx_le : x ≤ W9Walk.aW 4 / 2 := by
      dsimp [x]
      have hlt_neg : -((8 : ℝ) * (K : ℝ) ^ (4 : ℕ) * |α * (β_bulk - b)|) < -target := by linarith
      have hexp := (Real.exp_lt_exp.mpr hlt_neg).le
      have hexp_t : Real.exp (-target) = W9Walk.aW 4 / 2 := by
        dsimp [target]
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos haW4_pos), inv_div]
      rwa [hexp_t] at hexp
    linarith
  have haW4_le80 : W9Walk.aW 4 ≤ 1 / 80 := by
    have h := depth_four_loss
    linarith
  have hunb : UnboundedCold A := by
    intro B
    set b' := max B (β_bulk + 1)
    have hb'_ne : b' ≠ β_bulk := by
      have h1 : β_bulk + 1 ≤ b' := le_max_right B (β_bulk + 1)
      linarith
    obtain ⟨N, hN, hAN⟩ := hoff_bulk b' hb'_ne
    exact ⟨b', le_max_left B (β_bulk + 1), N, hN, hAN.trans haW4_le80⟩
  have hgain : ColdGainOn A β_dob := coldGainOn_of_unboundedCold hunb β_dob
  refine ⟨hoff_bulk, hunb, hgain, fun {δ_cross} hδ_pos hδ_le ↦ ?_, fun {δ_cross} hδ_pos b _ _ ↦ ?_⟩
  · set b_star := β_bulk - δ_cross
    have hb_ne : b_star ≠ β_bulk := by dsimp [b_star]; linarith
    refine ⟨b_star, by dsimp [b_star]; linarith, by dsimp [b_star]; linarith,
      hoff_bulk b_star hb_ne, fun M ↦ ?_⟩
    have hsum : b_star + δ_cross = β_bulk := by dsimp [b_star]; ring
    rw [hsum]
    exact (twoPhaseCoexistenceDefect_at_bulk_eq_log_two_gt_bar80 β_bulk α M).2
  · by_cases hhit : b + δ_cross = β_bulk
    · have hne2 : b + 2 * δ_cross ≠ β_bulk := by linarith
      exact ⟨b + 2 * δ_cross, by linarith, le_rfl, hoff_bulk (b + 2 * δ_cross) hne2⟩
    · exact ⟨b + δ_cross, le_rfl, by linarith, hoff_bulk (b + δ_cross) hhit⟩

/-- Exact `SU(N)` fundamental nontrivial-center trace dichotomy (`poc6`):
    `s(exp(2 pi i / N)) = N * cos(2 pi / N)` is strictly negative on `SU(2)` (`-2`) and `SU(3)`
    (`-3 / 2`), zero on `SU(4)`, and strictly positive for every `N >= 5` (creating the positive
    secondary center well responsible for the `SU(N >= 5)` bulk first-order point). -/
theorem sun_center_trace_sign_dichotomy :
    (2 : ℝ) * Real.cos (2 * Real.pi / 2) = -2 ∧
    (3 : ℝ) * Real.cos (2 * Real.pi / 3) = -(3 / 2 : ℝ) ∧
    (4 : ℝ) * Real.cos (2 * Real.pi / 4) = 0 ∧
    (∀ N : ℕ, 5 ≤ N → 0 < (N : ℝ) * Real.cos (2 * Real.pi / (N : ℝ))) := by
  have h2 : (2 : ℝ) * Real.cos (2 * Real.pi / 2) = -2 := by
    have heq : 2 * Real.pi / 2 = Real.pi := by ring
    rw [heq, Real.cos_pi]
    norm_num
  have h3 : (3 : ℝ) * Real.cos (2 * Real.pi / 3) = -(3 / 2 : ℝ) := by
    have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h4 : (4 : ℝ) * Real.cos (2 * Real.pi / 4) = 0 := by
    have heq : 2 * Real.pi / 4 = Real.pi / 2 := by ring
    rw [heq, Real.cos_pi_div_two, mul_zero]
  refine ⟨h2, h3, h4, fun N hN ↦ ?_⟩
  have hN_real : (5 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang_pos : 0 < 2 * Real.pi / (N : ℝ) := div_pos (mul_pos two_pos hpi) hN_pos
  have hang_lt : 2 * Real.pi / (N : ℝ) < Real.pi / 2 := by
    rw [div_lt_iff₀ hN_pos]
    nlinarith [hpi]
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (N : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hang_pos, hpi], hang_lt⟩
  exact mul_pos hN_pos hcos_pos

end

end Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D
