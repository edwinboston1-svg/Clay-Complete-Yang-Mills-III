/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
import Aperanton.UVTwistedStapledTwoLoopIncrement4D
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Self-Resetting Cold-Tilt Crossover Carrying, Quantitative Local-Shift Step Counts,
# and All-Simply-Connected Two-Stage Dimensional Transmutation

Handles the compact intermediate crossover window between proved strong-coupling cold windows
(241 / 2000 on SU(2) and dobrushinColdCeiling across all compact connected simple Lie groups)
and the ultraviolet Caswell-Jones two-loop regime, backed by deterministic C micro-PoC
poc4_compact_crossover_and_allcover.c and staked prior to authoring in STAKES.md Section 5:

1. **Above-241 and above-Dobrushin self-resetting cold-tilt step criteria (zero summability)**:
   `OddSeamTwistedStapledColdStepAbove241Hyp`,
   `su2_unboundedCold_and_tendsto_of_coldTilts_above_241`,
   `OddSeamTwistedStapledColdStepAboveDobrushinHyp`, and
   `allSimple_unboundedCold_and_tendsto_of_coldTilts_above_dobrushin`.
2. **Compact-interval crossover carrying into dyadicLastColdSchedule via depth-4 1 / 90
   self-resetting cold tilts, 1 / 75 bar steps, or finite-size localShift**:
   `CompactWindowColdTiltCarryHyp`,
   `uvEntrance_of_compactWindow_coldTilt_carry`,
   `crossoverStepCount`, `uvEntrance_of_compact_bar75_or_localShift`,
   `uvTwoLoopEntranceThreshold`, and `uvTwoLoopEntranceThreshold_pos_and_anchor_bounds`.
3. **End-to-end two-stage transmutation and Clay-complete weld across all simply-connected
   compact simple Lie groups and all 20 families**:
   `simplyConnected_twoStage_unboundedCold_hasymp_and_clayComplete4D`,
   `su2_twoStage_241_unboundedCold_hasymp_and_clayComplete4D`,
   `sun_su3_and_all20_universalCover_ground_vs_so3_foil`, and
   `all20_universalCover_dobrushin_and_quotient_foil`.
GRADE AT ENTRY (2026-12-08, the desk; root 943; the text read has the digest
3600369507 36292).

WHAT IT BINDS. swapDefect4D and the last cold coupling lastColdOf on the dyadic sides
(dyadicLastColdSchedule), the tilted stapled step bound at the cold tilts of root 802
(StapledStepBoundAtCold), the proved cold windows of the library (241/2000 for SU(2), the
Dobrushin ceiling 1 / (24 d) for every compact connected simple Lie group at the sides at
least 13728), the two-loop statement S1 of root 942, and the finish-line structures
GroundedYangMills4D and ClayCompleteYangMills4D.

WHAT IT PROVES.
(1) Section 1 (OddSeamTwistedStapledColdStepAbove241Hyp,
    su2_unboundedCold_and_tendsto_of_coldTilts_above_241,
    OddSeamTwistedStapledColdStepAboveDobrushinHyp,
    allSimple_unboundedCold_and_tendsto_of_coldTilts_above_dobrushin): FROM the hypothesis
    that for every B above the proved window there is delta > 0 such that at every coupling b
    of [window, B] and every side N with swap defect at most aW 4 a stapled step bound from b
    to b + delta holds (slack 1/90, bar 1/80): the last cold schedule stays above the window,
    (UNB), the divergence of the schedule (and for SU(2) the step row with the bar 1/75).
(2) Section 2 (CompactWindowColdTiltCarryHyp, uvEntrance_of_compactWindow_coldTilt_carry,
    crossoverStepCount, uvEntrance_of_compact_bar75_or_localShift,
    uvTwoLoopEntranceThreshold, uvTwoLoopEntranceThreshold_pos_and_anchor_bounds): FROM
    CompactWindowColdTiltCarryHyp (one delta_cross > 0 for every coupling b of
    [beta_anchor, beta_uv) and every side with swap defect at most aW 4) and a cold coupling
    beta_anchor: the last cold schedule reaches beta_uv at some index. With an explicit
    count floor((beta_uv - beta_anchor) / delta_cross) + 1 of steps: FROM the swap defect at
    most 1/75 at the last cold coupling plus delta_cross at every rung below beta_uv, or FROM
    a bound 16 N^4 localShift <= K_cross at the couplings above the last cold one with defect
    at most 1/75. The entrance threshold max(Dobrushin ceiling, c1, sqrt(2 C_rem / (c1 log 2))
    + 1) is positive and satisfies the three anchor conditions of root 942.
(3) Section 3 (simplyConnected_twoStage_unboundedCold_hasymp_and_clayComplete4D,
    su2_twoStage_241_unboundedCold_hasymp_and_clayComplete4D,
    sun_su3_and_all20_universalCover_ground_vs_so3_foil,
    all20_universalCover_dobrushin_and_quotient_foil): for a simply connected group with the
    carrier of its own dimension and a side M0 >= 13728: FROM CompactWindowColdTiltCarryHyp
    on [Dobrushin ceiling, entrance threshold) and UVColdTiltTwoLoopSandwichAboveHyp above
    the threshold: (UNB), the divergence of the last cold schedule, exactly one scale of its
    two-loop asymptotics, and, given root 626's bundle on every cold two-loop schedule and
    Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp, the three finish-line structures; the
    same for SU(2) from the window 241/2000. SU(N), N >= 2, and SU(3) are simply connected
    with a positive Dobrushin ceiling under the last cold coupling of every side at least
    13728; SO(3) is not simply connected; each of the twenty families has a simply connected
    cover with these properties.

HOW IT MEETS THE OTHER ROOTS. It is the statement S2 of the finish line's list with its
weld: the range of couplings between the proved window and the threshold of root 942's
two-loop statement S1. With root 942 the whole of (UNB) and of the last-cold asymptotics
follows from S1 and S2. Against the scoreboard (root 941): S1 and S2 give its hypothesis
(1), the step row; none of the six is removed.

ITS STRENGTH. Every weld takes CompactWindowColdTiltCarryHyp (or its variants of Section 1)
as a hypothesis: a stapled step bound of a FIXED size delta_cross at EVERY coupling of a
compact range and EVERY side with a small swap defect; no statement of the module derives
it. The welds of Section 3 take in addition UVColdTiltTwoLoopSandwichAboveHyp, and for the
finish-line structures root 626's bundle and the Layer-3B statement. The counts, the
threshold's properties and the statements on the covers have no hypothesis.

THE DOMAIN OF ITS THEOREMS. Sections 1 and 2: SU(2) with its fundamental carrier; compact
connected simple Lie groups, sides at least 13728 where the Dobrushin window is used, base
sides positive. Section 3: simply connected compact connected simple Lie groups with the
carrier of the group's own dimension, plaquette function and Killing ratio; the twenty
families.

THE CONTROL WORKS: the false claim (the entrance threshold of SU(3) at C_rem = 1 is at most
0; the module proves it positive) is rejected with a type mismatch at the claim, LEAN_RC=1.

Every one of the fourteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D

noncomputable section

local instance instNeZeroTwoMulCCCA (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMulCCCA (k M : ℕ) [NeZero M] : NeZero (2 ^ k * M) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne M)⟩

/-! ## Section 1. Self-resetting depth-4 cold-tilt steps above 241 / 2000 and Dobrushin -/

/-- Self-resetting depth-4 cold-tilt step hypothesis for 4D SU(2) asked strictly above the proved
    strong-coupling window `241 / 2000`: on each compact window `[241 / 2000, B]`, some step
    `delta > 0` admits a cold-tilt stapled step bound with non-summable loss `1 / 90 < 41 / 3600`
    whenever 4 free doublings have compressed the coarse defect under `W9Walk.aW 4`. -/
def OddSeamTwistedStapledColdStepAbove241Hyp : Prop :=
  ∀ {B : ℝ}, (241 / 2000 : ℝ) < B →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ b : ℝ, (241 / 2000 : ℝ) ≤ b → b ≤ B →
        ∀ (N : ℕ) [NeZero N],
          swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq b N ≤ W9Walk.aW 4 →
          ∃ a : ℝ,
            StapledStepBoundAtCold SU2Group su2GaugeCarrier.wilsonPlaq a b (b + δ)
              (1 / 90) (1 / 80) N

/-- General-group self-resetting depth-4 cold-tilt step hypothesis asked strictly above the
    universal strong-coupling window `dobrushinColdCeiling L.repDim = 1 / (24 * L.repDim)`. -/
def OddSeamTwistedStapledColdStepAboveDobrushinHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  let β_dob := dobrushinColdCeiling L.repDim
  ∀ {B : ℝ}, β_dob < B →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ b : ℝ, β_dob ≤ b → b ≤ B →
        ∀ (N : ℕ) [NeZero N],
          swapDefect4D G L.carrier.wilsonPlaq b N ≤ W9Walk.aW 4 →
          ∃ a : ℝ,
            StapledStepBoundAtCold G L.carrier.wilsonPlaq a b (b + δ)
              (1 / 90) (1 / 80) N

private lemma coldGainOn_of_depth4_coldTilts
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hstep : ∀ {B : ℝ}, β₁ < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ b : ℝ, β₁ ≤ b → b ≤ B →
          ∀ (N : ℕ) [NeZero N],
            swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 →
            ∃ a : ℝ,
              StapledStepBoundAtCold G C.wilsonPlaq a b (b + δ) (1 / 90) (1 / 80) N) :
    ColdGainOn (swapDefect4D G C.wilsonPlaq) β₁ := by
  intro B
  set B' : ℝ := max B (β₁ + 1)
  have hβ₁_lt : β₁ < B' := lt_of_lt_of_le (by linarith) (le_max_right B (β₁ + 1))
  obtain ⟨δ, hδ_pos, hB'⟩ := hstep hβ₁_lt
  refine ⟨δ, hδ_pos, fun b hb_lo hb_hi hc ↦ ?_⟩
  obtain ⟨M, hM, hA⟩ := hc
  set N : ℕ := 2 ^ 4 * M
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos two_pos 4) hM
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  have hA4 : swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 :=
    W9Walk.lemma_W1 C.interfaceICrit_swapDefect4D b M hA 4
  have hloss4 := depth_four_loss
  have hgap : swapDefect4D G C.wilsonPlaq b N + 1 / 90 < 1 / 80 := by linarith
  obtain ⟨a, ha⟩ := hB' b hb_lo (hb_hi.trans (le_max_left B (β₁ + 1))) N hA4
  have hb0 : 0 ≤ b := le_trans hβ₁ hb_lo
  have h2N := swapDefect4D_le_of_stapledStepBoundAtCold G C.continuous_wilsonPlaq a
    (by linarith : (0 : ℝ) ≤ b + δ) hb0 (by norm_num : (0 : ℝ) ≤ 1 / 90) N hgap ha
  exact ⟨b + δ, le_rfl, 2 * N, Nat.mul_pos two_pos hN_pos, by linarith⟩

/-- From `OddSeamTwistedStapledColdStepAbove241Hyp` alone (with zero summability and nothing asked
    below `241 / 2000`), derives `UnboundedCold` on 4D SU(2), automatic schedule divergence
    `Tendsto (dyadicLastColdSchedule ...) atTop atTop`, and the frequent-side `<= 1 / 75` compact
    ceiling step clause. -/
theorem su2_unboundedCold_and_tendsto_of_coldTilts_above_241
    (h : OddSeamTwistedStapledColdStepAbove241Hyp) :
    let L_su2 := su2IsCompactConnectedSimpleLieGroup
    ∃ (M₀ : ℕ) (_ : NeZero M₀), 0 < M₀ ∧
      (∀ k : ℕ, (241 / 2000 : ℝ) ≤ dyadicLastColdSchedule SU2Group L_su2 M₀ k) ∧
      UnboundedCold (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) ∧
      Tendsto (dyadicLastColdSchedule SU2Group L_su2 M₀) atTop atTop ∧
      (∀ {B : ℝ}, 0 < B →
        ∃ δ : ℝ, 0 < δ ∧
          ∃ᶠ k : ℕ in atTop,
            B ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) ∨
              swapDefect4D SU2Group L_su2.carrier.wilsonPlaq
                (lastColdOf SU2Group L_su2 (2 ^ k * M₀) + δ) (2 ^ k * M₀) ≤ 1 / 75) := by
  intro L_su2
  obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
  set M₀ : ℕ := N₁ + 1
  have hM₀ : 0 < M₀ := Nat.succ_pos N₁
  let instM₀ : NeZero M₀ := ⟨hM₀.ne'⟩
  have hcold241 : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (241 / 2000) M₀ ≤ 1 / 80 :=
    hN₁ M₀ (Nat.le_succ N₁) (241 / 2000) (by norm_num) le_rfl
  have hplaq : L_su2.carrier.wilsonPlaq = su2GaugeCarrier.wilsonPlaq := rfl
  have hbase : (241 / 2000 : ℝ) ≤ lastColdOf SU2Group L_su2 M₀ := by
    apply le_lastColdOf SU2Group L_su2 hM₀
    rwa [hplaq]
  have hmono : Monotone (dyadicLastColdSchedule SU2Group L_su2 M₀) :=
    monotone_lastColdOf_dyadic SU2Group L_su2 hM₀
  have hall_241 : ∀ k : ℕ, (241 / 2000 : ℝ) ≤ dyadicLastColdSchedule SU2Group L_su2 M₀ k := by
    intro k
    have hk0 : dyadicLastColdSchedule SU2Group L_su2 M₀ 0 ≤
        dyadicLastColdSchedule SU2Group L_su2 M₀ k := hmono (Nat.zero_le k)
    have h0eq : dyadicLastColdSchedule SU2Group L_su2 M₀ 0 = lastColdOf SU2Group L_su2 M₀ := by
      unfold dyadicLastColdSchedule dyadicConfBase; simp
    rw [h0eq] at hk0
    exact hbase.trans hk0
  have hgain : ColdGainOn (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) (241 / 2000) :=
    coldGainOn_of_depth4_coldTilts su2GaugeCarrier (by norm_num) h
  have hunb_su2 : UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) :=
    unboundedCold_of_coldGainOn hgain le_rfl ⟨M₀, hM₀, hcold241⟩
  have hunb : UnboundedCold (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) := by
    rwa [hplaq]
  have htend : Tendsto (dyadicLastColdSchedule SU2Group L_su2 M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule SU2Group L_su2 hM₀).mp hunb
  exact ⟨M₀, instM₀, hM₀, hall_241, hunb, htend,
    (unboundedCold_iff_frequent_compact_ceiling_step SU2Group L_su2 hM₀).mp hunb⟩

/-- General-group counterpart of `su2_unboundedCold_and_tendsto_of_coldTilts_above_241` for every
    compact connected simple Lie group `(G, L)` anchored at `dobrushinColdCeiling L.repDim` from
    base side `M₀ >= 13728`. -/
theorem allSimple_unboundedCold_and_tendsto_of_coldTilts_above_dobrushin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀)
    (h : OddSeamTwistedStapledColdStepAboveDobrushinHyp L) :
    let β_dob := dobrushinColdCeiling L.repDim
    0 < β_dob ∧
    (∀ k : ℕ, β_dob ≤ dyadicLastColdSchedule G L M₀ k) ∧
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
  intro β_dob
  have hM₀_pos : 0 < M₀ := by omega
  obtain ⟨hdob_pos, hdob_win, hdob_lc, _⟩ := simple_dobrushin_cold_window G L
  have hbase : β_dob ≤ lastColdOf G L M₀ := hdob_lc hM₀_ge
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) :=
    monotone_lastColdOf_dyadic G L hM₀_pos
  have hall_dob : ∀ k : ℕ, β_dob ≤ dyadicLastColdSchedule G L M₀ k := by
    intro k
    have hk0 := hmono (Nat.zero_le k)
    have h0eq : dyadicLastColdSchedule G L M₀ 0 = lastColdOf G L M₀ := by
      unfold dyadicLastColdSchedule dyadicConfBase; simp
    rw [h0eq] at hk0
    exact hbase.trans hk0
  have hcold_dob : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_dob :=
    ⟨M₀, hM₀_pos, (hdob_win hdob_pos.le le_rfl).2 hM₀_ge⟩
  have hgain : ColdGainOn (swapDefect4D G L.carrier.wilsonPlaq) β_dob :=
    coldGainOn_of_depth4_coldTilts L.carrier hdob_pos.le h
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    unboundedCold_of_coldGainOn hgain le_rfl hcold_dob
  have htend : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀_pos).mp hunb
  exact ⟨hdob_pos, hall_dob, hunb, htend⟩

/-! ## Section 2. Compact-window crossover carrying into dyadicLastColdSchedule -/

/-- Finite compact-window cold-tilt crossover hypothesis on `[beta_anchor, beta_uv)`: asks a single
    positive step `delta_cross > 0` with non-summable depth-4 loss `1 / 90` solely at couplings
    `b in [beta_anchor, beta_uv)` (nothing asked above `beta_uv`!). -/
def CompactWindowColdTiltCarryHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor β_uv : ℝ) : Prop :=
  ∃ δ_cross : ℝ, 0 < δ_cross ∧
    ∀ b : ℝ, β_anchor ≤ b → b < β_uv →
      ∀ (N : ℕ) [NeZero N],
        swapDefect4D G L.carrier.wilsonPlaq b N ≤ W9Walk.aW 4 →
        ∃ a : ℝ,
          StapledStepBoundAtCold G L.carrier.wilsonPlaq a b (b + δ_cross)
            (1 / 90) (1 / 80) N

/-- Carries any cold anchor `ColdCoupling ... beta_anchor` (`0 <= beta_anchor`) across the compact
    crossover `[beta_anchor, beta_uv)` via `CompactWindowColdTiltCarryHyp` and absorbs the resulting
    cold box `N_top` at `b_top >= beta_uv` into the fixed dyadic tower `2^m * M0` via `far_of_laws`
    (`32 * N_top <= 2^(32 * N_top) * M0`), delivering an explicit `m_anchor` with
    `beta_uv <= dyadicLastColdSchedule G L M0 m_anchor`. -/
theorem uvEntrance_of_compactWindow_coldTilt_carry
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_anchor : ℝ} (hβ_anc_nn : 0 ≤ β_anchor)
    (hcold_anc : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor)
    (β_uv : ℝ)
    (hcarry : CompactWindowColdTiltCarryHyp L β_anchor β_uv) :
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
        obtain ⟨a, ha⟩ := hstep b_n hbn_anc hbn_lt N hA4
        have h2N := swapDefect4D_le_of_stapledStepBoundAtCold G L.carrier.continuous_wilsonPlaq a
          (by linarith : (0 : ℝ) ≤ b_n + δ) hbn_nn (by norm_num : (0 : ℝ) ≤ 1 / 90) N hgap ha
        have hc_next : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) (b_n + δ) :=
          ⟨2 * N, Nat.mul_pos two_pos hN_pos, by linarith⟩
        rcases le_or_gt β_uv (b_n + δ) with hhit | hstill
        · exact Or.inl ⟨b_n + δ, hhit, hc_next⟩
        · refine Or.inr ⟨b_n + δ, ?_, hstill, hc_next⟩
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

/-- Explicit quantitative step count `floor((beta_uv - beta_anchor) / delta_cross) + 1` for direct
    dyadic `lastColdOf` crossover increments. -/
def crossoverStepCount (β_anchor β_uv δ_cross : ℝ) : ℕ :=
  Nat.floor ((β_uv - β_anchor) / δ_cross) + 1

/-- Quantitative compact-interval crossing theorem for `dyadicLastColdSchedule` under either the
    zero-derivative `1 / 75` sublevel step or the finite-size plaquette `localShift` bound
    (`16 * N^4 * localShift <= K_cross`, `delta_cross = 1 / (1200 * K_cross)`), reaching `beta_uv`
    at the explicit index `m_anchor = crossoverStepCount beta_anchor beta_uv delta_cross`. -/
theorem uvEntrance_of_compact_bar75_or_localShift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_anchor β_uv : ℝ} (hanc : β_anchor ≤ dyadicLastColdSchedule G L M₀ 0) :
    (∀ {δ_cross : ℝ}, 0 < δ_cross →
      (∀ k : ℕ, dyadicLastColdSchedule G L M₀ k < β_uv →
        swapDefect4D G L.carrier.wilsonPlaq
          (dyadicLastColdSchedule G L M₀ k + δ_cross) (2 ^ k * M₀) ≤ 1 / 75) →
      β_uv ≤ dyadicLastColdSchedule G L M₀ (crossoverStepCount β_anchor β_uv δ_cross)) ∧
    (∀ {K_cross : ℝ}, 0 < K_cross →
      (∀ k : ℕ, dyadicLastColdSchedule G L M₀ k < β_uv →
        ∀ β : ℝ, lastColdOf G L (2 ^ k * M₀) ≤ β →
          swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ 1 / 75 →
          16 * ((2 ^ k * M₀ : ℕ) : ℝ) ^ (4 : ℕ) *
            localShift L.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ K_cross) →
      β_uv ≤
        dyadicLastColdSchedule G L M₀
          (crossoverStepCount β_anchor β_uv (1 / (1200 * K_cross)))) := by
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀
  have hcore : ∀ {δ : ℝ}, 0 < δ →
      (∀ k : ℕ, dyadicLastColdSchedule G L M₀ k < β_uv →
        dyadicLastColdSchedule G L M₀ k + δ ≤ dyadicLastColdSchedule G L M₀ (k + 1)) →
      β_uv ≤ dyadicLastColdSchedule G L M₀ (crossoverStepCount β_anchor β_uv δ) := by
    intro δ hδ hgain
    set N_st := crossoverStepCount β_anchor β_uv δ
    by_contra hlt_top
    have hlt_all : ∀ k ≤ N_st, dyadicLastColdSchedule G L M₀ k < β_uv := fun k hk ↦
      lt_of_le_of_lt (hmono hk) (not_le.mp hlt_top)
    have hlin : ∀ k ≤ N_st, β_anchor + (k : ℝ) * δ ≤ dyadicLastColdSchedule G L M₀ k := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using hanc
      | succ k ih =>
        intro hk1
        have hk : k ≤ N_st := Nat.le_of_succ_le hk1
        have h1 := ih hk
        have h2 := hgain k (hlt_all k hk)
        push_cast
        linarith
    have hN_le := hlin N_st le_rfl
    have hN_lt := hlt_all N_st le_rfl
    have hfl_lt : (β_uv - β_anchor) / δ < (N_st : ℝ) := by
      dsimp [N_st, crossoverStepCount]
      push_cast
      exact Nat.lt_floor_add_one ((β_uv - β_anchor) / δ)
    have hmul_gt : β_uv - β_anchor < (N_st : ℝ) * δ := (div_lt_iff₀ hδ).mp hfl_lt
    linarith
  refine ⟨fun {δ_cross} hδ h75 ↦ hcore hδ fun k hk ↦ ?_,
    fun {K_cross} hK hloc ↦ hcore (by positivity) fun k hk ↦ ?_⟩
  · have hNk_pos : 0 < 2 ^ k * M₀ := Nat.mul_pos (pow_pos two_pos k) hM₀
    have hstep := lastColdOf_add_le_double G L hNk_pos (h75 k hk)
    have h2 : 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ := by ring
    unfold dyadicLastColdSchedule dyadicConfBase
    rwa [← h2]
  · have hNk_pos : 0 < 2 ^ k * M₀ := Nat.mul_pos (pow_pos two_pos k) hM₀
    have hstep := lastColdOf_double_of_sublevel_slope G L hNk_pos hK fun β hβ hdef ↦ by
      rw [defectSlope_eq_localShift L.carrier.continuous_wilsonPlaq β (2 ^ k * M₀)]
      exact hloc k hk β hβ hdef
    have h2 : 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ := by ring
    unfold dyadicLastColdSchedule dyadicConfBase
    rwa [← h2]

/-- Explicit UV two-loop entrance threshold guaranteeing simultaneously `b >= dobrushinColdCeiling`,
    `b >= faithfulOneLoopSlope F_sc`, and `C_rem <= (1 / 2) * (c_1 * log 2) * b^2`. -/
def uvTwoLoopEntranceThreshold {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d) (d_rep : ℕ) (C_rem : ℝ) : ℝ :=
  let c₁ := faithfulOneLoopSlope F_sc
  max (dobrushinColdCeiling d_rep)
    (max c₁ (Real.sqrt (2 * max C_rem 0 / (c₁ * Real.log 2)) + 1))

/-- Positivity and anchor dominance bounds of `uvTwoLoopEntranceThreshold`. -/
theorem uvTwoLoopEntranceThreshold_pos_and_anchor_bounds
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d) (d_rep : ℕ) (C_rem : ℝ) :
    let β_uv := uvTwoLoopEntranceThreshold F_sc d_rep C_rem
    0 < β_uv ∧
    dobrushinColdCeiling d_rep ≤ β_uv ∧
    faithfulOneLoopSlope F_sc ≤ β_uv ∧
    C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ) := by
  intro β_uv
  set c₁ := faithfulOneLoopSlope F_sc
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl_pos : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hd_le : dobrushinColdCeiling d_rep ≤ β_uv := le_max_left _ _
  have hmax2 : max c₁ (Real.sqrt (2 * max C_rem 0 / (c₁ * Real.log 2)) + 1) ≤ β_uv :=
    le_max_right _ _
  have hc₁_le : c₁ ≤ β_uv := (le_max_left _ _).trans hmax2
  have hpos : 0 < β_uv := lt_of_lt_of_le hc₁ hc₁_le
  have hsqrt_le : Real.sqrt (2 * max C_rem 0 / (c₁ * Real.log 2)) ≤ β_uv := by
    have h1 := (le_max_right c₁ (Real.sqrt (2 * max C_rem 0 / (c₁ * Real.log 2)) + 1)).trans hmax2
    linarith
  have harg_nn : 0 ≤ 2 * max C_rem 0 / (c₁ * Real.log 2) :=
    div_nonneg (mul_nonneg zero_le_two (le_max_right C_rem 0)) hcl_pos.le
  have hsq_ge : 2 * max C_rem 0 / (c₁ * Real.log 2) ≤ β_uv ^ (2 : ℕ) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt harg_nn] at h1
  have hrem_le : C_rem ≤ (1 / 2 : ℝ) * (c₁ * Real.log 2) * β_uv ^ (2 : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_left hsq_ge
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (c₁ * Real.log 2))
    have hsimp : (1 / 2 : ℝ) * (c₁ * Real.log 2) * (2 * max C_rem 0 / (c₁ * Real.log 2)) =
        max C_rem 0 := by
      field_simp [hcl_pos.ne']
    rw [hsimp] at hmul
    exact (le_max_left C_rem 0).trans hmul
  exact ⟨hpos, hd_le, hc₁_le, hrem_le⟩

/-! ## Section 3. All-simply-connected two-stage transmutation and all-20-family cover ground -/

/-- Two-stage crossover + UV two-loop master theorem across **every** simply-connected compact
    simple Lie group `(G, L)` (`[SimplyConnectedSpace G]`):
    - Stage 0 (`simple_dobrushin_cold_window`, unconditional): `dobrushinColdCeiling L.repDim` is
      cold at every `M0 >= 13728`;
    - Stage 1 (`CompactWindowColdTiltCarryHyp` on the finite interval
      `[dobrushinColdCeiling L.repDim, beta_uv]`, with non-summable `1 / 90` cold-tilt margin):
      carries `dyadicLastColdSchedule G L M0` into `[beta_uv, infty)` at an explicit `m_anchor`;
    - Stage 2 (`UVColdTiltTwoLoopSandwichAboveHyp` on `[beta_uv, infty)`): proves `UnboundedCold`,
      automatic `Tendsto (dyadicLastColdSchedule G L M0) atTop atTop`, unique dimensionally
      transmuted physical scale `Lambda > 0` satisfying `hasymp_lastCold`, and the full
      `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and
      `ClayCompleteFaithfulYangMills4D` target. -/
theorem simplyConnected_twoStage_unboundedCold_hasymp_and_clayComplete4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀)
    {C_rem : ℝ}
    (hcross :
      CompactWindowColdTiltCarryHyp L (dobrushinColdCeiling L.repDim)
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
    uvEntrance_of_compactWindow_coldTilt_carry L hM₀_pos hdob_pos.le hcold_dob β_uv hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hm_anchor hc₁_le hrem_le huv
  refine ⟨hunb, htend, hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L F_sc hplaq hcR hℓ
    hm_anchor hc₁_le hrem_le huv hlayer2A hlayer3B

/-- Specialized 4D SU(2) two-stage theorem starting at the sharper proved cold anchor `241 / 2000`
    (`~ 6x` above `dobrushinColdCeiling 2 = 1 / 48`). -/
theorem su2_twoStage_241_unboundedCold_hasymp_and_clayComplete4D
    (F_su2 : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_su2.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_su2.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem : ℝ}
    (hcross :
      CompactWindowColdTiltCarryHyp su2IsCompactConnectedSimpleLieGroup (241 / 2000)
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
    uvEntrance_of_compactWindow_coldTilt_carry L_su2 hM₀ (by norm_num) hcold241 β_uv hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L_su2 F_su2 hℓ
      hm_anchor hc₁_le hrem_le huv
  refine ⟨M₀, instM₀, hM₀, hunb, htend, hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L_su2 F_su2 hplaq hcR hℓ
    hm_anchor hc₁_le hrem_le huv hlayer2A hlayer3B

/-- Concrete realization of the Stage-0 topological and strong-coupling Dobrushin ground across all
    simply-connected `SUNGroup N` (`2 <= N`, including SU(2) and QCD `SU3Group`) and all 20
    `CompactSimpleGaugeFamily` universal covers, contrasted against the non-simply-connected
    center-blind adjoint quotient `SONGroup 3` (`SO(3)`). -/
theorem sun_su3_and_all20_universalCover_ground_vs_so3_foil :
    (∀ (N : ℕ) (hN : 2 ≤ N),
      SimplyConnectedSpace (SUNGroup N) ∧
      0 < dobrushinColdCeiling N ∧
      0 < oneLoopBetaSlope4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN) ∧
      ∀ {M : ℕ}, 13728 ≤ M →
        dobrushinColdCeiling N ≤
          lastColdOf (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN) M) ∧
    (SimplyConnectedSpace SU3Group ∧
      Nat.card (Subgroup.center SU3Group) = 3 ∧
      dobrushinColdCeiling 3 ≤
        lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup 13728) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  refine ⟨fun N hN ↦ ?_, ?_, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩
  · set L_N := sunIsCompactConnectedSimpleLieGroup N hN
    obtain ⟨hdob_pos, _, hdob_lc, _⟩ := simple_dobrushin_cold_window (SUNGroup N) L_N
    have hrep : L_N.repDim = N := rfl
    rw [hrep] at hdob_pos hdob_lc
    exact ⟨inferInstance, hdob_pos,
      (oneLoopSlope_and_dyadicStep_pos (SUNGroup N) L_N).1,
      fun {M} hM ↦ hdob_lc hM⟩
  · obtain ⟨_, _, hdob_lc, _⟩ :=
      simple_dobrushin_cold_window SU3Group su3IsCompactConnectedSimpleLieGroup
    exact ⟨inferInstance, su3_center_card, hdob_lc le_rfl⟩

/-- Complete 20-family universal-cover realization of Stage-0 strong-coupling Dobrushin coldness
    and positive one-loop asymptotic-freedom slope across all 13 classical and 7 exceptional
    constructors of `CompactSimpleGaugeFamily`, paired with topological refusal of non-trivial
    central quotients (`2 <= fam.pi1Order`). -/
theorem all20_universalCover_dobrushin_and_quotient_foil
    (fam : CompactSimpleGaugeFamily) :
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
      0 < dobrushinColdCeiling L_sc.repDim ∧
      0 < oneLoopBetaSlope4D G_sc L_sc ∧
      ∀ {M : ℕ}, 13728 ≤ M → dobrushinColdCeiling L_sc.repDim ≤ lastColdOf G_sc L_sc M := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, _,
    _, _, _, _, _, _, _, _, _, _, _,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π,
    hq, hnot_sc, _, _, _, _, _, _, _, hcont, hsurj, _, _, _, _⟩ :=
    every_compactSimpleGaugeFamily_realized fam
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  obtain ⟨hdob_pos, _, hdob_lc, _⟩ := simple_dobrushin_cold_window G_sc L_sc
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π,
    hq, hnot_sc, hcont, hsurj, hdob_pos,
    (oneLoopSlope_and_dyadicStep_pos G_sc L_sc).1,
    fun {M} hM ↦ hdob_lc hM⟩

end

end Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
