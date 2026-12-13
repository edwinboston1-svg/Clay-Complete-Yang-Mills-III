/-
  Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
  The middle range of the dial with a FREE landing: from every cold coupling of a compact
  window some cold coupling at least one fixed step further; the entrance of the last cold
  schedule into the two-loop range and the two-stage weld of root 943 from that statement.
-/
import Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D

/-!
# The compact window with a free landing

## What it binds

The swap defect `swapDefect4D` of the Wilson weight of a compact connected simple Lie group, the
cold couplings `ColdCoupling` (defect at most `1 / 80` at some side), the last cold coupling on
the dyadic sides (`dyadicLastColdSchedule`), the stapled step bound at the cold tilts of root
802 (`StapledStepBoundAtCold`), root 943's exact-landing statement
`CompactWindowColdTiltCarryHyp`, root 942's two-loop statement
`UVColdTiltTwoLoopSandwichAboveHyp`, and the finish-line structures `GroundedYangMills4D` and
`ClayCompleteYangMills4D`.

## What the module proves

* `FLG1` (`CompactWindowColdGainHyp`, `CompactWindowColdTiltFreeLandingHyp`,
  `compactWindowColdGain_of_window_empty`, `compactWindowColdTiltFreeLanding_of_carry`,
  `compactWindowColdGain_of_coldTiltFreeLanding`, `compactWindowColdGain_of_coldGainOn`).
  THE TWO FREE-LANDING FORMS: `CompactWindowColdGainHyp L β_anchor β_uv` says that for one step
  `δ_cross > 0` every cold coupling `b` of `[β_anchor, β_uv)` has a cold coupling `b'` with
  `b + δ_cross ≤ b'`; `CompactWindowColdTiltFreeLandingHyp` says the same through a stapled
  step bound from `b` to some `b' ≥ b + δ_cross` (slack `1 / 90`, bar `1 / 80`) at every side
  with swap defect at most `aW 4`. Root 943's exact-landing statement gives the second; the
  second gives the first for `β_anchor ≥ 0`; root 801's window form `ColdGainOn` gives the
  first; and the first holds with nothing asked when the window is empty.
* `FLG2` (`uvEntrance_of_compactWindow_coldGain`). THE ENTRANCE: from a cold coupling
  `β_anchor` and `CompactWindowColdGainHyp L β_anchor β_uv`, the last cold schedule of every
  base side `M₀ > 0` is at least `β_uv` at some index.
* `FLG3` (`simplyConnected_twoStage_of_compactWindow_coldGain`,
  `su2_twoStage_241_of_compactWindow_coldGain`). THE TWO-STAGE WELD WITH A FREE LANDING: for a
  simply connected group with the carrier of its own dimension and a side `M₀ ≥ 13728`: FROM
  `CompactWindowColdGainHyp` on `[Dobrushin ceiling, entrance threshold)` and
  `UVColdTiltTwoLoopSandwichAboveHyp` above the threshold: (UNB), the divergence of the last
  cold schedule, exactly one scale of its two-loop asymptotics, and, given root 626's bundle on
  every cold two-loop schedule and `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp`, the
  three finish-line structures; the same for SU(2) from the window `241 / 2000`.

## How it meets the other roots

It is the statement S2 of the finish line's list in the form of root 801's `ColdGainOn` (the
landing is free), restricted to the compact window that root 943 asks. Root 943's statement
asks the landing at exactly `b + δ_cross` for every coupling `b` of the window; a coupling at
which the swap defect of large boxes is not small (a point where two phases of the lattice
weight have equal free energy has swap defect near `log 2`) can then be met by `b + δ_cross`,
and the free landing passes over it. The two welds of root 943 follow from the welds here by
`compactWindowColdTiltFreeLanding_of_carry` and `compactWindowColdGain_of_coldTiltFreeLanding`.

## Its strength

The welds of `FLG3` take `CompactWindowColdGainHyp` and `UVColdTiltTwoLoopSandwichAboveHyp` as
hypotheses, and for the finish-line structures root 626's bundle and the Layer-3B statement;
`FLG1` and `FLG2` have no hypothesis beyond the ones they name.

## The domain of the theorems

`FLG1`, `FLG2`: every compact connected simple Lie group, every pair of couplings, every base
side `M₀ > 0`. `FLG3`: simply connected compact connected simple Lie groups with the carrier of
the group's own dimension, plaquette function and Killing ratio, `M₀ ≥ 13728`; SU(2) with its
fundamental carrier.
-/

set_option autoImplicit false

namespace Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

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
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D

noncomputable section

local instance instNeZeroTwoMulFLG (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMulFLG (k M : ℕ) [NeZero M] : NeZero (2 ^ k * M) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne M)⟩

/-! ## Section 1 (`FLG1`). The two free-landing forms -/

/-- THE COMPACT WINDOW WITH A FREE LANDING, AT THE LEVEL OF THE SWAP DEFECT: one step
    `δ_cross > 0` such that every cold coupling `b` of `[β_anchor, β_uv)` has a cold coupling
    `b'` with `b + δ_cross ≤ b'`. -/
def CompactWindowColdGainHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor β_uv : ℝ) : Prop :=
  ∃ δ_cross : ℝ, 0 < δ_cross ∧
    ∀ b : ℝ, β_anchor ≤ b → b < β_uv →
      ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b →
      ∃ b' : ℝ, b + δ_cross ≤ b' ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b'

/-- THE COMPACT WINDOW WITH A FREE LANDING, THROUGH THE STAPLED STEP: one step `δ_cross > 0`
    such that at every coupling `b` of `[β_anchor, β_uv)` and every side with swap defect at most
    `aW 4` there is a stapled step bound from `b` to some `b' ≥ b + δ_cross` (slack `1 / 90`,
    bar `1 / 80`). -/
def CompactWindowColdTiltFreeLandingHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor β_uv : ℝ) : Prop :=
  ∃ δ_cross : ℝ, 0 < δ_cross ∧
    ∀ b : ℝ, β_anchor ≤ b → b < β_uv →
      ∀ (N : ℕ) [NeZero N],
        swapDefect4D G L.carrier.wilsonPlaq b N ≤ W9Walk.aW 4 →
        ∃ b' : ℝ, b + δ_cross ≤ b' ∧ ∃ a : ℝ,
          StapledStepBoundAtCold G L.carrier.wilsonPlaq a b b' (1 / 90) (1 / 80) N

/-- **`FLG1` (`compactWindowColdGain_of_window_empty`).** When the window is empty the statement
    holds with nothing asked. -/
theorem compactWindowColdGain_of_window_empty
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ} (h : β_uv ≤ β_anchor) :
    CompactWindowColdGainHyp L β_anchor β_uv :=
  ⟨1, one_pos, fun _ hb_lo hb_hi _ ↦ absurd (lt_of_le_of_lt hb_lo hb_hi) (not_lt.mpr h)⟩

/-- **`FLG1` (`compactWindowColdTiltFreeLanding_of_carry`).** Root 943's exact-landing statement
    gives the free-landing statement through the stapled step. -/
theorem compactWindowColdTiltFreeLanding_of_carry
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ}
    (h : CompactWindowColdTiltCarryHyp L β_anchor β_uv) :
    CompactWindowColdTiltFreeLandingHyp L β_anchor β_uv := by
  obtain ⟨δ, hδ_pos, hstep⟩ := h
  refine ⟨δ, hδ_pos, fun b hb_lo hb_hi N _ hA ↦ ?_⟩
  obtain ⟨a, ha⟩ := hstep b hb_lo hb_hi N hA
  exact ⟨b + δ, le_rfl, a, ha⟩

/-- **`FLG1` (`compactWindowColdGain_of_coldTiltFreeLanding`).** The free-landing statement
    through the stapled step gives the free-landing statement at the level of the swap defect. -/
theorem compactWindowColdGain_of_coldTiltFreeLanding
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ} (hβ_anc_nn : 0 ≤ β_anchor)
    (h : CompactWindowColdTiltFreeLandingHyp L β_anchor β_uv) :
    CompactWindowColdGainHyp L β_anchor β_uv := by
  obtain ⟨δ, hδ_pos, hstep⟩ := h
  refine ⟨δ, hδ_pos, fun b hb_lo hb_hi hc ↦ ?_⟩
  obtain ⟨M, hM, hA⟩ := hc
  set N : ℕ := 2 ^ 4 * M
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos two_pos 4) hM
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  have hA4 : swapDefect4D G L.carrier.wilsonPlaq b N ≤ W9Walk.aW 4 :=
    W9Walk.lemma_W1 L.carrier.interfaceICrit_swapDefect4D b M hA 4
  have hgap : swapDefect4D G L.carrier.wilsonPlaq b N + 1 / 90 < 1 / 80 := by
    linarith [depth_four_loss]
  obtain ⟨b', hb'_ge, a, ha⟩ := hstep b hb_lo hb_hi N hA4
  have hb0 : 0 ≤ b := le_trans hβ_anc_nn hb_lo
  have h2N := swapDefect4D_le_of_stapledStepBoundAtCold G L.carrier.continuous_wilsonPlaq a
    (by linarith : (0 : ℝ) ≤ b') hb0 (by norm_num : (0 : ℝ) ≤ 1 / 90) N hgap ha
  exact ⟨b', hb'_ge, 2 * N, Nat.mul_pos two_pos hN_pos, by linarith⟩

/-- **`FLG1` (`compactWindowColdGain_of_coldGainOn`).** Root 801's window form of the gain gives
    the statement on every compact window above its base coupling. -/
theorem compactWindowColdGain_of_coldGainOn
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor : ℝ} (β_uv : ℝ)
    (h : ColdGainOn (swapDefect4D G L.carrier.wilsonPlaq) β_anchor) :
    CompactWindowColdGainHyp L β_anchor β_uv := by
  obtain ⟨δ, hδ_pos, hstep⟩ := h β_uv
  exact ⟨δ, hδ_pos, fun b hb_lo hb_hi hc ↦ hstep b hb_lo hb_hi.le hc⟩

/-! ## Section 2 (`FLG2`). The entrance of the last cold schedule -/

/-- **`FLG2` (`uvEntrance_of_compactWindow_coldGain`).** THE ENTRANCE: from a cold coupling
    `β_anchor` and the free-landing statement on `[β_anchor, β_uv)`, the last cold schedule of
    the base side `M₀` is at least `β_uv` at some index. -/
theorem uvEntrance_of_compactWindow_coldGain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_anchor : ℝ}
    (hcold_anc : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor)
    (β_uv : ℝ)
    (hgain : CompactWindowColdGainHyp L β_anchor β_uv) :
    ∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor := by
  obtain ⟨δ, hδ_pos, hstep⟩ := hgain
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
        obtain ⟨b', hb'_ge, hc_next⟩ := hstep b_n hbn_anc hbn_lt hc_n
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

/-! ## Section 3 (`FLG3`). The two-stage weld with a free landing -/

/-- **`FLG3` (`simplyConnected_twoStage_of_compactWindow_coldGain`).** THE TWO-STAGE WELD WITH A
    FREE LANDING, for a simply connected group. -/
theorem simplyConnected_twoStage_of_compactWindow_coldGain
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀)
    {C_rem : ℝ}
    (hcross :
      CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim)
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
    uvEntrance_of_compactWindow_coldGain L hM₀_pos hcold_dob β_uv hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hm_anchor hc₁_le hrem_le huv
  refine ⟨hunb, htend, hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L F_sc hplaq hcR hℓ
    hm_anchor hc₁_le hrem_le huv hlayer2A hlayer3B

/-- **`FLG3` (`su2_twoStage_241_of_compactWindow_coldGain`).** THE TWO-STAGE WELD WITH A FREE
    LANDING for SU(2), from the proved cold window `241 / 2000`. -/
theorem su2_twoStage_241_of_compactWindow_coldGain
    (F_su2 : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_su2.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_su2.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem : ℝ}
    (hcross :
      CompactWindowColdGainHyp su2IsCompactConnectedSimpleLieGroup (241 / 2000)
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
    uvEntrance_of_compactWindow_coldGain L_su2 hM₀ hcold241 β_uv hcross
  obtain ⟨_, hunb, htend, hex_Λ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L_su2 F_su2 hℓ
      hm_anchor hc₁_le hrem_le huv
  refine ⟨M₀, instM₀, hM₀, hunb, htend, hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L_su2 F_su2 hplaq hcR hℓ
    hm_anchor hc₁_le hrem_le huv hlayer2A hlayer3B

end

end Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
