/-
  Aperanton/LevelsHalveAboveAColdCouplingAndOneSideWindow4D.lean -- THE WALK OF THE LEVELS FROM
  A COLD COUPLING OF THE STRONG WINDOW, AT ONE SIDE PER COUPLING, IN THE WINDOW FORM
  (LC1 TO LC6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DU (staked before this module, commit 1ff1897925).  2026-12-05.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  WHY.  `LevelsHalvingUnboundedCold4D.unboundedCold_of_levelsHalve_walk` (LH2) starts its
  schedule at the coupling `0` and asks `LevelsHalve` across the step that leaves `0`.  At the
  coupling `0` every excited ratio of the Gram slice is `0` (argued on the page, not compiled),
  so that step asks every excited ratio at the next coupling to vanish: LH2 cannot be applied.
  Here the walk starts at a cold coupling of the strong window, and no step out of `0` is asked.

    LC1 `cold_next_of_levelsHalve`.
    LC2 `coldGain_of_levelsHalve_at_one_side`.
    LC3 `unboundedCold_of_levelsHalve_at_one_side`.
    LC4 `unboundedCold_of_levelsHalve_above_strong_window`.
    LC5 `coldGainOn_of_levelsHalve_window`.
    LC6 `unboundedCold_of_levelsHalve_window_above_strong_window`.

  WHAT THIS IS NOT.  The halving is proved over no positive step at any coupling, uniformly in
  the side, here or in any module of the library.  LC1 to LC6 are welds.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdGainWindowFormAndForwardStepJoin4D
import Aperanton.ColdSetStructure4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

noncomputable section

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D

/-! ## Part 1. LC1: one step at one side -/

/-- **LC1 (`cold_next_of_levelsHalve`).** A box of the side `N` under `aW 4` at the coupling
    `b`, and the halving of the levels of the slice of that side between `b` and `b'` at every
    large truncation, give a cold box of the side `2 N` at `b'`. -/
theorem cold_next_of_levelsHalve (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (N : ℕ) [NeZero N] (hA : swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4)
    (hlev : ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b b' K) :
    swapDefect4D G C.wilsonPlaq b' (2 * N) ≤ 1 / 80 := by
  have hcomp : ∀ᶠ K : ℕ in atTop,
      normTrace G (slice4 N) C.rep b' K (2 * N) ≤ normTrace G (slice4 N) C.rep b K N + 0 :=
    hlev.mono fun K hK ↦ by
      have h := normTrace_double_le_of_levelsHalve G (slice4 N) C.rep hK N
      linarith
  exact swapDefect4D_rung_of_additive_trace_slack G C.rep hb hb' N
    (le_trans hA aW_four_le) (by norm_num) hcomp

/-! ## Part 2. LC2, LC3, LC4: the gain and the walk, at one side per coupling -/

/-- **LC2 (`coldGain_of_levelsHalve_at_one_side`).** If every cold coupling `b ≥ β₁` has ONE
    side whose box is under `aW 4` and on whose slice the levels keep at least half their gap
    between `b` and `b + δ` (at every large truncation), the gain holds. -/
theorem coldGain_of_levelsHalve_at_one_side (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hlev : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ := by
  intro b hb hc
  obtain ⟨N, hN, hA, hK⟩ := hlev b hb hc
  have hb0 : 0 ≤ b := le_trans hβ₁ hb
  exact ⟨b + δ, le_rfl, 2 * N, Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne N)),
    cold_next_of_levelsHalve G C hb0 (by linarith) N hA hK⟩

/-- **LC3 (`unboundedCold_of_levelsHalve_at_one_side`).** With a step `δ > 0` and a cold
    coupling at the threshold: (UNB). -/
theorem unboundedCold_of_levelsHalve_at_one_side (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 < δ)
    (hcold : ColdCoupling (swapDefect4D G C.wilsonPlaq) β₁)
    (hlev : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_coldGain hδ (coldGain_of_levelsHalve_at_one_side G C hβ₁ hδ.le hlev)
    le_rfl hcold

/-- The coupling `1 / (430 d)` is cold for every carrier (at the side one). -/
theorem coldCoupling_strong_window (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    ColdCoupling (swapDefect4D G C.wilsonPlaq) (1 / (430 * (d : ℝ))) :=
  ⟨1, one_pos, Aperanton.Psychrotes.carrier_cold_side_one C le_rfl⟩

/-- **LC4 (`unboundedCold_of_levelsHalve_above_strong_window`). THE CORRECTED WALK.** (UNB) from
    the halving above the coupling `1 / (430 d)`, at one side per cold coupling, with one step
    `δ > 0`. No step out of the coupling `0` is asked. -/
theorem unboundedCold_of_levelsHalve_above_strong_window (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {δ : ℝ} (hδ : 0 < δ)
    (hlev : ∀ b : ℝ, 1 / (430 * (d : ℝ)) ≤ b →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_levelsHalve_at_one_side G C (by positivity) hδ
    (coldCoupling_strong_window G C) hlev

/-! ## Part 3. LC5, LC6: the window form -/

/-- **LC5 (`coldGainOn_of_levelsHalve_window`).** The window form: for every bound `B` a step
    `δ > 0` such that every cold coupling `b` with `β₁ ≤ b ≤ B` has one side whose box is under
    `aW 4` and on whose slice the levels keep at least half their gap between `b` and `b + δ`.
    Then the window form of the gain holds. -/
theorem coldGainOn_of_levelsHalve_window (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hlev : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, β₁ ≤ b → b ≤ B →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    ColdGainOn (swapDefect4D G C.wilsonPlaq) β₁ := by
  intro B
  obtain ⟨δ, hδ, h⟩ := hlev B
  refine ⟨δ, hδ, fun b hb hbB hc ↦ ?_⟩
  obtain ⟨N, hN, hA, hK⟩ := h b hb hbB hc
  have hb0 : 0 ≤ b := le_trans hβ₁ hb
  exact ⟨b + δ, le_rfl, 2 * N, Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne N)),
    cold_next_of_levelsHalve G C hb0 (by linarith) N hA hK⟩

/-- **LC6 (`unboundedCold_of_levelsHalve_window_above_strong_window`).** (UNB) from the window
    form of the halving above the coupling `1 / (430 d)`: the step may depend on the window,
    one side per coupling, no step out of the coupling `0`. -/
theorem unboundedCold_of_levelsHalve_window_above_strong_window (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hlev : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, 1 / (430 * (d : ℝ)) ≤ b → b ≤ B →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_coldGainOn (coldGainOn_of_levelsHalve_window G C (by positivity) hlev)
    le_rfl (coldCoupling_strong_window G C)

end

end Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
