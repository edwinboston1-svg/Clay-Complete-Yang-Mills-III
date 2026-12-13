/-
  Aperanton.ColdScheduleFormsHoldTriviallyAtTheBaseSideZero4D
  The degenerate instance of every cold-schedule form of the first two statements: at the base side
  0 a cold faithful two-loop schedule exists for every group and carrier.
-/
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

set_option linter.style.header false

/-!
# The cold-schedule forms hold trivially at the base side zero

WHAT IT PROVES. At the base side 0 a faithful two-loop schedule all of whose dyadic boxes are
under the bar exists for every group and carrier, because the defect of the side 0 is 0 by
definition. FROM WHICH HYPOTHESES: none. ITS STRENGTH: a control of every form of the first two
statements that speaks of a cold schedule: such a form must bind a positive base side or it says
nothing.

The kernel accepted this text on 2026-12-11 (the check `579020e8c7fc`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.ColdScheduleFormsHoldTriviallyAtTheBaseSideZero4D

/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F :
    Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d), ∃ (β₁ : ℝ) (δβ : ℕ → ℝ), 2 *
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β₁ ∧ (∀ m : ℕ,
    -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ δβ m) ∧ Filter.Tendsto
    δβ Filter.atTop (nhds 0) ∧ ∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
    (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase 0 m) ≤ 1 / 80)

/-- The degenerate base.  At the base side `0` every dyadic side is `0`, the swap defect of the
    side `0` is `0` by its definition, and so every faithful two-loop schedule has all its
    dyadic boxes under the bar, for every group and every carrier.  A statement that asks a
    cold two-loop schedule without a positive base side asks nothing. -/
theorem claim : Target := by
  unfold Target
  intro G _ _ _ _ _ _ _ _ d F
  have hc : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F := by
    unfold Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  refine ⟨2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F, fun _ => 0,
    le_rfl, fun _ => neg_nonpos.mpr hc.le, tendsto_const_nhds, fun m => ?_⟩
  have h0 : Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase 0 m = 0 := by
    simp [Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase]
  rw [h0]
  unfold Aperanton.LatticeGaugeModel4D.swapDefect4D
  rw [dite_eq_right (lt_irrefl 0)]
  norm_num

end Aperanton.ColdScheduleFormsHoldTriviallyAtTheBaseSideZero4D
