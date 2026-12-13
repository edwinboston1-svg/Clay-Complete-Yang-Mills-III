/-
  Aperanton.ColdReadSchedulesTendToInfinityUnderTheFirstTwoStatements4D
  Under the first two marked statements with the two size conditions, every schedule that the
  finish line reads tends to infinity.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

set_option linter.style.header false

/-!
# Cold read schedules tend to infinity under the first two statements

## What it binds

`ColdReadSchedule` (root 961: the schedules along which the finish line reads the third to the
sixth statement, in its two forms: a faithful two-loop schedule whose dyadic boxes are cold, and
the last cold schedule of the base), `UVColdTiltTwoLoopSandwichAboveHyp` (the first statement),
`dyadicLastColdSchedule` (the anchor of the second statement), `faithfulOneLoopSlope`.

## What it proves

* `coldReadSchedule_tendsto_atTop`: EVERY COLD READ SCHEDULE TENDS TO INFINITY. FROM the first
  statement above a threshold `β_uv` with a constant `C_rem`, the anchor
  `β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor`, `c₁ ≤ β_uv` and
  `C_rem ≤ (1/2) (c₁ log 2) β_uv²`, where `c₁ = faithfulOneLoopSlope F`: every `β_sc` with
  `ColdReadSchedule L F M₀ M₁ β_sc`, of either form, tends to `+∞`.

## Its domain

Every compact connected simple Lie group datum `L` on a group `G : Type` with a faithful carrier
`F`, every base `M₀ ≠ 0`, every second base `M₁`.

## Its strength

A tool. It proves none of the seven statements and it changes the count of none. It says that
the third to the sixth statement, which the finish line asks along cold read schedules only, are
asked along divergent schedules only, once the first two statements hold with the two size
conditions. The two-loop form needs none of the four hypotheses
(`faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop`); the last cold form is the flow of
`hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich`.
-/

namespace Aperanton.ColdReadSchedulesTendToInfinityUnderTheFirstTwoStatements4D

open Aperanton.UVTwistedStapledTwoLoopIncrement4D in
/-- **Every cold read schedule tends to infinity.** FROM the first statement above `β_uv` with
    the constant `C_rem`, the anchor of the second statement, `c₁ ≤ β_uv` and
    `C_rem ≤ (1/2) (c₁ log 2) β_uv²`: a schedule that the finish line reads at the bases `M₀`
    and `M₁`, of either form, tends to `+∞`. Domain: every compact connected simple Lie group
    datum with a faithful carrier and every base `M₀ ≠ 0`. -/
theorem coldReadSchedule_tendsto_atTop
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (d : ℕ)
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    (β_uv C_rem : ℝ) (m_anchor : ℕ)
    (hanchor : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hc1 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem)
    (M₁ : ℕ) (β_sc : ℕ → ℝ)
    (hread :
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F M₀ M₁ β_sc) :
    Filter.Tendsto β_sc Filter.atTop Filter.atTop := by
  rcases hread with ⟨β₁, δβ, hβ₁, hδlo, -, -, rfl⟩ | ⟨-, rfl⟩
  · exact (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F (NeZero.pos M₀) hβ₁ hδlo).1
  · exact (hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich
      L F (zero_lt_one : (0 : ℝ) < 1) hanchor hc1 hrem huv).2.2.1

end Aperanton.ColdReadSchedulesTendToInfinityUnderTheFirstTwoStatements4D
