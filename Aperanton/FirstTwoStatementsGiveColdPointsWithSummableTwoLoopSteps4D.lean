/-
  Aperanton.FirstTwoStatementsGiveColdPointsWithSummableTwoLoopSteps4D
  Necessary conditions of the first two statements: a sequence of couplings with summable two-loop
  steps whose dyadic boxes are cold, and any such sequence gives the unbounded cold couplings.
-/
import Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

set_option linter.style.header false

/-!
# What the first two statements must imply is a statement about cold points

WHAT IT PROVES. Every filling of the first four hypotheses of the Main Theorem yields a sequence
of couplings with summable two-loop steps whose dyadic boxes are cold; and any such sequence, cold
only from some index on and not at the last cold coupling, already gives the unbounded cold
couplings. FROM WHICH HYPOTHESES: for the first half the four hypotheses themselves; for the
second the sequence alone. ITS STRENGTH: a necessary condition and a tool: what the pair must
imply is a statement about cold points, not about the supremum of the cold set.

The kernel accepted this text on 2026-12-11 (the check `696dfc09bd56`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.FirstTwoStatementsGiveColdPointsWithSummableTwoLoopSteps4D

/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (L :
    Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F :
    Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d) (M₀ : ℕ), 0 < M₀ → ((∀ (β_uv
    C_rem : ℝ) (m_anchor : ℕ), β_uv ≤
    Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule G L
    M₀ m_anchor → Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β_uv →
    C_rem ≤ (1 / 2 : ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F *
    Real.log 2) * β_uv ^ (2 : ℕ) →
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem
    → ∃ (y err : ℕ → ℝ), Summable err ∧ (∀ᶠ m : ℕ in Filter.atTop,
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ y m) ∧ (∀ᶠ m : ℕ in
    Filter.atTop, |y (m + 1) - y m -
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2 - ((51 / 121
    : ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2 * Real.log 2)
    / y m| ≤ err m) ∧ (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
    (y m) (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m) ≤ 1 / 80)) ∧ ((∃ (y err : ℕ →
    ℝ), Summable err ∧ (∀ᶠ m : ℕ in Filter.atTop,
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ y m) ∧ (∀ᶠ m : ℕ in
    Filter.atTop, |y (m + 1) - y m -
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2 - ((51 / 121
    : ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2 * Real.log 2)
    / y m| ≤ err m) ∧ (∀ᶠ m : ℕ in Filter.atTop, Aperanton.LatticeGaugeModel4D.swapDefect4D G
    L.carrier.wilsonPlaq (y m) (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m) ≤ 1 /
    80)) → Aperanton.UnboundedCold.UnboundedCold (Aperanton.LatticeGaugeModel4D.swapDefect4D G
    L.carrier.wilsonPlaq))))

open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D in
open Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D in
/-- What every filling of the first four hypotheses of the finish line gives, and what that
    gives in turn.  First part: from the anchor, the two size conditions and the sandwich by
    cold tilts, a sequence of couplings with summable two-loop steps whose dyadic boxes are
    all cold (the last cold schedule itself).  Second part: any sequence of couplings with
    summable two-loop steps whose dyadic boxes are cold from some index on gives the unbounded
    cold couplings; the supremum of the cold set is not read. -/
theorem claim : Target := by
  unfold Target
  intro G _ _ _ _ _ _ _ _ L d F M₀ hM₀
  refine ⟨?_, ?_⟩
  · intro β_uv C_rem m_anchor h1 h2 h3 h4
    have : NeZero M₀ := ⟨hM₀.ne'⟩
    obtain ⟨err, hsum, hfloor, hstep⟩ :=
      summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor
        L F h1 h2 h3 h4
    exact ⟨Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀,
      err, hsum, hfloor, hstep,
      fun m => Aperanton.SimpleLieMatrixReduction4D.lastColdOf_mem G L
        (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀ m)⟩
  · rintro ⟨y, err, hsum, hfloor, hstep, hcold⟩
    intro B
    have htend : Filter.Tendsto y Filter.atTop Filter.atTop :=
      (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps
        F (ℓ_conf := 1) one_pos hM₀ y err hfloor hstep hsum).2.1
    obtain ⟨m, hm1, hm2⟩ := ((htend.eventually_ge_atTop B).and hcold).exists
    exact ⟨y m, hm1, Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m,
      Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀ m, hm2⟩

end Aperanton.FirstTwoStatementsGiveColdPointsWithSummableTwoLoopSteps4D
