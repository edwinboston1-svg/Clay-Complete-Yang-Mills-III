/-
  Aperanton.FloorClauseOfTheStepLawFromPositivity4D
  One clause of the step law of the last cold coupling proved with no hypothesis on Wilson's weight:
  the floor (last cold couplings at or above the one-loop slope from some depth on) follows from
  the step clause alone, because last cold couplings are positive and a positive sequence with
  summable two-loop steps passes every bound; so the step law is its step clause, and a cold
  sequence may be given with positivity in the place of the floor and at the bar 1/75.
-/
import Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
import Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
import Aperanton.SwapDefectSlope4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

set_option linter.style.header false

/-
  THE FLOOR CLAUSE OF THE STEP LAW IS AUTOMATIC: A POSITIVE SEQUENCE WITH SUMMABLE TWO-LOOP
  STEPS PASSES EVERY BOUND (FCP1 TO FCP5).

  ITS STRENGTH.  The module proves ONE CLAUSE of the step law of the last
  cold coupling (root 1170's `LastColdSummableTwoLoopSteps`, the second form of the first two
  marked statements) with no hypothesis on Wilson's weight: the clause that asks the last cold
  couplings to be at or above the one-loop slope from some depth on.

  WHAT IT BINDS.  The last cold schedule `dyadicLastColdSchedule`, the one-loop slope
  `faithfulOneLoopSlope` of a faithful carrier, the step law `LastColdSummableTwoLoopSteps`,
  the swap defect `swapDefect4D` and the cold sequences of root 1235's module on the finish
  line (`ColdSequenceWithSummableTwoLoopSteps`).

  WHAT IT PROVES.
  FCP1 `eventually_ge_of_pos_and_summable_twoLoop_steps` (A TOOL ON REAL SEQUENCES).  A
       sequence `y` that is positive from some index on and whose steps are
       `γ + ν / y m` up to a summable error, with `γ > 0` and `ν ≥ 0`, is at or above every
       bound from some index on: `ν / y m ≥ 0`, so every step is at least `γ` minus the error.
  FCP2 `summableTwoLoopSteps_of_summable_steps`.  FROM the step clause alone (a summable error
       and the two-loop steps of the last cold couplings from some depth on), on a base side
       `M₀ > 0`: the step law.  The last cold coupling of every box is positive (root library
       fact `lastColdOf_pos`), so FCP1 gives the floor.
  FCP3 `summableTwoLoopSteps_iff_summable_steps`.  The step law IS its step clause.
  FCP4 `coldSequence_of_pos`.  A cold sequence with summable two-loop steps may be given with
       positivity in the place of the floor.
  FCP5 `coldSequence_double_of_bar_seventy_five`.  A sequence with the floor and the steps
       whose dyadic boxes of the base `M` are under `1/75` from some index on is a cold
       sequence on the base `2 M` (the doubling law at a fixed coupling).

  FROM WHICH HYPOTHESES.  FCP1: the ones it names, on real numbers.  FCP2, FCP3: `M₀ > 0`.
  FCP4, FCP5: the clauses of the cold sequence that they do not prove.

  DOMAIN.  FCP2, FCP3: every compact connected simple Lie group datum and faithful carrier.
  FCP4, FCP5: every compact second countable Hausdorff group with a faithful carrier.

  WHAT STAYS A HYPOTHESIS.  The step clause of the law and every cold box above the
  strong-coupling band: each is asked by the statements that use it.
-/

namespace Aperanton.FloorClauseOfTheStepLawFromPositivity4D

open Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

/-- **FCP1 (a statement on real sequences: a tool).** A sequence that is positive from some
    index on and whose steps are `γ + ν / y m` up to a summable error, `γ > 0`, `ν ≥ 0`, is
    at or above every bound from some index on. -/
theorem eventually_ge_of_pos_and_summable_twoLoop_steps
    {y err : ℕ → ℝ} {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hsum : Summable err)
    (hpos : ∀ᶠ m : ℕ in atTop, 0 < y m)
    (hstep : ∀ᶠ m : ℕ in atTop, |y (m + 1) - y m - γ - ν / y m| ≤ err m) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, B ≤ y m := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hpos.and hstep)
  have hsum' : Summable (fun j : ℕ => err (j + m₀)) := (summable_nat_add_iff m₀).mpr hsum
  have herr0 : ∀ j : ℕ, 0 ≤ err (j + m₀) := fun j =>
    (abs_nonneg _).trans (hm₀ (j + m₀) (Nat.le_add_left m₀ j)).2
  have hpart : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, err (j + m₀) ≤ ∑' j : ℕ, err (j + m₀) := fun k =>
    sum_le_hasSum (Finset.range k) (fun j _ => herr0 j) hsum'.hasSum
  have hgrow : ∀ k : ℕ,
      y m₀ + (k : ℝ) * γ - ∑ j ∈ Finset.range k, err (j + m₀) ≤ y (k + m₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hm₀ (k + m₀) (Nat.le_add_left m₀ k)
      have hlow := (abs_le.mp hk.2).1
      have hdiv : 0 ≤ ν / y (k + m₀) := div_nonneg hν hk.1.le
      have hidx : k + 1 + m₀ = k + m₀ + 1 := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) * γ = (k : ℝ) * γ + γ := by
        push_cast
        ring
      rw [Finset.sum_range_succ, hidx, hcast]
      linarith [ih, hlow, hdiv]
  obtain ⟨K, hK⟩ := exists_nat_ge ((B + ∑' j : ℕ, err (j + m₀)) / γ)
  refine eventually_atTop.mpr ⟨K + m₀, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + m₀ := ⟨m - m₀, by omega⟩
  have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
  have h3 : B + ∑' j : ℕ, err (j + m₀) ≤ (k : ℝ) * γ :=
    (div_le_iff₀ hγ).mp (hK.trans hkK)
  linarith [hgrow k, hpart k, h3, (hm₀ m₀ le_rfl).1]

/-- **FCP2.** THE FLOOR CLAUSE OF THE STEP LAW IS AUTOMATIC: the step clause alone, on a
    positive base side, gives the step law of the last cold coupling. -/
theorem summableTwoLoopSteps_of_summable_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h : ∃ err : ℕ → ℝ, Summable err ∧ ∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
          faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) /
            dyadicLastColdSchedule G L M₀ m| ≤ err m) :
    LastColdSummableTwoLoopSteps L F M₀ := by
  obtain ⟨err, hsum, hstep⟩ := h
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc hlog2
  have hν : 0 ≤ (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < dyadicLastColdSchedule G L M₀ m :=
    Eventually.of_forall fun m =>
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L (dyadicConfBase_pos hM₀ m)
  exact ⟨err, hsum,
    eventually_ge_of_pos_and_summable_twoLoop_steps hγ hν hsum hpos hstep _, hstep⟩

/-- **FCP3.** The step law of the last cold coupling IS its step clause, on every positive
    base side. -/
theorem summableTwoLoopSteps_iff_summable_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    LastColdSummableTwoLoopSteps L F M₀ ↔
      ∃ err : ℕ → ℝ, Summable err ∧ ∀ᶠ m : ℕ in atTop,
        |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
            faithfulOneLoopSlope F * Real.log 2 -
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m| ≤ err m := by
  constructor
  · intro h
    obtain ⟨err, hsum, -, hstep⟩ := h
    exact ⟨err, hsum, hstep⟩
  · exact summableTwoLoopSteps_of_summable_steps L F hM₀

/-- **FCP4.** A cold sequence with summable two-loop steps, given with positivity in the
    place of the floor. -/
theorem coldSequence_of_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {y err : ℕ → ℝ}
    (hsum : Summable err) (hpos : ∀ᶠ m : ℕ in atTop, 0 < y m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |y (m + 1) - y m - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y m| ≤ err m)
    (hcold : ∀ᶠ m : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (y m) (dyadicConfBase M m) ≤ 1 / 80) :
    ColdSequenceWithSummableTwoLoopSteps F M := by
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc hlog2
  have hν : 0 ≤ (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le
  exact ⟨hM, y, err, hsum,
    eventually_ge_of_pos_and_summable_twoLoop_steps hγ hν hsum hpos hstep _, hstep, hcold⟩

/-- **FCP5.** A sequence with the floor and the two-loop steps whose dyadic boxes of the base
    `M` are under `1/75` from some index on is a cold sequence on the base `2 * M`. -/
theorem coldSequence_double_of_bar_seventy_five
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {y err : ℕ → ℝ}
    (hsum : Summable err) (hfloor : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F ≤ y m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |y (m + 1) - y m - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y m| ≤ err m)
    (h75 : ∀ᶠ m : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (y m) (dyadicConfBase M m) ≤ 1 / 75) :
    ColdSequenceWithSummableTwoLoopSteps F (2 * M) := by
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  refine ⟨Nat.mul_pos two_pos hM, y, err, hsum, hfloor, hstep, h75.mono fun m hm => ?_⟩
  have hdya : dyadicConfBase (2 * M) m = 2 * dyadicConfBase M m := by
    unfold dyadicConfBase
    ring
  rw [hdya, hplaq]
  rw [hplaq] at hm
  exact Aperanton.Klitys.swapDefect4D_double_of_le_seventy_five G F.rep (y m)
    (dyadicConfBase M m) hm

end Aperanton.FloorClauseOfTheStepLawFromPositivity4D
