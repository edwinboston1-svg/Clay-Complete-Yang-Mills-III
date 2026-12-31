import Aperanton.StepAndExitUnboundedCold4D

/-!
# Probe of `StepAndExitUnboundedCold4D`: known answers

Each example has a definite content; a changed definition or theorem of the module makes it fail.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.StepAndExitUnboundedCold4D

/-- K1: the exit X over an empty window holds, by the two window fields of the tube. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) {B_Φ C_rect β_floor β_target : ℝ} (M₀ : ℕ) [NeZero M₀]
    (h : β_target < β_floor) : ExitX G F r₀ B_Φ C_rect β_floor β_target M₀ :=
  fun _ hT ↦ absurd (hT.hβ_lo.trans hT.hβ_hi) (not_le.mpr h)

/-- K2: the step S is the statement written in the header, word for word. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ C_rect β_floor β_target c_lo : ℝ) (M₀ : ℕ) [NeZero M₀] :
    StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀ ↔
      ∀ {β_bare : ℝ}, β_target < β_bare →
        ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
          T.β_bare = β_bare →
          InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T →
          β_target < T.β_eff →
          ∃ T' : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
            T'.β_bare = β_bare ∧
            T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
            InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T' ∧
            c_lo ≤ T.β_eff - T'.β_eff :=
  Iff.rfl

/-- K3: with the fall `1` and the window ceiling `0`, the bare coupling `5 / 2` has a cold
    box of the side `2 ^ m * M₀` with `m ≤ 3`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) {B_Φ C_rect : ℝ} (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (M₀ : ℕ) [NeZero M₀]
    (hS : StepS G F r₀ B_Φ C_rect 0 0 1 M₀) (hX : ExitX G F r₀ B_Φ C_rect 0 0 M₀) :
    ∃ m : ℕ, m ≤ 3 ∧ swapDefect4D G F.wilsonPlaq (5 / 2) (2 ^ m * M₀) ≤ 1 / 80 := by
  obtain ⟨m, hm, hcold⟩ :=
    (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect le_rfl one_pos le_rfl
      M₀ hS hX).1 (β_bare := 5 / 2) (by norm_num)
  have hfl : Nat.floor (((5 : ℝ) / 2 - 0) / 1) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hfl] at hm
  exact ⟨m, hm, hcold⟩

/-- K4: the conclusion of the closing row is (UNB) as the library defines it. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ↔
      ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80 :=
  Iff.rfl
