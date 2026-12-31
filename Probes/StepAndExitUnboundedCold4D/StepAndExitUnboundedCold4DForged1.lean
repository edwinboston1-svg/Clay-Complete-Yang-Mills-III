import Aperanton.StepAndExitUnboundedCold4D

/-! Control 1 of `StepAndExitUnboundedCold4D`:
the closing row offered the exit X of a window with a higher ceiling. -/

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

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) {B_Φ C_rect β_floor β_target c_lo : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target) (M₀ : ℕ) [NeZero M₀]
    (hS : StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀)
    (hXbad : ExitX G F r₀ B_Φ C_rect β_floor (β_target + 1) M₀) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) :=
  (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn hc_lo hfl_t
    M₀ hS hXbad).2
