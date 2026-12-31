import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-! Control 2 of `WindowRecordOfColdBoxAndUnboundedColdIff4D`:
the row `WRC5` offered a box with a defect of at most `1 / 40`. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
open Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hbad : swapDefect4D G (charPlaq G R) β N ≤ 1 / 40) :
    ∀ j : ℕ, 3 ≤ j →
      0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ j * N) ∧
        swapDefect4D G (charPlaq G R) β (2 ^ j * N) ≤ 1 / 10240 :=
  swapDefect4D_two_pow_mul_le_of_cold G R β N hbad
