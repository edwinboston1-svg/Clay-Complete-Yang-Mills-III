import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-! Control 4 of `WindowRecordOfColdBoxAndUnboundedColdIff4D`:
the row `WRC3` offered a weight bounded below by `-1`. -/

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
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) (hbad : ∀ U, -1 ≤ w U)
    (V : Link4D Nc → G) :
    ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U ∂(linkHaar4D G Nf) ≤
      Real.exp (2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ)) *
        ∫ U, w U ∂(linkHaar4D G Nf) :=
  (blockWeight_two_sided G hs hb a hw hbad V).2
