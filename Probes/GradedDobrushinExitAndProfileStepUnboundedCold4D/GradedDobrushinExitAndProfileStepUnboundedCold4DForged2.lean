import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

/-! Control 2 of `GradedDobrushinExitAndProfileStepUnboundedCold4D`:
the row `GDX5` offered the smallness inequality at the coupling `β_target - 1`. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hbad : gradedKPDobrushinAlpha (d : ℝ) (β_target - 1) C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀)
    (hS : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) :=
  (unboundedCold_of_step_and_gradedDobrushinWindow G F r₀ hr₀ hBΦ hC_rect hfloor_nn hc_lo hfl_t
    hρ0 hρ1 hγ₀ hγ₀_1 hbad hS).2
