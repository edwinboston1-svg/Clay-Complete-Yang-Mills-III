import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

/-! Control 3 of `GradedDobrushinExitAndProfileStepUnboundedCold4D`:
the row `GDX8` offered a profile of the patch potential that falls with the coupling. -/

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
    {β_floor β_target c_lo ρ γ₀ : ℝ} {Bfun Cfun : ℝ → ℝ}
    (hbad : Antitone Bfun) (hCmono : Monotone Cfun)
    (hBwin : 0 ≤ Bfun β_target) (hCwin : 0 ≤ Cfun β_target)
    (hfloor_nn : 0 ≤ β_floor) (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target (Cfun β_target)
      (Bfun β_target / ρ ^ r₀) ρ ≤ 1 - γ₀)
    (hS : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      StepSP G F r₀ (Bfun β_target) β_floor β_target c_lo Bfun Cfun M₀) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) :=
  (unboundedCold_of_profileStep_and_gradedDobrushinWindow G F r₀ hr₀ hbad hCmono hBwin hCwin
    hfloor_nn hc_lo hfl_t hρ0 hρ1 hγ₀ hγ₀_1 hsmall hS).2
