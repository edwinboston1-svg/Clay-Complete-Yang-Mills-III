import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-! Control 3 of `WindowRecordOfColdBoxAndUnboundedColdIff4D`:
the row `WRC6` offered the smallness inequality at the coupling `β_target - 1`. -/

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
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (htarget : 0 ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hbad : gradedKPDobrushinAlpha (d : ℝ) (β_target - 1) C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      (UnboundedCold (swapDefect4D G F.wilsonPlaq) ↔
        ∀ B : ℝ, ∃ M₀ : ℕ, ∃ _ : NeZero M₀, M_min ≤ M₀ ∧
          ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
            B ≤ T.β_bare ∧
            InGeneralRangeCoupledExitTube G F r₀ B_Φ 0 β_target C_rect T) :=
  unboundedCold_iff_windowRecords G F r₀ hr₀ hBΦ hC_rect htarget hρ0 hρ1 hγ₀ hγ₀_1 hbad
