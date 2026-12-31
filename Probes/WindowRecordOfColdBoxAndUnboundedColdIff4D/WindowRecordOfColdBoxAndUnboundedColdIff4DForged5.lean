import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-! Control 5 of `WindowRecordOfColdBoxAndUnboundedColdIff4D`:
the row `WRC4` offered the inequality on the sharpness at the full box at `1 / 1280`. -/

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
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (M₀ : ℕ) [NeZero M₀]
    {B_Φ C_rect β_target β a : ℝ} (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (htarget : 0 ≤ β_target) (hβ : 0 ≤ β) (ha : 0 < a)
    (hεh : 2 * (a * (d : ℝ)) * (Fintype.card (Link4D (boxHalf4D M₀)) : ℝ) ≤ 1 / 2560)
    (hbad : 2 * (a * (d : ℝ)) * (Fintype.card (Link4D (boxFull4D M₀)) : ℝ) ≤ 1 / 1280)
    (hD : |swapDefect4D G F.wilsonPlaq β (2 * M₀)| ≤ 1 / 2560) :
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.β_bare = β ∧ T.sharpnesses = [a] ∧ T.β_eff = 0 ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ 0 β_target C_rect T :=
  exists_windowRecord_of_small_defect G F r₀ hr₀ M₀ hBΦ hC_rect htarget hβ ha hεh hbad hD
