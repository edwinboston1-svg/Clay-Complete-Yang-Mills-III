import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

/-! Control 4 of `GradedDobrushinExitAndProfileStepUnboundedCold4D`:
the row `GDX9b` offered a record of a window with a higher ceiling. -/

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
    {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ →
      ∀ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor (β_target + 1) C_rect T →
        swapDefect4D G F.wilsonPlaq T.β_bare (2 ^ T.sharpnesses.length * M₀) ≤ 1 / 80 :=
  (exists_minSide_coldBox_of_windowRecord G F r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hρ0 hρ1
    hγ₀ hγ₀_1 hsmall).elim fun M_min h ↦
    ⟨M_min, fun M₀ _ hM T hbad ↦ h.2.2 M₀ hM T hbad⟩
