/-
  Known answers of root 1578,
  GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage.
  KA1: the Kantorovich matrix of the fixed weight with no coordinate fixed.
  KA2: the gauge average of a constant reads no coordinate.
-/
import Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

namespace Aperanton.KantorovichRowProbe62

/-- KA1. -/
theorem ka1 {S G : Type*} [Fintype S] [DecidableEq S] [Group G] [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] {ρ : G → G → ℝ} {W : (S → G) → ℝ}
    {C : S → S → ℝ} (hWpos : ∀ ω, 0 < W ω) (hCW : KrInterdep μ ρ W C) :
    KrInterdep μ ρ (fun u ↦ W (fixOn (∅ : Finset S) u))
      (fun s t ↦ if s ∈ (∅ : Finset S) ∨ t ∈ (∅ : Finset S) then 0 else C s t) :=
  krInterdep_comp_fixOn ∅ hWpos hCW

/-- KA2. -/
theorem ka2 {S T G : Type*} [DecidableEq S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Fintype T] (src tgt : S → T) (c : ℝ) (e : S) (ω : S → G) (x : G) :
    gaugeAvg src tgt (fun _ ↦ c) (Function.update ω e x) = gaugeAvg src tgt (fun _ ↦ c) ω :=
  gaugeAvg_free src tgt (fun _ _ ↦ rfl) ω x

end Aperanton.KantorovichRowProbe62

#print axioms Aperanton.KantorovichRowProbe62.ka1
#print axioms Aperanton.KantorovichRowProbe62.ka2
