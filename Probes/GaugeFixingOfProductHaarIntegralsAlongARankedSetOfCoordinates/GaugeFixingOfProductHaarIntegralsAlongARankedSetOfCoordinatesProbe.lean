/-
  Known answers of root 1577,
  GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates.
  KA1: fixing no coordinate changes nothing.
  KA2: the action of `γ γ⁻¹` is the action of `γ` after that of `γ⁻¹`.
  KA3: the gauge fixing on the empty set of edges.
-/
import Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

namespace Aperanton.KantorovichRowProbe61

/-- KA1. -/
theorem ka1 {S G : Type*} [DecidableEq S] [Group G] (u : S → G) :
    fixOn (∅ : Finset S) u = u :=
  fixOn_empty u

/-- KA2. -/
theorem ka2 {S T G : Type*} [Group G] (src tgt : S → T) (γ : T → G) (u : S → G) :
    act src tgt (γ * γ⁻¹) u = act src tgt γ (act src tgt γ⁻¹ u) :=
  act_mul src tgt γ γ⁻¹ u

/-- KA3. -/
theorem ka3 {S T G : Type*} [Fintype S] [DecidableEq S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (src tgt : S → T) {H : (S → G) → ℝ} {K : ℝ} (hH : Measure.Obs H K)
    (hinv : ∀ (γ : T → G) (u : S → G), H (act src tgt γ u) = H u) :
    ∫ u, H u ∂(Measure.conf (probHaar G)) =
      ∫ u, H (fixOn (∅ : Finset S) u) ∂(Measure.conf (probHaar G)) :=
  integral_eq_integral_fixOn_of_act src tgt hH hinv (fun e ↦ src e) (fun _ ↦ 0) ∅ (by simp)
    (by simp)

end Aperanton.KantorovichRowProbe61

#print axioms Aperanton.KantorovichRowProbe61.ka1
#print axioms Aperanton.KantorovichRowProbe61.ka2
#print axioms Aperanton.KantorovichRowProbe61.ka3
