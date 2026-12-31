/-
  Known answers of root 1580,
  ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D.
  KA1: the forest has fifteen frozen classes.
  KA2: the root is the word `3`, of depth `0`.
  KA3: the deepest word, `6`, of depth `8`, has its parent at depth `7`.
  KA4: the frozen links of a box of side four.
-/
import Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

namespace Aperanton.KantorovichRowProbe64

/-- KA1. -/
theorem ka1 :
    (Finset.univ.filter fun p : Fin 16 × Fin 4 ↦ frozenW p.1 p.2 = true).card = 15 := by
  decide +kernel

/-- KA2. -/
theorem ka2 : ptab 3 = none ∧ depthW 3 = 0 := by
  decide

/-- KA3. -/
theorem ka3 : depthW (flip 6 2) + 1 = depthW 6 :=
  depthW_parent 6 2 true (by decide)

/-- KA4. -/
theorem ka4 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h4 : ∀ μ, N μ = 4) :
    Fixable (frozenSet (N := N)) :=
  fixable_frozenSet (fun μ ↦ by rw [h4 μ]; norm_num) (fun μ ↦ by rw [h4 μ]; exact ⟨2, rfl⟩)

end Aperanton.KantorovichRowProbe64

#print axioms Aperanton.KantorovichRowProbe64.ka1
#print axioms Aperanton.KantorovichRowProbe64.ka2
#print axioms Aperanton.KantorovichRowProbe64.ka3
#print axioms Aperanton.KantorovichRowProbe64.ka4
