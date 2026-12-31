/-
  Known answers of root 1581,
  KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D.
  KA1: the forest takes `46` out of the row of the class of the word `0` and the direction `3`.
  KA2: and `58` out of the row of the class of the word `1` and the direction `2`.
  KA3: the sum of the constant one over the six planes.
  KA4: the row over the free links at `k = 1/4`, `t = 1/10`.
-/
import Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
open Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

namespace Aperanton.KantorovichRowProbe65

/-- KA1. -/
theorem ka1 : lbW 0 3 = 46 := by
  decide +kernel

/-- KA2. -/
theorem ka2 : lbW 1 2 = 58 := by
  decide +kernel

/-- KA3. -/
theorem ka3 :
    ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, (fun _ : Fin 4 × Fin 4 ↦ (1 : ℕ)) pq.1 =
      1 + 1 + 1 + 1 + 1 + 1 :=
  sum_planes fun _ ↦ 1

/-- KA4. -/
theorem ka4 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (hE : ∀ μ : Fin 4, Even (N μ)) (x : KeptLink N) (hx : x ∉ frozenSet (N := N)) :
    ∑ y : KeptLink N, (if y ∈ frozenSet (N := N) then 0 else rowC (1 / 4) (1 / 10) x y) ≤
      104 * (2 * (1 / 4 : ℝ) * (1 / 10)) ^ 2 / (1 - 6 * (2 * (1 / 4 : ℝ) * (1 / 10)) ^ 2) :=
  rowC_free_row_le h2 hE (by norm_num) x hx

end Aperanton.KantorovichRowProbe65

#print axioms Aperanton.KantorovichRowProbe65.ka1
#print axioms Aperanton.KantorovichRowProbe65.ka2
#print axioms Aperanton.KantorovichRowProbe65.ka3
#print axioms Aperanton.KantorovichRowProbe65.ka4
