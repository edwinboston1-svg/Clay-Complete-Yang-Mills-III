/-
  Known answers of root 1521,
  KantorovichComparisonOfTwoGibbsWeightsOnAStar4D.
  KA1: `starC γ` joins the centre and a leaf `a` with `γ a` in both directions and is `0`
       between two leaves and at the centre.
  KA2: `centreVec` is `1` at the centre and `0` at a leaf.
  KA3: with no leaf the removed mass of the vector of the centre is at most `1` at the centre.
-/
import Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

namespace Aperanton.KantorovichRowProbe01

/-- KA1. -/
theorem ka1 {ι : Type*} (γ : ι → ℝ) (a b : ι) :
    starC γ none (some a) = γ a ∧ starC γ (some a) none = γ a ∧
      starC γ none none = 0 ∧ starC γ (some a) (some b) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- KA2. -/
theorem ka2 {ι : Type*} (a : ι) :
    centreVec (none : Option ι) = 1 ∧ centreVec (some a) = 0 :=
  ⟨rfl, rfl⟩

/-- KA3. -/
theorem ka3 (L : List (Option Empty)) :
    removed (starC fun _ : Empty ↦ (0 : ℝ)) L centreVec none ≤ 1 := by
  have h := (star_removed_le (γ := fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) (by simp) L).1
  simpa using h

end Aperanton.KantorovichRowProbe01

#print axioms Aperanton.KantorovichRowProbe01.ka1
#print axioms Aperanton.KantorovichRowProbe01.ka2
#print axioms Aperanton.KantorovichRowProbe01.ka3
