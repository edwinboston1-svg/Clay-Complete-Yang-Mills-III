/-
  Aperanton/OneStepCellShift4D.lean -- THE CELL COEFFICIENTS OF A TEST FUNCTION MOVED BY LATTICE
  STEPS OF THE TIME ARE THE CELL COEFFICIENTS MOVED.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 7 (staked before this module, commit 838a8a8d62); first half of prediction S6.

  `timeShiftSite σ j`: the site `σ` moved `j` steps along the time.
  `cellSite_add_timeVec`: the cell of `v + a j e₀` is the cell of `v` moved `j` steps.
  `cellInd_add_timeVec`, `cellCoeff_shiftFn`, `cellCoeffR_shiftFn`:
     `c_{f(· - a j e₀)}(σ) = c_f(σ - j e₀)`.

  What is NOT in this module.  The positivity of a cell coefficient; the schedule.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepInequality4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

section CellShift

variable {N : Fin 4 → ℕ}

/-- The site moved `j` steps along the time. -/
def timeShiftSite (σ : Site4D N) (j : ℤ) : Site4D N :=
  Function.update σ 0 (σ 0 + ((j : ℤ) : ZMod (N 0)))

lemma timeShiftSite_zero_coord (σ : Site4D N) (j : ℤ) :
    timeShiftSite σ j 0 = σ 0 + ((j : ℤ) : ZMod (N 0)) := by
  unfold timeShiftSite
  rw [Function.update_self]

lemma timeShiftSite_neg_add (σ : Site4D N) (j : ℤ) :
    timeShiftSite (timeShiftSite σ (-j)) j = σ := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    rw [timeShiftSite_zero_coord, timeShiftSite_zero_coord]
    push_cast
    ring
  · unfold timeShiftSite
    rw [Function.update_of_ne hμ, Function.update_of_ne hμ]

/-- The cell of `v + a j e₀` is the cell of `v` moved `j` steps. -/
lemma cellSite_add_timeVec {a : ℝ} (ha : 0 < a) (v : Spacetime4) (j : ℤ) :
    cellSite N a (v + timeVec (a * (j : ℝ))) = timeShiftSite (cellSite N a v) j := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    rw [timeShiftSite_zero_coord, cellSite_apply, cellSite_apply]
    have e : (v + timeVec (a * (j : ℝ))) 0 / a = v 0 / a + (j : ℝ) := by
      show (v 0 + timeVec (a * (j : ℝ)) 0) / a = v 0 / a + (j : ℝ)
      unfold timeVec
      simp only [↓reduceIte]
      field_simp
    rw [e, Int.floor_add_intCast]
    push_cast
    ring
  · unfold timeShiftSite
    rw [Function.update_of_ne hμ, cellSite_apply, cellSite_apply]
    have e : (v + timeVec (a * (j : ℝ))) μ = v μ := by
      show v μ + timeVec (a * (j : ℝ)) μ = v μ
      unfold timeVec
      simp only [hμ, ↓reduceIte, add_zero]
    rw [e]

lemma cellInd_add_timeVec {a : ℝ} (ha : 0 < a) (σ : Site4D N) (v : Spacetime4) (j : ℤ) :
    cellInd N a σ (v + timeVec (a * (j : ℝ))) = cellInd N a (timeShiftSite σ (-j)) v := by
  by_cases hσ : cellSite N a v = timeShiftSite σ (-j)
  · have h' : cellSite N a (v + timeVec (a * (j : ℝ))) = σ := by
      rw [cellSite_add_timeVec ha, hσ, timeShiftSite_neg_add]
    rw [cellInd_of_eq h', cellInd_of_eq hσ]
  · have h' : cellSite N a (v + timeVec (a * (j : ℝ))) ≠ σ := by
      intro h2
      apply hσ
      rw [cellSite_add_timeVec ha] at h2
      rw [← h2]
      have e := timeShiftSite_neg_add (timeShiftSite (cellSite N a v) j) (-j)
      rw [neg_neg] at e
      have e2 := timeShiftSite_neg_add (cellSite N a v) j
      -- `timeShiftSite (timeShiftSite c j) (-j) = c`
      funext μ
      by_cases hμ : μ = 0
      · subst hμ
        rw [timeShiftSite_zero_coord, timeShiftSite_zero_coord]
        push_cast
        ring
      · unfold timeShiftSite
        rw [Function.update_of_ne hμ, Function.update_of_ne hμ]
    rw [cellInd_of_ne h', cellInd_of_ne hσ]

/-- **THE CELL INTEGRALS OF A TEST FUNCTION MOVED BY LATTICE STEPS.** -/
theorem cellCoeff_shiftFn {a : ℝ} (ha : 0 < a) (f : SchwartzMap Spacetime4 ℂ) (j : ℤ)
    (σ : Site4D N) :
    cellCoeff N a (shiftFn (a * (j : ℝ)) f) σ = cellCoeff N a f (timeShiftSite σ (-j)) := by
  unfold cellCoeff
  have h1 : ∫ v : Spacetime4, shiftFn (a * (j : ℝ)) f v * cellInd N a σ v =
      ∫ v : Spacetime4, f v * cellInd N a σ (v + timeVec (a * (j : ℝ))) := by
    rw [← integral_sub_right_eq_self
      (fun v : Spacetime4 ↦ f v * cellInd N a σ (v + timeVec (a * (j : ℝ))))
      (timeVec (a * (j : ℝ)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show shiftFn (a * (j : ℝ)) f v * cellInd N a σ v =
      f (v - timeVec (a * (j : ℝ))) *
        cellInd N a σ (v - timeVec (a * (j : ℝ)) + timeVec (a * (j : ℝ)))
    rw [sub_add_cancel, shiftFn_apply]
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f v * cellInd N a σ (v + timeVec (a * (j : ℝ))) =
    f v * cellInd N a (timeShiftSite σ (-j)) v
  rw [cellInd_add_timeVec ha]

theorem cellCoeffR_shiftFn {a : ℝ} (ha : 0 < a) (f : SchwartzMap Spacetime4 ℂ) (j : ℤ)
    (σ : Site4D N) :
    cellCoeffR N a (shiftFn (a * (j : ℝ)) f) σ = cellCoeffR N a f (timeShiftSite σ (-j)) := by
  unfold cellCoeffR
  rw [cellCoeff_shiftFn ha]

end CellShift

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.cellSite_add_timeVec
#print axioms Aperanton.OneStep4D.cellCoeff_shiftFn
#print axioms Aperanton.OneStep4D.cellCoeffR_shiftFn
