/-
  Aperanton/OneStepCellPositive4D.lean -- A NON-NEGATIVE TEST FUNCTION HAS A POSITIVE CELL
  COEFFICIENT AT THE CELL OF EVERY POINT WHERE IT IS POSITIVE.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 7 (staked before this module, commit 838a8a8d62); second half of prediction S6.

  `cellCoeffR_pos`: for `a > 0`, a test function `f` with `0 ≤ Re f` everywhere and a point `v₀`
     with `0 < Re f(v₀)`: `0 < cellCoeffR N a f (cellSite N a v₀)`.

  The hypothesis `0 ≤ Re f` is used: a test function that changes sign can have a cell
  coefficient equal to `0` at the cell of a point where it is positive.

  What is NOT in this module.  The schedule.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCellShift4D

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

section CellPositive

variable {N : Fin 4 → ℕ}

/-- A point between `x` and the upper wall of the cell of `x` is in the cell of `x`. -/
lemma floor_div_eq_of_mem {a : ℝ} (ha : 0 < a) {x w : ℝ} (h1 : x ≤ w)
    (h2 : w < a * ((⌊x / a⌋ : ℤ) + 1)) : ⌊w / a⌋ = ⌊x / a⌋ := by
  rw [Int.floor_eq_iff]
  constructor
  · calc ((⌊x / a⌋ : ℤ) : ℝ) ≤ x / a := Int.floor_le _
      _ ≤ w / a := div_le_div_of_nonneg_right h1 ha.le
  · rw [div_lt_iff₀ ha]
    linarith [mul_comm a (((⌊x / a⌋ : ℤ) : ℝ) + 1)]

/-- **A POSITIVE CELL COEFFICIENT.** -/
theorem cellCoeffR_pos {a : ℝ} (ha : 0 < a) (f : SchwartzMap Spacetime4 ℂ)
    (hre : ∀ v : Spacetime4, 0 ≤ (f v).re) (v₀ : Spacetime4) (hv : 0 < (f v₀).re) :
    0 < cellCoeffR N a f (cellSite N a v₀) := by
  -- the integrand
  have hint : Integrable (fun v : Spacetime4 ↦ f v * cellInd N a (cellSite N a v₀) v) :=
    integrable_mul_cellInd N a f (cellSite N a v₀)
  have hreint : cellCoeffR N a f (cellSite N a v₀) =
      ∫ v : Spacetime4, (f v * cellInd N a (cellSite N a v₀) v).re := by
    unfold cellCoeffR cellCoeff
    exact (integral_re hint).symm
  rw [hreint]
  have hnn : ∀ v : Spacetime4, 0 ≤ (f v * cellInd N a (cellSite N a v₀) v).re := by
    intro v
    by_cases h : cellSite N a v = cellSite N a v₀
    · rw [cellInd_of_eq h, mul_one]
      exact hre v
    · rw [cellInd_of_ne h, mul_zero, Complex.zero_re]
  rw [integral_pos_iff_support_of_nonneg hnn hint.re]
  -- a small box at `v₀` inside the support
  have hcont : ContinuousAt (fun v : Spacetime4 ↦ (f v).re) v₀ :=
    (Complex.continuous_re.comp f.continuous).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont ((f v₀).re) hv
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℝ, b = fun μ ↦
      min (v₀ μ + ε / 2) (a * (((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1)) := ⟨_, rfl⟩
  have hbgt : ∀ μ : Fin 4, v₀ μ < b μ := by
    intro μ
    rw [hb]
    refine lt_min (by linarith) ?_
    have h1 : v₀ μ / a < ((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := (div_lt_iff₀ ha).mp h1
    linarith [mul_comm a (((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1)]
  have hsub : Set.pi Set.univ (fun μ : Fin 4 ↦ Set.Ico (v₀ μ) (b μ)) ⊆
      Function.support (fun v : Spacetime4 ↦ (f v * cellInd N a (cellSite N a v₀) v).re) := by
    intro w hw
    have hw' : ∀ μ : Fin 4, v₀ μ ≤ w μ ∧ w μ < b μ := fun μ ↦ hw μ (Set.mem_univ μ)
    have hcell : cellSite N a w = cellSite N a v₀ := by
      funext μ
      rw [cellSite_apply, cellSite_apply]
      have hlt : w μ < a * (((⌊v₀ μ / a⌋ : ℤ) : ℝ) + 1) := by
        have := (hw' μ).2
        rw [hb] at this
        exact lt_of_lt_of_le this (min_le_right _ _)
      rw [floor_div_eq_of_mem ha (hw' μ).1 hlt]
    have hdist : dist w v₀ < ε := by
      rw [dist_pi_lt_iff hε]
      intro μ
      rw [Real.dist_eq, abs_lt]
      have h1 := (hw' μ).1
      have h2 : w μ < v₀ μ + ε / 2 := by
        have := (hw' μ).2
        rw [hb] at this
        exact lt_of_lt_of_le this (min_le_left _ _)
      constructor <;> linarith
    have hpos := hball hdist
    rw [Real.dist_eq] at hpos
    have hfw : 0 < (f w).re := by
      have := (abs_lt.mp hpos).1
      linarith
    show (f w * cellInd N a (cellSite N a v₀) w).re ≠ 0
    rw [cellInd_of_eq hcell, mul_one]
    exact hfw.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_pi_Ico]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun μ _ ↦ ?_)
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  linarith [hbgt μ]

end CellPositive

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.cellCoeffR_pos
