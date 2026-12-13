/-
  Aperanton/TraceAmplitudeWeld4D.lean -- THE WELD OF THE AMPLITUDE TO THE TREE: THE PROVEN TWO-LOOP
  COEFFICIENT, THE TENSOR COUNT AS THE FACE COUNT OF THE CELL, AND THE PACE OF THE COLD LINE AT THE
  COUPLING OF THE KERNEL.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 24
  (staked before this module, commit fd247269fc); predictions W1, W2, W3.

  W1.  `beta0Coeff_eq_ymBeta0`, `beta1Coeff_eq_ymBeta1`: the coefficients of `BalabanUVMultiscale`
       are those of `Hyperbaino`.  `twoLoop_exponent_ymBeta`: `b₁/(2 b₀²) = 51/121` on `ymBeta1` by
       the road of `TraceTwoPointAmplitude4D`; `twoLoop_exponent_second_road`: the same number from
       the tree's own theorem `twoloop_universal_ratio_87groups`.
  W2.  `wickNorm_eq_card_cubeFace`: for an orthogonal matrix of size four the tensor count is the
       number of faces of the cell of `ContinuumO4Restoration4D`.
  W3.  `su2OneLoopStep_eq`: the one-loop step per doubling in the coupling of the kernel at `SU(2)`
       is `11 ln 2/(6π²)`; `tree_step_eq_two_mul`: the step `8 b₀ ln 2` is twice it;
       `lastCold_double_of_sublevel_slope_step`: a slope at most `1/(1200 δ)` wherever the defect is
       at most `1/75` gives `lastCold N + δ ≤ lastCold (2N)`;
       `lastCold_double_keeps_oneLoop_pace`: at the slope `π²/(2200 ln 2)` the gain is the one-loop
       step.

  WHAT THIS IS NOT.  The slope bound.  W3 takes it as `hslope`; no slope of any lattice is bounded
  here.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.TraceTwoPointAmplitude4D
import Aperanton.BufferedCollarRungThreeWeld
import Aperanton.ContinuumO4Restoration4D
import Aperanton.SwapDefectSublevelSlope4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.TraceAmplitude

open Aperanton.AllCompactSimpleLieGroups Aperanton.BalabanUVMultiscale

/-! ## W1. The proven coefficient -/

theorem beta0Coeff_eq_ymBeta0 (h : ℕ) : beta0Coeff h = Hyperbaino.ymBeta0 (h : ℝ) := by
  unfold beta0Coeff Hyperbaino.ymBeta0
  rfl

theorem beta1Coeff_eq_ymBeta1 (h : ℕ) : beta1Coeff h = Hyperbaino.ymBeta1 (h : ℝ) := by
  unfold beta1Coeff Hyperbaino.ymBeta1
  rfl

/-- The two-loop exponent on the coefficient of `Hyperbaino`, by the road of
`TraceTwoPointAmplitude4D`. -/
theorem twoLoop_exponent_ymBeta (R : CompactSimpleRootType) (hR : R.isValid) :
    Hyperbaino.ymBeta1 (R.dualCoxeter : ℝ) /
        (2 * Hyperbaino.ymBeta0 (R.dualCoxeter : ℝ) ^ 2) = 51 / 121 := by
  rw [← beta1Coeff_eq_ymBeta1, ← beta0Coeff_eq_ymBeta0]
  exact twoLoop_exponent R hR

/-- The same number by the tree's own theorem: a second road. -/
theorem twoLoop_exponent_second_road (R : CompactSimpleRootType) (hR : R.isValid) :
    Hyperbaino.ymBeta1 (R.dualCoxeter : ℝ) /
        (2 * Hyperbaino.ymBeta0 (R.dualCoxeter : ℝ) ^ 2) = 51 / 121 := by
  have h : (0 : ℝ) < (R.dualCoxeter : ℝ) := by exact_mod_cast dualCoxeter_pos R hR
  have h0 := Hyperbaino.twoloop_universal_ratio_87groups.1 (R.dualCoxeter : ℝ) h
  have h1 := h0.1
  have e : Hyperbaino.ymBeta1 (R.dualCoxeter : ℝ) /
      (2 * Hyperbaino.ymBeta0 (R.dualCoxeter : ℝ) ^ 2) =
      3 / 2 * (Hyperbaino.ymBeta1 (R.dualCoxeter : ℝ) / 3 /
        Hyperbaino.ymBeta0 (R.dualCoxeter : ℝ) ^ 2) := by
    ring
  rw [e, h1]
  norm_num

/-! ## W2. The cell -/

/-- **THE TENSOR COUNT OF THE FREE CURVATURE IS THE NUMBER OF FACES OF THE CELL.** -/
theorem wickNorm_eq_card_cubeFace (I : Matrix (Fin 4) (Fin 4) ℝ) (h : I.transpose * I = 1) :
    wickNorm I = (Fintype.card ContinuumO4Restoration4D.CubeFace4D : ℝ) := by
  rw [wickNorm_four I h, ContinuumO4Restoration4D.card_cubeFace4D]
  norm_num

end Aperanton.TraceAmplitude

/-! ## W3. The pace of the cold line at the coupling of the kernel -/

namespace Aperanton.Klitys

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D Aperanton.LastColdCoupling
open Aperanton.BalabanUVMultiscale

/-- The tree's notation for the SU(2) swap defect (local in each of its modules). -/
local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- The one-loop step per doubling at `SU(2)` in the coupling of the kernel, which multiplies the
unnormalised character: `β = 2/g²`, `1/g² = 2 b₀ ℓ`. -/
noncomputable def su2OneLoopStep : ℝ := 4 * beta0Coeff 2 * Real.log 2

theorem su2OneLoopStep_eq : su2OneLoopStep = 11 * Real.log 2 / (6 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold su2OneLoopStep beta0Coeff
  push_cast
  field_simp
  ring

theorem su2OneLoopStep_pos : 0 < su2OneLoopStep := by
  rw [su2OneLoopStep_eq]
  exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)

/-- The doubling step `8 b₀ ln 2` of `BalabanUVMultiscale` is twice the step of the kernel's
coupling: the factor is the dimension of the representation. -/
theorem tree_step_eq_two_mul : 8 * beta0Coeff 2 * Real.log 2 = 2 * su2OneLoopStep := by
  unfold su2OneLoopStep
  ring

/-- **THE PACE FROM A SLOPE BOUND ON THE SUBLEVEL SET**, in the step as the variable. -/
theorem lastCold_double_of_sublevel_slope_step {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hslope : ∀ β : ℝ, lastCold N ≤ β → Asu2 β N ≤ 1 / 75 → su2Slope β N ≤ 1 / (1200 * δ)) :
    lastCold N + δ ≤ lastCold (2 * N) := by
  have hK : (0 : ℝ) < 1 / (1200 * δ) := one_div_pos.mpr (mul_pos (by norm_num) hδ)
  have h := lastCold_double_of_sublevel_slope hN hK hslope
  have e : 1 / (1200 * (1 / (1200 * δ))) = δ := by
    field_simp
  rw [e] at h
  exact h

/-- **AT THE SLOPE `π²/(2200 ln 2)` THE COLD LINE KEEPS THE ONE-LOOP PACE.** -/
theorem lastCold_double_keeps_oneLoop_pace {N : ℕ} (hN : 0 < N)
    (hslope : ∀ β : ℝ, lastCold N ≤ β → Asu2 β N ≤ 1 / 75 →
      su2Slope β N ≤ Real.pi ^ 2 / (2200 * Real.log 2)) :
    lastCold N + 11 * Real.log 2 / (6 * Real.pi ^ 2) ≤ lastCold (2 * N) := by
  have hstep := su2OneLoopStep_pos
  rw [su2OneLoopStep_eq] at hstep
  refine lastCold_double_of_sublevel_slope_step hN hstep fun β hβ hA ↦ ?_
  have e : 1 / (1200 * (11 * Real.log 2 / (6 * Real.pi ^ 2))) =
      Real.pi ^ 2 / (2200 * Real.log 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    ring
  rw [e]
  exact hslope β hβ hA

end Aperanton.Klitys

#print axioms Aperanton.TraceAmplitude.beta0Coeff_eq_ymBeta0
#print axioms Aperanton.TraceAmplitude.beta1Coeff_eq_ymBeta1
#print axioms Aperanton.TraceAmplitude.twoLoop_exponent_ymBeta
#print axioms Aperanton.TraceAmplitude.twoLoop_exponent_second_road
#print axioms Aperanton.TraceAmplitude.wickNorm_eq_card_cubeFace
#print axioms Aperanton.Klitys.su2OneLoopStep_eq
#print axioms Aperanton.Klitys.tree_step_eq_two_mul
#print axioms Aperanton.Klitys.lastCold_double_of_sublevel_slope_step
#print axioms Aperanton.Klitys.lastCold_double_keeps_oneLoop_pace
