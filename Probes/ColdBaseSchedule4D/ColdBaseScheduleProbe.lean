/-
  ColdBaseScheduleProbe.lean -- the ACCEPTED side of the two-sided probe of
  Aperanton/ColdBaseSchedule4D.lean.  The known answers K-C1 of section 37 of the slope page, fixed
  before any run.  It must elaborate with no error and no warning.
-/
import Aperanton.ColdBaseSchedule4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.flexible false
set_option maxSynthPendingDepth 3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ColdBaseSchedule4D

namespace Aperanton.ColdBaseScheduleProbe

/-- K-C1: the bar times `68` is `17/20`. -/
theorem k_c1_bar : (68 : ℝ) * (1 / 80) = 17 / 20 := by norm_num

/-- K-C1: the base has the physical size `ℓ` when the spacing is `ℓ` over its side. -/
theorem k_c1_base (ℓ : ℝ) (nb : ℕ) (hnb : 0 < nb) : (nb : ℝ) * (ℓ / (nb : ℝ)) = ℓ := by
  have hne : (nb : ℝ) ≠ 0 := by exact_mod_cast hnb.ne'
  field_simp

/-- K-C1: the side of the torus in physical units is `2 · 2^r · ℓ`. -/
theorem k_c1_side (ℓ : ℝ) (nb r : ℕ) (hnb : 0 < nb) :
    ((2 * (2 ^ r * nb) : ℕ) : ℝ) * (ℓ / (nb : ℝ)) = 2 * (2 : ℝ) ^ r * ℓ := by
  have hne : (nb : ℝ) ≠ 0 := by exact_mod_cast hnb.ne'
  push_cast
  field_simp

/-- The rate of a shift by three base sides of side five is `(17/20)^3`. -/
theorem k_c_rate : (17 / 20 : ℝ) ^ (((3 * 5 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = (17 / 20 : ℝ) ^ 3 :=
  rate_of_base_shift (by norm_num) 3

/-- At `ℓ = 1` the rate of a shift by two base sides is `e^{−2 log(20/17)}`. -/
theorem k_c_gap : Real.exp (-(Real.log (20 / 17) / 1) * (((2 : ℕ) : ℝ) * 1)) = (17 / 20 : ℝ) ^ 2 :=
  exp_neg_gap_mul one_pos 2

/-- In the module, at the kernel's SU(2) carrier: a base at the bar, three doublings. -/
theorem k_c_module {β : ℝ} {nb : ℕ} (hnb : 0 < nb)
    (h : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β nb ≤ 1 / 80) :
    68 * swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 ^ 3 * nb) ≤
      (17 / 20 : ℝ) ^ (2 ^ 3) :=
  (dyad_rate_of_cold_base su2GaugeCarrier hnb h 3).1

end Aperanton.ColdBaseScheduleProbe

#print axioms Aperanton.ColdBaseScheduleProbe.k_c1_bar
#print axioms Aperanton.ColdBaseScheduleProbe.k_c1_base
#print axioms Aperanton.ColdBaseScheduleProbe.k_c1_side
#print axioms Aperanton.ColdBaseScheduleProbe.k_c_rate
#print axioms Aperanton.ColdBaseScheduleProbe.k_c_gap
#print axioms Aperanton.ColdBaseScheduleProbe.k_c_module
