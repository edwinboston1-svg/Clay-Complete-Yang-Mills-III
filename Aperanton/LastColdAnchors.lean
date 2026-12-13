/-
  Aperanton/LastColdAnchors.lean -- THE KNOWN VALUES OF THE LAST COLD COUPLING.

  `LastColdCoupling.lastCold N` is the largest coupling at which the box of side `N` of Wilson's
  SU(2) theory is cold.  This module reads off it what three lanes proved at one coupling.

   1. `lastCold_one_ge`: `1/859 ≤ lastCold 1` (lane A1, `Psychrotes.su2_cold_below_859`).
   2. `lastCold_ge_of_le`: `1/859 ≤ lastCold N` for every `N ≥ 64` (with lane A2,
      `SwapDefectEverySide.su2_cold_all_sides`).
   3. `lastCold_double_gain`: `lastCold N + 1 / (3276800 N⁴) ≤ lastCold (2 N)` (lane A1,
      `Psychrotes.su2_cold_persists`).  The last cold coupling strictly increases along the
      doublings of the side.

  The gain of item 3 is summable along the doublings: it gives no rate.  A gain that does not
  shrink with the side is the content of `ColdWithARate`
  (`LastColdCoupling.su2_coldWithARate_iff_lastCold_linear`) and is not proved here.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LastColdCoupling
import Aperanton.ColdSetStructure4D
import Aperanton.SwapDefectEverySide

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Aperanton.LastColdAnchors

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LastColdCoupling

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- Lane A1's anchor: the side one is cold up to `1/859`. -/
theorem lastCold_one_ge : (1 / 859 : ℝ) ≤ lastCold 1 :=
  le_lastCold one_pos (Aperanton.Psychrotes.su2_cold_below_859 le_rfl)

/-- With lane A2's law at one coupling: every side from `64` on is cold up to `1/859`. -/
theorem lastCold_ge_of_le {N : ℕ} (hN : 64 ≤ N) : (1 / 859 : ℝ) ≤ lastCold N :=
  le_lastCold (by omega)
    (Aperanton.SwapDefectEverySide.su2_cold_all_sides (1 / 859) one_pos
      (Aperanton.Psychrotes.su2_cold_below_859 le_rfl) (by omega : 64 * 1 ≤ N))

/-- Lane A1's persistence: the gain of the last cold coupling along a doubling of the side. -/
theorem lastCold_double_gain {N : ℕ} (hN : 0 < N) :
    lastCold N + 1 / (3276800 * (N : ℝ) ^ 4) ≤ lastCold (2 * N) := by
  have hcold : Asu2 (lastCold N) N ≤ 1 / 80 := lastCold_mem hN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos : (0 : ℝ) < 3276800 * (N : ℝ) ^ 4 := by positivity
  refine le_lastCold (Nat.mul_pos two_pos hN) (Aperanton.Psychrotes.su2_cold_persists hcold ?_)
  rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  exact (mul_one_div_cancel hpos.ne').le

/-- The last cold coupling strictly increases along a doubling of the side. -/
theorem lastCold_lt_double {N : ℕ} (hN : 0 < N) : lastCold N < lastCold (2 * N) := by
  have h := lastCold_double_gain hN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos : (0 : ℝ) < 1 / (3276800 * (N : ℝ) ^ 4) := by positivity
  linarith

end Aperanton.LastColdAnchors

#print axioms Aperanton.LastColdAnchors.lastCold_one_ge
#print axioms Aperanton.LastColdAnchors.lastCold_ge_of_le
#print axioms Aperanton.LastColdAnchors.lastCold_double_gain
#print axioms Aperanton.LastColdAnchors.lastCold_lt_double
