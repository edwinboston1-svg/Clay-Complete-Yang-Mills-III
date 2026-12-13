/-
  Aperanton/SliceGapAlongLastCold.lean -- THE GAP TRANSFER ON WILSON EXPECTATIONS, ALONG THE LAST
  COLD COUPLINGS, WITH NO HYPOTHESIS; AND THE CONTROL THAT SAYS WHAT IT DOES NOT CERTIFY.

  The tree's Theorem A, `RepresentationScheme.continuum_bridge_of_cold_rungs`, transfers the gap
  `(13/80)/(M a_UV)` to the datum of a representation scheme along cold rungs.  For SU(2) each of
  its hypotheses is now a theorem:
    the cold rungs       `LastColdCoupling.lastCold (rungN M m)`: the defect there is exactly 1/80;
    the scheme           lane A5's `SliceFieldState4D.su2SliceScheme`, whose lattice states are
                         limits, in the time extent, of Wilson expectations;
    the defect is ≥ 0    `CompactNonAbelianGaugeCarrier.interfaceICrit_swapDefect4D`.

  What is proved.
   1. `su2_slice_gap_along_lastCold`: for every base side `M ≠ 0` and every spacing `a_UV > 0`,
      the datum of the time-slice fields of SU(2), read along the last cold couplings of the
      rungs, satisfies `OSHasMassGap` with the gap `(13/80)/(M a_UV)`.  No hypothesis.
   2. `bar_along_lastColdSchedule`: on that schedule the defect of every rung is exactly `1/80`,
      so the rungs are warm; the tree's Theorem N makes this necessary for a positive time
      variance.
   3. THE CONTROL.  `su2_slice_gap_zero_schedule`: the same gap statement holds along the zero
      schedule; `su2_slice_trivial_zero_schedule` (lane A5's
      `ev_trivial_of_defect_tendsto_zero`): there the datum carries no connected correlation
      across any positive time.  So `OSHasMassGap` of a datum does not certify that the datum is
      not trivial.

  What is NOT proved.  No nonzero connected correlation of the datum of item 1 at a positive
  time is proved; without one, item 1 says nothing about a theory.  The schedule of item 1 is not
  proved to tend to infinity (that is the rate, `LastColdCoupling`).  The datum lives on the time
  axis over a three-torus of fixed physical side; nothing here is on four-dimensional space, and
  no limit of rescaled fields is taken.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LastColdCoupling
import Aperanton.SliceFieldState4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Aperanton.SliceGapAlongLastCold

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.LastColdCoupling Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D

/-- The schedule of the last cold couplings of the rungs of base side `M`. -/
noncomputable def lastColdSchedule (M : ℕ) : ℕ → ℝ := fun m ↦ lastCold (rungN M m)

/-- Every rung of the schedule is cold. -/
theorem cold_along_lastColdSchedule {M : ℕ} (hM : 0 < M) (m : ℕ) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (lastColdSchedule M m) (rungN M m) ≤
      1 / 80 :=
  lastCold_mem (rungN_pos hM m)

/-- Every rung of the schedule is exactly at the bar: the rungs are warm. -/
theorem bar_along_lastColdSchedule {M : ℕ} (hM : 0 < M) (m : ℕ) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (lastColdSchedule M m) (rungN M m) =
      1 / 80 :=
  lastCold_bar (rungN_pos hM m)

/-- **THE GAP TRANSFER ON WILSON EXPECTATIONS, WITH NO HYPOTHESIS.**  The datum of the time-slice
    fields of SU(2), read along the last cold couplings of the rungs, has the gap
    `(13/80)/(M a_UV)` in the sense of `OSHasMassGap`. -/
theorem su2_slice_gap_along_lastCold (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (su2SliceScheme ha (lastColdSchedule M) M).datum.toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  RepresentationScheme.continuum_bridge_of_cold_rungs ha
    (fun β N ↦ (su2GaugeCarrier.interfaceICrit_swapDefect4D).hA_nonneg β N)
    (NeZero.pos M)
    (fun m ↦ cold_along_lastColdSchedule (NeZero.pos M) m)
    (su2SliceScheme ha (lastColdSchedule M) M)

/-- THE CONTROL, first half: the same gap statement along the zero schedule. -/
theorem su2_slice_gap_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (su2SliceScheme ha (fun _ : ℕ ↦ (0 : ℝ)) M).datum.toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  RepresentationScheme.continuum_bridge_of_cold_rungs ha
    (fun β N ↦ (su2GaugeCarrier.interfaceICrit_swapDefect4D).hA_nonneg β N)
    (NeZero.pos M)
    (fun m ↦ by
      rw [swapDefect4D_beta_zero]
      norm_num)
    (su2SliceScheme ha (fun _ : ℕ ↦ (0 : ℝ)) M)

/-- THE CONTROL, second half: along the zero schedule the datum carries no connected correlation
    across a positive time (lane A5's `ev_trivial_of_defect_tendsto_zero`). -/
theorem su2_slice_trivial_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : Obs SU2Group M} (hx : x ∈ posAlg SU2Group M) {t : ℝ} (ht : 0 < t) :
    ev su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (reflAlg x * transAlg t x) =
      (ev su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x) ^ 2 :=
  ev_trivial_of_defect_tendsto_zero su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (by
      simp only [swapDefect4D_beta_zero]
      exact tendsto_const_nhds)
    hx ht

end Aperanton.SliceGapAlongLastCold

#print axioms Aperanton.SliceGapAlongLastCold.bar_along_lastColdSchedule
#print axioms Aperanton.SliceGapAlongLastCold.su2_slice_gap_along_lastCold
#print axioms Aperanton.SliceGapAlongLastCold.su2_slice_gap_zero_schedule
#print axioms Aperanton.SliceGapAlongLastCold.su2_slice_trivial_zero_schedule
