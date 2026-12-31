/-
  Aperanton.ContinuityOfTheDefectInTheCouplingAndBarHitting
  The partition function and the swap defect are continuous functions of the coupling on the
  whole real line, for every compact group, and between a cold and a hot coupling the defect
  takes the value of the bar exactly.

  Source: Aperanton.HotDeconfinementAndLinkGap (ekpyrosis), whose theorems are proved in the
  library. This module gives the principal ones names that state their content. It proves nothing
  new.

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.HotDeconfinementAndLinkGap

set_option linter.style.header false

/-!
# Continuity of the defect in the coupling, and the coupling where it meets the bar

* `partition_continuous`: `β ↦ Z(β, N)` is continuous on `ℝ`.
* `defect_continuous`: `β ↦ A(β, L)` is continuous on `ℝ`.
* `defect_meets_bar`: if on each box of a sequence the defect is at most the bar at one coupling
  and at least the bar at a larger one, there is a coupling at which it equals the bar.

No expansion is used and no coupling is singled out: at fixed size the defect has no
discontinuity in the coupling. This is the fixed-size fact behind the reading of S2 as the
absence of a transition between strong and weak coupling.
-/

namespace Aperanton.ContinuityOfTheDefectInTheCouplingAndBarHitting

/-- The partition function is continuous in the coupling. -/
alias partition_continuous := Aperanton.Ekpyrosis.continuous_wilsonPartition4D

/-- The swap defect is continuous in the coupling. -/
alias defect_continuous := Aperanton.Ekpyrosis.continuous_swapDefect4D

/-- Between a cold and a hot coupling the defect equals the bar somewhere. -/
alias defect_meets_bar := Aperanton.Ekpyrosis.exists_bar_hitting_schedule_swapDefect4D

end Aperanton.ContinuityOfTheDefectInTheCouplingAndBarHitting
