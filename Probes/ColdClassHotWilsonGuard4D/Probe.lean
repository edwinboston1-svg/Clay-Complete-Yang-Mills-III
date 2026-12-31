/- Probe of ColdClassHotWilsonGuard4D: the class of all theories of SU(2) is cold at no side. -/
import Aperanton.ColdClassHotWilsonGuard4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.GradedBridgeReduction4D Aperanton.ColdClassHotWilsonGuard4D

/-- The class of every theory of `SU(2)` is cold at no side. -/
theorem su2_univ_not_coldAt (M : ℕ) [NeZero M] :
    ¬ ColdAt SU2Group (Set.univ : Set (SideTheory SU2Group)) M :=
  not_coldAt_of_forall_wilsonTheory_mem su2IsCompactConnectedSimpleLieGroup
    fun _ _ ↦ Set.mem_univ _

#print axioms Aperanton.ColdClassHotWilsonGuard4D.exists_threshold_wilsonTheory_notMem_of_coldAt
#print axioms Aperanton.ColdClassHotWilsonGuard4D.not_coldAt_of_unbounded_wilsonTheory_mem
#print axioms Aperanton.ColdClassHotWilsonGuard4D.not_coldAt_of_forall_wilsonTheory_mem
#print axioms su2_univ_not_coldAt
