/-
  OptionsForged137.lean -- G137 (the Clay spec page's section 89): row UR2 handed the clause on
  the orbit of ANOTHER term of the rung contract.  `unboundedCold_of_rungs_of_unbounded` asks
  that the orbit of `R3` be not bounded above; here that is known of `R3'`.
  Expected: REFUSED, one error, an application type mismatch at `h'`.
-/
import Aperanton.RungOrbitUnboundedCold4D

open Aperanton Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D

theorem forged137 {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (IC : InterfaceICrit A)
    (IB : InterfaceIBase A β_UV) (R3 R3' : InterfaceIRung3 A β_UV)
    (h' : ∀ B : ℝ, ∃ m : ℕ, B ≤ rungβ R3' m) :
    UnboundedCold A :=
  unboundedCold_of_rungs_of_unbounded IC IB R3 h'
