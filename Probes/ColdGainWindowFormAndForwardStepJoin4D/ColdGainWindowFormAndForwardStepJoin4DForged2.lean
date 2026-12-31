import Aperanton.ColdGainWindowFormAndForwardStepJoin4D

/-! Control 2 of `ColdGainWindowFormAndForwardStepJoin4D`:
WJ3 with no cold coupling: a proof of `β₁ ≤ β₁` is given in the place of the cold coupling.
Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D

example {A : ℝ → ℕ → ℝ} {β₁ : ℝ} (h : ColdGainOn A β₁) : UnboundedCold A :=
  unboundedCold_of_coldGainOn h (le_refl β₁) (le_refl β₁)
