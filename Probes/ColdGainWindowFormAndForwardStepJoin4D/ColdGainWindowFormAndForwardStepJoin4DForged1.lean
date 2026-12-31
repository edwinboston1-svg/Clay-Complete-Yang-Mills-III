import Aperanton.ColdGainWindowFormAndForwardStepJoin4D

/-! Control 1 of `ColdGainWindowFormAndForwardStepJoin4D`:
the exact-landing form read off the window form. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D

example {A : ℝ → ℕ → ℝ} {β₁ : ℝ} (h : ColdGainOn A β₁) : WindowForwardStep A := h
