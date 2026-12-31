import Aperanton.ColdGainOneTargetWeakCoupling4D

/-! Control 1 of `ColdGainOneTargetWeakCoupling4D`:
CG1 with the step `δ = 0` in the place of `0 < δ`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.BalabanDefectDescent4D
open Aperanton.ColdGainOneTargetWeakCoupling4D

example {A : ℝ → ℕ → ℝ} {β₁ : ℝ} (hgain : ColdGain A β₁ 0) {b₀ : ℝ} (hb₀ : β₁ ≤ b₀)
    (hcold : ColdCoupling A b₀) : UnboundedCold A :=
  unboundedCold_of_coldGain (le_refl (0 : ℝ)) hgain hb₀ hcold
