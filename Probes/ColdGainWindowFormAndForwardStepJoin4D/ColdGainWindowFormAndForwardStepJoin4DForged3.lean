import Aperanton.ColdGainWindowFormAndForwardStepJoin4D

/-! Control 3 of `ColdGainWindowFormAndForwardStepJoin4D`:
WJ7b with the loss `1 / 80` in the place of `1 / 80 - aW k`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D

example {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (k : ℕ) {β₁ δ : ℝ} (e : ℝ → ℝ)
    (he : ∀ b : ℝ, β₁ ≤ b → e b ≤ 1 / 80)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ N : ℕ, 0 < N → A b N ≤ W9Walk.aW k →
      ∃ b' : ℝ, b + δ ≤ b' ∧ ∃ N' : ℕ, 0 < N' ∧ A b' N' ≤ A b N + e b) :
    ColdGain A β₁ δ :=
  coldGain_of_additive_loss_at_depth IC k e he hstep
