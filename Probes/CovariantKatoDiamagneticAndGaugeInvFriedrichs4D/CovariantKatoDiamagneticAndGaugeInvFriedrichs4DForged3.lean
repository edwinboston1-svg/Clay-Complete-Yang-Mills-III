/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

/-!
# Forged Control 3 for `CovariantKatoDiamagneticAndGaugeInvFriedrichs4D`

Weakens strict Friedrichs contraction `ε < 1` to `ε ≤ 1` in
`asymmetric_friedrichs_condExpSub_var_le`.
Countermodel: at `ε = 1` with `A₁ = A₂ = ∅` (`E₁ f = E₂ f = f`), `1 / (1 - ε^2) = 1 / 0 = 0` in
`ℝ`, so the conclusion collapses to `gibbsVar μ W f ≤ 0` for every non-constant `f`!

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged3

open MeasureTheory
open Aperanton
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

theorem forged_friedrichs_at_unit_cosine
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (W : (Fin 2 → Bool) → ℝ) (hW : Measure.Weight W 1 2)
    (A₁ A₂ : Finset (Fin 2)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1)
    (f : (Fin 2 → Bool) → ℝ) (hf : Measure.Obs f 1)
    (hmix : |gibbsCov μ W (condExpSub μ W A₁ f) (condExpSub μ W A₂ (condExpSub μ W A₁ f))| ≤
      ε * Real.sqrt (gibbsVar μ W (condExpSub μ W A₁ f) *
        gibbsVar μ W (condExpSub μ W A₂ (condExpSub μ W A₁ f)))) :
    gibbsVar μ W f ≤
      Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W A₁ f ω) ^ 2) +
        (1 / (1 - ε ^ 2)) * Measure.gibbs μ W (fun ω ↦
          (condExpSub μ W A₁ f ω - condExpSub μ W A₂ (condExpSub μ W A₁ f) ω) ^ 2) :=
  @asymmetric_friedrichs_condExpSub_var_le
    (Fin 2) inferInstance inferInstance Bool inferInstance μ inferInstance inferInstance
    W 1 2 hW A₁ A₂ ε hε0 hε_le f 1 hf hmix

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged3
