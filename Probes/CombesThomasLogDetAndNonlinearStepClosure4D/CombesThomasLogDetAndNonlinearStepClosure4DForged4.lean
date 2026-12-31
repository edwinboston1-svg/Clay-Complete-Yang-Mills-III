/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D

/-!
# Negative Control `Forged4` (`κ = 0` Zero Combes–Thomas Decay Guard) for
`Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D`

Weakens `(hκ : 0 < κ)` to `(hκ_bad : 0 ≤ κ)` in `walkTraceSupport_pinned_banach_le` (where `κ = 0`
gives `1 - exp(0) = 0` and volume-divergent lattice row sums). Must fail with `LEAN_RC=1`
(`errors=1`, `warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DForged4

open Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.PerturbativeUVDriftCone4D

local instance instNeZeroBoxFull_ctld_f4 : ∀ μ : Fin 4, NeZero (boxFull4D 4 μ) := fun μ ↦
  ⟨by fin_cases μ <;> simp [boxFull4D]⟩

theorem forged4_zero_combesThomas_rate
    (K : Matrix (Site4D (boxFull4D 4) × Fin 2) (Site4D (boxFull4D 4) × Fin 2) ℝ)
    (κ η : ℝ) (hκ_bad : 0 ≤ κ) (hη : 0 ≤ η)
    (hK : ∀ (x y : Site4D (boxFull4D 4)) (a b : Fin 2),
      |K (x, a) (y, b)| ≤ η * Real.exp (-κ * (torusPairDist4D x y : ℝ)))
    (k : ℕ) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    polymerBanachNorm (κ / 2) (torusSpan4D (boxFull4D 4))
        (fun X ↦ if (0 : Site4D (boxFull4D 4)) ∈ X then
          walkTraceSupport K k X / ((k + 1 : ℕ) : ℝ) else 0) ≤
      ((Fintype.card (Fin 2) : ℝ) * η) ^ (k + 1) * S_ct ^ k :=
  walkTraceSupport_pinned_banach_le
    (Nc := boxFull4D 4) (α := Fin 2) hκ_bad hη hK k

end Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DForged4
