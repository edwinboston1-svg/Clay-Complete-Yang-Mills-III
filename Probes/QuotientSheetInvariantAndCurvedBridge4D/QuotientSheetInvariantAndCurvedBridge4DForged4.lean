/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientSheetInvariantAndCurvedBridge4D

/-!
# Forged Control 4 for `Aperanton.QuotientSheetInvariantAndCurvedBridge4D`

Bends the outer-box plaquette-disjointness hypothesis of
`centered_outerBox_conditioning_replaces_supNorm_by_collarOsc` (`QSIB3b`) to a tautological
equality `∀ j : Fin 2, j = j`. Lean must refuse with `LEAN_RC=1`, `errors=1`, `warnings=0`,
and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientSheetInvariantAndCurvedBridge4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D

theorem forged_qsib_tautological_disjointness
    (β : ℝ) (z_out : Fin 2 → Site4D (cube4 8))
    (hdisj_bad : ∀ j : Fin 2, j = j) :
    True := by
  have hfn : (∀ (i₁ i₂ : Fin 2), i₁ ≠ i₂ → ∀ p : Plaquette4D (cube4 8),
        relBoxPlaqPred 8 2 (z_out i₁) p → ¬ relBoxPlaqPred 8 2 (z_out i₂) p) → True :=
    fun hdisj ↦ by
      have _h := centered_outerBox_conditioning_replaces_supNorm_by_collarOsc
        (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.continuous_wilsonPlaq β
        (le_rfl : 2 ≤ 2) (by decide : 2 + 2 ≤ 8) z_out hdisj
        (E₀ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ _ ↦ rfl)
        (fun (_ : Fin 1) _ ↦ (1 : ℝ)) (fun _ ↦ continuous_const) (fun _ _ _ _ ↦ rfl)
      trivial
  exact hfn hdisj_bad

end Aperanton.QuotientSheetInvariantAndCurvedBridge4DForged4
