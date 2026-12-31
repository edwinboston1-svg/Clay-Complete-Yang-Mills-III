/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

/-!
# Forged Negative Control for `CoarseTimeSlabLocalityAndBandGapHarmonicS24D`

Instantiates `unfiltered_eta_zero_true_reads_next_slab_foil` on `Bool` / `Multiplicative (ZMod 2)`
at `g₀ ≠ 1` first, then claims the unfiltered `η = fun _ ↦ true` wire (`η 0 = true`) also obeys
coarse-time slab locality (equaling `U_id`'s holonomy). Rejected with a `Type mismatch` at the
claim (`LEAN_RC=1`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

namespace Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Forged1

theorem forged_unfiltered_eta_zero_true_is_slab_local :
    let g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let z2 : Site4D (cube4 6) := fun μ ↦ if μ = 0 then 2 else 0
    let U_id : Link4D (cube4 6) → Multiplicative (ZMod 2) := fun _ ↦ 1
    let U_leak : Link4D (cube4 6) → Multiplicative (ZMod 2) :=
      Function.update U_id (z2, (0 : Fin 4)) g₀
    let X₀ : Site4D (cube4 3) := fun _ ↦ 0
    stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) =
      stapledPathHolonomy (Nc := cube4 3) U_id (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) := by
  intro g₀ z2 U_id U_leak X₀
  have hg₀ : g₀ ≠ 1 := by decide
  have htrue :
      stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) ≠
        stapledPathHolonomy (Nc := cube4 3) U_id (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) :=
    (unfiltered_eta_zero_true_reads_next_slab_foil hg₀).2.2
  exact htrue

end Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Forged1
