/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

/-! # Forged control 4 of `CoarseBallPropagatorSumAndBetaBallWeld4D`: the box is asked to grow in
lattice units only; the application must be refused at `hIR`. -/

set_option autoImplicit false

namespace Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged4

open Filter Set Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

theorem forged_ir_lattice_units
    {N_lat : ℕ → ℕ} {a_lat : ℕ → ℝ}
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ)) atTop atTop)
    {K_ir r : ℝ} (hK : 8 ≤ K_ir) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      K_ir * r ≤ (N_lat m : ℝ) * a_lat m ∧ 8 * r ≤ (N_lat m : ℝ) * a_lat m
    :=
  kir_box_eventually_of_hIR_tendsto_atTop hIR hK hr

end Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged4
