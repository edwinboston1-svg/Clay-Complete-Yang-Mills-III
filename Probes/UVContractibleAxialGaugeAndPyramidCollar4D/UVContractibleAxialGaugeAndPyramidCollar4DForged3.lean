/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

set_option autoImplicit false

namespace Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged3

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

/-- Forged3: weakens `R + 1 < M` to `R ≤ M` (`hRM_bad`) on `SU2Group` in
    `boxAxialGauge4D_plaqLadder_deficit_and_frob_le` (refuted by `UCPC4` at `M = 2, R = 1`).
    Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_boxAxialGauge_full_torus
    {R : ℕ} (hRM_bad : R ≤ 2)
    (U : Link4D (cube4 2) → SU2Group)
    (hflat : ∀ p ∈ boxPlaqs4D 2 R 0, plaquetteHolonomy4D U p = 1) :
    boxAxialGauge4D U 0 (0, 3) = 1 := by
  have hf := @boxAxialGauge4D_plaqLadder_deficit_and_frob_le SU2Group _ _ 2 2 R inferInstance
  exact (hf hRM_bad su2FundRep U 0 0 (fun α ↦ by unfold relBoxCoord4D; simp) 3).1 hflat

end Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged3
