/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

/-!
# Forged Control 2 (`IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged2`)

Relaxes `2 ≤ β` to `0 ≤ β` in `smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound`. Must
fail to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by
`p5b_forged2_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

theorem forged_secondMoment_without_beta_ge_two
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (M n : ℕ) [hM : NeZero M] (hMn : M = 2 * n)
    (β : ℝ) (hβ_nn : 0 ≤ β) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
        (fun U ↦ (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) ≤
        C_mom * (Real.log β) ^ 2 / β ^ 2 :=
  Exists.elim
    (smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound
      (G_sc := G_sc) (d_sc := d_sc) F_sc)
    fun C_mom h ↦ ⟨C_mom, h.1, (@h.2 M n hM hMn β hβ_nn).1⟩

end Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged2
