/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

/-!
# Forged Control 3 (`IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged3`)

Relaxes `euclidNormSq4 (p - q) ≤ ρ ^ 2` to `0 ≤ euclidNormSq4 (p - q)` in
`gball_cellLip_of_torusL1Dist_physGrad`. Must fail to compile (`LEAN_RC=1`, `errors=1`,
`warnings=0`, `mvars=0`); refuted by `p5c_forged3_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

theorem forged_torusL1Dist_without_ball_radius
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {a_sp ρ : ℝ} (ha : 0 < a_sp) (hρ : 0 ≤ ρ)
    {p q : Spacetime4} (hpq_nn : 0 ≤ euclidNormSq4 (p - q)) :
    (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊p μ / a_sp⌋))
      (idxSite (cube4 M) (fun μ ↦ ⌊q μ / a_sp⌋)) : ℝ) * a_sp ≤
      4 * ρ + 4 * a_sp :=
  (gball_cellLip_of_torusL1Dist_physGrad G (s := s) hs β
    (M := M) (r_pair := 0) (K_ord := 0)).1 (a_sp := a_sp) (ρ := ρ) ha hρ
    (p := p) (q := q) hpq_nn

end Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged3
