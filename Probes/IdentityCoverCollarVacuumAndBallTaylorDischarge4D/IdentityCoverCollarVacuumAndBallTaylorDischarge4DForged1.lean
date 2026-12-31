/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

/-!
# Forged Control 1 (`IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged1`)

Bends site `0` to arbitrary `z : Site4D (cube4 M)` in
`ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff`'s zero-mean identity
without translation covariance of `ψ`. Must fail to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`,
`mvars=0`); refuted by `k5a_forged1_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

theorem forged_ymExpect4D_annulusCondCentred_any_site_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M)) (_hψ : Continuous (ψ z)) (hψ0 : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M) (annulusCondCentred G s β M R ψ z) = 0 :=
  (ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff
    G hs β M R ψ hψ0).1

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged1
