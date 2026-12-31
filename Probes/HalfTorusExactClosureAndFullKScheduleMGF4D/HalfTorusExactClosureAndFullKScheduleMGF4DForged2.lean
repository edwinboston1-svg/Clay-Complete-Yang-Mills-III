/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

/-!
# Forged Control 2: Half-Side Coverage `M / 2 ≤ r` Bent to `M / 2 - 1 ≤ r` in `HTEC1d`

Countermodel: on `M = 4` (`M / 2 - 1 = 1`), at `r = 1`, the antipodal link at `(2, 0, 0, 0)` has
`torusInfDist 4 0 (2, 0, 0, 0) = 2 > 1` (`HTEC1b`), so `ballCondExpect` at `r = 1` still depends on
the antipodal link `W ((2, 0, 0, 0), 0)` when `Φ` reads that link.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr_bad : M / 2 - 1 ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_half_side_le G hs β hr_bad z hΦ W
