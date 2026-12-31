/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

/-!
# Forged Control 3: Half-Side `M / 2 ≤ r` Bent to `M / 4 ≤ r` in `SGHB3c`

Countermodel: on `SU2Group`, `M = 8`, `r = 2 = 8 / 4`, `z = 0`, an observable `Φ` supported on a
plaquette at site `(4, 0, 0, 0)` lies strictly outside `ballLinkPred 8 2 0`, so
`ballCondExpect ... Φ W = Φ W` varies with `W` rather than equaling `ymExpect4D ... Φ`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

example {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M]
    (hr_bad : M / 4 ≤ r) (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → SU2Group) :
    ballCondExpect SU2Group s β M r z Φ W = ymExpect4D SU2Group s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_div_two_le SU2Group (s := s) hs β (M := M) (r := r) hr_bad z
    (Φ := Φ) hΦ W
