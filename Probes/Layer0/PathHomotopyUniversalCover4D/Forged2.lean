/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Forged Control 2 for `Aperanton.PathHomotopyUniversalCover4D`

Passes the non-surjective trivial homomorphism `1 : SU2Group →* SU2Group` (dropping
`Function.Surjective π`) to `cover_pullback_wilsonAction4D_and_ymExpect4D_local` to claim that the
constant-`1` pushforward equals `linkHaar4D SU2Group (boxFull4D 2)` (genuinely false since Dirac
mass at `1` ≠ Haar measure on `SU(2)`; must fail with `rc = 1`).
-/

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PathHomotopyUniversalCover4D

theorem forged2_nonsurjective_linkHaar_pushforward
    (hbad : Continuous (1 : SU2Group →* SU2Group)) :
    Measure.map (fun (U : Link4D (boxFull4D 2) → SU2Group) (e : Link4D (boxFull4D 2)) ↦
        (1 : SU2Group →* SU2Group) (U e))
      (linkHaar4D SU2Group (boxFull4D 2)) = linkHaar4D SU2Group (boxFull4D 2) :=
  (cover_pullback_wilsonAction4D_and_ymExpect4D_local
    (1 : SU2Group →* SU2Group) hbad hbad
    (boxFull4D 2) (fun _ ↦ 0) continuous_const 1).2.2.1
