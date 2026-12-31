/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Forged Control 2 for `Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`

Relaxes `r <= movingOctaveRadiusCap ℓ_conf M₁` to `r <= ℓ_conf` in
`fixedOctave_physicalBox_and_torusImage_bounds` (`SFLC2a`) at `ℓ_conf = 1, M₁ = 1, q_uv = 0,
k_ir = 0, r = 1` (refuted by `movingOctaveSel 1 1 0 1 = 0 < 0 + 1`). Must fail with
`LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged2

open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

theorem forged2_relax_radiusCap_to_ell_conf :
    0 + 1 ≤ movingOctaveSel 1 1 0 1 :=
  (@fixedOctave_physicalBox_and_torusImage_bounds
    1 one_pos 1 inferInstance 0 0 1 one_pos (le_rfl : (1 : ℝ) ≤ 1)).1

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged2
