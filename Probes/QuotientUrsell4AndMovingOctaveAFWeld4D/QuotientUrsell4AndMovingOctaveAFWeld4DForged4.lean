/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

set_option autoImplicit false

open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

/- Forged4 (`QUAF4`): claims `(32 / 3)^2 * cAFCube 2 4 3 = cAFCube 2 4 3` instead of `3 1 3`. -/

example : (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 2 4 3 :=
  quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls.1.2
