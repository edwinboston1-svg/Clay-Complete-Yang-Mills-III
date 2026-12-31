/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D

set_option autoImplicit false

namespace Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged2

open Finset
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D

/-- Forged2: weakens `TraceAmplitude.normSq z ≠ 0` to `0 ≤ TraceAmplitude.normSq z` (`hz_bad`) in
    `greenLaplace4D_derivs_harmonic_and_gluonCurvCov`, admitting the singular origin `z = 0`. Must
    fail with a single `Application type mismatch` at `hz_bad` and `0` `?m`. -/
theorem forged_green_origin_singularity
    (z : Spacetime4) (hz_bad : 0 ≤ TraceAmplitude.normSq z) :
    (∑ α : Fin 4, greenLaplaceNegHess4D z α α) = 0 :=
  (greenLaplace4D_derivs_harmonic_and_gluonCurvCov (z := z) hz_bad).2.2.1

end Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged2
