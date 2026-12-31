/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

/-!
# Forged Probe 4: Vanishing Gaussian Value `0` vs `-1` on `SU(2)` Semicircle Fourth Cumulant
# (`LEAN_RC=1`)

Claims the `SU(2)` Haar semicircle fourth cumulant equals `0` where `-1` holds in
`su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils` (`USCC5`; must fail with a
type mismatch).
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

theorem forged4_zero_semicircle_fourth_cumulant :
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) -
      3 * (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) ^ 2 = 0 :=
  su2_semicircle_haar_fourth_cumulant_eq_neg_one
