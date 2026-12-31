/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

-- Forged1: claims Spin(8) Dirac killingCouplingRatio is 1 instead of 1 / 2.
example :
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 :=
  (spin4k_killingRatio_eq_two_mul_dirac_and_slope_half 2 le_rfl).2.1
