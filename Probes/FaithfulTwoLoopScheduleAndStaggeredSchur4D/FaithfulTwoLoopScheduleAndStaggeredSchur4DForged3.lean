/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

-- Forged3: keeps `<=` head and bends `256 * L_c^4` to `128 * L_c^4` in FTS1.
example (L_c : ℕ) [NeZero L_c] :
    treeSchurQuadForm aBlockUV (staggeredTransverseMode L_c) ≤ 128 * (L_c : ℝ) ^ 4 :=
  (staggeredTransverseMode_schur_lt_plaq_and_rect_zero L_c).2.2.2.2.2.1
