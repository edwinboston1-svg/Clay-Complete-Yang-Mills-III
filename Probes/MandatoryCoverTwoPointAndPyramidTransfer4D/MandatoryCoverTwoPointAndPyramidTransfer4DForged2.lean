/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

set_option autoImplicit false

open Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

/- Forged2 (`MCTP2a`): weakens `0 < M` to `0 ≤ M` in `abs_pair_diff_le_L4_good_and_bad`. -/

example {M ε q : ℝ} (hM_bad : 0 ≤ M) (hε : 0 ≤ ε) (hq : 0 < q) (u : ℝ) :
    |u| ≤ u ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M :=
  (abs_pair_diff_le_L4_good_and_bad (M := M) (ε := ε) (q := q) hM_bad hε hq).1 u
