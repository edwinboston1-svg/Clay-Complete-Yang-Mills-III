/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D

/-!
# Control `Forged3` for `Aperanton.IntraBlockFibreWeld4D`

The probe's `K3` with one bent piece: the side is supplied with `2 ≤ L_c` where
`doubled_cover_nonTreeHess_log_det_diff_le` asks for `3 ≤ L_c` (the three time steps `-1, 0, 1`
of the cyclic form are distinct only from the side `3`). Lean must refuse the argument `hLc_bad`
with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockFibreWeld4DForged3

open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D

theorem forged3_log_det_bound_from_side_two
    {L_c : ℕ} [NeZero L_c] (hLc_bad : 2 ≤ L_c) (d_G : ℕ) :
    |(d_G : ℝ) *
        (2 * (-(1 / 2 : ℝ) *
            Real.log ((1 : ℝ) • nonTreeHessMat (boxHalf4D L_c) 1 + (0 : ℝ) • 1).det) -
          (-(1 / 2 : ℝ) *
            Real.log ((1 : ℝ) • nonTreeHessMat (boxFull4D L_c) 1 + (0 : ℝ) • 1).det))| ≤
      784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor 1) ^ L_c /
        (1 - nonTreeContractionFactor 1) :=
  (doubled_cover_nonTreeHess_log_det_diff_le hLc_bad d_G one_pos one_pos le_rfl).2.2

end Aperanton.IntraBlockFibreWeld4DForged3
