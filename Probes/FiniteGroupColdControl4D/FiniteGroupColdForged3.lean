import Aperanton.FiniteGroupColdControl4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option autoImplicit false

open Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FiniteGroupColdControl4D

-- Forged 3 (written 2026-12-02): the HYPOTHESIS on the side of the box is bent. The module's row
-- on `swapDefect4D` at `Q₈` asks a side `L` with `NeZero L`; here the side is 0. The expected
-- refusal is the missing instance `NeZero 0`. The unbent copy is K-FG3 of
-- `FiniteGroupColdControlProbe` (the side 1), and K-FG4 there is a kernel proof that this
-- statement is false.
theorem forged_q8_limit_at_side_zero :
    Tendsto (fun β : ℝ ↦ swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β 0)
      atTop (𝓝 (Real.log 92)) :=
  (q8_flat_deconfinement_eventually_gt_log8 0).1
