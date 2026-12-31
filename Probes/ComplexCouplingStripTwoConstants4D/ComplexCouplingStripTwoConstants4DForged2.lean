/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComplexCouplingStripTwoConstants4D

/-!
# Forged Control 2 of `ComplexCouplingStripTwoConstants4D`

Weakens strict concentric inclusion `r < R` to `r ≤ R` in `borelCaratheodory_complexDefect_ball`.
Real countermodel: `f(w) = log (1 - w / R)` on `Metric.ball 0 R` has `Re f(w) ≤ log 2` everywhere
inside the open ball yet diverges (`|f(w)| → +∞`) as `w → R` on `closedBall 0 R` (while Lean's
division by `R - r = 0` evaluates the RHS to `0`).
Expected: `LEAN_RC=1`, single application type mismatch at `hrR_bad`.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingStripTwoConstants4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ComplexCouplingStripTwoConstants4D

theorem forged2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r : ℝ} (hβ₀ : 0 ≤ β₀) (hR : 0 < R) (hr0 : 0 ≤ r) (hrR_bad : r ≤ R)
    (L : ℕ) [NeZero L]
    (P : ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R L) :
    ∀ z ∈ Metric.closedBall (β₀ : ℂ) r,
      ‖P.complexDefect z - (swapDefect4D G C.wilsonPlaq β₀ L : ℂ)‖ ≤
        384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r) :=
  borelCaratheodory_complexDefect_ball C hβ₀ hR hr0 hrR_bad L P

end Aperanton.ComplexCouplingStripTwoConstants4DForged2
