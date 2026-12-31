/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComplexCouplingStripTwoConstants4D

/-!
# Forged Control 3 of `ComplexCouplingStripTwoConstants4D`

Weakens `hanchor` in `complexDefect_slitDisc_twoConstants` from the interval `Icc (β₀ - r) β₀` to
the single midpoint `b = β₀`.
Real countermodel: `f(z) = (z - β₀)^2` vanishes (`ε = 0`) at the single point `z = β₀` yet equals
`(β₁ - β₀)^2 > 0 = 0^{1 - θ} M_BC^θ` at every `β₁ ∈ (β₀, β₀ + r)` because `Re u = 0` sweeps the
entire segment `(β₀ - r, β₀]`, not `{β₀}` alone.
Expected: `LEAN_RC=1`, single application type mismatch at `hanchor_bad`.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingStripTwoConstants4DForged3

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ComplexCouplingStripTwoConstants4D

theorem forged3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r β₁ ε : ℝ} (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R)
    (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r)) (L : ℕ) [NeZero L]
    (P : ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R L)
    (hanchor_bad : swapDefect4D G C.wilsonPlaq β₀ L ≤ ε) :
    let θ := (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))
    let M_BC := swapDefect4D G C.wilsonPlaq β₀ L +
      384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r)
    θ ∈ Ioo 0 1 ∧
      swapDefect4D G C.wilsonPlaq β₁ L ≤ ε ^ (1 - θ) * M_BC ^ θ :=
  complexDefect_slitDisc_twoConstants C hβ₀r hr hrR hβ₁ L P hanchor_bad

end Aperanton.ComplexCouplingStripTwoConstants4DForged3
