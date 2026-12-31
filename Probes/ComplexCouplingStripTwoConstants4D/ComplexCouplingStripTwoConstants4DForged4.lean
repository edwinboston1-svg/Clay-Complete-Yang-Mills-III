/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComplexCouplingStripTwoConstants4D

/-!
# Forged Control 4 of `ComplexCouplingStripTwoConstants4D`

Weakens `J.Infinite` to `J.Nonempty` in `unboundedCold_of_frequent_zeroFree_discs`.
Real countermodel: at a single fixed side `k = 0` (`J = {0}`), `wilsonPartition4DComplex` is
continuous and strictly positive on `[0, ∞)`, so EVERY carrier (including adjoint `SU(2)` or
finite-group foils where `(UNB)` fails) has a positive zero-free disc around every `β_star > 0` on
`2^0 * M`, without `ε^{1 - θ} M_BC^θ` ever shrinking below `1 / 80`.
Expected: `LEAN_RC=1`, single application type mismatch at `hdisc_bad`.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingStripTwoConstants4DForged4

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.ComplexCouplingStripTwoConstants4D

theorem forged4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (hdisc_bad : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Ioo β₀ (β₀ + r) ∧
        J.Nonempty ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_frequent_zeroFree_discs C hdisc_bad

end Aperanton.ComplexCouplingStripTwoConstants4DForged4
