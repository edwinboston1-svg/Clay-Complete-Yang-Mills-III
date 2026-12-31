/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DressedBlockedTheory4D

/-!
# Control `Forged1` for `Aperanton.DressedBlockedTheory4D`

The probe's `K1` with one bent piece: the defect at the side `M` of the record of Wilson's theory
is claimed to be the library's swap defect at the side `2 * M` (a statement on the defect of the
lattice measure). `dressedTheoryDefect4D_bareWilson` gives the side `M`. Lean must refuse the
term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.DressedBlockedTheory4D

/-- The module's own instance of this fact is local to it. -/
local instance instNeZeroTwoMulForged (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged1_defect_of_the_wilson_record_at_the_doubled_side
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L_cur : ℕ) [NeZero L_cur] (M : ℕ) [NeZero M] :
    dressedTheoryDefect4D G (bareWilsonDressedUV G hs hβ L_cur) M =
      swapDefect4D G s β (2 * M) :=
  dressedTheoryDefect4D_bareWilson G hs hβ L_cur M

end Aperanton.DressedBlockedTheory4DForged1
