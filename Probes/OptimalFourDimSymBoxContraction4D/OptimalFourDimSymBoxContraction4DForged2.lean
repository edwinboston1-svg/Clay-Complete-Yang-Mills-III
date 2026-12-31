import Aperanton.OptimalFourDimSymBoxContraction4D

/-!
# Forged control 2 (the bar of the constant `40`, bent), written 2026-11-30

Gives `swapDefect4D_double_le_sq_of_le_one_sixtieth` a defect of at most `1/45` at `(β, N)` where
the theorem asks `1/60` (the constant `40` is certified on `[0, 1/60]` only). Must fail with one
type mismatch at `hA_bad`.
-/

set_option autoImplicit false

namespace Aperanton.OptimalFourDimSymBoxContraction4DForged2

open Aperanton.LatticeGaugeModel4D
open Aperanton.OptimalFourDimSymBoxContraction4D

theorem forged2_forty_at_bar_one_fortyfifth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA_bad : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤
      40 * (swapDefect4D G (charPlaq G R) β N) ^ 2 :=
  swapDefect4D_double_le_sq_of_le_one_sixtieth G R β N hA_bad

end Aperanton.OptimalFourDimSymBoxContraction4DForged2
