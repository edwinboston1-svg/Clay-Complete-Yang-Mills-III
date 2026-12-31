import Aperanton.OptimalFourDimSymBoxContraction4D

/-!
# Forged control 1 (the hypothesis on the lattice measure, bent), written 2026-11-30

Gives `swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth` a defect of at most `1/40` at `(β, N)`
where the theorem asks `1/45`. Must fail with one type mismatch at `hA_bad`.
-/

set_option autoImplicit false

namespace Aperanton.OptimalFourDimSymBoxContraction4DForged1

open Aperanton.LatticeGaugeModel4D
open Aperanton.OptimalFourDimSymBoxContraction4D

theorem forged1_bar_one_fortieth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA_bad : swapDefect4D G (charPlaq G R) β N ≤ 1 / 40) :
    swapDefect4D G (charPlaq G R) β (16 * N) ≤ 1 / 80 :=
  swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β N hA_bad

end Aperanton.OptimalFourDimSymBoxContraction4DForged1
