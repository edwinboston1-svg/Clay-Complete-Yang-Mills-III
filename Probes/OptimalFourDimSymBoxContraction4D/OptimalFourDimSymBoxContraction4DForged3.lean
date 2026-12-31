import Aperanton.OptimalFourDimSymBoxContraction4D

/-!
# Forged control 3 (the comparison between two couplings, bent), written 2026-11-30

Gives `swapDefect4D_rung_of_defect_comparison_wide` the comparison of the two exact defects at
the constant `5/2` where the theorem asks `200/81` (`5/2 > 200/81`). Must fail with one type
mismatch at `hcomp_bad`.
-/

set_option autoImplicit false

namespace Aperanton.OptimalFourDimSymBoxContraction4DForged3

open Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.OptimalFourDimSymBoxContraction4D

theorem forged3_comparison_five_halves
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hcomp_bad : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G R β' (2 * N) (slice4 N) ≤
        5 / 2 * exactAxis0Defect G R β N (slice4 N)) :
    swapDefect4D G (charPlaq G R) β' (32 * N) ≤ 1 / 80 :=
  swapDefect4D_rung_of_defect_comparison_wide G R hβ hβ' N hA hcomp_bad

end Aperanton.OptimalFourDimSymBoxContraction4DForged3
