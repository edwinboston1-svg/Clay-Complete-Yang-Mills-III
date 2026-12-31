import Aperanton.OptimalFourDimSymBoxContraction4D

/-!
# Forged control 4 (the budget of the additive chain, bent), written 2026-11-30

Gives `cold_sides_of_additive_chain_under_one_fortyfifth` partial sums kept under `1/40` where
the theorem asks `1/45`. Must fail with one type mismatch at `hbudget_bad`.
-/

set_option autoImplicit false

namespace Aperanton.OptimalFourDimSymBoxContraction4DForged4

open Aperanton.LatticeGaugeModel4D
open Aperanton.OptimalFourDimSymBoxContraction4D

theorem forged4_budget_one_fortieth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (βs : ℕ → ℝ) (S : ℕ → ℕ) (ε : ℕ → ℝ) {a₀ : ℝ}
    (hbase : swapDefect4D G (charPlaq G R) (βs 0) (S 0) ≤ a₀)
    (hstep : ∀ m, swapDefect4D G (charPlaq G R) (βs m) (S m) ≤ 1 / 45 →
      swapDefect4D G (charPlaq G R) (βs (m + 1)) (S (m + 1)) ≤
        swapDefect4D G (charPlaq G R) (βs m) (S m) + ε m)
    (hbudget_bad : ∀ m, a₀ + ∑ i ∈ Finset.range m, ε i ≤ 1 / 40) (m : ℕ) :
    swapDefect4D G (charPlaq G R) (βs m) (16 * S m) ≤ 1 / 80 :=
  (cold_sides_of_additive_chain_under_one_fortyfifth G R βs S ε hbase hstep hbudget_bad m).2

end Aperanton.OptimalFourDimSymBoxContraction4DForged4
