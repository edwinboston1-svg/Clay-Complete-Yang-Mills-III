import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

/- FORGED CONTROL. A false claim that must be rejected: the second difference of the character at
   three words at a paired distance claimed to be at most `‖1‖ D²`, the square of the first
   difference ALONE, with the terms `2 t⁴ + 2 t² (‖ρ(x₀) − 1‖ + D)` left out.
   ARGUED at the definition `PairClose`: take `xp = x₀` (so `D = 0`), any `xm`, and
   `t = 2 ‖1‖ + 1`. Two unitary matrices are within `2 ‖1‖` of each other, so the three
   conditions of `PairClose` hold (`0 ≤ t`, `‖ρ(xm) − ρ(x₀)‖ ≤ t`, and the second difference of
   the matrices is `‖ρ(xm) − ρ(x₀)‖ ≤ t ≤ t²`). The claim then reads
   `|χ(xm) − χ(x₀)| ≤ 0`, false for `x₀` the unit and any `xm` whose matrix is not the unit.
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {xp x₀ xm : G} {t : ℝ} (h : PairClose R xp x₀ xm t) :
    |charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ xp - R.ρ x₀) ^ 2 := by
  have htrue := pairClose_charPlaq_sq_firstDifference R h
  exact htrue
