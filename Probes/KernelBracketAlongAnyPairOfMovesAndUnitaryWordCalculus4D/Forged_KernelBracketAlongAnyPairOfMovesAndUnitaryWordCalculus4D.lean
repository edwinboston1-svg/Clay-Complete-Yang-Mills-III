import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

/- FORGED CONTROL. A false claim that must be rejected: the second difference of a product of
   two blocks claimed to be at most the sum of the second differences of the blocks, the
   products of their first differences left out. For the phases `e^{iθ}`, `1`, `e^{−iθ}` in
   both blocks the second difference of the product is `2 − 2 cos 2θ`, near `4 θ²`, and the sum
   of the two is near `2 θ²`. By the module's law the two products of first differences are
   added. The statement that holds is taken from the module's law first; the false claim is
   then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (xp x₀ xm yp y₀ ym : G) :
    frobNorm (R.ρ (xp * yp) + R.ρ (xm * ym) - (R.ρ (x₀ * y₀) + R.ρ (x₀ * y₀))) ≤
      frobNorm (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) +
        frobNorm (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)) := by
  have htrue := frobNorm_rho_mul_pair_le R xp x₀ xm yp y₀ ym
  exact htrue
