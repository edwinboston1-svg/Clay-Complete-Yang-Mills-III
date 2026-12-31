import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

/- FORGED CONTROL. A false claim that must be rejected: the matrix of a commutator claimed to be
   the unit matrix in every unitary representation of every group (its Frobenius distance from
   the unit at most 0). In a group that is not commutative with a faithful representation a
   commutator is not the unit. By the module's law the distance is at most twice the product of
   the distances of the two elements from the unit. The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (w g : G) :
    frobNorm (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) ≤ 0 := by
  have htrue := frobNorm_rho_commutator_sub_one_le R w g
  exact htrue
