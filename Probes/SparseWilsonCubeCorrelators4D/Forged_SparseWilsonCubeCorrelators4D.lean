/-
  A forged claim on the module SparseWilsonCubeCorrelators4D: the scaled cost is said to decay at
  the rate 4 n log 2 - 3 * rate p (the factor 2 of the rate replaced by 3); the staked proof term
  is scaled_cost.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.SparseWilsonCubeCorrelators4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SparseWilsonCubeCorrelators4D

namespace Aperanton.SparseWilsonCubeCorrelatorsForged

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

theorem forged (ℓ : ℝ) (M : ℕ) (ε p : ℝ) (n m : ℕ) :
    Z F ℓ M m ^ n * cost F M ε p m =
      (Z F ℓ M 0 ^ n * ((2 * (M : ℝ)) ^ 4 * 486 ^ cutoff F ε p)) *
        Real.exp ((m : ℝ) * (4 * n * Real.log 2 - 3 * rate p)) :=
  scaled_cost F ℓ M ε p n m

end Aperanton.SparseWilsonCubeCorrelatorsForged
