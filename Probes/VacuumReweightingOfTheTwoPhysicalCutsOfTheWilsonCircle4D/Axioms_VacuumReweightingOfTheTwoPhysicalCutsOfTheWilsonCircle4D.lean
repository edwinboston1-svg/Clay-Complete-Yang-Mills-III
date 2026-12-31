import Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D

open Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D

#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.ratio
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.ratio_cont
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.endpoint_integral
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.weighted_endpoints
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.ratio_moments
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.likelihood
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.likelihood_cont
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.wilson_endpoints
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.wilson_moments
#print axioms Aperanton.VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.signed_replacement

open Aperanton.LatticeGaugeModel4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D

-- The normalized weight has mean one. Reject a spurious second subtraction.
example (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (m : ℕ)
    (v : (Link3D S → SU2Group) → ℝ) (hv : Continuous v)
    (hn : energy (sliceHaar3D SU2Group S) v = 1) (l : ℝ) (hl : 0 < l)
    (he : ∀ x, evolve (sliceHaar3D SU2Group S) (wilsonLayer su2GaugeCarrier t S) v x = l * v x) :
    let P := ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq t (cons4 (m+m+1+1) S)
    P (likelihood S t m v l) = 1 := by
  intro P
  fail_if_success
    have wrong : P (likelihood S t m v l) = 0 := (wilson_moments S t m hv hn hl he).1
  exact (wilson_moments S t m hv hn hl he).1
