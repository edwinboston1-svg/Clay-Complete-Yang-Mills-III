import Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D

open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D

#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.schur
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.subtractMode
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.subtract_cont
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.subtract_evolve
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.finite_contraction
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.remainder_mass
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.remainder_bound
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.doubled_ceiling
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.thermal_bounds
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.power_wave
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.slab_wave
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.doubled_remainder
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.strip_constants
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.normalizedCircle
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.circle_eq
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.wilson_thermal_bounds
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.circle_ratio
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.wilson_strip
#print axioms Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D.stopped_pair_bound

open Aperanton.LatticeGaugeModel4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

-- Reject a missing square on the eigenvalue of the slab.
example (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t l : ℝ) (m : ℕ) :
    normalizedCircle S t l m = mass (sliceHaar3D SU2Group S)
      (wilsonSlab su2GaugeCarrier t S m) / (l ^ (m+1)) ^ 2 := by
  fail_if_success
    have wrong : normalizedCircle S t l m = mass (sliceHaar3D SU2Group S)
        (wilsonSlab su2GaugeCarrier t S m) / l ^ (m+1) := circle_eq S t l m
  exact circle_eq S t l m
