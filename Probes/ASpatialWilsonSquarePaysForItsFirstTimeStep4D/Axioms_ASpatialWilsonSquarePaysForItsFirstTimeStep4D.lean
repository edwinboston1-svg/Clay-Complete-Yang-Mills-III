import Aperanton.ASpatialWilsonSquarePaysForItsFirstTimeStep4D

open Aperanton Aperanton.WilsonSquareSignal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareSignal.largeCoupling
#print axioms Aperanton.WilsonSquareSignal.eventually_large
#print axioms Aperanton.WilsonSquareSignal.face
#print axioms Aperanton.WilsonSquareSignal.face_ct
#print axioms Aperanton.WilsonSquareSignal.face_floor
#print axioms Aperanton.WilsonSquareSignal.contact
#print axioms Aperanton.WilsonSquareSignal.away
#print axioms Aperanton.WilsonSquareSignal.current
#print axioms Aperanton.WilsonSquareSignal.current_ct
#print axioms Aperanton.WilsonSquareSignal.against
#print axioms Aperanton.WilsonSquareSignal.current_bound
#print axioms Aperanton.WilsonSquareSignal.squareAt
#print axioms Aperanton.WilsonSquareSignal.bond
#print axioms Aperanton.WilsonSquareSignal.bond_inj
#print axioms Aperanton.WilsonSquareSignal.cap_eq
#print axioms Aperanton.WilsonSquareSignal.touches
#print axioms Aperanton.WilsonSquareSignal.misses
#print axioms Aperanton.WilsonSquareSignal.sum_pair
#print axioms Aperanton.WilsonSquareSignal.blind
#print axioms Aperanton.WilsonSquareSignal.periodic_cost
#print axioms Aperanton.WilsonSquareSignal.vacuum_cost
#print axioms Aperanton.WilsonSquareSignal.necessary_budget

open Filter

example : ∀ᶠ t in Filter.atTop, largeCoupling t := by
  fail_if_success
    have wrong : ∀ᶠ t in Filter.atTop, largeCoupling (-t) := eventually_large
  exact eventually_large
