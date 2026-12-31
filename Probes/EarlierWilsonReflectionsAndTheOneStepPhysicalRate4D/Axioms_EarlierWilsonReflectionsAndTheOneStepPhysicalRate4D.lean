import Aperanton.EarlierWilsonReflectionsAndTheOneStepPhysicalRate4D

open Aperanton Aperanton.WilsonSquareSignal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareSignal.propagates
#print axioms Aperanton.WilsonSquareSignal.loss
#print axioms Aperanton.WilsonSquareSignal.strength
#print axioms Aperanton.WilsonSquareSignal.price
#print axioms Aperanton.WilsonSquareSignal.step_floor
#print axioms Aperanton.WilsonSquareSignal.later_floor
#print axioms Aperanton.WilsonSquareSignal.rate_of_price
#print axioms Aperanton.WilsonSquareSignal.form
#print axioms Aperanton.WilsonSquareSignal.quotient
#print axioms Aperanton.WilsonSquareSignal.series
#print axioms Aperanton.WilsonSquareSignal.quadratic
#print axioms Aperanton.WilsonSquareSignal.form_bounds
#print axioms Aperanton.WilsonSquareSignal.quotient_rises
#print axioms Aperanton.WilsonSquareSignal.scaled_iterate
#print axioms Aperanton.WilsonSquareSignal.shift_pair
#print axioms Aperanton.WilsonSquareSignal.even_pair

example {E : ℕ → ℝ} (hp : ∀ j, 0 < E j) (d : ℕ) :
    strength E d ^ 2 * E (2*d) = (E d / E (2*d)) ^ 2 := by
  fail_if_success
    have wrong : strength E d ^ 2 * E (2*d) = E d / E (2*d) := price hp d
  exact price hp d
