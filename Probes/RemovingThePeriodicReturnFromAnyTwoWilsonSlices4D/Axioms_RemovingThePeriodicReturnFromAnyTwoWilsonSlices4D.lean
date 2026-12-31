import Aperanton.RemovingThePeriodicReturnFromAnyTwoWilsonSlices4D

open Aperanton Aperanton.WilsonSquareSignal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareSignal.residual
#print axioms Aperanton.WilsonSquareSignal.return_bound
#print axioms Aperanton.WilsonSquareSignal.testArc
#print axioms Aperanton.WilsonSquareSignal.periodic
#print axioms Aperanton.WilsonSquareSignal.ground
#print axioms Aperanton.WilsonSquareSignal.price_return
#print axioms Aperanton.WilsonSquareSignal.return_limit
#print axioms Aperanton.WilsonSquareSignal.ground_pair
#print axioms Aperanton.WilsonSquareSignal.ground_one
#print axioms Aperanton.WilsonSquareSignal.divided
#print axioms Aperanton.WilsonSquareSignal.divided_ct
#print axioms Aperanton.WilsonSquareSignal.divided_symm
#print axioms Aperanton.WilsonSquareSignal.divided_wave
#print axioms Aperanton.WilsonSquareSignal.cuts
#print axioms Aperanton.WilsonSquareSignal.marked
#print axioms Aperanton.WilsonSquareSignal.expectation
#print axioms Aperanton.WilsonSquareSignal.ratio_eq
#print axioms Aperanton.WilsonSquareSignal.vacuum_limit

example (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t l : ℝ)
    (x y : Link3D S → SU2Group) :
    divided S t l x y = divided S t l y x := by
  fail_if_success
    have wrong : divided S t l x y = divided S t (2*l) y x := divided_symm S t l x y
  exact divided_symm S t l x y
