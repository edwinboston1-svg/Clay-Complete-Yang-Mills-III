import Aperanton.TheReflectedWilsonSquareAtOnePhysicalUnit4D

open Aperanton Aperanton.WilsonSquareSignal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareSignal.Wave
#print axioms Aperanton.WilsonSquareSignal.wave_exists
#print axioms Aperanton.WilsonSquareSignal.schur_one
#print axioms Aperanton.WilsonSquareSignal.divided_positive
#print axioms Aperanton.WilsonSquareSignal.ground_marginals
#print axioms Aperanton.WilsonSquareSignal.dirichlet
#print axioms Aperanton.WilsonSquareSignal.all_positive
#print axioms Aperanton.WilsonSquareSignal.lift
#print axioms Aperanton.WilsonSquareSignal.lift_energy
#print axioms Aperanton.WilsonSquareSignal.lift_properties
#print axioms Aperanton.WilsonSquareSignal.response
#print axioms Aperanton.WilsonSquareSignal.unit_floor
#print axioms Aperanton.WilsonSquareSignal.physical_step
#print axioms Aperanton.WilsonSquareSignal.quarter_test
#print axioms Aperanton.WilsonSquareSignal.predictor
#print axioms Aperanton.WilsonSquareSignal.innovation
#print axioms Aperanton.WilsonSquareSignal.predicts
#print axioms Aperanton.WilsonSquareSignal.noise
#print axioms Aperanton.WilsonSquareSignal.noise_window
#print axioms Aperanton.WilsonSquareSignal.quarter_variance
#print axioms Aperanton.WilsonSquareSignal.insertion
#print axioms Aperanton.WilsonSquareSignal.measured
#print axioms Aperanton.WilsonSquareSignal.ticks
#print axioms Aperanton.WilsonSquareSignal.clock_exact
#print axioms Aperanton.WilsonSquareSignal.sequence
#print axioms Aperanton.WilsonSquareSignal.scheduled_floor
#print axioms Aperanton.WilsonSquareSignal.survives_if_matched

example {M i : ℕ} (h : 0 < M) (hi : 3 ≤ i) :
    8 * ticks M i = Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M i := by
  fail_if_success
    have wrong : 4 * ticks M i = Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M i :=
      (clock_exact h hi).2.1
  exact (clock_exact h hi).2.1
