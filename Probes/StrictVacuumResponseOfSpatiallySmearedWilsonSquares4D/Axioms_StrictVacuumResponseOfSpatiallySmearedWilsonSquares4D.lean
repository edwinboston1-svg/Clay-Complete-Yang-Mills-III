import Aperanton.StrictVacuumResponseOfSpatiallySmearedWilsonSquares4D

open Aperanton Aperanton.WilsonSquareSignal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareSignal.tour
#print axioms Aperanton.WilsonSquareSignal.closed
#print axioms Aperanton.WilsonSquareSignal.simple
#print axioms Aperanton.WilsonSquareSignal.cap
#print axioms Aperanton.WilsonSquareSignal.cap_ct
#print axioms Aperanton.WilsonSquareSignal.probe
#print axioms Aperanton.WilsonSquareSignal.probe_ct
#print axioms Aperanton.WilsonSquareSignal.invariant
#print axioms Aperanton.WilsonSquareSignal.varies
#print axioms Aperanton.WilsonSquareSignal.temporal
#print axioms Aperanton.WilsonSquareSignal.mean
#print axioms Aperanton.WilsonSquareSignal.seed
#print axioms Aperanton.WilsonSquareSignal.seed_ct
#print axioms Aperanton.WilsonSquareSignal.centered
#print axioms Aperanton.WilsonSquareSignal.dual
#print axioms Aperanton.WilsonSquareSignal.dual_image
#print axioms Aperanton.WilsonSquareSignal.detected
#print axioms Aperanton.WilsonSquareSignal.first_energy
#print axioms Aperanton.WilsonSquareSignal.positive_form

example {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] (p : Site3D S → ℝ)
    (g : Site3D S → SU2Group) (x : Link3D S → SU2Group) :
    probe p (gauge3D g x) = probe p x := by
  fail_if_success
    have wrong : probe p (gauge3D g x) = probe p x + 1 := invariant p g x
  exact invariant p g x
