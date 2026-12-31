import Aperanton.TheSignedCurvatureOfTheShiftedWilsonSquare4D

open Aperanton Aperanton.WilsonSquareWindow
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareWindow.budget
#print axioms Aperanton.WilsonSquareWindow.charge
#print axioms Aperanton.WilsonSquareWindow.curvature
#print axioms Aperanton.WilsonSquareWindow.remainder
#print axioms Aperanton.WilsonSquareWindow.charge_eq
#print axioms Aperanton.WilsonSquareWindow.weighted_innovations
#print axioms Aperanton.WilsonSquareWindow.mixed
#print axioms Aperanton.WilsonSquareWindow.mixed_charge
#print axioms Aperanton.WilsonSquareWindow.signed_saving
#print axioms Aperanton.WilsonSquareWindow.contrast
#print axioms Aperanton.WilsonSquareWindow.signed_time
#print axioms Aperanton.WilsonSquareWindow.drops
#print axioms Aperanton.WilsonSquareWindow.earlier_block
#print axioms Aperanton.WilsonSquareWindow.contrast_le
#print axioms Aperanton.WilsonSquareWindow.physical_band
#print axioms Aperanton.WilsonSquareWindow.innovation_sum
#print axioms Aperanton.WilsonSquareWindow.late_innovations
#print axioms Aperanton.WilsonSquareWindow.strict_ceiling
#print axioms Aperanton.WilsonSquareWindow.margin_to_window
#print axioms Aperanton.WilsonSquareWindow.traceAt
#print axioms Aperanton.WilsonSquareWindow.slope
#print axioms Aperanton.WilsonSquareWindow.rotated_face
#print axioms Aperanton.WilsonSquareWindow.multiplier
#print axioms Aperanton.WilsonSquareWindow.starGram
#print axioms Aperanton.WilsonSquareWindow.quartic_contact

example (E : ℕ → ℝ) : charge (curvature E) 1 = E 1 - remainder E 1 := by
  fail_if_success
    have wrong : charge (curvature E) 1 = E 1 + remainder E 1 := charge_eq E 1
  exact charge_eq E 1
