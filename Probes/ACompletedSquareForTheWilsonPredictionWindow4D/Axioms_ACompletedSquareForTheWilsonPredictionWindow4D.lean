import Aperanton.ACompletedSquareForTheWilsonPredictionWindow4D

open Aperanton Aperanton.WilsonSquareWindow
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

#print axioms Aperanton.WilsonSquareWindow.pairedValue
#print axioms Aperanton.WilsonSquareWindow.trialCost
#print axioms Aperanton.WilsonSquareWindow.samples
#print axioms Aperanton.WilsonSquareWindow.completion
#print axioms Aperanton.WilsonSquareWindow.overlap_bound
#print axioms Aperanton.WilsonSquareWindow.last_difference
#print axioms Aperanton.WilsonSquareWindow.second_band
#print axioms Aperanton.WilsonSquareWindow.fraction
#print axioms Aperanton.WilsonSquareWindow.cooled
#print axioms Aperanton.WilsonSquareWindow.sampled
#print axioms Aperanton.WilsonSquareWindow.physical_trial

example (E : ℕ → ℝ) : fraction E 2 = (E 2 + E 3) / (2 * E 2) := by
  fail_if_success
    have wrong : fraction E 2 = (E 2 + E 4) / (2 * E 2) := by
      norm_num [fraction, Finset.sum_range_succ]
  norm_num [fraction, Finset.sum_range_succ]
