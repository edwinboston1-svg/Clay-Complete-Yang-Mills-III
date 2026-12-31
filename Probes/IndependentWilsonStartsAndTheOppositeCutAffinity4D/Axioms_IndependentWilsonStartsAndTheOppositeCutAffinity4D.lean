import Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D

open Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D

#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.rowMass_pos
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.continuous_rowMass
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.transition_total
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.start_total
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.short_density
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.starts_probability
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.continuous_affinity
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.affinity_eq_integral
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.affinity_le_one
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.density_times_affinity_sq
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.integral_affinity_sq
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.full_density
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilsonStarts_probability
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilsonAffinity_continuous
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilsonAffinity_range
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilson_integral_affinity_sq
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilsonAffinity_pos
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.full_correction
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.rowMass
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.transition
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.start
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.starts
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.affinity
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilsonStarts
#print axioms Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D.wilsonAffinity

-- The sign-reversed exponential cannot be substituted into the same identity.
open MeasureTheory Aperanton.LatticeGaugeModel4D

example (t : ℝ) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (m : ℕ) :
    (∫ p, wilsonAffinity su2GaugeCarrier t M m p ^ 2 ∂wilsonStarts su2GaugeCarrier t M m) =
      Real.exp (-exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M) := by
  fail_if_success
    have wrong : (∫ p, wilsonAffinity su2GaugeCarrier t M m p ^ 2
        ∂wilsonStarts su2GaugeCarrier t M m) =
        Real.exp (exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M) :=
      wilson_integral_affinity_sq su2GaugeCarrier t M m
  exact wilson_integral_affinity_sq su2GaugeCarrier t M m
