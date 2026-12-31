import Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D

open Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D

#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.connected
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.decreasing
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.cluster_from_integers
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.gap_from_generators
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.survives
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.physical_time
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.Matches
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.matched_norm
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.integer_bound
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.gap_of_matching
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.survives_of_floor
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.halfIndex
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.short_period
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.full_side
#print axioms Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.two_loop_bridge

open Aperanton Aperanton.W4Bridge

-- The gap is for the supplied completed datum at exactly the tested rate.
example {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)
    {γ : ℝ} (hγ : 0 < γ) {U : Set E} (hspan : Submodule.span ℝ U = ⊤)
    (h : ∀ x ∈ U, ∀ k : ℕ, connected D x (k+1) ≤
      Real.exp (-(k : ℝ) * γ) * connected D x 1) : OSHasMassGap D γ := by
  fail_if_success
    have wrong : OSHasMassGap D (2 * γ) := gap_from_generators D hγ hspan h
  exact gap_from_generators D hγ hspan h
