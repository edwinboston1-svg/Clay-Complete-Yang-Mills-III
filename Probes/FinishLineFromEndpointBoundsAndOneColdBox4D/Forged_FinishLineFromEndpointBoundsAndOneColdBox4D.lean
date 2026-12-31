import Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D

set_option autoImplicit false

open Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D

/- THE KNOWN ANSWER, FROM THE MODULE'S OWN LAW: between two DIFFERENT forms the logarithm of
   the mixture is strictly above the mixture of the logarithms. -/
example {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) * Real.log a + t * Real.log b < Real.log ((1 - t) * a + t * b) :=
  log_mixture_gt_of_ne ha hb hab ht0 ht1

/- FORGED CONTROL. A false claim that must be rejected: the strict inequality between two
   EQUAL forms. The statement that holds there (the two sides are equal) is proved first; the
   false claim is then compared with it. -/
example {a t : ℝ} :
    (1 - t) * Real.log a + t * Real.log a < Real.log ((1 - t) * a + t * a) := by
  have htrue : (1 - t) * Real.log a + t * Real.log a = Real.log ((1 - t) * a + t * a) := by
    have h : (1 - t) * a + t * a = a := by ring
    rw [h]
    ring
  exact htrue
