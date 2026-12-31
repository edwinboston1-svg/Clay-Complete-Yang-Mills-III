import Aperanton.WilsonProjectedHeadTuple4D

set_option autoImplicit false

#print axioms Aperanton.WilsonProjectedHeadTuple4D.projected_tuple
#print axioms Aperanton.WilsonProjectedHeadTuple4D.onset_fifty_one
#print axioms Aperanton.WilsonProjectedHeadTuple4D.onset_endpoint
#print axioms Aperanton.WilsonProjectedHeadTuple4D.curvature_of_two_contrasts
#print axioms Aperanton.WilsonProjectedHeadTuple4D.cutPoly
#print axioms Aperanton.WilsonProjectedHeadTuple4D.cutPoly_lower
#print axioms Aperanton.WilsonProjectedHeadTuple4D.exp_of_finite_moments
#print axioms Aperanton.WilsonProjectedHeadTuple4D.paired_split
#print axioms Aperanton.WilsonProjectedHeadTuple4D.joint_product
#print axioms Aperanton.WilsonProjectedHeadTuple4D.weighted_cell

open Aperanton.WilsonProjectedHeadTuple4D

-- The reflected contact polynomial is not positive on the entire negative ray.
example : ¬ ((1 / 2 : ℝ) ^ 1 ≤ cutPoly 1 1 1) := by norm_num [cutPoly]

-- A power of 50 in the first tuple onset fails its exponent test.
example : (50 : ℝ) * (1/60) < 17/20 := by norm_num
