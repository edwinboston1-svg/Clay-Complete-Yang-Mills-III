import Aperanton.TwistedWilsonSlice4D
import Aperanton.WilsonStripContraction4D

/-!
# The common negative Haar weight of both Wilson strips

The lists of tail links, the closed sequence of time links and three of the
four middle connectors are arbitrary parameters. Each of the two integrals
evaluated below integrates the starting-layer links and then one link of
each arm and one middle connector on the other layer. The result depends
only on the lengths of the arms. This is the conditional integral for the
two specified fillings. No assertion about minimality is needed here.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory Link

/-- Reversing an arm reverses the order and inverts each oriented link. -/
def reverseArm (path : List Link) : List Link := path.reverse.map (fun x => x⁻¹)

theorem reverse_arm_product (path : List Link) :
    (reverseArm path).prod = path.prod⁻¹ := by
  induction path with
  | nil => simp [reverseArm]
  | cons x xs ih =>
    unfold reverseArm at *
    simp only [List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

def firstEdges (left right : List Link) (a b p q : Link) : List Link :=
  (a :: left) ++ [p] ++ (b :: right) ++ [q]

def secondEdges (left right : List Link) (a b r s : Link) : List Link :=
  (a :: left) ++ [r] ++ reverseArm (b :: right) ++ [s]

/-- The two initial arm links and the two middle connectors contribute four. -/
def loopLength (left right : List Link) : ℕ := left.length + right.length + 4

theorem first_edges_length (left right : List Link) (a b p q : Link) :
    (firstEdges left right a b p q).length = loopLength left right := by
  simp only [firstEdges, loopLength, List.length_append, List.length_cons, List.length_nil]
  omega

theorem second_edges_length (left right : List Link) (a b r s : Link) :
    (secondEdges left right a b r s).length = loopLength left right := by
  simp only [secondEdges, loopLength, reverseArm, List.length_append, List.length_cons,
    List.length_nil, List.length_map, List.length_reverse]
  omega

theorem first_edges_trace (left right : List Link) (a b p q : Link) :
    tr (firstEdges left right a b p q).prod =
      firstLoop (a*left.prod) (b*right.prod) p q := by
  simp only [firstEdges, firstLoop, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, mul_assoc]

theorem second_edges_trace (left right : List Link) (a b r s : Link) :
    tr (secondEdges left right a b r s).prod =
      secondLoop (a*left.prod) (b*right.prod) r s := by
  simp only [secondEdges, secondLoop, List.prod_append, reverse_arm_product,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

variable (μ : Measure Link)

/-- Strip from the first loop and the middle square on the second layer. -/
noncomputable def firstFilling (time : ℕ → Link) (left right : List Link) (q r s : Link) : ℝ :=
  ∫ p, ∫ b, ∫ a, closedStrip μ time (firstEdges left right a b p q) *
    tr (secondEdges left right a b r s).prod * middleSquare p q r s ∂μ ∂μ ∂μ

/-- Strip in the opposite direction, from the second loop. -/
noncomputable def secondFilling (time : ℕ → Link) (left right : List Link) (q r s : Link) : ℝ :=
  ∫ p, ∫ b, ∫ a, tr (firstEdges left right a b p q).prod *
    closedStrip μ time (secondEdges left right a b r s) * middleSquare p q r s ∂μ ∂μ ∂μ

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

private theorem factor_out (C : ℝ) (u v q r s : Link) :
    (∫ p, ∫ b, ∫ a, C * (firstLoop (a*u) (b*v) p q * secondLoop (a*u) (b*v) r s *
      middleSquare p q r s) ∂μ ∂μ ∂μ) = C * (-(1/4)) := by
  rw [← twisted_slice_integral μ u v q r s]
  simp only [integral_const_mul C]

theorem first_filling_integral (time : ℕ → Link) (left right : List Link) (q r s : Link) :
    firstFilling μ time left right q r s = (1/2)^(loopLength left right) * (-(1/4)) := by
  simp only [firstFilling, closed_strip_contraction μ, first_edges_length, first_edges_trace,
    second_edges_trace]
  rw [← factor_out μ _ left.prod right.prod q r s]
  simp only [mul_assoc]

theorem second_filling_integral (time : ℕ → Link) (left right : List Link) (q r s : Link) :
    secondFilling μ time left right q r s = (1/2)^(loopLength left right) * (-(1/4)) := by
  simp only [secondFilling, closed_strip_contraction μ, second_edges_length, first_edges_trace,
    second_edges_trace]
  rw [← factor_out μ _ left.prod right.prod q r s]
  have swap (x y c z : ℝ) : x * (c*y) * z = c * (x*y*z) := by ring
  simp only [swap]

/-- The two equal weights times the Wilson coefficient per face. -/
theorem joint_leading_coefficient (time₁ time₂ : ℕ → Link) (left right : List Link)
    (q r s : Link) (n : ℕ) (hn : loopLength left right = n) :
    ((1:ℝ)/2)^(n+1) * (firstFilling μ time₁ left right q r s +
      secondFilling μ time₂ left right q r s) = -((1:ℝ)/2)^(2*n+2) := by
  rw [first_filling_integral, second_filling_integral, hn, two_mul, pow_add, pow_add, pow_succ]
  ring

theorem length_for_the_box (left right : List Link) (m : ℕ)
    (hl : left.length = 2 * m + 1) (hr : right.length = 2 * m + 1) :
    loopLength left right = 4*m+6 := by
  unfold loopLength
  omega

theorem example_degree_fifteen (time₁ time₂ : ℕ → Link) (left right : List Link)
    (q r s : Link) (hl : left.length = 5) (hr : right.length = 5) :
    ((1:ℝ)/2)^15 * (firstFilling μ time₁ left right q r s +
      secondFilling μ time₂ left right q r s) = -(1 / 1073741824) := by
  have hn := length_for_the_box left right 2 hl hr
  have h := joint_leading_coefficient μ time₁ time₂ left right q r s 14 hn
  norm_num at h ⊢
  exact h

end WilsonStrip
