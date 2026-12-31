import Aperanton.WilsonSignedShellResponse4D

set_option autoImplicit false

#print axioms Aperanton.WilsonSignedShellResponse4D.test_sq
#print axioms Aperanton.WilsonSignedShellResponse4D.signed_product
#print axioms Aperanton.WilsonSignedShellResponse4D.small_bias
#print axioms Aperanton.WilsonSignedShellResponse4D.shell_budget
#print axioms Aperanton.WilsonSignedShellResponse4D.projected_row_error

-- A shell price at the obstruction scale cannot be a fourth-power price.
example (r β : ℝ) (hr : 1 < r) (hb : 0 < β) (hs : β ≤ r) :
    1 / r ^ 4 < 1 / (β * r) := by
  have hp : 0 < r := by linarith
  have ht : r ^ 2 < r ^ 4 := pow_lt_pow_right₀ hr (by decide)
  apply one_div_lt_one_div_of_lt (by positivity)
  exact lt_of_le_of_lt (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hs hp.le) ht
