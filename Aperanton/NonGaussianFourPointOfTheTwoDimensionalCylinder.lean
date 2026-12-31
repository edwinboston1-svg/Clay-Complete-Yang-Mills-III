/-
  Aperanton.NonGaussianFourPointOfTheTwoDimensionalCylinder
  The connected four-point function of the SU(2) character on the two-dimensional cylinder is
  strictly negative, with the value -1 at coincident points, while that of a Gaussian field is zero.

  Source: Aperanton.ConnectedFourPointNonGaussian (diorthosis), whose theorems are proved in the
  library. This module gives the principal ones names that state their content. It proves nothing
  new.

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.ConnectedFourPointNonGaussian

set_option linter.style.header false

/-!
# The non-Gaussian four-point function of the two-dimensional cylinder

* `gaussian_connected_four_point_eq_zero`: Wick's rule makes the connected four-point function
  of a Gaussian field vanish.
* `cylinder_connected_four_point_neg`: the closed form on the cylinder, its value `-1` at
  coincident points and its strict negativity.
* `gaussian_or_interacting`: the two cases exclude one another.

This is a solved instance of clause (G7): a Yang-Mills measure whose fourth cumulant is not zero.
-/

namespace Aperanton.NonGaussianFourPointOfTheTwoDimensionalCylinder

/-- Wick's rule: the connected four-point function of a Gaussian field is zero. -/
alias gaussian_connected_four_point_eq_zero :=
  Aperanton.ConnectedFourPoint.gaussian_wick_connected_four_point_zero

/-- The connected four-point function on the cylinder: closed form, the value `-1`, negativity. -/
alias cylinder_connected_four_point_neg :=
  Aperanton.ConnectedFourPoint.su2_cylinder_connected_4pt_strictly_negative

/-- A Gaussian datum and the cylinder datum exclude one another. -/
alias gaussian_or_interacting :=
  Aperanton.ConnectedFourPoint.gaussian_vs_non_gaussian_datum_dichotomy

end Aperanton.NonGaussianFourPointOfTheTwoDimensionalCylinder
