import Aperanton.PeterWeylFiniteCenterCore

/-!
# Forged Control 2 for `Aperanton.PeterWeylFiniteCenterCore`

Claims that the Haar integral of the zero function on `SU2Group` is positive, from
`probHaar_integral_pos_of_nonneg`, handing `h0 : 0 ≤ g 1` where the theorem asks `0 < g x₀`
(false: the integral is `0`; must fail with `LEAN_RC=1`, a type mismatch at `h0`).

As first written this file did not open `Aperanton.LatticeGaugeModel4D`, so `SU2Group` was an
unknown identifier and Lean never reached the claim. The namespace is opened 2026-11-21.
-/

set_option linter.style.header false
set_option autoImplicit false

open MeasureTheory Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.PeterWeylFiniteCenterCore

theorem forged2_zero_function_has_positive_integral
    (h0 : (0 : ℝ) ≤ (fun _ : SU2Group ↦ (0 : ℝ)) 1) :
    0 < ∫ _x : SU2Group, (0 : ℝ) ∂(probHaar SU2Group) :=
  (probHaar_integral_pos_of_nonneg (G := SU2Group) (g := fun _ ↦ (0 : ℝ))
    continuous_const (fun _ ↦ le_rfl) h0).1
