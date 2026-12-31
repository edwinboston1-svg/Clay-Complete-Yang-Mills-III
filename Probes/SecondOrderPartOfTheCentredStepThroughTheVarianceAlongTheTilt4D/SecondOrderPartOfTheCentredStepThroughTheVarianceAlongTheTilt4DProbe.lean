import Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

/-!
# Known answers of `SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D`

K1: the bound of the second order at `g t = t ^ 2`, `v = 2`, `ε = 3` reads
`3 ^ 2 ≤ 0 ^ 2 + 2 * 0 * 3 + 2 * 3 ^ 2 / 2`: the two sides are equal, so the constant `1 / 2` of
the bound is attained.
K2: the same at `ε = -3`: the bound holds for `ε` of either sign.
K3: `var_form` at `a = 6`, `b = 2`, `c = 2`.
K4: on a box, the function `0` has variance at most `0 ^ 2` along the tilt of any weight.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

example : (3 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2 + 2 * 0 * 3 + 2 * 3 ^ 2 / 2 :=
  le_taylor_two_of_deriv2_le (g := fun t : ℝ ↦ t ^ 2) (g' := fun t : ℝ ↦ 2 * t)
    (g'' := fun _ : ℝ ↦ 2)
    (fun t ↦ by simpa using hasDerivAt_pow 2 t)
    (fun t ↦ by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)) 3 (fun _ _ ↦ le_rfl)

example : (-3 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2 + 2 * 0 * (-3) + 2 * (-3) ^ 2 / 2 :=
  le_taylor_two_of_deriv2_le (g := fun t : ℝ ↦ t ^ 2) (g' := fun t : ℝ ↦ 2 * t)
    (g'' := fun _ : ℝ ↦ 2)
    (fun t ↦ by simpa using hasDerivAt_pow 2 t)
    (fun t ↦ by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)) (-3) (fun _ _ ↦ le_rfl)

example : (6 : ℝ) / 2 - (2 / 2) ^ 2 = (6 * 2 - 2 * 2) / 2 ^ 2 :=
  var_form (by norm_num)

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C : (Link4D N → G) → ℝ} (hC : Continuous C) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    tiltVar G C (fun _ ↦ 0) t ≤ 0 ^ 2 :=
  tiltVar_le_sq_of_abs_le G hC continuous_const hC0 hZ (fun _ ↦ by simp) t
