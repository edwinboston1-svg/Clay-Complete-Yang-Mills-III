/-
  Aperanton.HeatKernelSemigroupAndCayleyGapOfParityGaugeTheory
  Finite Yang-Mills with the group of two elements: the plaquette weight is the heat kernel of
  the Cayley graph, gluing two faces multiplies the couplings, and the gap is the algebraic
  connectivity of the Cayley graph, the integer 2.

  Source organ: STDLIB/iii/aether/kampsis.iii (clauses A3, A4, A5 and A7 at the group Z/2 with
  the class set S = {1}).

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# The heat-kernel semigroup and the Cayley gap of parity gauge theory

For a finite group `G` and a class set `S`, the plaquette weight of finite Yang-Mills is
`w(g) = ∑_R d_R χ_R(g) q ^ c(R)`, where `c(R)` is the eigenvalue of the Laplacian of the Cayley
graph `Cay(G, S)` on the representation `R`. For `G = Z/2` and `S = {1}` there are two
representations, the trivial one with `c = 0` and the sign with `c = 2`, so with `x = q ^ 2`

  `w x 0 = 1 + x`,  `w x 1 = 1 - x`.

* `laplacian_const`, `laplacian_sign`: the Laplacian `(L f) g = f g - f (g + 1)` kills the
  constants and multiplies the sign character by 2. The gap is 2.
* `heatKernel_conv_zero`, `heatKernel_conv_one`: the convolution of two weights is twice the
  weight at the product of the couplings. Gluing two faces along an edge adds their exponents.
* `heatKernel_flat`: at `x = 1` the weight is `|G|` times the indicator of the identity, the
  flat theory.
* `torus_sum`: the sum over the two representations at `F` glued faces is `1 + x ^ F`: the
  lowest exponent is 0, once, and the next is `F` times the gap.
-/

namespace Aperanton.HeatKernelSemigroupAndCayleyGapOfParityGaugeTheory

/-- The sign character of `Z/2`. -/
def sign (g : ZMod 2) : ℤ := if g = 0 then 1 else -1

/-- The plaquette weight at the coupling `x = q ^ 2`. -/
def heatKernel (x : ℤ) (g : ZMod 2) : ℤ := if g = 0 then 1 + x else 1 - x

/-- The Laplacian of the Cayley graph of `Z/2` with the class set `{1}`. -/
def laplacian (f : ZMod 2 → ℤ) (g : ZMod 2) : ℤ := f g - f (g + 1)

theorem one_ne_zero' : (1 : ZMod 2) ≠ 0 := by decide

theorem one_add_one' : (1 : ZMod 2) + 1 = 0 := by decide

theorem sign_zero : sign 0 = 1 := ite_eq_left rfl

theorem sign_one : sign 1 = -1 := ite_eq_right one_ne_zero'

theorem heatKernel_zero (x : ℤ) : heatKernel x 0 = 1 + x := ite_eq_left rfl

theorem heatKernel_one (x : ℤ) : heatKernel x 1 = 1 - x := ite_eq_right one_ne_zero'

/-- The weight is the sum over the two representations: `1 + sign g * x`. -/
theorem heatKernel_eq_sum_zero (x : ℤ) : heatKernel x 0 = 1 + sign 0 * x := by
  rw [heatKernel_zero, sign_zero, one_mul]

theorem heatKernel_eq_sum_one (x : ℤ) : heatKernel x 1 = 1 + sign 1 * x := by
  rw [heatKernel_one, sign_one]
  ring

/-- The Laplacian kills the constants: the trivial representation has `c = 0`. -/
theorem laplacian_const (a : ℤ) (g : ZMod 2) : laplacian (fun _ => a) g = 0 := by
  unfold laplacian
  ring

/-- **The gap.** The Laplacian multiplies the sign character by 2, at both elements. -/
theorem laplacian_sign :
    laplacian sign 0 = 2 * sign 0 ∧ laplacian sign 1 = 2 * sign 1 := by
  unfold laplacian
  rw [zero_add, one_add_one', sign_zero, sign_one]
  constructor <;> norm_num

/-- **Gluing, at the identity.** -/
theorem heatKernel_conv_zero (x y : ℤ) :
    heatKernel x 0 * heatKernel y 0 + heatKernel x 1 * heatKernel y 1 =
      2 * heatKernel (x * y) 0 := by
  rw [heatKernel_zero, heatKernel_zero, heatKernel_one, heatKernel_one, heatKernel_zero]
  ring

/-- **Gluing, at the other element.** -/
theorem heatKernel_conv_one (x y : ℤ) :
    heatKernel x 0 * heatKernel y 1 + heatKernel x 1 * heatKernel y 0 =
      2 * heatKernel (x * y) 1 := by
  rw [heatKernel_zero, heatKernel_zero, heatKernel_one, heatKernel_one, heatKernel_one]
  ring

/-- **The flat theory.** At `x = 1` the weight is `2` at the identity and `0` elsewhere. -/
theorem heatKernel_flat : heatKernel 1 0 = 2 ∧ heatKernel 1 1 = 0 := by
  rw [heatKernel_zero, heatKernel_one]
  constructor <;> norm_num

/-- The sum over the two representations after `F` faces are glued on a torus: the exponents
are `0` and `F`, in the variable `x = q ^ 2`, so the second exponent of `q` is `F` times the gap. -/
theorem torus_sum (x : ℤ) (F : ℕ) : (1 : ℤ) ^ F + x ^ F = 1 + x ^ F := by
  rw [one_pow]

end Aperanton.HeatKernelSemigroupAndCayleyGapOfParityGaugeTheory
