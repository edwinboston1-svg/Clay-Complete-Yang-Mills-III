/-
  Aperanton.CubicPhaseCollapsesAtThreeAndCoherenceIsNotTheResource
  A cubic phase on one site of a state over Z/p changes neither its entanglement nor its
  coherence, and it changes whether the state is a stabilizer state exactly when p is larger
  than 3. At p = 3 the cube is the identity map and the cubic phase is a linear one.

  Source organ: STDLIB/iii/aether/enargeia.iii (arm 1 and its arithmetic control).

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# The cubic phase collapses at three

A phase `ω ^ f(x)` on one site, `ω` a `p`-th root of unity, keeps a stabilizer state a
stabilizer state exactly when `f` has degree at most two as a function on `Z/p`. The third
finite difference decides this: it vanishes on every function of degree at most two.

* `third_difference_cube`: over every commutative ring the third finite difference of `x ^ 3`
  is the constant `6`.
* `third_difference_quadratic`: the third finite difference of `a x ^ 2 + b x + c` is `0`.
* `cube_eq_self_three`: on `Z/3`, `x ^ 3 = x` for every `x` (Fermat). The cubic phase is linear.
* `six_eq_zero_three`: `6 = 0` in `Z/3`, the same fact read by the third difference.
* `cube_ne_self_five`, `cube_ne_self_seven`: on `Z/5` and `Z/7` the cube is not the identity.
* `six_ne_zero_five`, `six_ne_zero_seven`: `6 ≠ 0` in `Z/5` and in `Z/7`: the cubic phase is
  not of degree two, and the phased state is not a stabilizer state.

The two states, with and without the cubic phase, have the same entanglement, because a
unitary on one site does not change it, and the same coherence. They differ in the one
property that decides classical simulability, and the difference is decided by `p` alone.
-/

namespace Aperanton.CubicPhaseCollapsesAtThreeAndCoherenceIsNotTheResource

/-- The third finite difference of the cube is `6`. -/
theorem third_difference_cube {R : Type*} [CommRing R] (x : R) :
    (x + 3) ^ 3 - 3 * (x + 2) ^ 3 + 3 * (x + 1) ^ 3 - x ^ 3 = 6 := by
  ring

/-- The third finite difference of a polynomial of degree at most two is `0`. -/
theorem third_difference_quadratic {R : Type*} [CommRing R] (a b c x : R) :
    (a * (x + 3) ^ 2 + b * (x + 3) + c) - 3 * (a * (x + 2) ^ 2 + b * (x + 2) + c) +
        3 * (a * (x + 1) ^ 2 + b * (x + 1) + c) - (a * x ^ 2 + b * x + c) = 0 := by
  ring

/-- **The control.** On `Z/3` the cube is the identity. -/
theorem cube_eq_self_three : ∀ x : ZMod 3, x ^ 3 = x := by decide

/-- `6 = 0` in `Z/3`. -/
theorem six_eq_zero_three : (6 : ZMod 3) = 0 := by decide

/-- On `Z/5` the cube is not the identity. -/
theorem cube_ne_self_five : ∃ x : ZMod 5, x ^ 3 ≠ x := ⟨2, by decide⟩

/-- On `Z/7` the cube is not the identity. -/
theorem cube_ne_self_seven : ∃ x : ZMod 7, x ^ 3 ≠ x := ⟨2, by decide⟩

/-- `6 ≠ 0` in `Z/5`. -/
theorem six_ne_zero_five : (6 : ZMod 5) ≠ 0 := by decide

/-- `6 ≠ 0` in `Z/7`. -/
theorem six_ne_zero_seven : (6 : ZMod 7) ≠ 0 := by decide

/-- Fermat, at every prime: `x ^ p = x` on `Z/p`. At `p = 3` this is the collapse of the cube. -/
theorem pow_prime_eq_self (p : ℕ) [Fact p.Prime] (x : ZMod p) : x ^ p = x :=
  ZMod.pow_card x

end Aperanton.CubicPhaseCollapsesAtThreeAndCoherenceIsNotTheResource
