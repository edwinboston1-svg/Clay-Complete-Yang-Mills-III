/-
  Known answers of root 1512, FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D.
  KA1: at the constant function one on the sixteen corners, with the two read corners the
       corner of all `false` and the corner of all `true`: the sum of the squares is 16, the
       energy of the edges is zero, the reading is 2, and `16 ≤ 0 + 8 · 2²`.
  KA2: at `a = 16/17` the two numbers of the floor are equal: `min (2/17) (a/8) = 2/17`.
-/
import Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D

namespace Aperanton.PathBlockReadingProbe

/-- KA1. -/
theorem ka1 :
    ∑ ε : Cube 4, ((fun _ : Cube 4 ↦ (1 : ℝ)) ε) ^ 2
      ≤ 17 / 2 * cubeEnergy 4 (fun _ : Cube 4 ↦ (1 : ℝ))
        + 8 * ((fun _ : Cube 4 ↦ (1 : ℝ)) (fun _ ↦ false)
            + (fun _ : Cube 4 ↦ (1 : ℝ)) (fun _ ↦ true)) ^ 2 :=
  cube_pathReading_real (fun _ ↦ 1) (fun _ ↦ false) (fun _ ↦ true)
    (by
      intro h
      have h2 := congrFun h 0
      simp at h2)

/-- KA2. -/
theorem ka2 : min (2 / 17 : ℝ) ((16 / 17) / 8) = 2 / 17 := by
  rw [show ((16 : ℝ) / 17) / 8 = 2 / 17 by norm_num, min_self]

end Aperanton.PathBlockReadingProbe

#print axioms Aperanton.PathBlockReadingProbe.ka1
#print axioms Aperanton.PathBlockReadingProbe.ka2
