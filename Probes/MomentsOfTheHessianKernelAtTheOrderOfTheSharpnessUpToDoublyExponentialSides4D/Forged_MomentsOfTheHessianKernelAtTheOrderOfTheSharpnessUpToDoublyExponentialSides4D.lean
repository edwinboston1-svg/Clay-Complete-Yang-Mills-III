import Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D

/-!
A sighted negative control for
`MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D`.
The bound of the weight of a ball with the constant `80` in the place of `81` is FALSE at
`p = 0`, `R = 1`, `x = 1` (`81 ≤ 80`). The term below must be refused with a type
mismatch.
-/

open Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D
open Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D

example (p : ℕ) {R : ℕ} {x : ℝ} (hx : 1 ≤ x) (hR : (R : ℝ) ≤ x) :
    ballMomentWeight p R ≤ 80 * 4 ^ p * x ^ (p + 4) :=
  ballMomentWeight_le_of_le p hx hR
