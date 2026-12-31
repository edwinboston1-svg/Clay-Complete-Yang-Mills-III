import Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

open Finset
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

/- FORGED CONTROL. It must fail on its claim: the parallel sum `1 * 1 / (1 + 1)` of the theorem
   is replaced by the sum `1 + 1` of the two stiffnesses. The claim is false: at `x = x'` the
   exact defect of the midpoint is `(1 / 8) * (y - y') ^ 2`. -/
example (x x' y y' : Fin 1 → ℝ) :
    gaussianTwoBlock 1 1 1 (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
      (gaussianTwoBlock 1 1 1 x y + gaussianTwoBlock 1 1 1 x' y') / 2 -
        ((1 + 1) / 8) * ∑ j : Fin 1, (y j - y' j) ^ 2 :=
  gaussianTwoBlock_joint_midpoint_parallelSum 1 one_pos one_pos x x' y y'
