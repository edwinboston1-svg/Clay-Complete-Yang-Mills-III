import Aperanton.MidpointBrascampLiebMarginalDefect4D

open Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointBrascampLiebMarginalDefect4D

/- FORGED CONTROL. It must fail on its claim: the modulus of the effective potential is claimed
   to be the sum `1 + 3` of the stiffness and the sharpness; the theorem gives the parallel sum
   `1 * 3 / (1 + 3)`, and the claim is false (the marginal's exact modulus is `3 / 4`). -/
example (y y' : Fin 1 → ℝ) :
    boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) (fun j ↦ (y j + y' j) / 2) ≤
      (boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) y +
        boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) y') / 2 -
        ((1 + 3) / 8) * ∑ j : Fin 1, (y j - y' j) ^ 2 :=
  gaussianTwoBlock_one_marginal_parallelSum_of_fibre_and_cross (a := 0) (b := 1) (κ₀ := 1)
    (α := 3) zero_lt_one one_pos (by norm_num) y y'
