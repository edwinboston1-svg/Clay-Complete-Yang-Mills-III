import Aperanton.MidpointBrascampLiebMarginalDefect4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointBrascampLiebMarginalDefect4D

/-- The known answer with numbers: stiffness `1`, sharpness `3`; the modulus of the effective
    potential is the parallel sum `1 * 3 / (1 + 3)`. -/
example (y y' : Fin 1 → ℝ) :
    boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) (fun j ↦ (y j + y' j) / 2) ≤
      (boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) y +
        boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) y') / 2 -
        (1 * 3 / (1 + 3) / 8) * ∑ j : Fin 1, (y j - y' j) ^ 2 :=
  gaussianTwoBlock_one_marginal_parallelSum_of_fibre_and_cross (a := 0) (b := 1) (κ₀ := 1)
    (α := 3) zero_lt_one one_pos (by norm_num) y y'
