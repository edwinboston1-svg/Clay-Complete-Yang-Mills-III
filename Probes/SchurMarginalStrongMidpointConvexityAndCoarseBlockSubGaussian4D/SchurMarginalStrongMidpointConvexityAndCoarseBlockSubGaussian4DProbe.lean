import Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

open Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D

/-- The known answer at one coordinate: stiffness `1`, sharpness `3`, the coordinate function.
    The modulus is the parallel sum `1 * 3 / (1 + 3)`. -/
example (t : ℝ) :
    boxProbExpect 1 0 1 (boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3))
        (fun y ↦ Real.exp (t * (y 0 -
          boxProbExpect 1 0 1 (boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3))
            (fun y ↦ y 0)))) ≤
      Real.exp (1 ^ 2 * t ^ 2 / (1 * 3 / (1 + 3))) :=
  gaussianTwoBlock_coarse_subgaussian_parallelSum 1 (a := 0) (b := 1) (κ₀ := 1) (α := 3)
    (L_lip := 1) zero_lt_one one_pos (by norm_num) zero_le_one
    (f := fun y : Fin 1 → ℝ ↦ y 0) (continuous_apply 0)
    (fun y y' _ _ ↦ by
      simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, one_mul, le_refl]) t

/-- The joint midpoint inequality of the quadratic two-block density at two coordinates. -/
example (x x' y y' : Fin 2 → ℝ) :
    gaussianTwoBlock 2 2 2 (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
      (gaussianTwoBlock 2 2 2 x y + gaussianTwoBlock 2 2 2 x' y') / 2 -
        (2 * 2 / (2 + 2) / 8) * ∑ j : Fin 2, (y j - y' j) ^ 2 :=
  gaussianTwoBlock_joint_midpoint_parallelSum 2 two_pos two_pos x x' y y'
