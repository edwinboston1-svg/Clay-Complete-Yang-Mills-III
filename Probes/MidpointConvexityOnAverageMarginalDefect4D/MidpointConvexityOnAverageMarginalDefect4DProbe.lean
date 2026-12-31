import Aperanton.MidpointConvexityOnAverageMarginalDefect4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D

/-- The theorem at numbers: the quadratic two-block density at one coordinate, stiffness `1`,
    sharpness `3`, the coarse values `1`, `0` and their midpoint `1 / 2`. The fibre modulus is
    `4`, the density's defect is the constant `3 / 8`, the odd difference has the Lipschitz
    constant `3 / 2`, the envelope is `0`. -/
example :
    boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) +
        (3 / 8 + boxProbExpect 1 0 1
          (fun x ↦ gaussianTwoBlock 1 1 3 x (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (fun _ ↦ 0) -
            (0 + 3 / 2) ^ 2 / 4) ≤
      (boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) (fun _ : Fin 1 ↦ (1 : ℝ)) +
        boxMarginalNegLog 1 0 1 (gaussianTwoBlock 1 1 3) (fun _ : Fin 1 ↦ (0 : ℝ))) / 2 := by
  have hc : ∀ c : Fin 1 → ℝ, Continuous fun x : Fin 1 → ℝ ↦ gaussianTwoBlock 1 1 3 x c := by
    intro c
    unfold gaussianTwoBlock
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact (continuous_const.mul ((continuous_apply i).pow 2)).add
      (continuous_const.mul ((continuous_const.sub (continuous_apply i)).pow 2))
  have key : ∀ (z e : ℝ), e = -(3 / 2) * z → |e| ≤ 3 / 2 * |z| := by
    intro z e he
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact boxMarginalNegLog_midpoint_defect_ge_on_average (a := 0) (b := 1) zero_lt_one 1
    (Φ := gaussianTwoBlock 1 1 3) (y := fun _ ↦ 1) (y' := fun _ ↦ 0) (ym := fun _ ↦ 1 / 2)
    (hc _) (hc _) (hc _) (lam := fun _ ↦ 0) continuous_const
    (κ := 4) (L := 3 / 2) (Λ := 0) (d := 3 / 8) (by norm_num) (by norm_num) le_rfl
    (fun x x' _ _ ↦ by
      simp only [gaussianTwoBlock, Fin.sum_univ_one]
      exact le_of_eq (by ring))
    (fun x x' _ _ ↦ by
      simp only [gaussianTwoBlock, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      exact key _ _ (by ring))
    (fun x x' _ _ ↦ by simp)
    (fun x _ ↦ by
      simp only [gaussianTwoBlock, Fin.sum_univ_one]
      exact le_of_eq (by ring))
