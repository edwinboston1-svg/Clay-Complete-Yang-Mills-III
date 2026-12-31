import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

/- FORGED CONTROL. It must fail on its claim: the effective potential is claimed not to move at
   all between `y = 1` and `y = 2`, where the theorem gives the bound `+ 1`. -/
example : boxMarginalNegLog 1 0 1 (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ x 0 ^ 2 + y) 2 ≤
    boxMarginalNegLog 1 0 1 (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ x 0 ^ 2 + y) 1 := by
  have hc : ∀ y : ℝ, Continuous fun x : Fin 1 → ℝ ↦ x 0 ^ 2 + y := fun y ↦
    ((continuous_apply 0).pow 2).add continuous_const
  exact boxMarginalNegLog_sub_le (a := 0) (b := 1) zero_lt_one 1
    (Φ := fun (x : Fin 1 → ℝ) (y : ℝ) ↦ x 0 ^ 2 + y) (y := 1) (y' := 2) (L := 1)
    (hc 1) (hc 2) (fun x _ ↦ by
      show x 0 ^ 2 + 2 ≤ x 0 ^ 2 + 1 + 1
      linarith)
