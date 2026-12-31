import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

/-- The force of the effective potential on a bed: the density `x² + y` moves by `1` between
    `y = 1` and `y = 2`, and so does the effective potential, at most. -/
example : boxMarginalNegLog 1 0 1 (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ x 0 ^ 2 + y) 2 ≤
    boxMarginalNegLog 1 0 1 (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ x 0 ^ 2 + y) 1 + 1 := by
  have hc : ∀ y : ℝ, Continuous fun x : Fin 1 → ℝ ↦ x 0 ^ 2 + y := fun y ↦
    ((continuous_apply 0).pow 2).add continuous_const
  exact boxMarginalNegLog_sub_le (a := 0) (b := 1) zero_lt_one 1
    (Φ := fun (x : Fin 1 → ℝ) (y : ℝ) ↦ x 0 ^ 2 + y) (y := 1) (y' := 2) (L := 1)
    (hc 1) (hc 2) (fun x _ ↦ by
      show x 0 ^ 2 + 2 ≤ x 0 ^ 2 + 1 + 1
      linarith)
