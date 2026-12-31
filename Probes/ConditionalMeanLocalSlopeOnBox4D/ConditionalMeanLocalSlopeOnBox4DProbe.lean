import Aperanton.ConditionalMeanLocalSlopeOnBox4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D

/-- The known answer with no coupling: the constant of the second-order term is `0` when the
    cross constant is `0`. -/
example (D' : ℕ) (a b κ Bu : ℝ) : condMeanSlopeConst D' a b κ 0 Bu = 0 := by
  unfold condMeanSlopeConst
  simp

/-- The known answer with the same density twice: the two means are equal, and the bound is
    `Var * (exp 0 - 1) = 0`. -/
example {D : ℕ} {a b κ' : ℝ} (hlt : a < b) (hκ' : 0 < κ') {W g : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hg : Continuous g)
    (hW_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ' / 8) * ∑ i : Fin D, (x i - y i) ^ 2) :
    (boxProbExpect D a b W g - boxProbExpect D a b W g) ^ 2 ≤
      (boxProbExpect D a b W (fun x ↦ g x ^ 2) - (boxProbExpect D a b W g) ^ 2) *
        (Real.exp ((0 : ℝ) ^ 2 / κ') - 1) :=
  boxProbExpect_mean_response_sq_le_variance (L_b := 0) hlt hκ' (le_refl 0) hW hW hg hW_sc
    (fun x y _ _ ↦ by simp)

/-- `exp s - 1 ≤ s * exp s` at `s = 0`. -/
example : Real.exp 0 - 1 ≤ 0 * Real.exp 0 := exp_sub_one_le_mul_exp 0

/-- Two points of a box of dimension `1` are at distance at most `sqrt 1 * (b - a)`. -/
example {a b : ℝ} (hab : a ≤ b) {y y' : Fin 1 → ℝ} (hy : ∀ j, y j ∈ Set.Icc a b)
    (hy' : ∀ j, y' j ∈ Set.Icc a b) :
    Real.sqrt (∑ j : Fin 1, (y' j - y j) ^ 2) ≤ Real.sqrt (1 : ℕ) * (b - a) :=
  sqrt_sum_sq_sub_le_diam hab hy hy'
