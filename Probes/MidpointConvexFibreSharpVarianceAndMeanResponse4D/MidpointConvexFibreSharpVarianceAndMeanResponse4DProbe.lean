import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/-- The inequality `2 + u^2 ≤ exp u + exp (-u)` is an equality at `u = 0`. -/
example : (2 : ℝ) + 0 ^ 2 = Real.exp 0 + Real.exp (-0) := by
  rw [neg_zero, Real.exp_zero]
  norm_num

/-- The known answer of `SVR1`: a CONSTANT function (`L = 0`). Its variance is at most
    `0 ^ 2 / κ = 0`, and the variance of a constant is `0`: the bound is attained. -/
example {D : ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 < κ) {W : (Fin D → ℝ) → ℝ}
    (hW : Continuous W)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2) (c : ℝ) :
    boxProbExpect D a b W (fun _ ↦ c ^ 2) - (boxProbExpect D a b W (fun _ ↦ c)) ^ 2 ≤
      (0 : ℝ) ^ 2 / κ :=
  boxProbExpect_variance_le_of_midpoint_convex hlt hκ le_rfl hW
    (continuous_const : Continuous fun _ : Fin D → ℝ ↦ c) hW_sc
    (fun x y _ _ ↦ by rw [sub_self, abs_zero, zero_mul])

/-- The variance of a constant is exactly `0` (both sides of the instance above). -/
example {D : ℕ} {a b : ℝ} (hlt : a < b) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) (c : ℝ) :
    boxProbExpect D a b W (fun _ ↦ c ^ 2) - (boxProbExpect D a b W (fun _ ↦ c)) ^ 2 = 0 := by
  rw [boxProbExpect_const hlt hW, boxProbExpect_const hlt hW, sub_self]

/-- The known answer of `SVR2`: the SAME density twice (`L_b = 0`). The right side is
    `(L_g^2 / κ) * (exp 0 - 1) = 0`: the mean does not move. -/
example {D : ℕ} {a b κ L_g : ℝ} (hlt : a < b) (hκ : 0 < κ) (hLg : 0 ≤ L_g)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    (boxProbExpect D a b W g - boxProbExpect D a b W g) ^ 2 ≤
      L_g ^ 2 / κ * (Real.exp ((0 : ℝ) ^ 2 / κ) - 1) :=
  boxProbExpect_mean_response_sq_le hlt hκ hκ hLg le_rfl hW hW hg hW_sc hW_sc hg_lip
    (fun x y _ _ ↦ by rw [sub_self, sub_self, sub_self, abs_zero, zero_mul])

/-- The right side of the instance above is `0`. -/
example (κ L_g : ℝ) : L_g ^ 2 / κ * (Real.exp ((0 : ℝ) ^ 2 / κ) - 1) = 0 := by
  rw [zero_pow (by norm_num), zero_div, Real.exp_zero, sub_self, mul_zero]

/-- The known answer of `SVR3`: a CONSTANT family (`ℓ = 0`). The bound is `L_g * 0 / κ = 0`. -/
example {D : ℕ} {a b κ L_g : ℝ} (hlt : a < b) (hκ : 0 < κ) (hLg : 0 ≤ L_g)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D a b W g - boxProbExpect D a b W g| ≤ L_g * 0 / κ :=
  boxProbExpect_mean_response_le_of_family hlt hκ hLg le_rfl (W := fun _ ↦ W)
    (fun _ _ ↦ hW) hg (fun _ _ ↦ hW_sc) hg_lip
    (fun _ _ _ _ x y _ _ ↦ by rw [sub_self, sub_self, sub_self, abs_zero, zero_mul, zero_mul])
