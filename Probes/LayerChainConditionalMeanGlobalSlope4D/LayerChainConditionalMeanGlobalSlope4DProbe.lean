import Aperanton.LayerChainConditionalMeanGlobalSlope4D

open MeasureTheory
open Aperanton.LayerChainConditionalMeanGlobalSlope4D

/-- With no layer behind the fibre the constant is the one-fibre response `ℓ lam / κ`. -/
example (κ ℓ lam : ℝ) : chainSlopeConst κ ℓ lam 0 = ℓ * lam / κ := by
  unfold chainSlopeConst
  rw [pow_zero, Real.sqrt_one, mul_one]

/-- The constant through two layers when the cross constant equals the modulus. -/
example : chainSlopeConst 1 1 1 2 = 1 / 2 := by
  unfold chainSlopeConst
  rw [show ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The known answer of the subdivision: a function on a box whose increments are at most
    `M r^2` in the distance `r` is constant on the box. -/
example {D : ℕ} {a b M : ℝ} {F : (Fin D → ℝ) → ℝ}
    (hloc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |F x - F y| ≤ 0 * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
        M * ∑ i : Fin D, (x i - y i) ^ 2)
    (x y : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) :
    F x = F y := by
  have h := abs_sub_le_of_local_quadratic hloc x y hx hy
  rw [zero_mul] at h
  have h0 : |F x - F y| = 0 := le_antisymm h (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- The limit lemma with nothing added. -/
example (A B : ℝ) (h : ∀ n : ℕ, 0 < n → A ≤ B + 0 / n) : A ≤ B :=
  le_of_forall_nat_le_add_div le_rfl h
