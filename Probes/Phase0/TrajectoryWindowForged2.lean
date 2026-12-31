/-
  TrajectoryWindowForged2.lean -- (B2) of the stake of 2026-11-11: THE BOUND KNOWN ONE STEP TOO
  LATE, on `D (k + 2)` in the place of `D (k + 1)`.  A bent hypothesis.
  Predicted: NOT COMPILED, a type mismatch at the argument `h3_forged`.
-/
import Aperanton.TrajectoryWindow

open Aperanton.TrajectoryWindow

example (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3_forged : ∀ k, ∀ x ∈ D bt Xmin (k + 2),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    ∃ x₀, traj bt x₀ K = X ∧ ∀ j ≤ K, Xmin ≤ traj bt x₀ j :=
  trajectory_in_window bt a f Xmin c ρ F h1 h3_forged ha hf hρ hρc K X hXw
