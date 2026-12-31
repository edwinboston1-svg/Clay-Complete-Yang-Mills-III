/-
  TrajectoryWindowForged4.lean -- written for the landing of 2026-11-21 (the Phase 0 page, 5.2):
  THE SHIFTS ALLOWED TO OUTRUN THE DRIFT, `ρ ≤ c + 1` in the place of `ρ ≤ c`.  A bent
  hypothesis.
  Predicted: NOT COMPILED, a type mismatch at the argument `hρc_forged`.
-/
import Aperanton.TrajectoryWindow

open Aperanton.TrajectoryWindow

example (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc_forged : ρ ≤ c + 1) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    ∃ x₀, traj bt x₀ K = X ∧ ∀ j ≤ K, Xmin ≤ traj bt x₀ j :=
  trajectory_in_window bt a f Xmin c ρ F h1 h3 ha hf hρ hρc_forged K X hXw
