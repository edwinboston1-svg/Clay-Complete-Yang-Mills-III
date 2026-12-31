/-
  TrajectoryWindowForged1.lean -- (B1) of the stake of 2026-11-11: THE TARGET BENT, `X + 1` in
  the place of `X`, "proved" by the corollary's own proof.  A bent conclusion.
  Predicted: NOT COMPILED, a type mismatch at `hK`.
-/
import Aperanton.TrajectoryWindow

open Aperanton.TrajectoryWindow

example (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    ∃ x₀, traj bt x₀ K = X + 1 ∧ ∀ j ≤ K, Xmin ≤ traj bt x₀ j := by
  obtain ⟨x₀, hK, _, _, hwin, _⟩ :=
    trajectory_window bt a f Xmin c ρ F h1 h3 ha hf hρ hρc K X hXw
  exact ⟨x₀, hK, hwin⟩
