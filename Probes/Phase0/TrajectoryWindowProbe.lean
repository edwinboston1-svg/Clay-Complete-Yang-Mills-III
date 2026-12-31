/-
  TrajectoryWindowProbe.lean -- the ACCEPTED side of the probe of `Aperanton/TrajectoryWindow`
  (the Phase 0 page, 5.2; the stake of 2026-11-11 unchanged).

  K1: for the constant shift `c` the trajectory is `x₀ - k * c`, by induction.
  K2: `constant_shift_example` at `c = 1`, `Xmin = 0`, `X = 5`, `K = 3`, and the known answer on
      the other side: the bare value `8` ends at `5` after three steps and never leaves the
      window (its steps are `8, 7, 6, 5`).
  K3: `trajectory_window` and its two corollaries, used from outside as stated.
-/
import Aperanton.TrajectoryWindow

set_option autoImplicit false

open Aperanton.TrajectoryWindow

/-- K1: the trajectory of the constant shift. -/
theorem k1_traj_const (c x₀ : ℝ) (k : ℕ) : traj (fun _ _ ↦ c) x₀ k = x₀ - (k : ℝ) * c := by
  induction k with
  | zero => simp [traj_zero]
  | succ k ih =>
    rw [traj_succ, ih]
    push_cast
    ring

/-- K2, the theorem's side: a bare value exists. -/
theorem k2_exists :
    ∃ x₀, traj (fun _ _ ↦ (1 : ℝ)) x₀ 3 = 5 ∧ ∀ j ≤ 3, (0 : ℝ) ≤ traj (fun _ _ ↦ (1 : ℝ)) x₀ j :=
  constant_shift_example 1 0 5 zero_le_one 3 (by norm_num)

/-- K2, the known answer: the bare value is `8`. -/
theorem k2_known_answer :
    traj (fun _ _ ↦ (1 : ℝ)) 8 3 = 5 ∧ ∀ j ≤ 3, (0 : ℝ) ≤ traj (fun _ _ ↦ (1 : ℝ)) 8 j := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [k1_traj_const]
    norm_num
  · rw [k1_traj_const]
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    linarith

/-- K3: the three statements used from outside as stated. -/
example (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    (∃ x₀, traj bt x₀ K = X ∧ ∀ j ≤ K, Xmin ≤ traj bt x₀ j) ∧
      (∃ x₀, traj bt x₀ K = X ∧ ∀ i j, i ≤ j → j ≤ K → traj bt x₀ j - 2 * F ≤ traj bt x₀ i) ∧
      ∃ x₀, traj bt x₀ K = X ∧ x₀ ∈ D bt Xmin (K + 1) := by
  refine ⟨trajectory_in_window bt a f Xmin c ρ F h1 h3 ha hf hρ hρc K X hXw,
    trajectory_cross_scale bt a f Xmin c ρ F h1 h3 ha hf hρ hρc K X hXw, ?_⟩
  obtain ⟨x₀, hK, _, _, _, hD⟩ := trajectory_window bt a f Xmin c ρ F h1 h3 ha hf hρ hρc K X hXw
  exact ⟨x₀, hK, hD⟩

#print axioms k1_traj_const
#print axioms k2_exists
#print axioms k2_known_answer
