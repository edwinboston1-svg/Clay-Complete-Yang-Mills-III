import Aperanton.AdaptiveRevealsAndSeparateChainLengths4D
open Aperanton.AdaptiveRevealsAndSeparateChainLengths4D
example : depth 3 = 1 := by
  have h := depth_spec (by norm_num : (1 : ℝ) < 3)
  have h₁ : (depth 3 : ℝ) < 2 := by linarith
  have h₂ : (1 : ℝ) ≤ depth 3 := by linarith
  have ha : depth 3 < 2 := by exact_mod_cast h₁
  have hb : 1 ≤ depth 3 := by exact_mod_cast h₂
  omega
example : depth (31/10) = 2 := by
  have h := depth_spec (by norm_num : (1 : ℝ) < 31/10)
  have h₁ : (depth (31/10) : ℝ) < 3 := by linarith
  have h₂ : (1 : ℝ) < depth (31/10) := by linarith
  have ha : depth (31/10) < 3 := by exact_mod_cast h₁
  have hb : 1 < depth (31/10) := by exact_mod_cast h₂
  omega
example : ¬ ((depth 3 : ℝ) + 2 < 3) := by
  exact not_lt.mpr (depth_spec (by norm_num : (1 : ℝ) < 3)).2
example : ¬ (8 * (1 : ℝ) * 1 ≤ 1 / 2) ∧ 16 * (0 : ℝ) * 1 * 1 ≤ 1 := by norm_num
