import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

/- PROBE 1 (the claim of the control is false). The bar of the step row, 1/75, is not at most
   the cold threshold 1/80. -/
example : ¬ ((1 : ℝ) / 75 ≤ 1 / 80) := by norm_num

/- PROBE 2. The two numbers of the step row and of the cold set, in the order the module
   proves. -/
example : (1 : ℝ) / 80 < 1 / 75 := cold_threshold_lt_step_bar
