import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

/- FORGED CONTROL. A false claim that must be rejected: the bar of the step row is at most the
   cold threshold, `1/75 ≤ 1/80` (the module proves `1/80 < 1/75`; with the claim a step under
   the bar would already be a cold box). -/
example : (1 : ℝ) / 75 ≤ 1 / 80 := le_of_lt cold_threshold_lt_step_bar
