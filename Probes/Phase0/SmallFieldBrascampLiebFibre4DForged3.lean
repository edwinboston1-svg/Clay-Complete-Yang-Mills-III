import Aperanton.SmallFieldBrascampLiebFibre4D


namespace SmallFieldBrascampLiebFibre4DForged3

open Aperanton Aperanton.SmallFieldBrascampLiebFibre4D

theorem forged_full_wrap_nonzero (L_c : ℕ) [NeZero L_c] :
    ((cyclicLocalMat (2 * L_c) (fwdStepBlock Unit)) ^ L_c).trace = (L_c : ℝ) :=
  id (k2_cyclic_wrap_at_length_ne L_c).2.2

end SmallFieldBrascampLiebFibre4DForged3
