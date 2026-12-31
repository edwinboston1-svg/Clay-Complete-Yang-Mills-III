import Aperanton.SmallFieldBrascampLiebFibre4D


namespace SmallFieldBrascampLiebFibre4DForged2

open Aperanton Aperanton.SmallFieldBrascampLiebFibre4D

theorem forged_unscaled_trace {L_c : ℕ} [NeZero L_c]
    (K : ℤ → Matrix Unit Unit ℝ) {k : ℕ} (hk : k < L_c) :
    ((cyclicLocalMat (2 * L_c) K) ^ k).trace = ((cyclicLocalMat L_c K) ^ k).trace :=
  id (cyclic_doubled_trace_pow_eq K hk)

end SmallFieldBrascampLiebFibre4DForged2
