import Aperanton.SmallFieldBrascampLiebFibre4D


namespace SmallFieldBrascampLiebFibre4DForged4

open Aperanton Aperanton.SmallFieldBrascampLiebFibre4D

theorem forged_half_prefactor {L_c : ℕ} [NeZero L_c]
    (K : ℤ → Matrix Unit Unit ℝ)
    (hTh : (cyclicLocalMat L_c K).IsHermitian)
    (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (heig_h : ∀ i, |hTh.eigenvalues i| ≤ q)
    (heig_f : ∀ j, |hTf.eigenvalues j| ≤ q)
    {c : ℝ} (hc : 0 < c) :
    |2 * (-(1 / 2 : ℝ) * Real.log
        (c • ((1 : Matrix (ZMod L_c × Unit) (ZMod L_c × Unit) ℝ) - cyclicLocalMat L_c K)).det) -
      (-(1 / 2 : ℝ) * Real.log
        (c • ((1 : Matrix (ZMod (2 * L_c) × Unit) (ZMod (2 * L_c) × Unit) ℝ) -
          cyclicLocalMat (2 * L_c) K)).det)| ≤
      1 * (Fintype.card Unit : ℝ) * q ^ L_c / (1 - q) :=
  id (doubled_cover_log_det_diff_le K hTh hTf hq0 hq1 heig_h heig_f hc).2.2

end SmallFieldBrascampLiebFibre4DForged4
