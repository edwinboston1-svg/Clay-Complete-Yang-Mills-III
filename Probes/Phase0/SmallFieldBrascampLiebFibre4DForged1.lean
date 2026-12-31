import Aperanton.SmallFieldBrascampLiebFibre4D


namespace SmallFieldBrascampLiebFibre4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.SmallFieldBrascampLiebFibre4D

theorem forged_three_mul {G : Type*} [Group G] {L_c : ℕ} [NeZero L_c]
    (s : G → ℝ) (β : ℝ) (V : Link4D (boxHalf4D L_c) → G) :
    wilsonAction4D s β (pullbackConfig4D V) = 3 * wilsonAction4D s β V :=
  id (coverSite4D_wilsonAction4D_eq_two_mul s β V).2.1

end SmallFieldBrascampLiebFibre4DForged1
