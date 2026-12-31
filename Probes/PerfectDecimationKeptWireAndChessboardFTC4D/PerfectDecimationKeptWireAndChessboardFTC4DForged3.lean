import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

set_option autoImplicit false

open Set
open Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

namespace Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D

/-- **Forged3:** Weakens `0 < n_sub` to `0 ≤ n_sub` in `ftc_log_partition_sub_contour_le`.
    Must be rejected. -/
theorem forged3_zero_sublattice
    {f u u_up : ℝ → ℝ} {b₀ b₁ vol n_sub c_sh k P_bad : ℝ}
    (hb : b₀ ≤ b₁) (hvol : 0 < vol) (hsub_weak : 0 ≤ n_sub) (hk : 0 ≤ k)
    (hderiv : ∀ x ∈ Set.Icc b₀ b₁, HasDerivAt f (-vol * u x) x)
    (hu_cont : ContinuousOn u (Set.Icc b₀ b₁))
    (hup_cont : ContinuousOn u_up (Set.Icc b₀ b₁))
    (hu_le : ∀ x ∈ Set.Icc b₀ b₁, u x ≤ u_up x)
    (hchess : P_bad ≤ Real.exp ((k / (n_sub * vol)) * (-vol * c_sh + (f b₀ - f b₁)))) :
    P_bad ≤ Real.exp ((k / n_sub) * (-c_sh + ∫ x in b₀..b₁, u_up x)) :=
  ftc_log_partition_sub_contour_le (f := f) (u := u) (u_up := u_up)
    (b₀ := b₀) (b₁ := b₁) (vol := vol) (n_sub := n_sub) (c_sh := c_sh)
    (k := k) (P_bad := P_bad)
    hb hvol hsub_weak hk hderiv hu_cont hup_cont hu_le hchess

end Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D
