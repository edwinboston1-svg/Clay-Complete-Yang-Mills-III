import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

set_option autoImplicit false

open Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

namespace Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D

/-- **Forged4:** Weakens `2 < x` to `0 < x` in `gd_single_plaq_mgf_chernoff_eq`
    (false for `x ≤ 2`, where `θ = 1 - 2 / x ≤ 0`). Must be rejected. -/
theorem forged4_small_x_chernoff {x : ℝ} (hx_weak : 0 < x) :
    let θ := 1 - 2 / x
    0 < θ ∧ θ < 1 ∧
    (1 - θ)⁻¹ ^ 2 * Real.exp (-(θ * x)) = (x / 2) ^ 2 * Real.exp (2 - x) :=
  gd_single_plaq_mgf_chernoff_eq (x := x) hx_weak

end Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D
