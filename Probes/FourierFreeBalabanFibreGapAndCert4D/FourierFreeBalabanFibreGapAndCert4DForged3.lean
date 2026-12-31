import Aperanton.FourierFreeBalabanFibreGapAndCert4D

set_option autoImplicit false

open Aperanton.FourierFreeBalabanFibreGapAndCert4D

namespace Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D

/-- **Forged3:** Weakens `θ < 1` to `θ ≤ 1` in `kpTubeCeiling_step_invariant`.
    Must be rejected. -/
theorem forged3_theta_le_one
    {θ C_pert C_lf c_sf β β' φ φ' : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_weak : θ ≤ 1)
    (hCp : 0 ≤ C_pert) (hCl : 0 ≤ C_lf) (hcs : 0 ≤ c_sf)
    (hβ'_pos : 0 < β') (hβ'_le : β' ≤ β)
    (hφ_le : φ ≤ kpTubeCeiling θ C_pert C_lf c_sf β)
    (hφ'_step : φ' ≤ θ * φ + C_pert / β ^ 2 + C_lf * Real.exp (-(c_sf * β))) :
    φ' ≤ kpTubeCeiling θ C_pert C_lf c_sf β' :=
  kpTubeCeiling_step_invariant hθ_nn hθ_weak hCp hCl hcs hβ'_pos hβ'_le hφ_le hφ'_step

end Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D
