import Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

namespace Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D

/-- **Forged1 (lattice-measure control on `linkHaar4D SU2Group (boxFull4D 1)`):**
    Weakens `∫ w ∂linkHaar4D = 1` to `≤ 1` in `gibbs_bogoliubov_partition_lower_bound`.
    Must be rejected. -/
theorem forged1_subnorm_density_su2_linkHaar4D
    {w E : (Link4D (boxFull4D 1) → SU2Group) → ℝ}
    (hw_pos : ∀ ω, 0 < w ω)
    (hw_int : Integrable w (linkHaar4D SU2Group (boxFull4D 1)))
    (hw_weak : ∫ ω, w ω ∂(linkHaar4D SU2Group (boxFull4D 1)) ≤ 1)
    (hF_int : Integrable (fun ω ↦ w ω * (E ω + Real.log (w ω)))
      (linkHaar4D SU2Group (boxFull4D 1)))
    (hZ_int : Integrable (fun ω ↦ Real.exp (-E ω)) (linkHaar4D SU2Group (boxFull4D 1))) :
    Real.exp (-(∫ ω, w ω * (E ω + Real.log (w ω)) ∂(linkHaar4D SU2Group (boxFull4D 1)))) ≤
      ∫ ω, Real.exp (-E ω) ∂(linkHaar4D SU2Group (boxFull4D 1)) :=
  gibbs_bogoliubov_partition_lower_bound (linkHaar4D SU2Group (boxFull4D 1))
    hw_pos hw_int hw_weak hF_int hZ_int

end Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D
