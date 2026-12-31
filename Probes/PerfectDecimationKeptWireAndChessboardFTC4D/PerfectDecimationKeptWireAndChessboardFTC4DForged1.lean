import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PerfectCoverDecimation4D
open Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

namespace Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D

/-- **Forged1 (lattice-measure control on `linkHaar4D SU2Group (boxFull4D 1)`):**
    Weakens `∀ u₀, ∫ V, K u₀ V ∂linkHaar4D = 1` to `≤ 1` in
    `integral_coarseKeptBoltzmann_eq_decimated`. Must be rejected. -/
theorem forged1_subnorm_kernel_su2_linkHaar4D (β : ℝ)
    {K : (KeptLink (boxFull4D 1) → SU2Group) → (Link4D (boxFull4D 1) → SU2Group) → ℝ}
    (hK_cont : Continuous (Function.uncurry K))
    (hK_weak : ∀ u₀ : KeptLink (boxFull4D 1) → SU2Group,
      ∫ V, K u₀ V ∂(linkHaar4D SU2Group (boxFull4D 1)) ≤ 1) :
    ∫ V, coarseKeptBoltzmann K (charPlaq SU2Group su2FundRep) β V
        ∂(linkHaar4D SU2Group (boxFull4D 1)) =
      ∫ u₀, decimatedWeight (charPlaq SU2Group su2FundRep) β u₀
        ∂(Measure.pi fun _ : KeptLink (boxFull4D 1) ↦ probHaar SU2Group) :=
  integral_coarseKeptBoltzmann_eq_decimated (continuous_charPlaq SU2Group su2FundRep) β
    hK_cont hK_weak

end Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D
