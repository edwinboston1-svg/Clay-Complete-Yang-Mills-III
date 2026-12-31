import Aperanton.MCTensorSO4DegenerateSystemControl4D

/-!
# Forged control 2 of `MCTensorSO4DegenerateSystemControl4D` (the empty basis decomposition)

`DSC1` with its hypothesis `sys.toBasis α = 0` bent to `sys.toBasis α = Finsupp.single u 1`: a
channel that IS one basis channel. Its state need not vanish.

Must be rejected, with one type mismatch at `hα_bad`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton
open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.OffDiagOSDatum
open Aperanton.LatticeGaugeModel4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MCTensorSO4DegenerateSystemControl4D

namespace Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged2

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {θ_sign : FullChannelIdx4D → ℝ}

theorem forged2_toBasis_single
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (α : FullChannelIdx4D) (u : Σ s : sys.SectorIdx, Fin (sys.secDim s))
    (hα_bad : sys.toBasis α = Finsupp.single u 1) (f : SchwartzMap Spacetime4 ℂ) :
    mcGNSChannelState
          (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
          (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) α f = 0 :=
  channelState_eq_zero_of_toBasis_eq_zero sys hTimeRefl α hα_bad f

end Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged2
