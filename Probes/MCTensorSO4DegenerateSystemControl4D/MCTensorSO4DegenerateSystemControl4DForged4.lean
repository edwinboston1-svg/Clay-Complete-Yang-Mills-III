import Aperanton.MCTensorSO4DegenerateSystemControl4D

/-!
# Forged control 4 of `MCTensorSO4DegenerateSystemControl4D` (another family's time-reflection law)

`DSC3` given the time-reflection law of a family `S_mix₂` that is not the family of the system.

Must be rejected, with one type mismatch at `hTimeRefl₂`.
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

namespace Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged4

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {θ_sign : FullChannelIdx4D → ℝ}

theorem forged4_timeRefl_of_other_family
    {S_mix₂ : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl₂ : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix₂ n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix₂ n αs F)
    (w : DisplacedPlaqMonomial4D) (f : SchwartzMap Spacetime4 ℂ) : True := by
  have _ := degSys_polyChannelState_eq_zero sys hTimeRefl₂ w f
  trivial

end Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged4
