import Aperanton.MCTensorSO4DegenerateSystemControl4D

/-!
# Forged control 3 of `MCTensorSO4DegenerateSystemControl4D` (one system in place of every system)

`DSC4` with its hypothesis asked of the ONE given system only. That statement is not refuted by
the degenerate system: what `DSC4` refutes is the form asked of every system.

Must be rejected, with one type mismatch at `hone`.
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

namespace Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged3

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {θ_sign : FullChannelIdx4D → ℝ}

theorem forged3_one_system_only
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hone :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) :
    False :=
  no_universal_poly_witness sys hTimeRefl hone

end Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged3
