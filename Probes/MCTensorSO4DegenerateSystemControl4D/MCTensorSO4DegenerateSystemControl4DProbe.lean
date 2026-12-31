import Aperanton.MCTensorSO4DegenerateSystemControl4D

/-!
# Probe of `MCTensorSO4DegenerateSystemControl4D`: the rows named, `DSC4` applied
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

namespace Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Probe

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {θ_sign : FullChannelIdx4D → ℝ}

/-- Every row of the module is named. -/
theorem rows_named : True := by
  have _ := @boundaryDist_eq_zero_of_toBasis_eq_zero
  have _ := @channelState_eq_zero_of_toBasis_eq_zero
  let _ := @degMix
  let _ := @degSys
  have _ := @degMix_timeRefl
  have _ := @degSys_polyChannelState_eq_zero
  have _ := @no_universal_poly_witness
  trivial

/-- `DSC4` applied: as soon as one system over `S` exists, the second clause of the excited-channel
    block in the form asked of every system (the form before 2026-11-28) does not hold. -/
theorem dsc4_applied
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    ¬ (∀ (S_mix' : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (sys' : MCTensorSO4System S S_mix' θ_sign)
      (hTimeRefl' : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix' n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix' n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys' hTimeRefl')
        (mcSystemTubeKernel_differentiableOn sys' hTimeRefl')
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys' hTimeRefl')
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys' hTimeRefl'
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) :=
  fun hall ↦ no_universal_poly_witness sys hTimeRefl hall

end Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Probe
