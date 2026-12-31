import Aperanton.MCTensorSO4DegenerateSystemControl4D
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

/-!
# Forged control 1 of `MCTensorSO4DegenerateSystemControl4D` (the limit premise)

A block in the repaired form, asked only of a mixed family that is a limit of the lattice channel
functionals along `ν`, is put to the degenerate system with the limit statement of the ORIGINAL
family in place of the one for `degMix S`. This is the attack that refuted the form asked of every
system; against the repaired form it has to stop at the limit premise.

Must be rejected, with one type mismatch at `hlim`.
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
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

namespace Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged1

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {θ_sign : FullChannelIdx4D → ℝ}

theorem forged1_degenerate_system_put_to_limit_block
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (P_full : CurvatureRenormTower4D) (ν : ℕ → ℕ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hlim : IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_full ν S_mix)
    (hblock :
      ∀ (S_mix' : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_full ν S_mix' →
      ∀ (sys' : MCTensorSO4System S S_mix' θ_sign)
        (hTimeRefl' : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix' n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix' n αs F_s),
        ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ f : SchwartzMap Spacetime4 ℂ,
            mcGNSChannelState
              (boundaryDistOfTubeMixed (mcSystemTubeKernel sys' hTimeRefl')
                (mcSystemTubeKernel_differentiableOn sys' hTimeRefl')
                (mcSystemTubeKernel_hasBoundedImTubePolyBound sys' hTimeRefl'))
              (mcSystemBoundaryDist_borchersPosDef sys' hTimeRefl') (embedPoly4D w) f ≠ 0) :
    False := by
  have hw : IsProperPlaqWord4D [((fun _ ↦ 0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))] := by
    refine ⟨by simp, ?_⟩
    intro item hitem
    rw [List.mem_singleton] at hitem
    subst hitem
    decide
  obtain ⟨f, hne⟩ :=
    hblock (degMix S) hlim (degSys sys) (degMix_timeRefl sys hTimeRefl) _ hw
  exact hne (degSys_polyChannelState_eq_zero sys hTimeRefl _ f)

end Aperanton.Probes.MCTensorSO4DegenerateSystemControl4D.Forged1
