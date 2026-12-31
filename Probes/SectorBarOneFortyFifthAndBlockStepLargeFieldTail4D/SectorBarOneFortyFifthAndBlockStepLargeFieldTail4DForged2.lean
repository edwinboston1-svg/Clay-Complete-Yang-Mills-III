import Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

/-!
# Forged control 2 (the range of the exponent, bent), written 2026-12-01

Gives `su2_klineLargeField_coarseAverage_le_exp50` an exponent `θ ≤ 2 β` where the theorem asks
`θ ≤ β` (the moment bound `exp 50` is proved for `0 ≤ θ ≤ β` only). Must fail with one type
mismatch at `hθβ_bad`.
-/

set_option autoImplicit false

namespace Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

theorem forged2_theta_twice_beta
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hN : ∀ μ : Fin 4, ∃ m : ℕ, N μ = 2 * m ∧ 2 ≤ m)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ_bad : θ ≤ 2 * β) (a ε : ℝ) :
    (∫ V' : Link4D M → SU2Group,
        klineLargeFieldEffBoltzmann4D SU2Group su2FundRep (N := N) β a ε V'
          ∂(linkHaar4D SU2Group M)) /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * Real.exp 50 * Real.exp (-(θ * ε)) :=
  su2_klineLargeField_coarseAverage_le_exp50 hN hβ hθ0 hθβ_bad a ε

end Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged2
