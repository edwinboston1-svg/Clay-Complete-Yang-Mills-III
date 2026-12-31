import Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

/-!
# Forged control 3 (the sides of the lattice, bent), written 2026-12-01

Gives `su2_klineLargeField_coarseAverage_le_exp50` a lattice whose sides are `2 m` with `1 ≤ m`
where the theorem asks `2 ≤ m` (the moment bound is proved on sides that are even and at least
`4`). Must fail with one type mismatch at `hN_bad`.
-/

set_option autoImplicit false

namespace Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged3

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

theorem forged3_sides_two
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hN_bad : ∀ μ : Fin 4, ∃ m : ℕ, N μ = 2 * m ∧ 1 ≤ m)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (a ε : ℝ) :
    (∫ V' : Link4D M → SU2Group,
        klineLargeFieldEffBoltzmann4D SU2Group su2FundRep (N := N) β a ε V'
          ∂(linkHaar4D SU2Group M)) /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * Real.exp 50 * Real.exp (-(θ * ε)) :=
  su2_klineLargeField_coarseAverage_le_exp50 hN_bad hβ hθ0 hθβ a ε

end Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged3
