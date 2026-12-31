import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4DForged6

open Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

-- Forged 6 (written 2026-12-02): THE HYPOTHESIS `hodd` of `MFCI3b` is bent and handed to the
-- module's own row. The row asks the twist to have the sum `1` over the `(0, 1)` two-torus;
-- here it is asked to have the sum `0` (an even flux, as the twist `ζ = 0` has, for which
-- `σ = 0` leaves no plaquette frustrated). The second control of the landing omits the
-- hypothesis and hands the row un-applied. The unbent copy is `unbent_forged2_6` of the second
-- positive text.
theorem forged_frustrated_plaquette_from_an_even_flux
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) (ζ : Plaquette4D N → ZMod 2)
    (hodd_bent : (∑ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩)) = 0) :
    ∀ σ : Link4D N → ZMod 2, ∃ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) +
        isingD1 σ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) ≠ 0 :=
  exists_frustrated_plaquette_on_twoTorus x₂ x₃ ζ hodd_bent

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4DForged6
