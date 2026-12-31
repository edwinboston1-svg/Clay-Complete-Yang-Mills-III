import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4DForged5

open Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

-- Forged 5 (written 2026-12-02): THE HYPOTHESIS `hmatch` of `MFCI2d` is bent and handed to the
-- module's own row. The row asks the sign field of the couplings to be the twist `ζ` plus a
-- coboundary; here it is asked to be a coboundary alone (the term `ζ p +` dropped), the case
-- in which `MFCI2c` gives the twisted partition function at `|K|`, not the untwisted one. The
-- first control of the landing omits the hypothesis and hands the row un-applied. The unbent
-- copy is `unbent_forged1_5` of the second positive text.
theorem forged_thick_vortex_match_from_a_coboundary_sign_field
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) (γ : Link4D N → ZMod 2)
    (hmatch_bent : ∀ p : Plaquette4D N, realNegBit (K p) = isingD1 γ p) :
    isingGaugePartition4D K ζ = isingGaugePartition4D (fun p ↦ |K p|) 0 :=
  isingGaugePartition4D_thick_vortex_match K ζ γ hmatch_bent

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4DForged5
