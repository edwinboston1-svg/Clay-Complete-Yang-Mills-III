import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 14 (Section 103, CP-9): Tries to pass `g2_classical_tier_and_spin4k_cp9_witnesses`'s
-- `¬ Function.Injective R.ρ` proof as a faithful irreducible unitary representation of `Spin(8)`.
theorem forged_spin8_has_faithful_irred_rep
    {d : ℕ} (R : ContUnitaryRep (Spin4kGroup 2) d) (hirr : IsSubspaceIrreducible R) :
    Function.Injective R.ρ :=
  (g2_classical_tier_and_spin4k_cp9_witnesses.2.2.2 2 le_rfl).2.2 R hirr
