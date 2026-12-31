/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVTwistedStapledTwoLoopIncrement4D

/-!
# Consumer Probe and Axiom Audit for Wave-2 Module A

Exercises concrete SU(2) instantiations of the exact factor-4 canonicalFineField twisted
plaquette deficit identity, the caswellJonesDyadicIncrement positivity and Nielsen-Hughes
matching identity, and the backward cold-tilt transfer:
* `kat1_su2_canonicalFineField_factor_four`
* `kat2_su2_caswellJones_pos_and_oneLoopShift`
-/

set_option autoImplicit false

namespace Aperanton.UVTwistedStapledTwoLoopIncrementProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D

/-- Concrete instantiation on (2, 2, 2, 2) -> (4, 4, 4, 4) of the exact factor-4 twisted
    plaquette deficit law on SU(2). -/
theorem kat1_su2_canonicalFineField_factor_four
    (V : Link4D (fun _ : Fin 4 ↦ 2) → SU2Group) :
    let Nc : Fin 4 → ℕ := fun _ ↦ 2
    let Nf : Fin 4 → ℕ := fun _ ↦ 4
    let z₁ : Fin 4 → SU2Group := Function.update 1 1 su2NegOne
    twPlaqDeficit4D 2 su2GaugeCarrier.wilsonPlaq (oddSeamTwist z₁)
        (canonicalFineField (Nc := Nc) (Nf := Nf) (fun _ ↦ rfl) V) =
      4 * twPlaqDeficit4D 2 su2GaugeCarrier.wilsonPlaq (timeTwist 0 z₁) V := by
  intro Nc Nf z₁
  have hs1 : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
    unfold CompactNonAbelianGaugeCarrier.wilsonPlaq su2GaugeCarrier ContUnitaryRep.char su2FundRep
    dsimp only
    rw [su2_coe_one, Matrix.trace_one, Fintype.card_fin]
    norm_num
  exact canonicalFineField_oddSeam_twPlaqDeficit_eq_four_mul (fun _ ↦ rfl) hs1 z₁ V

/-- Concrete verification on any faithful SU(2) carrier with c_R = killingRatio that the
    Caswell-Jones dyadic increment strictly exceeds the positive Nielsen-Hughes one-loop shift. -/
theorem kat2_su2_caswellJones_pos_and_oneLoopShift
    {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    (hcR : F.c_R = Aperanton.SimpleLieKillingCasimir4D.killingRatio
      su2IsCompactConnectedSimpleLieGroup) :
    0 < oneLoopBetaShift2 SU2Group su2IsCompactConnectedSimpleLieGroup ∧
    oneLoopBetaShift2 SU2Group su2IsCompactConnectedSimpleLieGroup <
      caswellJonesDyadicIncrement F 2 := by
  obtain ⟨hpos, hlt, heq, _⟩ := caswellJonesDyadicIncrement_pos_and_abelian_foil
    su2IsCompactConnectedSimpleLieGroup F hcR (by norm_num : (0 : ℝ) < 2)
  rw [← heq]
  exact ⟨hpos, hlt⟩

end Aperanton.UVTwistedStapledTwoLoopIncrementProbe

section AxiomAudit
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVTwistedStapledTwoLoopIncrementProbe

#print axioms kat1_su2_canonicalFineField_factor_four
#print axioms kat2_su2_caswellJones_pos_and_oneLoopShift
end AxiomAudit
