/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Negative Control 4 (`LFPM3b`):
Weakening `4 * C_exp ≤ M_mgf` to `C_exp ≤ M_mgf` in `spanningCutSet_mgf_pure_linear_beta_radii`
must be refused. Countermodel: at the boundary `2 * a = s 1 * θ * β`, summing `2 * C_exp * (1/2)^k`
gives `4 * C_exp > C_exp`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

theorem forged4_ceiling_factor_one_instead_of_four
    (F : FaithfulGaugeCarrier (SUNGroup 2) 2) (C_exp M_mgf : ℝ)
    (hC1 : 1 ≤ C_exp) (hM_bad : C_exp ≤ M_mgf)
    (hexp : ∀ p : Plaquette4D (cube4 4), ymExpect4D (SUNGroup 2) F.wilsonPlaq 1 (cube4 4)
      (fun U ↦ Real.exp ((1 : ℝ) * (1 : ℝ) *
        (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤ C_exp)
    (hrange : 2 * ((1 : ℕ) : ℝ) ^ 4 ≤ F.c_R * 1 * (2 : ℝ) * 1 * 1) :
    ymExpect4D (SUNGroup 2) F.wilsonPlaq 1 (cube4 4)
      (Set.indicator (spanningCutSetGoodEvent4D F (1 / 10) 4 1)
        (fun U ↦ Real.exp (((F.c_R * 1)⁻¹ * ((1 : ℕ) : ℝ) ^ 4) *
          |annulusCondCentred (SUNGroup 2) F.wilsonPlaq 1 4 1
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  @spanningCutSet_mgf_pure_linear_beta_radii (SUNGroup 2) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    2 F (1 / 10) 1 M_mgf 1 1 C_exp zero_lt_one zero_lt_one zero_lt_one hC1 hM_bad 4 inferInstance
    hexp 1 le_rfl hrange

end Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged4
