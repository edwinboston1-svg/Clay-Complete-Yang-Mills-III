/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Forged Control 3 (`UNCS3`): Weakening `R_b + 1 < M` to `R_b + 1 ≤ M` on `SU2Group` Axial Comb

Must fail to typecheck (`LEAN_RC=1`, `0` `?m`): weakens strict contractibility `R_b + 1 < M` to
`R_b + 1 ≤ M` in `boxAxialGauge4D_smallField_frob_ball_of_plaq_bound` on `SU2Group`.
-/

set_option autoImplicit false

namespace UVNonAbelianCumulantSeparationAndLogWeld4DForged3

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

noncomputable section

theorem forged_axial_comb_non_strict_contractible
    (M R_b : ℕ) [NeZero M] (hRM_bad : R_b + 1 ≤ M)
    (U : Link4D (cube4 M) → SU2Group) (z₀ x : Site4D (cube4 M))
    (hx : ∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_b) (μ : Fin 4)
    {ε_p : ℝ} (hε : 0 ≤ ε_p)
    (hplaq : ∀ p ∈ boxPlaqs4D M R_b z₀,
      ((2 : ℝ) - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ≤ ε_p) :
    frobNorm (su2FundRep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
      36 * (R_b : ℝ) * ((R_b : ℝ) + 1) ^ 4 * ε_p :=
  boxAxialGauge4D_smallField_frob_ball_of_plaq_bound hRM_bad su2FundRep U z₀ hε hplaq x μ hx

end

end UVNonAbelianCumulantSeparationAndLogWeld4DForged3
