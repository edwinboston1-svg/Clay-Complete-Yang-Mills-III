/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

/-!
# Forged Control 2 for `Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D`

Bends the contractible sub-box condition `R_B + 1 < M` to the strictly weaker `R_B < M` in
`treeFixed_linPlaqCurl_coercive_and_zero_kernel` (`LGAS2b`, unbent copy in `Probe 5.2`; refuted at
`M = 2, R_B = 1` (`1 < 2`) by `lgasToronZeroMode` in `LGAS4b.2.2.2.1`, where `linPlaqCurl = 0` yet
`frobNorm^2 = 2 > 0`).
Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DForged2

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

noncomputable section

theorem forged2_relax_contractible_box_bound_to_lt
    (M R_B : ℕ) [NeZero M] (hRM_weak : R_B < M)
    (z₀ : Site4D (cube4 M)) (B : Link4D (cube4 M) → Matrix (Fin 2) (Fin 2) ℂ)
    (htree : IsBoxCombTreeZero z₀ R_B B)
    (x : Site4D (cube4 M)) (hx : ∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B)
    (μ : Fin 4) :
    frobNorm (B (x, μ)) ^ 2 ≤
      3 * (R_B : ℝ) * ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2 :=
  (treeFixed_linPlaqCurl_coercive_and_zero_kernel hRM_weak z₀ B htree).1 x hx μ

end

end Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DForged2
