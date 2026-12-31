/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

/-!
# Control 3 of `KlineBlockStepToGradedKPDressedEntrance4D`

Weakens `128 * K_s ^ 2 ≤ L` to `6 * K_s ≤ L` in `gradedKP_dressedSwapDefect_cold_of_sq_margin`
(violating the quadratic moat decay margin needed for `≤ 1 / 160`).
-/

set_option autoImplicit false

namespace Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged3

open Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

theorem forged3 {K_s L : ℕ} [NeZero L] (hK2 : 2 ≤ K_s) (hL_bad : 6 * K_s ≤ L)
    (β_eff c_rect : ℝ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (halpha : gradedKPDobrushinAlpha (2 : ℝ) β_eff c_rect A ρ ≤ 1 / 2)
    (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) :
    |dressedSwapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β_eff c_rect L
      (localPatchAction4D (N := boxHalf4D L) (gradedKPPatchPotential K_s w))
      (localPatchAction4D (N := boxFull4D L) (gradedKPPatchPotential K_s w))| ≤ 1 / 160 :=
  gradedKP_dressedSwapDefect_cold_of_sq_margin hK2 hL_bad
    (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
    (fun g ↦ abs_charPlaq_le_dim (SUNGroup 2) (sunFundRep 2) g)
    β_eff c_rect hA hρ0 hρ1 halpha w hw_cont hw_bd

end Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged3
