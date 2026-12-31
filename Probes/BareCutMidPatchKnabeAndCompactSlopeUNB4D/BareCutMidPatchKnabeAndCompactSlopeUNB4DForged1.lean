/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

/-!
# Forged Control 1 for `Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`

Bends the patch Poincaré threshold `36 / (m : ℝ) < Γ_m` to `18 / (m : ℝ) < Γ_m` inside `hpatch` of
`unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m` (`BCKP3b`; unbent copy in `Probe.lean`).
Must fail with `errors=1, warnings=0, mvars=0` at `hpatch_bent`.
-/

set_option autoImplicit false

namespace Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

theorem forged_bend_patch_threshold_eighteen_div_m
    (hpatch_bent : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ (m : ℕ), 2 ≤ m ∧ ∃ Γ_m : ℝ, 18 / (m : ℝ) < Γ_m ∧
        ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), m ≤ L ∧ L_min ≤ L ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                      (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L) L
                      (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L) L
                      (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L) L
                      (charPlaq SU3Group su3FundRep) β τ u (patchUpdate ω σ)) g)) :
    UnboundedCold (swapDefect4D SU3Group (charPlaq SU3Group su3FundRep)) :=
  unboundedCold_of_bareCutMidSlab_patch_thirtySix_div_m
    (continuous_charPlaq SU3Group su3FundRep)
    (charPlaq_conj SU3Group su3FundRep)
    (fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g)
    hpatch_bent

end Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4DForged1
