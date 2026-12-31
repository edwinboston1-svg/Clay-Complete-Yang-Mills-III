/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

/-!
# Forged Control 3 (`m ≤ 2` Degenerate Patch Side) for
# `Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`

Countermodel: relaxes `2 < m` to `1 ≤ m` in `unboundedCold_of_bareDressedCutMid_patch_knabe_gap`
(at `r₀ = 2`, `m = 1` or `m = 2` fails `r₀ < m`, leaving `m - r₀ = 0` common patches along each
coordinate axis). Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D.Forged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D

theorem forged_relax_patch_side_gt_two_to_ge_one
    (hpatch_forged : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∃ (m : ℕ), 1 ≤ m ∧ ∃ Γ_m : ℝ,
        4 * (2 : ℝ) * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) < Γ_m ∧
        ∀ L_min : ℕ, ∃ (L : ℕ) (_ : NeZero L), m ≤ L ∧ L_min ≤ L ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L)) (ω : Link4D (boxHalf4D L) → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxHalf4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L)) (ω : Link4D (boxFull4D L) → SU3Group)
              {g : (dressedCubePatch4D m x₀ → SU3Group) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
              Γ_m * gibbsVar (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar SU3Group)
                  (fun σ : dressedCubePatch4D m x₀ → SU3Group ↦
                    dressedCutMidBoltzmann4D (N := boxFull4D L) (r₀ := 2) L
                      (charPlaq SU3Group su3FundRep) β 0 0 τ u (patchUpdate ω σ)) g)) :
    UnboundedCold (swapDefect4D SU3Group (charPlaq SU3Group su3FundRep)) := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  let s0 : SU3Group → ℝ := charPlaq SU3Group su3FundRep
  have hs : Continuous s0 := continuous_charPlaq SU3Group su3FundRep
  have hs_conj : ∀ h x : SU3Group, s0 (h * x * h⁻¹) = s0 x := charPlaq_conj SU3Group su3FundRep
  have hb : ∀ g : SU3Group, |s0 g| ≤ ((3 : ℕ) : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g
  exact @unboundedCold_of_bareDressedCutMid_patch_knabe_gap
    SU3Group i1 i2 i3 i4 i5 i6 i7 i8 s0 hs hs_conj ((3 : ℕ) : ℝ) hb hpatch_forged

end Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D.Forged3
