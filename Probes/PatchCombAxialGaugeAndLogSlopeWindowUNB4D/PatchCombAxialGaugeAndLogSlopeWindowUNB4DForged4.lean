/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

/-!
# Forged Control 4 (Drop `IsInteriorPatchGaugeInvariant` in Comb Haar Jacobian `1`) for
# `Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`

Countermodel: drops `hg_gi : IsInteriorPatchGaugeInvariant m x₀ g` from
`patchCombGauge_haar_jacobian_one_gibbsVar` on `SU2Group` (refuted by evaluating `charPlaq` on a
comb-tree link, where `g ∘ extendPatchNonTree = 2` has `gibbsVar = 0` while `gibbsVar > 0` on
`dressedCubePatch4D m x₀` at `β = 0`). Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

theorem forged_drop_interior_gauge_invariance_in_comb_jacobian
    {N : Fin 4 → ℕ} [iN : ∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ)
    (L : ℕ) (β τ₀ u₀ : ℝ) (x₀ : Site4D N) (ω : Link4D N → SU2Group)
    {g : (dressedCubePatch4D m x₀ → SU2Group) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g Kg) :
    Measure.gibbs (probHaar SU2Group)
        (fun τ : dressedCubePatch4D m x₀ → SU2Group ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq SU2Group su2FundRep) β τ₀ u₀ (patchUpdate ω τ)) g =
      Measure.gibbs (probHaar SU2Group)
        (fun σ : PatchNonTreeLinks m x₀ → SU2Group ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq SU2Group su2FundRep) β τ₀ u₀
            (patchUpdate ω (extendPatchNonTree m x₀ σ)))
        (fun σ ↦ g (extendPatchNonTree m x₀ σ)) ∧
    gibbsVar (probHaar SU2Group)
        (fun τ : dressedCubePatch4D m x₀ → SU2Group ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq SU2Group su2FundRep) β τ₀ u₀ (patchUpdate ω τ)) g =
      gibbsVar (probHaar SU2Group)
        (fun σ : PatchNonTreeLinks m x₀ → SU2Group ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq SU2Group su2FundRep) β τ₀ u₀
            (patchUpdate ω (extendPatchNonTree m x₀ σ)))
        (fun σ ↦ g (extendPatchNonTree m x₀ σ)) := by
  let i1 : Group SU2Group := inferInstance
  let i2 : TopologicalSpace SU2Group := inferInstance
  let i3 : IsTopologicalGroup SU2Group := inferInstance
  let i4 : CompactSpace SU2Group := inferInstance
  let i6 : SecondCountableTopology SU2Group := inferInstance
  let i7 : MeasurableSpace SU2Group := inferInstance
  let i8 : BorelSpace SU2Group := inferInstance
  let s0 : SU2Group → ℝ := charPlaq SU2Group su2FundRep
  have hs : Continuous s0 := continuous_charPlaq SU2Group su2FundRep
  have hs_conj : ∀ h x : SU2Group, s0 (h * x * h⁻¹) = s0 x := charPlaq_conj SU2Group su2FundRep
  have hb : ∀ x : SU2Group, |s0 x| ≤ ((2 : ℕ) : ℝ) :=
    fun x ↦ abs_charPlaq_le_dim SU2Group su2FundRep x
  exact @patchCombGauge_haar_jacobian_one_gibbsVar
    N iN SU2Group i1 i2 i3 i4 i6 i7 i8 m hm hm_lt L s0 hs hs_conj ((2 : ℕ) : ℝ) hb
    β τ₀ u₀ x₀ ω g Kg hg

end Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged4
