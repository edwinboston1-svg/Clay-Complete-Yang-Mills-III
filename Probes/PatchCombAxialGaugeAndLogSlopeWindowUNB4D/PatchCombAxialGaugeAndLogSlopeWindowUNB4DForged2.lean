/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

/-!
# Forged Control 2 (Relax `m < N ρ` to `m ≤ N ρ` Full-Torus Wrap) for
# `Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`

Countermodel: relaxes strict proper-patch containment `hm_lt : ∀ ρ : Fin 4, m < N ρ` to
`hm_forged : ∀ ρ : Fin 4, m ≤ N ρ` in `patchCombTree_card_and_interior_gauge_fixing` (refuted by
`torusPolyakovLoop_conj_and_flat_winding_obstruction`: at `m = c` on `N = fun _ ↦ c`, all `c ^ 4`
sites are interior rather than `(c - 1) ^ 4`). Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

theorem forged_relax_proper_patch_lt_to_le
    {N : Fin 4 → ℕ} [iN : ∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hm : 2 ≤ m) (hm_forged : ∀ ρ : Fin 4, m ≤ N ρ)
    (x₀ : Site4D N) :
    ((Finset.univ.filter fun z : Site4D N ↦ IsInteriorPatchSite4D m x₀ z).card = (m - 1) ^ 4) ∧
    (patchCombTree4D m x₀ ⊆ dressedCubePatch4D m x₀) ∧
    ((patchCombTree4D m x₀).card = (m - 1) ^ 4) ∧
    (Fintype.card (PatchNonTreeLinks m x₀) = 4 * m ^ 4 - (m - 1) ^ 4) ∧
    (∀ (τ : dressedCubePatch4D m x₀ → SU2Group) (z : Site4D N),
      ¬ IsInteriorPatchSite4D m x₀ z → patchCombGauge m x₀ τ z = 1) ∧
    (∀ (ω : Link4D N → SU2Group) (τ : dressedCubePatch4D m x₀ → SU2Group)
        (b : dressedCubePatch4D m x₀),
      b.1 ∈ patchCombTree4D m x₀ →
      (gaugeTransform4D (patchCombGauge m x₀ τ) (patchUpdate ω τ)) b.1 = 1 ∧
        patchCombGaugedCfg m x₀ τ b = 1) ∧
    (∀ (τ : dressedCubePatch4D m x₀ → SU2Group)
        {g : (dressedCubePatch4D m x₀ → SU2Group) → ℝ},
      IsInteriorPatchGaugeInvariant m x₀ g → g (patchCombGaugedCfg m x₀ τ) = g τ) ∧
    (∀ (γ : Site4D N → SU2Group),
      (∀ z : Site4D N, ¬ IsInteriorPatchSite4D m x₀ z → γ z = 1) →
      ∀ (ω : Link4D N → SU2Group) (τ : dressedCubePatch4D m x₀ → SU2Group),
        patchCombGaugedCfg m x₀
          (fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1) =
          patchCombGaugedCfg m x₀ τ) := by
  let i1 : Group SU2Group := inferInstance
  exact @patchCombTree_card_and_interior_gauge_fixing N iN SU2Group i1 m hm hm_forged x₀

end Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged2
