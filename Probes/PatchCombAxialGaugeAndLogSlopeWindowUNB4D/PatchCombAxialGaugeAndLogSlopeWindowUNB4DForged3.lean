/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

/-!
# Forged Control 3 (Relax `1 ≤ m` to `0 ≤ m` Empty Patch) for
# `Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`

Countermodel: relaxes `hm1 : 1 ≤ m` to `hm_forged : 0 ≤ m` in
`cutMidSlab_patch_holleyStroock_gap_pos_unconditional` (at `m = 0`, `dressedCubePatch4D 0 x₀ = ∅`
has `heatBathDirichlet = 0` while `patchHolleyStroockGap > 0`). Must fail with 1 error, 0 warnings,
and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

theorem forged_relax_patch_side_ge_one_to_ge_zero
    {N : Fin 4 → ℕ} [iN : ∀ μ, NeZero (N μ)] (hN2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (L : ℕ) (β : ℝ) {τ u : ℝ} (hτ : |τ| ≤ 1) (hu : |u| ≤ 1)
    {m : ℕ} (hm_forged : 0 ≤ m) (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
    {g : (dressedCubePatch4D m x₀ → SUNGroup 3) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g Kg) :
    0 < patchHolleyStroockGap ((3 : ℕ) : ℝ) β m ∧
    patchHolleyStroockGap ((3 : ℕ) : ℝ) β m *
        gibbsVar (probHaar (SUNGroup 3))
          (fun σ : dressedCubePatch4D m x₀ → SUNGroup 3 ↦
            cutMidSlabBoltzmann4D (N := N) L
              (charPlaq (SUNGroup 3) su3FundRep) β τ u (patchUpdate ω σ)) g ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (fun σ : dressedCubePatch4D m x₀ → SUNGroup 3 ↦
          cutMidSlabBoltzmann4D (N := N) L
            (charPlaq (SUNGroup 3) su3FundRep) β τ u (patchUpdate ω σ)) g := by
  let i1 : Group (SUNGroup 3) := inferInstance
  let i2 : TopologicalSpace (SUNGroup 3) := inferInstance
  let i3 : IsTopologicalGroup (SUNGroup 3) := inferInstance
  let i4 : CompactSpace (SUNGroup 3) := inferInstance
  let i6 : SecondCountableTopology (SUNGroup 3) := inferInstance
  let i7 : MeasurableSpace (SUNGroup 3) := inferInstance
  let i8 : BorelSpace (SUNGroup 3) := inferInstance
  let s0 : SUNGroup 3 → ℝ := charPlaq (SUNGroup 3) su3FundRep
  have hs : Continuous s0 := continuous_charPlaq (SUNGroup 3) su3FundRep
  have hb : ∀ x : SUNGroup 3, |s0 x| ≤ ((3 : ℕ) : ℝ) :=
    fun x ↦ abs_charPlaq_le_dim (SUNGroup 3) su3FundRep x
  exact @cutMidSlab_patch_holleyStroock_gap_pos_unconditional
    N iN hN2 (SUNGroup 3) i1 i2 i3 i4 i6 i7 i8 L s0 hs ((3 : ℕ) : ℝ) hb
    β τ u hτ hu m hm_forged x₀ ω g Kg hg

end Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged3
