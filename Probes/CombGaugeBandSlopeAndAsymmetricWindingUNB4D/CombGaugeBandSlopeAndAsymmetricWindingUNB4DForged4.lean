/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

/-!
# Forged Control 4 (Weaken `L / 2 + m ≤ L` to `L / 2 ≤ L` in `CGBA1b`) for
# `Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D`

Countermodel (paired with unbent copy & compiled `L = 4, m = 3` cut-collision countermodel in
`probe_unbent_forged4_and_cut_collision`): weakens `hm_sub : L / 2 + m ≤ L` to
`hm_forged : L / 2 ≤ L` in `cutOpened_midPatch_and_combNonTree_expect_eq` on `SU2Group`.
Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D
open Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

theorem forged_weaken_midPatch_cutAvoidance_bound
    {L m : ℕ} [NeZero L] (hm : 2 ≤ m) (hm_forged : L / 2 ≤ L)
    (β : ℝ) {g_h : (dressedCubePatch4D m (midSiteHalf L) → SU2Group) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g_h Kg) :
    (∀ ρ : Fin 4, m < boxHalf4D L ρ ∧ m < boxFull4D L ρ) ∧
    (IsInteriorPatchGaugeInvariant m (midSiteHalf L) g_h →
      ∀ ω : Link4D (boxHalf4D L) → SU2Group,
        Measure.gibbs (probHaar SU2Group)
            (fun τ : dressedCubePatch4D m (midSiteHalf L) → SU2Group ↦
              cutOpenedBoltzmann4D (N := boxHalf4D L) L
                (charPlaq SU2Group su2FundRep) β 0 (patchUpdate ω τ)) g_h =
          Measure.gibbs (probHaar SU2Group)
            (fun σ : PatchNonTreeLinks m (midSiteHalf L) → SU2Group ↦
              cutOpenedBoltzmann4D (N := boxHalf4D L) L
                (charPlaq SU2Group su2FundRep) β 0
                (patchUpdate ω (extendPatchNonTree m (midSiteHalf L) σ)))
            (fun σ ↦ g_h (extendPatchNonTree m (midSiteHalf L) σ))) := by
  have hs2 := continuous_charPlaq SU2Group su2FundRep
  have hs2_conj := charPlaq_conj SU2Group su2FundRep
  have hb2 : ∀ u : SU2Group, |charPlaq SU2Group su2FundRep u| ≤ ((2 : ℕ) : ℝ) :=
    fun u ↦ abs_charPlaq_le_dim SU2Group su2FundRep u
  have h := cutOpened_midPatch_and_combNonTree_expect_eq hm hm_forged hs2 hs2_conj hb2 β hg
  exact ⟨h.1, h.2.2⟩

end Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged4
