/-
Forged control 3 of the module StaticFarOutsideMixingAndPropBColdBox4D (the dressed-blocked
page, section 66). Written 2026-11-30.
It must be refused by one type mismatch at the bent hypothesis.
-/
import Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

/-!
# Forged probe 3 (`SFMB3`, the bar on the bad set doubled)

Weakens `p_bad ≤ 1 / (30720 * β * L ^ 3)` to `p_bad ≤ 1 / (15360 * β * L ^ 3)` in
`propBPrime_swapDefect4D_le_of_typicalOutside_osc` on `SU2Group`. Must fail (`LEAN_RC=1`) with a
type mismatch at `hp_bad_weak`.
-/

set_option autoImplicit false

namespace Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

theorem forged3_doubled_badSet_bar_rejected
    {L : ℕ} (hL : 2 ≤ L) {s : SU2Group → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β Ω_G p_bad : ℝ} (hβ : 0 < β) (hΩ_nn : 0 ≤ Ω_G) (hp_nn : 0 ≤ p_bad)
    (hΩ_bar : Ω_G ≤ 1 / (7680 * β * (L : ℝ) ^ 3))
    (hp_bad_weak : p_bad ≤ 1 / (15360 * β * (L : ℝ) ^ 3))
    (htyp : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (G_half : Set (Link4D (boxHalf4D L) → SU2Group))
          (G_full : Set (Link4D (boxFull4D L) → SU2Group))
          (a_lo a_hi : ℝ),
          MeasurableSet G_half ∧ MeasurableSet G_full ∧
          -1 ≤ a_lo ∧ a_hi ≤ 1 ∧ a_lo ≤ a_hi ∧ a_hi - a_lo ≤ Ω_G ∧
          (∀ U ∈ G_half,
            a_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ a_hi) ∧
          (∀ V ∈ G_full,
            a_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ a_hi) ∧
          Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (Set.indicator G_halfᶜ (fun _ ↦ (1 : ℝ))) ≤ p_bad ∧
          Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (Set.indicator G_fullᶜ (fun _ ↦ (1 : ℝ))) ≤ p_bad) :
    swapDefect4D SU2Group s β L ≤ 1 / 80 :=
  (propBPrime_swapDefect4D_le_of_typicalOutside_osc hL hs zero_le_one hb hβ hΩ_nn hp_nn
    htyp).2 rfl hΩ_bar hp_bad_weak

end Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged3
