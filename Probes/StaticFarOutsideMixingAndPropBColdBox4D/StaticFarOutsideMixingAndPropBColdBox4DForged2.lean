/-
Forged control 2 of the module StaticFarOutsideMixingAndPropBColdBox4D (the dressed-blocked
page, section 66). Written 2026-11-30.
It must be refused by one type mismatch at the bent hypothesis.
-/
import Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

/-!
# Forged probe 2 (`SFMB3`, the bar doubled)

Weakens `Ω ≤ 1 / (3840 * β * L ^ 3)` to `Ω ≤ 1 / (1920 * β * L ^ 3)` in
`propB_swapDefect4D_le_of_farOutside_osc` on `SU2Group`. Must fail (`LEAN_RC=1`) with a type
mismatch at `hΩ_bad`.
-/

set_option autoImplicit false

namespace Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged2

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

theorem forged2_doubled_bar_rejected
    {L : ℕ} (hL : 2 ≤ L) {s : SU2Group → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β Ω : ℝ} (hβ : 0 < β) (hΩ_nn : 0 ≤ Ω)
    (hΩ_bad : Ω ≤ 1 / (1920 * β * (L : ℝ) ^ 3))
    (hosc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (m_lo m_hi : ℝ), m_hi - m_lo ≤ Ω ∧
          (∀ U : Link4D (boxHalf4D L) → SU2Group,
            m_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ m_hi) ∧
          (∀ V : Link4D (boxFull4D L) → SU2Group,
            m_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ m_hi)) :
    swapDefect4D SU2Group s β L ≤ 1 / 80 :=
  (propB_swapDefect4D_le_of_farOutside_osc hL hs hb hβ hΩ_nn hosc).2 hΩ_bad

end Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged2
