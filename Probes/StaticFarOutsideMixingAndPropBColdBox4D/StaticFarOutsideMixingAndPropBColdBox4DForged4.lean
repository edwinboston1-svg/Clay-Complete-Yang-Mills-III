/-
Forged control 4 of the module StaticFarOutsideMixingAndPropBColdBox4D (the dressed-blocked
page, section 66). Written 2026-11-30.
It must be refused by one type mismatch at the bent hypothesis.
-/
import Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

/-!
# Forged probe 4 (`SFMB4`, a zero rate of decay refused)

Weakens `(hm : 0 < m)` to `(hm_bad : 0 ≤ m)` in `propBPrime_peierls_badOutside_weld` on
`SU2Group`. Must fail (`LEAN_RC=1`) with a type mismatch at `hm_bad`.
-/

set_option autoImplicit false

namespace Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged4

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

theorem forged4_zero_rate_rejected
    {s : SU2Group → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β C_g C_p m κ : ℝ} (hβ : 0 < β) (hCg : 0 < C_g) (hCp : 0 < C_p) (hm_bad : 0 ≤ m)
    (hκ : 0 < κ)
    (htyp_L : ∀ (L : ℕ) (hL2 : 2 ≤ L), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (G_half : Set (Link4D (boxHalf4D L) → SU2Group))
          (G_full : Set (Link4D (boxFull4D L) → SU2Group))
          (a_lo a_hi : ℝ),
          MeasurableSet G_half ∧ MeasurableSet G_full ∧
          -1 ≤ a_lo ∧ a_hi ≤ 1 ∧ a_lo ≤ a_hi ∧ a_hi - a_lo ≤ C_g * Real.exp (-m * (L : ℝ)) ∧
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
            (Set.indicator G_halfᶜ (fun _ ↦ (1 : ℝ))) ≤ C_p * Real.exp (-κ * (L : ℝ)) ∧
          Measure.gibbs (probHaar SU2Group) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (Set.indicator G_fullᶜ (fun _ ↦ (1 : ℝ))) ≤ C_p * Real.exp (-κ * (L : ℝ))) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, swapDefect4D SU2Group s β L ≤ 1 / 80 :=
  propBPrime_peierls_badOutside_weld hs hb hβ hCg hCp hm_bad hκ htyp_L

end Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged4
