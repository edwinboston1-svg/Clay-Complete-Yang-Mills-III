/-
Forged control 1 of the module StaticFarOutsideMixingAndPropBColdBox4D (the dressed-blocked
page, section 66). Written 2026-11-30.
It must be refused by one type mismatch at the bent hypothesis.
-/
import Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

/-!
# Forged probe 1 (`SFMB1`, the control on the lattice measure: the bar on the means doubled)

Weakens the hypothesis on the lattice measure of `swapDefect4D_le_48_beta_L3_of_cutDiff` on
`SU2Group`: the difference of the plaquette means under the opened cut measures is only bounded
by `2 * η` where the theorem asks `η`. Must fail (`LEAN_RC=1`) with a type mismatch at
`hdiff_bad`. (Changed 2026-11-30: as first written this control bent the side `2 ≤ L`, which is
not a statement about the measure.)
-/

set_option autoImplicit false

namespace Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged1

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

theorem forged1_cutDiff_bar_doubled
    {L : ℕ} (hL : 2 ≤ L) {s : SU2Group → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hdiff_bad : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        cutPlaqMeanDiff4D SU2Group L s β τ p ≤ 2 * η) :
    swapDefect4D SU2Group s β L ≤ 48 * β * (L : ℝ) ^ 3 * η :=
  swapDefect4D_le_48_beta_L3_of_cutDiff hL hs hb hβ hη hdiff_bad

end Aperanton.StaticFarOutsideMixingAndPropBColdBox4DForged1
