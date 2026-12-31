/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutSlabHeatBathCrossover4D

/-! # Negative Control `Forged3` for `Aperanton.CutSlabHeatBathCrossover4D` -/

set_option autoImplicit false

namespace Aperanton.CutSlabHeatBathCrossover4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D

/-- `Forged3`: Passes `(hL_bad : 4 ≤ L)` where `(hL : 6 ≤ L)` is required in
    `swapDefect4D_le_of_cutMidSlab_cov`. -/
theorem forged_cutMidSlab_side_floor
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : T2Space G] [inst6 : SecondCountableTopology G]
    [inst7 : MeasurableSpace G] [inst8 : BorelSpace G]
    {L : ℕ} (hL_bad : 4 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β C_cov : ℝ} (hβ : 0 ≤ β) (hC_nn : 0 ≤ C_cov)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      ∀ q ∈ midSlabPlaquettes4D (boxHalf4D L) L,
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u)
          (fun U ↦ s (plaquetteHolonomy4D U p))
          (fun U ↦ s (plaquetteHolonomy4D U q))| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      ∀ q ∈ midSlabPlaquettes4D (boxFull4D L) L,
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))
          (fun V ↦ s (plaquetteHolonomy4D V q))| ≤ C_cov) :
    swapDefect4D G s β L ≤ 3456 * β ^ 2 * (L : ℝ) ^ 6 * C_cov :=
  @swapDefect4D_le_of_cutMidSlab_cov G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8
    L hL_bad s hs b hb β C_cov hβ hC_nn hcov_half hcov_full

end Aperanton.CutSlabHeatBathCrossover4DForged3
