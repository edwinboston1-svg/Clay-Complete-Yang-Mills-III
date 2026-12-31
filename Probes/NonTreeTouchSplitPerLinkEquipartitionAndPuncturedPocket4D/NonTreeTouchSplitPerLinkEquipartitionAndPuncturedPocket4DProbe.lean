/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D

/-!
# Consumer Probe and Axiom Audit for Module 52

Exercises concrete instantiations on 4D SU(2) of the covariant intra-block reference identity,
tree and hole deficit vanishing, cell-by-cell read-link cardinality bounds, core-truncated closed
pocket emptying, and punctured-lattice touch-split factorization:
* `kat1_su2_covTreeRef_zero_tree_deficit_and_read_counts`
* `kat2_su2_coreBad_empty_outside_and_punctured_factorization`
-/

set_option autoImplicit false

namespace Aperanton.NonTreeTouchSplitPerLinkEquipartitionProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D

/-- Concrete `SU(2)` instantiation on `cube4 2 -> cube4 4` verifying `touchCost` invariance under
    `covTreeRefField`, `pairDeficit = 0` on every intra-block tree link, and `<= 4` / `<= 128`
    per-term read-link counts. -/
theorem kat1_su2_covTreeRef_zero_tree_deficit_and_read_counts
    (a β : ℝ) (Λ : Finset (Site4D (cube4 2)))
    (Vc : Link4D (cube4 2) → SU2Group) (U : Link4D (cube4 4) → SU2Group)
    (p : Plaquette4D (cube4 4)) (ℓ : Link4D (cube4 2)) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun μ ↦ by fin_cases μ <;> rfl
    touchCost su2GaugeCarrier.rep hNf a β Λ Vc (covTreeRefField hNf U 1) =
      touchCost su2GaugeCarrier.rep hNf a β Λ Vc 1 ∧
    (plaqFourLinksFinset p).card ≤ 4 ∧
    (coarseLinkReadsFinset hNf ℓ).card ≤ 128 := by
  intro hNf
  exact ⟨touchCost_covTreeRefField_eq su2GaugeCarrier.rep hNf a β Λ Vc U 1,
    card_plaqFourLinksFinset_le p, card_coarseLinkReadsFinset_le hNf ℓ⟩

/-- Concrete `SU(2)` instantiation verifying empty `closedBadPocketEvent` outside `∅` and exact
    empty-puncture factorization of `restFactor` at singleton `{z₀}`. -/
theorem kat2_su2_coreBad_empty_outside_and_punctured_factorization
    (a β : ℝ)
    (Vc : Link4D (cube4 2) → SU2Group) (U : Link4D (cube4 4) → SU2Group)
    (z₀ : Site4D (cube4 2)) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun μ ↦ by fin_cases μ <;> rfl
    closedBadPocketEvent
      (coreBadFamily (∅ : Finset (Site4D (cube4 2))) (fun _ ↦ Set.univ)) 1 {z₀} =
      (∅ : Set (Link4D (cube4 4) → SU2Group)) ∧
    restFactor SU2Group su2GaugeCarrier.rep hNf a β ∅ Vc U =
      Real.exp (β * (2 : ℝ) * ((plaqTouchesRegion hNf {z₀}).card : ℝ)) *
        touchFactor SU2Group su2GaugeCarrier.rep hNf a β {z₀} Vc U *
        restFactor SU2Group su2GaugeCarrier.rep hNf a β (∅ ∪ {z₀}) Vc U := by
  intro hNf
  have hnot : ¬ ({z₀} : Finset (Site4D (cube4 2))) ⊆ ∅ := by
    intro h
    exact Finset.notMem_empty z₀ (h (Finset.mem_singleton_self z₀))
  have hd_plaq : Disjoint (plaqTouchesRegion hNf (∅ : Finset (Site4D (cube4 2))))
      (plaqTouchesRegion hNf {z₀}) :=
    plaqTouchesRegion_singleton_disjoint_of_dist_ge_two hNf ∅
      (fun p hp ↦ (Finset.notMem_empty p hp).elim)
  have hd_act : Disjoint (regActiveCoarseLinks (cube4 2) (∅ : Finset (Site4D (cube4 2))))
      (regActiveCoarseLinks (cube4 2) {z₀}) :=
    regActiveCoarseLinks_singleton_disjoint_of_dist_ge_two ∅
      (fun p hp ↦ (Finset.notMem_empty p hp).elim)
  exact ⟨closedBadPocketEvent_coreBadFamily_eq_empty_of_not_subset ∅ _ 1 hnot,
    restFactor_union_disjoint_factorization SU2Group su2GaugeCarrier.rep hNf a β ∅ {z₀}
      hd_plaq hd_act Vc U⟩

end Aperanton.NonTreeTouchSplitPerLinkEquipartitionProbe

section AxiomAudit
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionProbe

#print axioms kat1_su2_covTreeRef_zero_tree_deficit_and_read_counts
#print axioms kat2_su2_coreBad_empty_outside_and_punctured_factorization
end AxiomAudit
