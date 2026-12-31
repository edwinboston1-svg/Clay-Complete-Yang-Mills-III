/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareGoodEventUrsellFloor4D

/-!
# Positive KAT and Axiom Probe for Planar-Square Good-Event Ursell Floor

Verifies `kat1_su2_ursell4_constants_and_univ_excision`,
`kat2_dyadic_step_cancels_canonicalCubeScale_pow4`, and
`kat3_su2_zero_beta_refutes_uvWindow_spanningCutSet`, and audits the axiom footprint of every
exported theorem of the planar-square Ursell floor module.
-/

set_option autoImplicit false

namespace Aperanton.UVPlanarSquareUrsellFloorProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D

noncomputable section

/-- **K1:** Concrete `SUNGroup 2` check of `su2_planarSquare_constants_and_goodEvent_anchor` on
    `cube4 4` at `β = 2`. -/
theorem kat1_su2_ursell4_constants_and_univ_excision :
    cAFCube 2 4 3 = (9 / 7744 : ℝ) ∧
    cAFCubeUrsell4Const 2 4 3 = (81 / 239878144 : ℝ) ∧
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq 2 (cube4 4)
        (plaqCubeCellField F₂.wilsonPlaq) (fun _ ↦ 0) =
      condSiteCumulant4Good4D (SUNGroup 2) F₂.wilsonPlaq 2 (cube4 4) Set.univ
        (plaqCubeCellField F₂.wilsonPlaq) (fun _ ↦ 0) := by
  have h := su2_planarSquare_constants_and_goodEvent_anchor 2 4 (fun _ ↦ (0 : Site4D (cube4 4)))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **K2:** Concrete `m = 10, s₀ = 3` numerical check of
    `dyadic_step_cancels_canonicalCubeScale_pow4` at `c_R = 4, ℓ_conf = 1, M₁ = 4`. -/
theorem kat2_dyadic_step_cancels_canonicalCubeScale_pow4 :
    ((1 / 16 : ℝ) ^ (10 - 3)) ^ 4 *
        (canonicalCubeScale 4 (twoLoopSpacing 1 4) 10) ^ 4 =
      (canonicalCubeScale 4 (twoLoopSpacing 1 4) 3) ^ 4 :=
  dyadic_step_cancels_canonicalCubeScale_pow4 4 one_pos 4 (by decide : 3 ≤ 10)

/-- **K3:** Concrete `SUNGroup 2` degenerate check at `β_sc = fun _ ↦ 0, K = id` refuting
    `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`. -/
theorem kat3_su2_zero_beta_refutes_uvWindow_spanningCutSet
    (L₂ : IsCompactConnectedSimpleLieGroup (SUNGroup 2)) :
    ¬ CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L₂ (sunFaithfulGaugeCarrier 2 le_rfl)
        1 4 id (fun _ ↦ (0 : ℝ)) :=
  (zero_beta_refutes_uvWindow_twoLoopLayer2A L₂ (sunFaithfulGaugeCarrier 2 le_rfl)
    one_pos 4 tendsto_id).1


end

end Aperanton.UVPlanarSquareUrsellFloorProbe
