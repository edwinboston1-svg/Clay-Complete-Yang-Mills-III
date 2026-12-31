/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

/-!
# Control `Forged4` (Gaussian `g_floor = 0` Allowed in `RAUR4a` `hUrsell4_lb`) for
# `Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D`

Weakens `0 < g_floor` to `0 ≤ g_floor` when building `FaithfulUVBoxCumulant4Hyp` for
`faithful_cover_hUrsell4_lb_of_uv_pointwise_box` on `SUNGroup 2` (falsified at `g_floor = 0,
g_eff = 0`, where a Wick/Gaussian measure has `connSiteCumulant4 = 0` and `ursellCumulant4 = 0`,
violating `0 < δ4 ≤ ‖ursellCumulant4 ... T₀‖`). Lean must refuse `hg_nonneg` with `LEAN_RC=1`
and `0 ?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged4

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

theorem forged4_zero_coupling_floor_in_faithful_cover_hUrsell4_lb
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (g_floor : ℝ) (hg_nonneg : 0 ≤ g_floor)
    (g_eff : ℕ → ℝ)
    (hev : ∀ᶠ m : ℕ in atTop,
      let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
      let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
      let N_m := twoLoopTorusSide 2 K m
      let a_m := twoLoopSpacing 1 2 m
      let Z_m := canonicalCubeScale F₂.c_R (twoLoopSpacing 1 2) m
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D 1 one_pos 0).f i (x i) ≠ 0) →
        |Z_m ^ 4 *
            connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq (β_sc m) (cube4 N_m)
              (plaqCubeCellField F₂.wilsonPlaq)
              (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) -
          ymFreeUrsell4 (simpleLieDim L₂) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L₂)
              (squareConfig4D (uvOctaveScale 1 0 / 20)) * (g_eff m) ^ 4)) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam (sunFaithfulGaugeCarrier 2 le_rfl)
            (twoLoopTorusSide 2 K) (twoLoopSpacing 1 2) β_sc
            (canonicalCubeScale (sunFaithfulGaugeCarrier 2 le_rfl).c_R
              (twoLoopSpacing 1 2)) m) T₀‖ :=
  faithful_cover_hUrsell4_lb_of_uv_pointwise_box
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
    (sunFaithfulGaugeCarrier 2 le_rfl) one_pos 2 K β_sc
    ⟨0, g_floor, g_eff, hg_nonneg, hev⟩

end Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged4
