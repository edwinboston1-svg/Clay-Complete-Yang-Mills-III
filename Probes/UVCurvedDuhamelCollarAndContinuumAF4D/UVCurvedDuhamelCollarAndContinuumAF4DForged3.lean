/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged3

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-- Forged3 (lattice-measure control): weakens `4 * δ ≤ r` to `8 * δ ≤ r` (`hcoarse_bad`) on
    `iterCoarseSiteCorr` of `SU2Group` in `iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2`.
    Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_iterCoarseSiteCorr_narrow_window
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hcoarse_bad : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 8 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : 0 ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide 1 id 0 m)
        let φ_coarse := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1 (scaleBox4D (m - 0) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr SU2Group F_sc.wilsonPlaq (fun _ ↦ 8) 1 Nc_m (m - 0)
              (twoLoopSpacing 1 1 m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube 2 F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    0 < cAFCube 2 F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup) := by
  have hf := iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2
    su2IsCompactConnectedSimpleLieGroup F_sc (ℓ_conf := 1) one_pos (M₀ := 1) id (fun _ ↦ 1)
    (fun _ _ ↦ 8) 0
  have hf1 := fun h ↦ (hf h).1
  exact hf1 hcoarse_bad

end Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged3
