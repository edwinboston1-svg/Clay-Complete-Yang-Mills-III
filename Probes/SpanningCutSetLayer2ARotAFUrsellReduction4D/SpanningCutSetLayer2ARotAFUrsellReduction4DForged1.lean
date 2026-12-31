/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

/-!
# Control `Forged1` (Genuine `ymExpect4D` / `iterCoarseSiteCorr` Torus-Octave Control) for
# `Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D`

Reverses `s₁ ≤ m` to `m < s₁` in `iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves` on
`SUNGroup 2` (falsified at `s₁ = 2, m = 0, M₁ = 2, K = id`: `m - s₁ = 0`, so `scaleBox4D 0 Nc_m`
has side `16` whereas `cube4 (twoLoopTorusSide 2 id 0)` has side `4`, making the two `ymExpect4D`
correlators live on inequivalent finite 4-tori `16⁴` vs `4⁴`). Lean must refuse `hm_bad` with
`LEAN_RC=1` and zero metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

theorem forged1_reversed_octave_in_iterCoarseSiteCorr_eq_fine
    (β : ℝ) (K : ℕ → ℕ) (s₁ m : ℕ) (hm_bad : m < s₁)
    (aSeq : ℕ → ℝ) (x : SpacetimeN 2) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let Nc_m := cube4 (uvCoarseSide 2 K s₁ m)
    let a_m := twoLoopSpacing 1 2 m
    let Z_m := canonicalCubeScale F₂.c_R (twoLoopSpacing 1 2) m
    let φ_coarse := faithfulRescaledCubeField F₂ Z_m β (scaleBox4D (m - s₁) Nc_m)
    let φ_fine := faithfulRescaledCubeField F₂ Z_m β (cube4 (twoLoopTorusSide 2 K m))
    iterCoarseSiteCorr (SUNGroup 2) F₂.wilsonPlaq aSeq β Nc_m (m - s₁) a_m φ_coarse 2 x =
      siteCorr F₂.wilsonPlaq β (cube4 (twoLoopTorusSide 2 K m)) a_m φ_fine 2 x :=
  iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves (sunFaithfulGaugeCarrier 2 le_rfl)
    1 β 2 K (s₁ := s₁) (m := m) hm_bad aSeq 2 x

end Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged1
