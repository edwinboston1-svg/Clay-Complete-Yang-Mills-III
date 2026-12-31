/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelLatticeUVAndCover4D`

Bends the positive lattice-spacing hypothesis `0 < a` of
`integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress` to `ha_bad : 0 ≤ a` (at `a = 0`,
`cellIdx 0` collapses all continuum points to lattice site `0` and `(2 * a)⁻¹ = 0`). Lean must
refuse `ha_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeUVAndCover4DForged2

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.MultiChannelLatticeUVAndCover4D

theorem forged2_symDiffSchwartz_stress_ibp_with_nonneg_spacing
    (P : CurvatureRenormTower4D) (a : ℝ) (ha_bad : 0 ≤ a)
    (β : ℝ) (ξ₀ : Fin 1 → FullChannelIdx4D) (ν : Fin 4)
    (G_fn : SchwartzMap (SpacetimeN 1) ℂ) :
    (∑ μ : Fin 4,
      latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
        (cube4 4) a 1
        (fun j ↦ latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
          su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (Function.update ξ₀ 0 (embedTag4D (.stress2pp μ ν)) j) 0)
        (symDiffSchwartz a 1 0 (basisVec4 μ) G_fn)) =
      -latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
        (cube4 4) a 1
        (Function.update
          (fun j ↦ latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
            su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4)
            (fun _ _ _ ↦ 0) P (ξ₀ j) 0) 0
          (latRenormSymDivStress su2IsCompactConnectedSimpleLieGroup.carrier
            su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4)
            (fun _ _ _ ↦ 0) P a 0 ν)) G_fn :=
  (@integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2 2
    su2IsCompactConnectedSimpleLieGroup.carrier
    su2IsCompactConnectedSimpleLieGroup.carrier.rep
    (fun _ ↦ 4) (fun _ ↦ inferInstance) (fun _ _ _ ↦ 0)
    (fun _ _ ↦ continuous_const) P a ha_bad).2.2.2 0 0 β ξ₀ 0 ν G_fn

end Aperanton.MultiChannelLatticeUVAndCover4DForged2
