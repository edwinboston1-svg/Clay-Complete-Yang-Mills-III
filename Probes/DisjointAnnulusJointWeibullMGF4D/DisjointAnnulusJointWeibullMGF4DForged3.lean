/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DisjointAnnulusJointWeibullMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

open Aperanton Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVCompositeOperatorLocalization4D

-- Forged3: Shrinks collar radius `2 * R + 1` to `R` in `annulusCondCentred_congr...` (must fail).
theorem forged3_insufficient_collar_radius
    (β : ℝ) (ψ : Site4D (cube4 8) → (Link4D (cube4 8) → SU2Group) → ℝ)
    (hψ_loc : ∀ U₁ U₂,
      (∀ e, SiteNear4D (cube4 8) 1 0 e.1 → U₁ e = U₂ e) → ψ 0 U₁ = ψ 0 U₂)
    (W₁ W₂ : Link4D (cube4 8) → SU2Group)
    (hW : ∀ e, ballLinkPred 8 1 0 e → W₁ e = W₂ e) :
    annulusCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β 8 1 ψ 0 W₁ =
    annulusCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β 8 1 ψ 0 W₂ :=
  annulusCondCentred_congr_ball_two_mul_add_one SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β le_rfl le_rfl ψ 0 hψ_loc hW
