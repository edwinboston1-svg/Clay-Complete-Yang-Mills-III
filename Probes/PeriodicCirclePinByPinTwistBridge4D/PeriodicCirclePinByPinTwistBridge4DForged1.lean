/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicCirclePinByPinTwistBridge4D

/-!
# Forged Negative Control 1 (`PCPB3` on `linkHaar4D (SUNGroup 3)`):
Weakening `0 ≤ r ω` to `-1 ≤ r ω` in `periodic_torus_twistDefect_le_of_pinByPin_goodWall`
directly on `linkHaar4D (SUNGroup 3)` must be refused.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicCirclePinByPinTwistBridge4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D

theorem forged1_signed_ratio_on_su3_haar
    (G_wall : Set (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3)) (hG : MeasurableSet G_wall)
    (r : (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3) → ℝ)
    (hr_int : Integrable r (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)))
    (hr_bad : ∀ ω, -1 ≤ r ω)
    (hgood : ∀ ω ∈ G_wall, 1 - r ω ≤ (Real.pi ^ 2 / 2) * 0)
    (hbad : ((linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) G_wallᶜ).toReal ≤ 1) :
    1 - ∫ ω, r ω ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2) ≤
      (Real.pi ^ 2 / 2) * 0 + 1 :=
  periodic_torus_twistDefect_le_of_pinByPin_goodWall
    (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) G_wall hG r hr_int hr_bad
    (h := 0) (δ_bad := 1) le_rfl hgood hbad

end Aperanton.PeriodicCirclePinByPinTwistBridge4DForged1
