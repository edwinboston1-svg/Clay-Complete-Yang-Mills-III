/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

/-!
# Forged Control 1 for `Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D`

Bends local site-dependent gauge invariance `∀ g : Site4D (cube4 4) → SUNGroup 2` to the
strictly weaker global constant-`g₀` conjugation invariance `∀ g₀ : SUNGroup 2` in
`ymExpect4D_and_smallField_axialGauge_ball_enclosure` (`LGAS2a`, unbent copy in `Probe 5.1`;
refuted by `LGAS4b.2.2.1`, where `Φ U := su2F.wilsonPlaq (U (0, 3))` satisfies global `g₀`
invariance yet `ymExpect4D ... Φ = 0 ≠ 2`).
Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

theorem forged1_relax_local_to_global_gauge_invariance_in_ymExpect4D
    (hglobal : ∀ (g₀ : SUNGroup 2) (U : Link4D (cube4 4) → SUNGroup 2),
      su2F.wilsonPlaq (gaugeTransform4D (fun _ ↦ g₀) U (0, 3)) =
        su2F.wilsonPlaq (U (0, 3))) :
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su2F.wilsonPlaq (boxAxialGauge4D U 0 (0, 3))) =
      ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su2F.wilsonPlaq (U (0, 3))) :=
  ((ymExpect4D_and_smallField_axialGauge_ball_enclosure su2F (M := 4) 0).1 1 2
    (Φ := fun U ↦ su2F.wilsonPlaq (U (0, 3))) hglobal).1

end

end Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DForged1
