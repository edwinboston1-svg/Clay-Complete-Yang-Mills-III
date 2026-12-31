/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedCollarAndLatticeAF4DForged1

open MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCurvedCollarAndLatticeAF4D

/-- Forged1 (lattice-measure control): weakens `1 ≤ β` to `0 ≤ β` (`hβ_bad`) on `ymExpect4D` of
    `SU2Group` in `twoLoopTorusSide_plaqSet_largeField_le`. Must fail with `LEAN_RC=1` and
    `0` `?m`. -/
theorem forged_su2_twoLoopTorusSide_plaqSet_beta_ge_zero
    {β : ℝ} (hβ_bad : 0 ≤ β)
    (P_ball : Finset (Plaquette4D (cube4 (twoLoopTorusSide 1 id 0))))
    (hcard : (P_ball.card : ℝ) ≤ 6 * (((0 : ℕ) : ℝ) + 1) ^ 4)
    (hwin : ((0 : ℕ) : ℝ) ≤ ((1 : ℝ) / (4 * kappaBanachUV)) * β) :
    ∃ B : ℝ,
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
        (cube4 (twoLoopTorusSide 1 id 0))
        ((plaqSetSmallField4D su2IsCompactConnectedSimpleLieGroup P_ball 1)ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤ B := by
  obtain ⟨C_lf, _, hbnd⟩ := twoLoopTorusSide_plaqSet_largeField_le
    su2IsCompactConnectedSimpleLieGroup (M₁ := 1) id (δ_p := 1) (C_card := 6)
    one_pos (by norm_num)
  exact ⟨C_lf * Real.exp (-(kappaBanachUV * ((0 : ℕ) : ℝ))),
    (hbnd 0 0 (β := β) hβ_bad P_ball hcard hwin).2⟩

end Aperanton.UVCurvedCollarAndLatticeAF4DForged1
