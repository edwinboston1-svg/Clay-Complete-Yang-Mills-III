/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-!
# Forged Control 4 for `Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D`

Drops the `(R : ℝ) ^ 4` scaling factor in the coupling-radii threshold `48 * c_tilt * (R : ℝ) ^ 4
≤ β` of `sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail`, claiming `ymExpect4D ... ≤ exp 50`
on `eightFaceExtFlux4D` whenever `48 * c_tilt ≤ β` regardless of how large `R` is. Falsified at
fixed `β = 48`, `c_tilt = 1`, and large `R` (`m = 4 * R + 6`) where `E[eightFaceExtFlux4D]` scales
as `R ^ 4 / β → +∞` as `R → ∞`.
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

namespace Aperanton.Probes.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-- **Forged4:** claims `ymExpect4D ... ≤ Real.exp 50` on `eightFaceExtFlux4D` under `48 * c_tilt ≤
    β` without the `(R : ℝ) ^ 4` factor. Must be rejected by the kernel. -/
theorem forged4_missing_r4_in_coupling_radii_threshold
    {m R : ℕ} [NeZero (2 * m)] (hm2 : 2 ≤ m)
    {β c_tilt : ℝ} (hβ : 0 < β) (hc_nn : 0 ≤ c_tilt)
    (h_no_r4 : 48 * c_tilt ≤ β) :
    ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
        β (cube4 (2 * m))
        (fun W ↦ Real.exp (c_tilt *
          eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R W)) ≤ Real.exp 50 :=
  sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail.{0}.1
    (m := m) (R := R) (β := β) (c_tilt := c_tilt) hm2 hβ hc_nn h_no_r4

end Aperanton.Probes.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D
