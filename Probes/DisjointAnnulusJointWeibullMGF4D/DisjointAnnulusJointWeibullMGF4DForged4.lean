/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DisjointAnnulusJointWeibullMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged control 4: `DAJW2a` with an exterior factor that reads INSIDE the ball

`ymExpect4D_mul_ballCondExpect_le_measurable_bdd` asks the exterior factor `G_ext` to depend
only on the links OUTSIDE the ball. Here it is asked to depend only on the links inside it.

(The control found beside the module reversed the conclusion of `dajw_candor_fence_4D`; it is
kept as found under
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/s06/probes_asfound/`.)
-/

set_option autoImplicit false

namespace Aperanton.DisjointAnnulusJointWeibullMGF4DForged4

open Aperanton Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVCompositeOperatorLocalization4D

theorem forged4_exterior_factor_inside_the_ball (β : ℝ) (z : Site4D (cube4 8))
    (G_ext Φ : (Link4D (cube4 8) → SU2Group) → ℝ)
    (hG_meas : Measurable G_ext) (hΦ_meas : Measurable Φ)
    (hG_nn : ∀ U, 0 ≤ G_ext U) (hG_bdd : ∀ U, G_ext U ≤ 2)
    (hΦ_nn : ∀ U, 0 ≤ Φ U) (hΦ_bdd : ∀ U, Φ U ≤ 2)
    (hG_ext_bad : ∀ U₁ U₂ : Link4D (cube4 8) → SU2Group,
      (∀ e : Link4D (cube4 8), ballLinkPred 8 1 z e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂)
    (hcond : ∀ W : Link4D (cube4 8) → SU2Group, ballCondExpect SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 1 z Φ W ≤ 1) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ G_ext U * Φ U) ≤
      1 * ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        G_ext :=
  (ymExpect4D_mul_ballCondExpect_le_measurable_bdd SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (M := 8) (r := 1) z
    (G_ext := G_ext) (Φ := Φ) hG_meas hΦ_meas (B_ext := 2) (B_Φ := 2) (M_mgf := 1)
    hG_nn hG_bdd hΦ_nn hΦ_bdd zero_le_one hG_ext_bad hcond).2

end Aperanton.DisjointAnnulusJointWeibullMGF4DForged4
