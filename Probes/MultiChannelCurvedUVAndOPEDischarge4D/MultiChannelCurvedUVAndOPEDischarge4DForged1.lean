/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Control `Forged1` for `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`

Bends the collar margin `r_loc + 1 ≤ r` in `mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius`
to `hr_bad : r_loc ≤ r` (at `r = r_loc`, boundary plaquettes of `ballLinkPred` read links read by
`Φ`, invalidating interior bulk cancellation). Lean must refuse `hr_bad` with a single type
mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged1

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

theorem forged1_duhamel_collarCov_with_insufficient_radius
    (β : ℝ) (M r_loc r : ℕ) [NeZero M]
    (hr_bad : r_loc ≤ r) (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → SU2Group) → ℝ) (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U V : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U e = V e) → Φ U = Φ V)
    (W₀ W₁ : Link4D (cube4 M) → SU2Group) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    ballCondExpect SU2Group C2.wilsonPlaq β M r z Φ W₁ -
        ballCondExpect SU2Group C2.wilsonPlaq β M r z Φ W₀ =
      (∫ t in (0 : ℝ)..1, ∑ p ∈ mcCollarBoundaryPlaqs M r z,
        mcDuhamelSinglePlaqCollarCov SU2Group C2.wilsonPlaq β M r z Φ W₀ W₁ p t) := by
  intro C2
  have h := mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius SU2Group
    C2.continuous_wilsonPlaq β M r_loc r hr_bad z hΦ_cont hΦ_loc W₀ W₁
  exact h.2.2.2.1

end Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged1
