/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D

/-!
# Control `Forged3` for `Aperanton.QuotientContinuumUniversality4D`

Bends the strict periodic-ball radius hypothesis `torusInfDist (2 * n) 0 p.1 < n` of
`antipodalTwistCochain_eq_one_of_torusInfDist_lt` to `hdist_bad : torusInfDist (2 * n) 0 p.1 ≤ n`
(mathematically false at `p.1 = antipodalSite4D n` where `torusInfDist = n` and the flux sheet
takes value `f p.2 ≠ 1`!). Lean must refuse `hdist_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientContinuumUniversality4DForged3

open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TorusH2ExactClassification4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D)
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D

theorem forged3_antipodalTwistCochain_one_at_radius_le_n
    {G_sc G : Type*} [iG1 : Group G_sc] [iG2 : Group G]
    (n : ℕ) [iN : NeZero n] (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc)
    (f : Plane4D → Additive π_G.ker)
    (p : Plaquette4D (cube4 (2 * n)))
    (hdist_bad : torusInfDist (2 * n) 0 p.1 ≤ n) :
    antipodalTwistCochain n π_G hcent f p = 1 :=
  @antipodalTwistCochain_eq_one_of_torusInfDist_lt G_sc G iG1 iG2
    n iN π_G hcent f p hdist_bad

end Aperanton.QuotientContinuumUniversality4DForged3
