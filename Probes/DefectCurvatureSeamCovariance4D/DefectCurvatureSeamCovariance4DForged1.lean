/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# Forged Control 1 of `DefectCurvatureSeamCovariance4D`

Drops the antipodal wrap-seam covariance sum `∑ z, siteActionCov ... (embedSite1 L z)` from the
identity `defectCurvature_eq_pairedBulk_sub_antipodal`.
Real countermodel: at `L = 1`, `β = 0` on `SU(2)` (or any correlation across temporal distance `L`
in `boxFull4D L`), the antipodal slab covariance sum is nonzero, so omitting it breaks equality.
Expected: `LEAN_RC=1`, single type mismatch on the RHS of
`defectCurvature_eq_pairedBulk_sub_antipodal`.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSeamCovariance4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.DressedDobrushinColdBase4D Aperanton.DefectCurvatureSeamCovariance4D

theorem forged1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] :
    defectCurvature (G := G) s β L =
      16 * (L : ℝ) ^ 4 *
        (∑ z : Site4D (boxHalf4D L),
          (siteActionCov G s β (boxHalf4D L) 0 z -
            siteActionCov G s β (boxFull4D L) 0 (embedSite0 L z))) :=
  defectCurvature_eq_pairedBulk_sub_antipodal hs β L

end Aperanton.DefectCurvatureSeamCovariance4DForged1
