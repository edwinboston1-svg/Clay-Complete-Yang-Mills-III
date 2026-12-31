/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# Forged Control 2 of `DefectCurvatureSeamCovariance4D`

Drops the factor `2` on the half-box cut-opened action variance in
`cutOpened_defectCurvature_eq_zero`, claiming
`cutOpenedActionVariance ... (boxHalf4D L) - cutOpenedActionVariance ... (boxFull4D L) = 0`.
Real countermodel: at `τ = 0`, `boxFull4D L` factors into TWO independent copies of `boxHalf4D L`,
so `Var_full(S_open) = 2 * Var_half(S_open)`, and `Var_half - Var_full = -Var_half < 0` for every
non-constant plaquette weight `s`.
Expected: `LEAN_RC=1`, single type mismatch against `cutOpened_defectCurvature_eq_zero`.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSeamCovariance4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.DefectCurvatureSeamCovariance4D

theorem forged2
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) [NeZero L] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g : G, |s g| ≤ b)
    (β : ℝ) :
    cutOpenedActionVariance G L s β (boxHalf4D L) -
      cutOpenedActionVariance G L s β (boxFull4D L) = 0 :=
  cutOpened_defectCurvature_eq_zero G L hs hb β

end Aperanton.DefectCurvatureSeamCovariance4DForged2
