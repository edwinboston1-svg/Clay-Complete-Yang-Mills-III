/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

/-!
# Forged Control 2: Torus Fit `4 * r + 3 ≤ M` Dropped in `TCSE2a`

Countermodel: at `M = 4, r = 1` (`4 * r + 3 = 7 > 4`), `2 * r + 1 = 3` wraps around `ZMod 4` to
distance `1 ≤ 2 = 2 * r`, so `(x, 1)` lies INSIDE `ballLinkPred 4 2 0` rather than outside.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

theorem forged_wraparound_tangentialCollar
    {M r : ℕ} [NeZero M] (hfit_bent : r ≤ M) (u : Fin 3 → Fin (2 * r)) :
    (¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 1) ∧
      torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (tangentialCollarSite4D M r u) 1, 2) ∧
      torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 1) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (shiftSite4D (tangentialCollarSite4D M r u) 2, 1) ∧
      torusInfDist M 0 (shiftSite4D (tangentialCollarSite4D M r u) 2) = 2 * r + 1) ∧
    (¬ ballLinkPred M (2 * r) 0 (tangentialCollarSite4D M r u, 2) ∧
      torusInfDist M 0 (tangentialCollarSite4D M r u) = 2 * r + 1) :=
  @tangentialCollarPlaq_links_in_thinCollar M r inferInstance hfit_bent u

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged2
