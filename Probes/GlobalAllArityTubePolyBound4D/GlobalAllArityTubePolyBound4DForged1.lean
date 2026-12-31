/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalAllArityTubePolyBound4D

set_option autoImplicit false

namespace Aperanton.GlobalAllArityTubePolyBound4DForged1

open Aperanton.GlobalAllArityTubePolyBound4D
open Aperanton.MellinGap (WordSystem ConeDecay)

/-- Forged1: bends `0 < lam` to `0 ≤ lam` in `dilateWordSystem_coneDecay` (fails at `lam = 0`). -/
theorem forged1_dilateWordSystem_coneDecay_nonneg
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Gen ι : Type*} {d : ℕ}
    (S : WordSystem K Gen ι) (V : (Fin d → ℝ) → K →L[ℂ] K)
    (hcone : ConeDecay S.T V) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConeDecay (dilateWordSystem S lam).T (dilateV V lam) :=
  dilateWordSystem_coneDecay S V hcone hlam

end Aperanton.GlobalAllArityTubePolyBound4DForged1
