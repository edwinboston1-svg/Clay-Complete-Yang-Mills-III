/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadialTwoPointAndStressWard4D

/-!
# Negative Control G2 for `Aperanton.RadialTwoPointAndStressWard4D`

Weakens strict Euclidean positive time `0 < w 0` to `0 ≤ w 0` (permitting `w 0 = 0` outside the
forward tube) in `tubeKernel_wickVec_eq_twoPointRadial` (must be refused with one
`Application type mismatch`).
-/

set_option autoImplicit false

namespace Aperanton.RadialTwoPointAndStressWard4DForged2

open Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum Aperanton.OffDiagTimeGap
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RadialTwoPointAndStressWard4D

theorem forged_rw_g2
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {w : Spacetime4} (hw0_bad : 0 ≤ w 0) :
    tubeKernel hC₀ hlaws ho4 hreal 1
      (fun _ μ ↦ if μ = 0 then Complex.I * (w 0 : ℂ) else (w μ : ℂ)) =
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ) :=
  tubeKernel_wickVec_eq_twoPointRadial hC₀ hlaws ho4 hreal hw0_bad

end Aperanton.RadialTwoPointAndStressWard4DForged2
