/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

/-!
# Control `Forged2` (`SignedPerm4` Replaced for `O(4)` Invariance in `RAUR2b`) for
# `Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D`

Weakens `O(4)` invariance `∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) x, K (o4EquivN 2 Q x) = K x`
to `384`-element hyperoctahedral `SignedPerm4` invariance (falsified by `taxicabTwoPointKernel4D`
in `RAUR5`, which is invariant under all `384` elements of `SignedPerm4` yet breaks Pythagorean
`(3/5, 4/5)` `O(4)` rotation). Lean must refuse `hsp_only` with `LEAN_RC=1` and `0 ?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

theorem forged2_signedPerm4_substituted_for_o4_invariance
    (F_s : OffDiagSchwartzSubmodule 2) (hsep : IsOffDiagWithSep 2 1 2 F_s.1)
    (K : SpacetimeN 2 → ℝ)
    (hsp_only : ∀ (g : SignedPerm4) (x : SpacetimeN 2),
      K (o4EquivN 2 (SignedPerm4.toOrthogonal g) x) = K x)
    (hK_cd2 : ∀ y ∈ offDiagOpenShell4D 2 (1 / 2), ContDiffAt ℝ (2 : ℕ) K y)
    (hK_bd : ∀ y ∈ offDiagShell4D 2 1, (∀ i : Fin 2, euclidNormSq4 (y i) ≤ 2 ^ 2) →
      |K y| ≤ 1 ∧ ‖fderiv ℝ K y‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ K) y‖ ≤ 1)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ContDiff ℝ (2 : ℕ)
      (fun x : SpacetimeN 2 ↦ schwartzO4N 2 Q⁻¹ F_s.1 x * ((K x : ℝ) : ℂ)) :=
  ((Classical.choose_spec
      (schwartzO4N_mul_o4Kernel_contDiff2_and_fderiv2_le F_s hsep)).2
    K zero_le_one hsp_only hK_cd2 hK_bd Q).1

end Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged2
