/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

/-!
# Forged control 4: `PLHJ4b` with one plaquette ten times farther from the identity

`unitary_three_plaq_prod_frob_sq_le_36` asks `frobNorm (u_j - 1) ^ 2 ≤ 4 * ε_p` of each of the
three unitaries. Here the third satisfies only `≤ 40 * ε_p`.

(The control found beside the module asserted the cardinality `16` where the module proves `15`:
a numeral bent in a conclusion. It is kept as found under
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/s06/probes_asfound/`.)
-/

set_option autoImplicit false

namespace Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged4

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

theorem forged4_three_plaq_with_one_far_plaquette
    {d : ℕ} (u₁ u₂ u₃ : Matrix.unitaryGroup (Fin d) ℂ)
    {ε_p : ℝ} (hε : 0 ≤ ε_p)
    (hu₁ : Aperanton.SimpleLieMatrixReduction4D.frobNorm (u₁.1 - 1) ^ 2 ≤ 4 * ε_p)
    (hu₂ : Aperanton.SimpleLieMatrixReduction4D.frobNorm (u₂.1 - 1) ^ 2 ≤ 4 * ε_p)
    (hu₃_bad : Aperanton.SimpleLieMatrixReduction4D.frobNorm (u₃.1 - 1) ^ 2 ≤ 40 * ε_p) :
    Aperanton.SimpleLieMatrixReduction4D.frobNorm ((u₁ * u₂ * u₃).1 - 1) ^ 2 ≤ 36 * ε_p :=
  unitary_three_plaq_prod_frob_sq_le_36 u₁ u₂ u₃ (ε_p := ε_p) hε hu₁ hu₂ hu₃_bad

end Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged4
