/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DressedBlockedTheory4D

/-!
# Control `Forged6` for `Aperanton.DressedBlockedTheory4D`

The probe's `K8` with one bent piece: the factor `β_orth` is left out of the right side, so the
flat Hessian is claimed to be the cell Hessian itself where `nonTreeFlatHessian4D_eq_nonTreeHessMat`
gives `β_orth` times it. Lean must refuse the term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4DForged6

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D (NonTreeLink4D)
open Aperanton.DressedBlockedTheory4D

theorem forged6_flat_hessian_without_the_coupling
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ) (β_orth a_blk : ℝ)
    (w₁ w₂ : NonTreeLink4D Nc Nf) (α α' : Fin d_lie) :
    nonTreeFlatHessian4D d_lie β_orth a_blk (w₁, α) (w₂, α') =
      if α = α' then
        nonTreeHessMat Nc a_blk ((nonTreeCellEquiv hNf).symm w₁)
          ((nonTreeCellEquiv hNf).symm w₂)
      else 0 :=
  nonTreeFlatHessian4D_eq_nonTreeHessMat hNf d_lie β_orth a_blk w₁ w₂ α α'

end Aperanton.DressedBlockedTheory4DForged6
