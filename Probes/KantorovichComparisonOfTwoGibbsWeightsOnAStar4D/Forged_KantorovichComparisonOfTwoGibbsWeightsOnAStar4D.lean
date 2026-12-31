/-
  A forged claim against root 1521, KantorovichComparisonOfTwoGibbsWeightsOnAStar4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the removed mass of the vector of the
  centre is at most `1 / (1 - ∑ a, γ a ^ 3)` at the centre. The module holds the bound `1 / (1 -
  ∑ a, γ a ^ 2)`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at the
  term of the claim.
-/
import Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

theorem forged_star_removed_le {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → ℝ}
    (hγ : ∀ a, 0 ≤ γ a) (hΛ : ∑ a, γ a ^ 2 < 1) (L : List (Option ι)) :
    removed (starC γ) L centreVec none ≤ 1 / (1 - ∑ a, γ a ^ 3) ∧
      ∀ a, removed (starC γ) L centreVec (some a) ≤ γ a / (1 - ∑ a, γ a ^ 2) :=
  star_removed_le hγ hΛ L
