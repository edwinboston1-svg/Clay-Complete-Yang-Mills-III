/-
  A forged claim against root 1546, LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that `√(36 + κ²) J₆ ≤ 4 J₄` for `κ ≥
  0`. The module holds the bound with `5 J₄`, which is an equality at `κ = 0`. The compile is to
  end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D

set_option linter.style.header false

set_option autoImplicit false

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D

theorem forged_turan_lower_next {κ : ℝ} (hκ : 0 ≤ κ) :
    sqrt (36 + κ ^ 2) * hbJ 6 κ ≤ 4 * hbJ 4 κ :=
  turan_lower_next hκ
