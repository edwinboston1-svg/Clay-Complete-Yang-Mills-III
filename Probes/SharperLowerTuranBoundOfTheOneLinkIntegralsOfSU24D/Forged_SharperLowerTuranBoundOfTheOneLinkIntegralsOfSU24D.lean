/-
  A forged claim against root 1537, SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that `3 J₂ ≤ (4/3 + √(25/4 + κ²)) J₄` for `κ ≥
  0`. The module holds the bound with `3/2 + √(25/4 + κ²)`, which is an equality at `κ = 0`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D

theorem forged_turan_lower_sharp {κ : ℝ} (hκ : 0 ≤ κ) :
    3 * hbJ 2 κ ≤ (4 / 3 + sqrt (25 / 4 + κ ^ 2)) * hbJ 4 κ :=
  turan_lower_sharp hκ
