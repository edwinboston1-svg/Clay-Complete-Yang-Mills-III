/-
  A forged claim against root 1574,
  TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the bound of the one-link response is at
  most `637/2500` on the first strip of the third part. The module holds the constant
  `2549/10000`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at the term
  of the claim.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D

theorem forged_strip_18 {κ a b v : ℝ} (hκ1 : (99 / 100 : ℝ) ≤ κ) (hκ2 : κ ≤ (26 / 25 : ℝ))
    (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 637 / 2500 :=
  strip_18 hκ1 hκ2 ha0 ha1 h
