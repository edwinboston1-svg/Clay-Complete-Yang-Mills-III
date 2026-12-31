/-
  A forged claim against root 1581,
  KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D. STAKED 2026-12-19
  BEFORE THE RUN: the claim below says that the forest takes at least `47` out of the row of
  every free kept class. The module holds the bound `46`, which three classes attain. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
open Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

theorem forged_lbW_ge : ∀ (s : Fin 16) (l : Fin 4), coverDir s ≠ l → frozenW s l = false →
    47 ≤ lbW s l :=
  lbW_ge
