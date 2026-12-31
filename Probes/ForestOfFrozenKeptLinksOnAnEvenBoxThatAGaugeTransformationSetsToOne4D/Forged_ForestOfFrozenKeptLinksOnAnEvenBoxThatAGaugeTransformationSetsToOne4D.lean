/-
  A forged claim against root 1580,
  ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D. STAKED 2026-12-19
  BEFORE THE RUN: the claim below says that the parent of a word lies two levels above it. The
  module holds that it lies one level above it. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
-/
import Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

theorem forged_depthW_parent : ∀ (s : Fin 16) (μ : Fin 4) (b : Bool), ptab s = some (μ, b) →
    depthW (flip s μ) + 2 = depthW s :=
  depthW_parent
