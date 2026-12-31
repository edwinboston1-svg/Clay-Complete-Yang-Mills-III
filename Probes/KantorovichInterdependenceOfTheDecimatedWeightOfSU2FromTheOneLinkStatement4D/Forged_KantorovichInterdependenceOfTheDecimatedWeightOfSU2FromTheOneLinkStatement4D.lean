/-
  A forged claim against root 1524,
  KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the row sums of `rowC` are at most `149
  (2 k t)² / (1 - 6 (2 k t)²)`. The module holds the constant `150`. The compile is to end with
  LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem forged_rowC_row_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k t : ℝ}
    (h6 : 6 * (2 * k * t) ^ 2 < 1) (x : KeptLink N) :
    ∑ y : KeptLink N, rowC k t x y ≤ 149 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) :=
  rowC_row_le h2 hE h6 x
