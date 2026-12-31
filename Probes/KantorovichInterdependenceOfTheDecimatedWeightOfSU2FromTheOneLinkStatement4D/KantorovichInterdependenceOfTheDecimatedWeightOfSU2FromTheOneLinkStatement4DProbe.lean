/-
  Known answers of root 1524,
  KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D.
  KA1: the matrix `rowC` is `0` on the diagonal.
  KA2: at `k = 307/1000`, `t = 13/100` the matrix `rowC` is nonnegative.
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

namespace Aperanton.KantorovichRowProbe04

/-- KA1. -/
theorem ka1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k t : ℝ) (x : KeptLink N) :
    rowC k t x x = 0 := by
  simp [rowC]

/-- KA2. -/
theorem ka2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x y : KeptLink N) :
    0 ≤ rowC (307 / 1000) (13 / 100) x y :=
  rowC_nonneg (by norm_num) x y

end Aperanton.KantorovichRowProbe04

#print axioms Aperanton.KantorovichRowProbe04.ka1
#print axioms Aperanton.KantorovichRowProbe04.ka2
