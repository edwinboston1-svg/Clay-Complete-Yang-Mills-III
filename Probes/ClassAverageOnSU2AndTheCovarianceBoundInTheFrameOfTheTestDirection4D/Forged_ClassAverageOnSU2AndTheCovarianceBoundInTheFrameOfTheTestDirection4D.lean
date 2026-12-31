/-
  A forged claim against root 1529,
  ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D. STAKED 2026-12-19 BEFORE
  THE RUN: the claim below says that the class average at the reflected member is at least the
  class average less `|sc g|`. The module holds the loss `2 |sc g|`. The compile is to end with
  LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution (fold_cov_le)
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

theorem forged_cavg_refl_ge (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ) (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) (g : SU2Group) :
    cavg B₀ ψ g - 1 * |sc g| ≤ cavg B₀ ψ (reflNeg g) :=
  cavg_refl_ge hB hB1 hψm hlip g
