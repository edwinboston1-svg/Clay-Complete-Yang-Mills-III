/-
  A forged claim against root 1569,
  ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that the covariance bound with the factor `t` holds as soon as `4 t²
  ≥ 1`. The module holds the hypothesis `3 t² ≥ 1`. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the argument `ht` (the inequality with `4 t²` where the one with `3
  t²` is asked).
-/
import Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D
open Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution (fold_cov_le)
open Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

theorem forged_frame_cov_le_var (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 1 ≤ 4 * t ^ 2) {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, ψ g * sc g * dens B₀ kp g ∂μH) -
        (∫ g, ψ g * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + excT t B₀ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, (sc g + excT t B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) :=
  frame_cov_le_var hB hB1 hkp ht0 ht hψm hlip
