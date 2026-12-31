/-
  A forged claim against root 1538, OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the transverse variance of the
  bound in the frame satisfies `(κ² + 3) v² + 3 v ≥ 1`. The module holds the lower bound `(κ² +
  4) v² + 3 v ≥ 1`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at the
  term of the claim.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D (sqrt_qn_smul_rho)
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D (vq_lower_sharp)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

theorem forged_frame_bound_kept (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp) :
    ∃ κ a b v : ℝ, 0 ≤ κ ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ kp = κ * a ∧
      2 * Real.sqrt (qn B₀) = κ * b ∧
      κ = 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) ∧
      0 < v ∧ v ≤ 1 / 4 ∧
      1 ≤ (κ ^ 2 + 3) * v ^ 2 + 3 * v ∧
      2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 ∧
      1 + κ ^ 2 / 8 ≤ ∫ g, dens B₀ kp g ∂μH ∧
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + exc B₀ g) * sc g * dens B₀ kp g ∂μH) -
          (∫ g, (sc g + exc B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
        (∫ g, dens B₀ kp g ∂μH) ^ 2 * (v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
            (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)))) +
          kp * ((shc (2 * kp) + shc kp) / 2) * shc (κ * b) ^ 2 * (1 / (20 * Real.pi)) :=
  frame_bound_kept hB hB1 hkp
