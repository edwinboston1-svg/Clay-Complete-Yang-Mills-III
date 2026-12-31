/-
  Known answers of root 1569,
  ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D.
  KA1: at `t = 1` the excess is that of root 1529.
  KA2: the excess is even under the reflection.
  KA3: the covariance bound at `t = 3/5`.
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

namespace Aperanton.KantorovichRowProbe44

/-- KA1. -/
theorem ka1 (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : excT 1 B₀ g = exc B₀ g := by
  rw [excT_eq]
  ring

/-- KA2. -/
theorem ka2 (t : ℝ) (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    excT t B₀ (reflNeg g) = excT t B₀ g :=
  excT_refl t B₀ g

/-- KA3. -/
theorem ka3 {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ}
    (hkp : 0 ≤ kp) {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, ψ g * sc g * dens B₀ kp g ∂μH) -
        (∫ g, ψ g * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + excT (3 / 5) B₀ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, (sc g + excT (3 / 5) B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) :=
  frame_cov_le_var hB hB1 hkp (by norm_num) (by norm_num) hψm hlip

end Aperanton.KantorovichRowProbe44

#print axioms Aperanton.KantorovichRowProbe44.ka1
#print axioms Aperanton.KantorovichRowProbe44.ka2
#print axioms Aperanton.KantorovichRowProbe44.ka3
