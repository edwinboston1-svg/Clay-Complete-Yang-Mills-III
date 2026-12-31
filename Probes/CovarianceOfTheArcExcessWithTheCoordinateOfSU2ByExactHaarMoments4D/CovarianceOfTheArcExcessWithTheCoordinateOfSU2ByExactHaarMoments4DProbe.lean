/-
  Known answers of root 1548,
  CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D.
  KA1: the chord slope at `κ = 0`.
  KA2: the polynomial of the bound at `ω = 0`, `l = 0`: the Haar moment `1/20`.
  KA3: the chord bound of `shc` at `p = 2`: an equality.
  KA4: `X_le_exact` at `kp = 0`: the covariance of the arc excess with the coordinate is at most
       zero under a tilt with no part along the test direction.
-/
import Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe33

/-- KA1. -/
theorem ka1 : lamK 0 = 0 := by
  unfold lamK
  rw [mul_zero, shc_zero]
  norm_num

/-- KA2. -/
theorem ka2 : xpoly 0 0 = 1 / 20 := by
  unfold xpoly
  norm_num

/-- KA3. -/
theorem ka3 {κ : ℝ} (hκ : 0 ≤ κ) : shc (κ * 2) ≤ 1 + lamK κ * 2 ^ 2 :=
  shc_le_chord hκ (by norm_num) le_rfl

/-- KA4. -/
theorem ka4 {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) :
    (∫ g, dens B₀ 0 g ∂μH) * (∫ g, fhat (χ g) * sc g * dens B₀ 0 g ∂μH) -
        (∫ g, fhat (χ g) * dens B₀ 0 g ∂μH) * (∫ g, sc g * dens B₀ 0 g ∂μH) ≤ 0 := by
  have h := X_le_exact hB hB1 (le_refl (0 : ℝ))
  rw [zero_mul, zero_div] at h
  exact h

end Aperanton.KantorovichRowProbe33

#print axioms Aperanton.KantorovichRowProbe33.ka1
#print axioms Aperanton.KantorovichRowProbe33.ka2
#print axioms Aperanton.KantorovichRowProbe33.ka3
#print axioms Aperanton.KantorovichRowProbe33.ka4
