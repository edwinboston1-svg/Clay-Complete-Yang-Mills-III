/-
  Aperanton.ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D
  The cold window of SU(2) up to the coupling `15/100`, with no hypothesis:
  `SU2ColdWindowUpTo (15 / 100)`, from the one-link Kantorovich statement
  `TiltKR (667 / 2500) (9 / 10)`, by the covariance bound in the frame with the arc excess bounded
  by exact Haar moments.
-/
import Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

set_option linter.style.header false

/-!
# The cold window of SU(2) up to 15/100, by exact moments of the arc excess

## What it binds
`frame_cov_le` of root 1529; `FrameCov`, `tiltKR_of_frameCov` of root 1539;
`su2ColdWindowUpTo_of_tiltKR` of root 1525; root 1305's `SU2ColdWindowUpTo`;
`frame_bound_exact` of
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D`;
`Tfun4`, `xpoly_nonneg` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D`;
`num_bound_exact` of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D`.

## The statement it supplies
`su2ColdWindowUpTo_fifteen_hundredths` is the hypothesis `h : SU2ColdWindowUpTo b` of root
1305's `exists_cold_box_of_window` and `anchor_of_window` at `b = 15/100`: a cold box at the
coupling `15/100`, and for every `β_uv ≤ 15/100` a side whose last cold coupling is at least
`β_uv`. Root 1542 holds the window up to `142/1000`, root 1534 up to `13/100`. It is a statement
at the couplings `0 ≤ β ≤ 15/100`.

## What it proves
* `frameCov_of_num4`: a bound `Tfun4 κ a b v ≤ K` on `κ ≤ κmax`, under the constraints of
  `frame_bound_exact`, gives `FrameCov K κmax`.
* `frameCov_holds_exact`: `FrameCov (667/2500) (2 · (9/10))`.
* `tiltKR_holds_exact`: `TiltKR (667/2500) (9/10)`.
* `su2ColdWindowUpTo_fifteen_hundredths`: `SU2ColdWindowUpTo (15/100)`, by
  `su2ColdWindowUpTo_of_tiltKR` at `β_max = 15/100`, `k = 667/2500`, where
  `156 (2 k β_max)² = 0.999399`.

## From which hypotheses
None.

## The domain of the theorems
SU(2) with its fundamental character; the window statement of root 1305 at `b = 15/100`.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (lamK_nonneg)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D (frame_bound_exact)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- **A numerical bound of `Tfun4` gives the covariance bound in the frame.** -/
theorem frameCov_of_num4 {K κmax : ℝ}
    (hnum : ∀ κ a b v : ℝ, 0 ≤ κ → κ ≤ κmax → 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 → 0 < v →
      v ≤ 1 / 4 → 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v →
      1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v → 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 →
      Tfun4 κ a b v ≤ K) :
    FrameCov K κmax := by
  intro B₀ hB hB1 kp hkp hsmall ψ hψm hlip
  have h1 := frame_cov_le hB hB1 hkp hψm hlip
  obtain ⟨κ, a, b, v, hκ0, ha0, hb0, hab, hkpκ, -, hκM, hv0, hv4, hvlo, hvnx, hvan, hN, hmain⟩ :=
    frame_bound_exact hB hB1 hkp
  have hκ : κ ≤ κmax := by
    rw [hκM]
    exact hsmall
  have hnum' := hnum κ a b v hκ0 hκ ha0 hb0 hab hv0 hv4 hvlo hvnx hvan
  unfold Tfun4 at hnum'
  rw [← hkpκ] at hnum'
  have hXb0 : 0 ≤ kp * xpoly (shc (κ * b) - 1) (lamK kp) / Real.pi := by
    have h2 : 0 ≤ shc (κ * b) - 1 := by linarith [one_le_shc (κ * b)]
    have h3 := xpoly_nonneg h2 (lamK_nonneg kp)
    have h4 := Real.pi_pos
    exact div_nonneg (mul_nonneg hkp h3) h4.le
  obtain ⟨Xb, hXb⟩ : ∃ Xb : ℝ, Xb = kp * xpoly (shc (κ * b) - 1) (lamK kp) / Real.pi :=
    ⟨_, rfl⟩
  rw [← hXb] at hmain hnum' hXb0
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ∫ g, dens B₀ kp g ∂μH := ⟨_, rfl⟩
  rw [← hNdef] at h1 hmain hN ⊢
  have hN1 : 0 < 1 + κ ^ 2 / 8 + κ ^ 4 / 192 := by positivity
  have hD : 0 < (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 := by positivity
  have hNsq : (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hN1.le hN 2
  have hq0 : 0 ≤ Xb / (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 := div_nonneg hXb0 hD.le
  have hXle : Xb ≤ N ^ 2 * (Xb / (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hNsq hq0
    have e : (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 * (Xb / (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2) = Xb := by
      field_simp
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hnum' (sq_nonneg N)
  linarith

/-- **The covariance bound in the frame at `667/2500`, for tilts of norm at most `9/10`.** -/
theorem frameCov_holds_exact : FrameCov (667 / 2500) (2 * (9 / 10)) :=
  frameCov_of_num4 fun κ a b v hκ0 hκ ha hb hab hv0 hv4 hvA hvN hvan ↦
    num_bound_exact hκ0 (le_trans hκ (by norm_num)) ha hb hab hv0 hv4 hvA hvN hvan

/-- **The one-link Kantorovich statement at `(667/2500, 9/10)`.** -/
theorem tiltKR_holds_exact : TiltKR (667 / 2500) (9 / 10) :=
  tiltKR_of_frameCov (by norm_num) frameCov_holds_exact

/-- **The cold window up to `15/100`.** -/
theorem su2ColdWindowUpTo_fifteen_hundredths : SU2ColdWindowUpTo (15 / 100) :=
  su2ColdWindowUpTo_of_tiltKR (β_max := 15 / 100) (k := 667 / 2500) (by norm_num)
    (by norm_num)
    (by
      rw [show (6 : ℝ) * (15 / 100) = 9 / 10 by norm_num]
      exact tiltKR_holds_exact)
    (by norm_num)

end Aperanton.ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D
