/-
  Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
  The cold window of SU(2) up to the coupling `157/1000`, with no hypothesis:
  `SU2ColdWindowUpTo (157 / 1000)`, from the one-link Kantorovich statement
  `TiltKR (2549 / 10000) (471 / 500)`, by the covariance bound in the frame with the class
  weights compared by their variance.
-/
import Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D

set_option linter.style.header false

/-!
# The cold window of SU(2) up to 157/1000, by the variance of the class weights

## What it binds
`FrameCov`, `tiltKR_of_frameCov` of root 1539; `su2ColdWindowUpTo_of_tiltKR` of root 1525; root
1305's `SU2ColdWindowUpTo`; `frame_cov_le_var` of
`Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D`;
`frame_bound_var` of
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D`;
`Tfun5` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D`;
`num_bound_var` of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D`;
`xpoly_nonneg` of root 1550.

## The statement it supplies
`su2ColdWindowUpTo_157_thousandths` is the hypothesis `h : SU2ColdWindowUpTo b` of root 1305's
`exists_cold_box_of_window` and `anchor_of_window` at `b = 157/1000`: a cold box at the coupling
`157/1000`, and for every `β_uv ≤ 157/1000` a side whose last cold coupling is at least `β_uv`.
Root 1553 holds the window up to `15/100`, root 1542 up to `142/1000`, root 1534 up to `13/100`.
It is a statement at the couplings `0 ≤ β ≤ 157/1000`.

## What it proves
* `frameCov_of_num5`: for `t ≥ 0` with `3 t² ≥ 1`, a bound `Tfun5 t κ a b v ≤ K` on `κ ≤ κmax`,
  under the constraints of `frame_bound_var`, gives `FrameCov K κmax`.
* `frameCov_holds_var`: `FrameCov (2549/10000) (2 · (471/500))`.
* `tiltKR_holds_var`: `TiltKR (2549/10000) (471/500)`.
* `su2ColdWindowUpTo_157_thousandths`: `SU2ColdWindowUpTo (157/1000)`, by
  `su2ColdWindowUpTo_of_tiltKR` at `β_max = 157/1000`, `k = 2549/10000`, where
  `156 (2 k β_max)² = 0.999364`.

## From which hypotheses
None.

## The domain of the theorems
SU(2) with its fundamental character; the window statement of root 1305 at `b = 157/1000`.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (lamK_nonneg)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D (frame_cov_le_var)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D (Tfun5)
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- **A numerical bound of `Tfun5 t` gives the covariance bound in the frame.** -/
theorem frameCov_of_num5 {t K κmax : ℝ} (ht0 : 0 ≤ t) (ht : 1 ≤ 3 * t ^ 2)
    (hnum : ∀ κ a b v : ℝ, 0 ≤ κ → κ ≤ κmax → 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 → 0 < v →
      v ≤ 1 / 4 → 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v →
      1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v → 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 →
      Tfun5 t κ a b v ≤ K) :
    FrameCov K κmax := by
  intro B₀ hB hB1 kp hkp hsmall ψ hψm hlip
  have h1 := frame_cov_le_var hB hB1 hkp ht0 ht hψm hlip
  obtain ⟨κ, a, b, v, hκ0, ha0, hb0, hab, hkpκ, -, hκM, hv0, hv4, hvlo, hvnx, hvan, hN, hmain⟩ :=
    frame_bound_var hB hB1 hkp t
  have hκ : κ ≤ κmax := by
    rw [hκM]
    exact hsmall
  have hnum' := hnum κ a b v hκ0 hκ ha0 hb0 hab hv0 hv4 hvlo hvnx hvan
  unfold Tfun5 at hnum'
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

/-- **The covariance bound in the frame at `2549/10000`, for tilts of norm at most `471/500`.** -/
theorem frameCov_holds_var : FrameCov (2549 / 10000) (2 * (471 / 500)) :=
  frameCov_of_num5 (t := 3 / 5) (by norm_num) (by norm_num)
    fun κ a b v hκ0 hκ ha hb hab hv0 hv4 hvA hvN hvan ↦
      num_bound_var hκ0 (le_trans hκ (by norm_num)) ha hb hab hv0 hv4 hvA hvN hvan

/-- **The one-link Kantorovich statement at `(2549/10000, 471/500)`.** -/
theorem tiltKR_holds_var : TiltKR (2549 / 10000) (471 / 500) :=
  tiltKR_of_frameCov (by norm_num) frameCov_holds_var

/-- **The cold window up to `157/1000`.** -/
theorem su2ColdWindowUpTo_157_thousandths : SU2ColdWindowUpTo (157 / 1000) :=
  su2ColdWindowUpTo_of_tiltKR (β_max := 157 / 1000) (k := 2549 / 10000) (by norm_num)
    (by norm_num)
    (by
      rw [show (6 : ℝ) * (157 / 1000) = 471 / 500 by norm_num]
      exact tiltKR_holds_var)
    (by norm_num)

end Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
