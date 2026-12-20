/-
  Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D
  The cold window of SU(2) up to the coupling `142/1000`, and the one-link Kantorovich
  statement `TiltKR (2819/10000) (852/1000)` from which the Kantorovich row of the decimated
  weight gives it. Neither takes a hypothesis. The windows up to `14/100` and `137/1000` are
  stated beside it.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
import Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D

set_option linter.style.header false

/-!
# The cold window of SU(2) up to `142/1000`, by the anisotropy term of the one-link bound

## What it binds
Root 1305's `SU2ColdWindowUpTo`; `TiltKR` of
`Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D`;
`su2ColdWindowUpTo_of_tiltKR` of
`Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D`; `frame_cov_le` of
`Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D`;
`frame_bound_kept` of `Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D`;
`FrameCov`, `tiltKR_of_frameCov` of
`Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D`;
`Tfun3` of `Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D`;
`num_bound_kept` of `Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D`.

## The statement it supplies
`su2ColdWindowUpTo_142_thousandths : SU2ColdWindowUpTo (142 / 1000)`. Root 1305's
`exists_cold_box_of_window` and `anchor_of_window` take a window as their hypothesis: with this
one they give a cold box at the coupling `142/1000` and, for every `β_uv ≤ 142/1000`, a side
whose last cold coupling is at least `β_uv`.
`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D`
holds the window up to `13/100` from `TiltKR (307/1000) (78/100)`; its bound in the frame leaves
the anisotropy term of the exact class moments out and bounds the transverse variance from
below by root 482's `aniso_nonpos`. With the term kept and the sharper lower Turán bound the
bound in the frame is at most `2819/10000` for tilts of norm at most
`852/1000 = 6 · (142/1000)`, and `156 (2 · (2819/10000) · (142/1000))² < 1`.

## What it proves
* `frameCov_of_num`: if `Tfun3 κ a b v ≤ K` for all `0 ≤ κ ≤ κmax`, `a ≥ 0`, `b ≥ 0` with
  `a² + b² = 1` and `0 < v ≤ 1/4` with `1 ≤ (κ² + 4) v² + 3 v` and `(2/3) κ² v² + 4 v ≤ 1`, then
  `FrameCov K κmax`.
* `frameCov_holds`: `FrameCov (2819 / 10000) (2 * (852 / 1000))`.
* `tiltKR_holds_kept`: `TiltKR (2819 / 10000) (852 / 1000)`.
* `su2ColdWindowUpTo_142_thousandths`: `SU2ColdWindowUpTo (142 / 1000)`.
* `su2ColdWindowUpTo_fourteen_hundredths`: `SU2ColdWindowUpTo (14 / 100)`.
* `su2ColdWindowUpTo_137_thousandths`: `SU2ColdWindowUpTo (137 / 1000)`.

## From which hypotheses
`frameCov_of_num` takes the numerical bound it names. The other five are closed statements.

## The domain of the theorems
SU(2) with its fundamental character on the periodic four-dimensional lattice.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D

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
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

/-- **A numerical bound of `Tfun3` gives the covariance bound in the frame.** -/
theorem frameCov_of_num {K κmax : ℝ}
    (hnum : ∀ κ a b v : ℝ, 0 ≤ κ → κ ≤ κmax → 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 → 0 < v →
      v ≤ 1 / 4 → 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v → 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 →
      Tfun3 κ a b v ≤ K) :
    FrameCov K κmax := by
  intro B₀ hB hB1 kp hkp hsmall ψ hψm hlip
  have h1 := frame_cov_le hB hB1 hkp hψm hlip
  obtain ⟨κ, a, b, v, hκ0, ha0, hb0, hab, hkpκ, -, hκM, hv0, hv4, hvlo, hvan, hN, hmain⟩ :=
    frame_bound_kept hB hB1 hkp
  have hκ : κ ≤ κmax := by
    rw [hκM]
    exact hsmall
  have hnum' := hnum κ a b v hκ0 hκ ha0 hb0 hab hv0 hv4 hvlo hvan
  unfold Tfun3 at hnum'
  rw [← hkpκ] at hnum'
  have hXb0 : 0 ≤ kp * ((shc (2 * kp) + shc kp) / 2) * shc (κ * b) ^ 2 *
      (1 / (20 * Real.pi)) := by
    have h2 := shc_pos (2 * kp)
    have h3 := shc_pos kp
    have h4 := Real.pi_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg hkp (by linarith)) (sq_nonneg _)) (by positivity)
  obtain ⟨Xb, hXb⟩ : ∃ Xb : ℝ, Xb = kp * ((shc (2 * kp) + shc kp) / 2) * shc (κ * b) ^ 2 *
      (1 / (20 * Real.pi)) := ⟨_, rfl⟩
  rw [← hXb] at hmain hnum' hXb0
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ∫ g, dens B₀ kp g ∂μH := ⟨_, rfl⟩
  rw [← hNdef] at h1 hmain hN ⊢
  have hN1 : 0 < 1 + κ ^ 2 / 8 := by positivity
  have hD : 0 < (1 + κ ^ 2 / 8) ^ 2 := by positivity
  have hNsq : (1 + κ ^ 2 / 8) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hN1.le hN 2
  have hq0 : 0 ≤ Xb / (1 + κ ^ 2 / 8) ^ 2 := div_nonneg hXb0 hD.le
  have hXle : Xb ≤ N ^ 2 * (Xb / (1 + κ ^ 2 / 8) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hNsq hq0
    have e : (1 + κ ^ 2 / 8) ^ 2 * (Xb / (1 + κ ^ 2 / 8) ^ 2) = Xb := by
      field_simp
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hnum' (sq_nonneg N)
  linarith

/-- **The covariance bound in the frame at `2819/10000`, for tilts of norm at most `852/1000`.** -/
theorem frameCov_holds : FrameCov (2819 / 10000) (2 * (852 / 1000)) :=
  frameCov_of_num fun κ a b v hκ0 hκ ha hb hab hv0 hv4 hvA hvan ↦
    num_bound_kept hκ0 (le_trans hκ (by norm_num)) ha hb hab hv0 hv4 hvA hvan

/-- **The one-link Kantorovich statement at `(2819/10000, 852/1000)`.** -/
theorem tiltKR_holds_kept : TiltKR (2819 / 10000) (852 / 1000) :=
  tiltKR_of_frameCov (by norm_num) frameCov_holds

/-- **The cold window up to `142/1000`.** -/
theorem su2ColdWindowUpTo_142_thousandths : SU2ColdWindowUpTo (142 / 1000) :=
  su2ColdWindowUpTo_of_tiltKR (β_max := 142 / 1000) (k := 2819 / 10000) (by norm_num)
    (by norm_num)
    (by
      rw [show (6 : ℝ) * (142 / 1000) = 852 / 1000 by norm_num]
      exact tiltKR_holds_kept)
    (by norm_num)

/-- **The cold window up to `14/100`.** -/
theorem su2ColdWindowUpTo_fourteen_hundredths : SU2ColdWindowUpTo (14 / 100) :=
  su2ColdWindowUpTo_142_thousandths.anti (by norm_num)

/-- **The cold window up to `137/1000`.** -/
theorem su2ColdWindowUpTo_137_thousandths : SU2ColdWindowUpTo (137 / 1000) :=
  su2ColdWindowUpTo_142_thousandths.anti (by norm_num)

end Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D
