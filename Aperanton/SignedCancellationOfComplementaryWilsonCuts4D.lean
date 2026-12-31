/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourCutTestsOfThePositivePartOfTheOpenWilsonSlab4D

/-!
# Signed curvature and complementary measurements on the periodic Wilson boxes

Project the four centered arc energies separately onto their endpoint slices.
The sum of the projections has mean zero. A four-cut mark and its complement
see opposite first moments of that sum. Their second moments recombine
without discarding either sign. The only term multiplied by the signed
likelihood change is the conditional variance within one arc.

Write F for the full-box mean of the mark, S = A' and Q = A''. For 0 < F < 1
the two fitted values give a deduction of t² F'² / (F (1-F)). Opposite fits
give the two squares 4 (S-F')²/9 and (S+8F')²/18 without a division by F.
A rise by 3/4 over at most 4η followed by a further 3η in the cold interval
forces the price from root 2797 and a deduction t²/(225η²) at one coupling.

For the signed sum use a primitive of a log² a. On a cold interval centered
at b, the integral of A log²(A) Q plus (log(A) S)²/4 against r - |t-b| is
at most 1/128. This is an integral bound. Its kernel has mass r².
-/

namespace Aperanton.WilsonComplementary

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.WilsonPinnedArcs Aperanton.WilsonOpenProbes
open Aperanton.WilsonCutVariance Aperanton.WilsonMixedCuts Aperanton.WilsonSlabLog
open Aperanton.WilsonArcBalance
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D (lay_shift0Conf)
open Aperanton.TraceRung (slice4)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative continuous_shift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.Klitys (plaqSum continuous_plaqSum)
open private read edge delta_cont project_right from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open private crossing from Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
open private contact_value mid_ct from
  Aperanton.TheLogarithmOfTheWilsonSlabAndTheJointSignedResponseAtTwoCuts4D
open private outer_slices mark_step mark_move sum_center atTime from
  Aperanton.FourCutTestsOfThePositivePartOfTheOpenWilsonSlab4D

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * H)
local notation "P" => cons4 H M
local notation "Q" => cons4 L M
local notation "Ω" => (Link4D P → G)
local notation "Λ" => (Link4D Q → G)
local notation "Ξ" => (Link3D M → G)
local notation "T" => ZMod L
local notation "𝓕" => C(Λ, ℝ)
local notation "𝓗" => C(Ξ, ℝ)

/-- The conditional score of the full action on the four cuts, in units of t. -/
def jointScore (t : ℝ) : 𝓕 :=
  let f := edge N t (centre N t) L
  f 0 + f 1 + f 2 + f 3

private theorem shifted (t : ℝ) (i : ℕ) (U : Λ) :
    proj N t (centre N t) L i U =
    proj N t (centre N t) L 0 (shift0Conf (↑(i * N) : ℤ) U) := by
  simp only [proj, sliceAt_shift0Conf, zero_mul, Nat.cast_zero, zero_add, one_mul,
    Int.cast_natCast, add_mul, Nat.cast_add, add_comm (N : T)]

private theorem energy_shift (t : ℝ) (i : ℕ) :
    read N t L (edge N t (centre N t) L i ^ 2) =
    read N t L (edge N t (centre N t) L 0 ^ 2) := by
  change E t Q (fun U ↦ proj N t (centre N t) L i U ^ 2) =
    E t Q (fun U ↦ proj N t (centre N t) L 0 U ^ 2)
  rw [← ymExpect4D_shift0Conf G χ t Q (↑(i * N) : ℤ)
    (fun U ↦ proj N t (centre N t) L 0 U ^ 2)]
  exact congrArg (E t Q) (funext fun U ↦ congrArg (· ^ 2) (shifted N t i U))

private theorem polarization {B : Type*} [CommRing B] [Algebra ℝ B]
    (m : B →ₗ[ℝ] ℝ) (x y z w : B)
    (hy : m (y ^ 2) = m (x ^ 2)) (hz : m (z ^ 2) = m (x ^ 2)) (hw : m (w ^ 2) = m (x ^ 2)) :
    m ((x+y+z+w) ^ 2) + m ((x-y+z-w) ^ 2) =
      8 * m (x ^ 2) + 4 * (m (x*z) + m (y*w)) := by
  let a := x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2
  let b := x*z + y*w
  have h : (x+y+z+w) ^ 2 + (x-y+z-w) ^ 2 = a + a + ((b+b)+(b+b)) := by
    unfold a b
    ring
  rw [← map_add, h]
  simp only [a, b, map_add, hy, hz, hw]
  ring

/-- Polarization trades the alternating square and opposite-arc products for
one negative square of the sum. This uses both orientations at every size. -/
theorem score_cycle (t : ℝ) :
    E t Q (fun U ↦ jointScore N t U ^ 2) + E t Q (fun U ↦ cycle N t U ^ 2) =
      8 * E t Q (fun U ↦ proj N t (centre N t) L 0 U ^ 2) +
        4 * (oppositePair N t 0 + oppositePair N t 1) := by
  unfold oppositePair
  rw [cross N t (centre N t) L (by omega) 0 (0+2) (by omega) (by omega) (by decide),
    cross N t (centre N t) L (by omega) 1 (1+2) (by omega) (by omega) (by decide)]
  exact polarization (read N t L) _ _ _ _ (energy_shift N t 1)
    (energy_shift N t 2) (energy_shift N t 3)

private theorem symmetrize (t : ℝ) :
    8 * E t P (fun U ↦ reading N t U ^ 2) - 2 * E t P (gap N t) =
      8 * E t P (fun U ↦ mid N t U ^ 2) := by
  let x : C(Ω, ℝ) := ⟨reading N t, reading_ct N t⟩
  let y : C(Ω, ℝ) := ⟨fun U ↦ reading N t (turn N U), (reading_ct N t).comp (turn_cont N)⟩
  let m : C(Ω, ℝ) := ⟨mid N t, mid_ct N t⟩
  have e : (x-y) ^ 2 + (4 : ℝ) • (m ^ 2) = (2 : ℝ) • (x ^ 2 + y ^ 2) := by
    ext U
    change (x U-y U) ^ 2 + 4 * ((x U+y U)/2) ^ 2 = 2 * (x U ^ 2 + y U ^ 2)
    ring
  have he := congrArg (read N t H) e
  have hy : read N t H (y ^ 2) = read N t H (x ^ 2) := by
    change E t P (fun U ↦ reading N t (turn N U) ^ 2) = E t P (fun U ↦ reading N t U ^ 2)
    exact turn_mean N t (fun U ↦ reading N t U ^ 2)
  simp only [map_add, map_smul, smul_eq_mul, hy] at he
  change 8 * read N t H (x ^ 2) - 2 * read N t H ((x-y) ^ 2) = 8 * read N t H (m ^ 2)
  linarith only [he]

private theorem signed_contact (t : ℝ) :
    seam N t = E t P (fun U ↦ delta N t U * fluctuation N t U) +
      2 * (E t Q (fun U ↦ proj N t (centre N t) L 0 U ^ 2) -
        E t P (fun U ↦ reading N t U ^ 2)) := by
  have h := crossing N t (h := fun _ ↦ 0) continuous_const
  rw [show energy N t (fun _ ↦ 0) = (fun U ↦ reading N t U ^ 2) from
    funext (energy_zero N t)] at h
  simp only [remainder, sub_zero] at h
  rw [← h]
  let d : C(Ω, ℝ) := ⟨delta N t, delta_cont N t⟩
  let v : C(Ω, ℝ) := ⟨fluctuation N t, fluctuation_cont N t⟩
  let x : C(Ω, ℝ) := ⟨reading N t, reading_ct N t⟩
  have e : (fun U ↦ delta N t U * response N t U) =
      ⇑(d*v + d*x ^ 2 + d*x ^ 2) := by
    funext U
    rw [contact_value]
    change d U * (v U + 2 * x U ^ 2) = d U * v U + d U * x U ^ 2 + d U * x U ^ 2
    ring
  rw [seam, e]
  change read N t H (d*v + d*x ^ 2 + d*x ^ 2) = read N t H (d*v) + 2 * read N t H (d*x ^ 2)
  rw [map_add, map_add]
  ring

/-- The common within-arc variance cancels exactly. The sole remaining variance
is paired with the mean-zero change of density, with its original sign. -/
theorem signed_score {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) +
      E t Q (fun U ↦ jointScore N t U ^ 2) =
    8 * E t P (fun U ↦ mid N t U ^ 2) -
      4 * E t P (fun U ↦ delta N t U * fluctuation N t U) := by
  have h := signed_identity N ht
  rw [WilsonMixedCuts.overlap_eq, signed_contact] at h
  linarith only [h, score_cycle N t, symmetrize N t]

private theorem marked_arc (t : ℝ) (g : 𝓗) (i : ℕ) :
    E t Q (fun U ↦ mark N g 0 U * arc N t (centre N t) L i U) =
    E t Q (fun U ↦ mark N g 0 U * proj N t (centre N t) L i U) := by
  have base := project_right N t (centre N t) L (by omega) 0 (mark N g 0).continuous
    (by
      intro U V hv
      simp only [zero_mul, Nat.cast_zero] at hv
      obtain ⟨h₀,h₁,h₂,h₃⟩ := outer_slices N U V hv
      simp only [mark, atTime, ContinuousMap.pow_apply, ContinuousMap.mul_apply,
        ContinuousMap.coe_mk, zero_add, h₀, h₁, h₂, h₃])
  have fix (j : ℕ) : mark N g (↑(j*N) : T) = mark N g 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul j N, Nat.cast_add, mark_step, ih]
  have a (U : Λ) : arc N t (centre N t) L 0 (shift0Conf (↑(i*N) : ℤ) U) =
      arc N t (centre N t) L i U := by
    simp only [arc, lay_shift0Conf, Int.cast_natCast, zero_mul, Nat.cast_zero, zero_add,
      add_comm (↑(i*N) : T)]
  rw [← ymExpect4D_shift0Conf G χ t Q (↑(i*N) : ℤ) (fun U ↦
       mark N g 0 U * arc N t (centre N t) L 0 U),
      ← ymExpect4D_shift0Conf G χ t Q (↑(i*N) : ℤ) (fun U ↦
       mark N g 0 U * proj N t (centre N t) L 0 U)] at base
  simp only [a, mark_move, Int.cast_natCast, fix, ← shifted N t i] at base
  exact base

open private raw from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

set_option maxHeartbeats 850000 in
-- Expand four projections and the centered score under the Wilson expectation.
/-- The measurement is held fixed in the derivative. No parity hypothesis. -/
theorem marked_score (t : ℝ) (g : 𝓗) :
    E t Q (fun U ↦ mark N g 0 U * jointScore N t U) = t * deriv (readingMean N g) t := by
  let f := edge N t (centre N t) L
  let x := raw N t (centre N t) L
  let m := read N t L
  let b := mark N g 0
  let y : 𝓕 := ⟨plaqSum χ, continuous_plaqSum (continuous_charPlaq G R)⟩
  have h (i : ℕ) : m (b * f i) = m (b * x i) := (marked_arc N t g i).symm
  have hx : b * (x 0 + x 1 + x 2 + x 3) = t • (b*y - m y • b) := by
    ext U
    change b U * (arc N t (centre N t) L 0 U + arc N t (centre N t) L 1 U +
      arc N t (centre N t) L 2 U + arc N t (centre N t) L 3 U) =
      t * (b U * y U - m y * b U)
    rw [sum_center]
    change b U * (t * (y U - m y)) = _
    ring
  have hd : deriv (readingMean N g) t = m (b*y) - m b * m y :=
    (hasDerivAt_ymExpect4D (continuous_charPlaq G R) t Q b.continuous).deriv
  rw [hd]
  change m (b * (f 0 + f 1 + f 2 + f 3)) = _
  have ht := congrArg m hx
  simp only [mul_add, map_add, map_smul, smul_eq_mul, map_sub, h] at ht ⊢
  linarith only [ht]

theorem score_zero (t : ℝ) : E t Q (jointScore N t) = 0 := by
  have h := marked_score N t 1
  have k : readingMean N 1 = fun _ ↦ (1:ℝ) := by
    funext b
    have e : (⇑(mark N 1 0) : Λ → ℝ) = fun _ ↦ 1 := by
      funext U
      simp [mark, atTime]
    rw [readingMean, e, ymExpect4D_one G (continuous_charPlaq G R)]
  rw [k] at h
  simpa [mark, atTime] using h

/-- The same projected score on the complementary outcome has exactly
the opposite first response, even where the two outcomes have very different mass. -/
theorem complementary_score (t : ℝ) (g : 𝓗) :
    E t Q (fun U ↦ (1 - mark N g 0 U) * jointScore N t U) =
      -(t * deriv (readingMean N g) t) := by
  simp_rw [sub_mul, one_mul]
  rw [ymExpect4D_sub G (continuous_charPlaq G R) t Q (jointScore N t).continuous
    (show Continuous (fun U ↦ mark N g 0 U * jointScore N t U) from
      (mark N g 0).continuous.mul (jointScore N t).continuous), score_zero, marked_score, zero_sub]

/-- Both residual squares, with a separate fitted score on each outcome. -/
def residual (t : ℝ) (g : 𝓗) (u v : ℝ) : 𝓕 :=
  let b := mark N g 0
  let y := jointScore N t
  b * (y - u • (1:𝓕)) ^ 2 + (1 - b) * (y - v • (1:𝓕)) ^ 2

theorem residual_nonneg (t : ℝ) {g : 𝓗} (hg : ∀ x, |g x| ≤ 1) (u v : ℝ) :
    0 ≤ E t Q (residual N t g u v) := by
  apply ymExpect4D_nonneg G (continuous_charPlaq G R)
  intro U
  have ha (s : T) : |atTime N g s U| ≤ 1 := hg _
  have hb : mark N g 0 U ≤ 1 := by
    simp only [mark, ContinuousMap.pow_apply, ContinuousMap.mul_apply]
    apply (sq_le_one_iff_abs_le_one _).mpr
    simp only [abs_mul]
    have h {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hz : y ≤ 1) : x * y ≤ 1 :=
      (mul_le_of_le_one_left hy hx).trans hz
    exact h (h (h (ha _) (abs_nonneg _) (ha _)) (abs_nonneg _) (ha _)) (abs_nonneg _) (ha _)
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))

theorem residual_eq (t : ℝ) (g : 𝓗) (u v : ℝ) :
    E t Q (residual N t g u v) =
      E t Q (fun U ↦ jointScore N t U ^ 2) -
        2 * (u-v) * (t * deriv (readingMean N g) t) +
        u ^ 2 * readingMean N g t + v ^ 2 * (1 - readingMean N g t) := by
  let b := mark N g 0
  let y := jointScore N t
  let m := read N t L
  have h : residual N t g u v = y ^ 2 - (2*u) • (b*y) - (2*v) • ((1-b)*y) +
      (u ^ 2) • b + (v ^ 2) • (1-b) := by
    ext U
    simp only [residual, y, b, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul]
    ring
  have hx : m (b*y) = t * deriv (readingMean N g) t := marked_score N t g
  have hz : m ((1-b)*y) = -(t * deriv (readingMean N g) t) := complementary_score N t g
  have ho : m 1 = 1 := ymExpect4D_one G (continuous_charPlaq G R) t Q
  change m (residual N t g u v) =
    m (y ^ 2) - 2 * (u-v) * (t * deriv (readingMean N g) t) + u ^ 2 * m b + v ^ 2 * (1 - m b)
  rw [h, map_add, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    hx, hz, map_sub, ho]
  simp only [smul_eq_mul]
  ring

/-- Optimal conditional means for the two outcomes. -/
theorem captured (t : ℝ) (g : 𝓗) (hp : 0 < readingMean N g t)
    (hq : readingMean N g t < 1) :
    let p := readingMean N g t
    let d := deriv (readingMean N g) t
    E t Q (fun U ↦ jointScore N t U ^ 2) =
      t ^ 2 * (d ^ 2 / (p*(1-p))) + E t Q (residual N t g (t*d/p) (-(t*d)/(1-p))) := by
  intro p d
  have hp' : 0 < p := hp
  have hq' : 0 < 1-p := sub_pos.mpr hq
  rw [residual_eq]
  change _ = t ^ 2 * (d ^ 2 / (p*(1-p))) + (_ - 2 * _ * (t*d) + _ * p + _ * (1-p))
  field_simp
  ring

/-- Pointwise signed upper estimate. The singular term at small measurement
probability is on the favorable side. The arc variance is paired with the
density shift before any estimate is made. -/
theorem signed_fisher {t : ℝ} (ht : 0 < t) {g : 𝓗} (hg : ∀ x, |g x| ≤ 1)
    (hp : 0 < readingMean N g t) (hq : readingMean N g t < 1) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2 +
        deriv (readingMean N g) t ^ 2 / (readingMean N g t * (1 - readingMean N g t))) ≤
      8 * E t P (fun U ↦ mid N t U ^ 2) -
        4 * E t P (fun U ↦ delta N t U * fluctuation N t U) := by
  have h := signed_score N ht
  rw [captured N t g hp hq] at h
  linarith only [h, residual_nonneg N t hg (t * deriv (readingMean N g) t / readingMean N g t)
    (-(t * deriv (readingMean N g) t) / (1 - readingMean N g t))]
open private observed_deriv mean_bounds from
  Aperanton.FourCutTestsOfThePositivePartOfTheOpenWilsonSlab4D
open Aperanton.WilsonOpenTest (depth)
local notation "A" => swapDefect4D G χ

/-- A division-free version, including probability zero and probability one.
The two fitted values are opposite. Completing the square in the two slopes
gives the coefficient 4/9, with the second square retained. -/
theorem signed_square {t : ℝ} (ht : 0 < t) (g : 𝓗) :
    let d := deriv (readingMean N g) t
    t ^ 2 * (weightedShift N t + 4/9 * (slope N t - d) ^ 2 + (slope N t + 8*d) ^ 2 / 18) +
      E t Q (residual N t g (2*t*d) (-(2*t*d))) =
      8 * E t P (fun U ↦ mid N t U ^ 2) -
        4 * E t P (fun U ↦ delta N t U * fluctuation N t U) := by
  intro d
  rw [residual_eq, ← signed_score N ht]
  unfold d
  ring

private theorem stop {f d j : ℝ → ℝ} {u v η : ℝ} (hv : u < v) (hη : 0 < η)
    (hl : v - u ≤ 4 * η)
    (h₁ : ∀ t ∈ Set.Icc u (v + 3 * η), HasDerivAt f (d t) t)
    (h₂ : ∀ t, HasDerivAt d (j t) t)
    (h₃ : f v - f u ≤ -(7 / 10)) (h₄ : -(3 / 10) ≤ f (v + 3 * η) - f v) :
    ∃ t ∈ Set.Ioo u (v + 3 * η), d t ≤ -(1/10)/η ∧ 1/(96*η ^ 2) ≤ j t := by
  let w := v + 3 * η
  have hw : v < w := by unfold w; linarith
  have hc : ContinuousOn f (Set.Icc u w) :=
    fun t ht ↦ (h₁ t ht).continuousAt.continuousWithinAt
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun t ↦ (h₂ t).continuousAt
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f d hv
    (hc.mono (Set.Icc_subset_Icc le_rfl hw.le)) (fun t ht ↦ h₁ t ⟨ht.1.le,(ht.2.trans hw).le⟩)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope f d hw
    (hc.mono (Set.Icc_subset_Icc hv.le le_rfl)) (fun t ht ↦ h₁ t ⟨(hv.trans ht.1).le,ht.2.le⟩)
  let a := -(1/10)/η
  have hdx : d x ≤ -(7/40)/η := by
    rw [hx', div_le_div_iff₀ (sub_pos.mpr hv) hη]
    linarith only [mul_le_mul_of_nonneg_right h₃ hη.le,hl]
  have hlx : d x < a :=
    hdx.trans_lt (div_lt_div_of_pos_right (by norm_num) hη)
  have hdy : a ≤ d y := by
    unfold a
    rw [hy', div_le_div_iff₀ hη (sub_pos.mpr hw)]
    unfold w
    linarith only [mul_le_mul_of_nonneg_right h₄ hη.le]
  have hxy := hx.2.trans hy.1
  obtain ⟨z,⟨hz,hz'⟩,hzmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_le (continuous_const (y := a)) hd)).exists_isLeast
      (show (Set.Icc x y ∩ {t | a ≤ d t}).Nonempty from ⟨y,⟨hxy.le,le_rfl⟩,hdy⟩)
  change a ≤ d z at hz'
  have hxz : x < z := hz.1.lt_of_ne (by rintro rfl; exact hlx.not_ge hz')
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope d j hxz hd.continuousOn (fun s _ ↦ h₂ s)
  have hty := ht.2.trans_le hz.2
  refine ⟨t,⟨hx.1.trans ht.1,hty.trans hy.2⟩,?_,?_⟩
  · exact le_of_not_ge (fun h ↦ ht.2.not_ge (hzmin ⟨⟨ht.1.le,hty.le⟩,h⟩))
  have hzx : z-x ≤ 7*η := by unfold w at hy; linarith only [hz.2,hx.1,hy.2,hl]
  rw [ht', le_div_iff₀ (sub_pos.mpr hxz)]
  refine (mul_le_mul_of_nonneg_left hzx (by positivity : 0 ≤ 1/(96*η ^ 2))).trans ?_
  refine le_trans ?_ (sub_le_sub hz' hdx)
  unfold a
  field_simp
  linarith

set_option maxHeartbeats 900000 in
-- Normalize the two estimates at the stopping point with the same scale.
/-- One coupling witnesses both the large positive-part test from root 2797
and a compulsory subtraction on the signed side. Only 3η beyond v is needed.
The test works for every endpoint field at that very same coupling. -/
theorem simultaneous (hn : Even N) (g : 𝓗) (hg : ∀ x, |g x| ≤ 1)
    {u v η : ℝ} (hu : 0 < u) (hv : u < v) (hη : 0 < η) (hl : v - u ≤ 4 * η)
    (ha : ∀ t ∈ Set.Icc u (v + 3 * η), 0 < A t H ∧ A t H ≤ 1 / 80)
    (hs : 3 / 4 ≤ readingMean N g v - readingMean N g u) :
    ∃ t ∈ Set.Ioo u (v + 3 * η),
      (∀ h : 𝓗, A t H * factor (A t H) ≤ 768 * η ^ 2 * Real.exp (3 * A t H / 4) *
        openPositive N t h (depth t (A t H))) ∧
      t ^ 2 * (weightedShift N t + 1 / (225 * η ^ 2)) ≤
        8 * E t P (fun U ↦ mid N t U ^ 2) -
          4 * E t P (fun U ↦ delta N t U * fluctuation N t U) := by
  let w := v + 3 * η
  have hw : v < w := by unfold w; linarith
  let f := observed N g
  let d := fun t ↦ slope N t - deriv (readingMean N g) t
  let j := fun t ↦ weightedShift N t - deriv (deriv (readingMean N g)) t
  have hd (t : ℝ) (ht : t ∈ Set.Icc u w) : HasDerivAt f (d t) t :=
    observed_deriv N g (hu.trans_le ht.1)
  have hj (t : ℝ) : HasDerivAt d (j t) t :=
    (derivative N t).sub (dial N g t).differentiableAt.hasDerivAt
  have h₁ : f v - f u ≤ -(7 / 10) := by
    unfold f observed
    linarith only [hs,(ha u ⟨le_rfl,(hv.trans hw).le⟩).1,(ha v ⟨hv.le,hw.le⟩).2]
  have h₂ : -(3 / 10) ≤ f w - f v := by
    unfold f observed
    linarith only [hs,(ha v ⟨hv.le,hw.le⟩).2,(ha w ⟨(hv.trans hw).le,le_rfl⟩).1,
      (mean_bounds N g hg u).1,(mean_bounds N g hg w).2]
  obtain ⟨t,ht,h₃,h₄⟩ := stop hv hη hl hd hj h₁ h₂
  have hp := hu.trans ht.1
  refine ⟨t,ht,?_,?_⟩
  · intro h
    obtain ⟨hap,hau⟩ := ha t (Set.Ioo_subset_Icc_self ht)
    have hf := WilsonSmallSlope.factor_pos hap (by linarith)
    have hr : 0 < depth t (A t H) := div_pos (by positivity) (mul_pos hap hf)
    have hx := (mul_le_mul_of_nonneg_left h₄ (sq_nonneg t)).trans
      (observed_upper N hn hp g h hg hr)
    rw [depth] at hx ⊢
    field_simp at hx
    linarith only [hx]
  have h₅ : 1 / (225 * η ^ 2) ≤ 4/9 * (d t) ^ 2 := by
    have h₆ : 1/10/η ≤ -(d t) := by rw [neg_div] at h₃; linarith only [h₃]
    have h₇ := pow_le_pow_left₀ (by positivity) h₆ 2
    rw [neg_sq] at h₇
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₇ (by norm_num : (0 : ℝ) ≤ 4/9))
    field_simp
    norm_num
  have h₈ := signed_square N hp g
  dsimp only at h₈
  let p := deriv (readingMean N g) t
  have hr := residual_nonneg N t hg (2*t*p) (-(2*t*p))
  change 1 / (225 * η ^ 2) ≤ 4/9 * (slope N t - p) ^ 2 at h₅
  change t ^ 2 * (weightedShift N t + 4/9 * (slope N t - p) ^ 2 +
    (slope N t + 8*p) ^ 2 / 18) + E t Q (residual N t g (2*t*p) (-(2*t*p))) = _ at h₈
  linarith only [h₈,hr,mul_le_mul_of_nonneg_left h₅ (sq_nonneg t),
    mul_nonneg (sq_nonneg t) (sq_nonneg (slope N t + 8*p))]

/-- Preserve both fitted squares in the weighted expression. If the probability
is zero or one, fitting the constant zero on both outcomes is exact. -/
def signedSum (g : 𝓗) (t : ℝ) : ℝ :=
  let p := readingMean N g t
  let d := deriv (readingMean N g) t
  let u := if 0 < p ∧ p < 1 then t*d/p else 0
  let v := if 0 < p ∧ p < 1 then -(t*d)/(1-p) else 0
  let i := if 0 < p ∧ p < 1 then t ^ 2 * (d ^ 2 / (p*(1-p))) else 0
  (8 * E t P (fun U ↦ mid N t U ^ 2) -
    4 * E t P (fun U ↦ delta N t U * fluctuation N t U) -
    E t Q (residual N t g u v) - i) / t ^ 2

theorem signedSum_eq {t : ℝ} (ht : 0 < t) (g : 𝓗) :
    signedSum N g t = weightedShift N t + slope N t ^ 2 / 2 := by
  have h := signed_score N ht
  unfold signedSum
  dsimp only
  rw [div_eq_iff (by positivity : t ^ 2 ≠ 0)]
  by_cases hp : 0 < readingMean N g t ∧ readingMean N g t < 1
  · simp only [ite_eq_left hp]
    rw [captured N t g hp.1 hp.2] at h
    linarith only [h]
  simp only [ite_eq_right hp, residual_eq, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_mul, add_zero]
  linarith only [h]

end
end Aperanton.WilsonComplementary

namespace Aperanton.WilsonComplementary
open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TraceRung (slice4)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative continuous_shift)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D (slope_cont)
open Aperanton.WilsonSmallSlope (factor)
open private deriv_a from Aperanton.SignedCurvatureAtVanishingWilsonDefectAndSlope4D

noncomputable section
set_option autoImplicit false

/-- An antiderivative of the exact curvature weight. -/
def potential (a : ℝ) := a ^ 2 * (2 * Real.log a ^ 2 - 2 * Real.log a + 1) / 4

theorem potential_deriv {a : ℝ} (ha : 0 < a) :
    HasDerivAt potential (factor a) a := by
  have h := Real.hasDerivAt_log ha.ne'
  refine ((((hasDerivAt_id' a).pow 2).mul
    ((((h.pow 2).const_mul 2).sub (h.const_mul 2)).add_const 1)).div_const 4).congr_deriv ?_
  unfold factor
  simp only [Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private theorem factor_deriv {a : ℝ} (ha : 0 < a) :
    HasDerivAt factor (Real.log a ^ 2 + 2 * Real.log a) a := by
  refine ((hasDerivAt_id' a).mul ((Real.hasDerivAt_log ha.ne').pow 2)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem log_cold {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 80) : Real.log a ≤ -3 := by
  have h : Real.exp 3 ≤ 27 := by
    rw [show (3 : ℝ) = ↑(3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans_eq (by norm_num)
  rw [Real.log_le_iff_le_exp ha, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  linarith only [hu, mul_le_mul_of_nonneg_left h ha.le]

theorem potential_bounds {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 80) :
    0 ≤ potential a ∧ potential a ≤ (a * Real.log a) ^ 2 := by
  have h := log_cold ha hu
  unfold potential
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (Real.log a)]))
      (by norm_num)
  rw [mul_pow, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (Real.log a + 3)]

private theorem gradient_gain {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 80) :
    factor a / 2 + Real.log a ^ 2 / 4 ≤ Real.log a ^ 2 + 2 * Real.log a := by
  have hl := log_cold ha hu
  unfold factor
  nlinarith only [hl, sq_nonneg (Real.log a + 3),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.log a))]

/-- The kernel has height r and mass r². -/
def tent (b r : ℝ) (f : ℝ → ℝ) :=
  (∫ x in (b - r)..b, (x - (b - r)) * f x) + ∫ x in b..(b + r), (b + r - x) * f x

private theorem tent_upper {b r : ℝ} (hr : 0 < r) {F d j f : ℝ → ℝ}
    (hF : ∀ x ∈ Icc (b - r) (b + r), HasDerivAt F (d x) x)
    (hd : ∀ x ∈ Icc (b - r) (b + r), HasDerivAt d (j x) x)
    (hc : ContinuousOn f (Icc (b - r) (b + r)))
    (hj : ∀ x ∈ Icc (b - r) (b + r), f x ≤ j x) :
    tent b r f ≤ F (b - r) + F (b + r) - 2 * F b := by
  have hl : b - r ≤ b := by linarith
  have hu : b ≤ b + r := by linarith
  have h₁ := Icc_subset_Icc (le_refl (b - r)) hu
  have h₂ := Icc_subset_Icc hl (le_refl (b + r))
  have left (x : ℝ) (hx : x ∈ Icc (b - r) b) :
      HasDerivAt (fun y ↦ (y - (b - r))*d y - F y) ((x - (b - r))*j x) x := by
    refine ((((hasDerivAt_id' x).sub_const (b - r)).mul (hd x (h₁ hx))).sub
      (hF x (h₁ hx))).congr_deriv ?_
    ring
  have right (x : ℝ) (hx : x ∈ Icc b (b + r)) :
      HasDerivAt (fun y ↦ (b + r - y)*d y + F y) ((b + r - x)*j x) x := by
    refine ((((hasDerivAt_id' x).const_sub (b + r)).mul (hd x (h₂ hx))).add
      (hF x (h₂ hx))).congr_deriv ?_
    ring
  have l := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hl
    (g := fun x ↦ (x - (b - r))*d x - F x) (fun x hx ↦ (left x hx).continuousAt.continuousWithinAt)
    (g' := fun x ↦ (x - (b - r))*j x) (φ := fun x ↦ (x - (b - r))*f x)
    (fun x hx ↦ (left x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (((continuousOn_id.sub continuousOn_const).mul (hc.mono h₁)).integrableOn_Icc)
    (fun x hx ↦ mul_le_mul_of_nonneg_left (hj x (h₁ (Ioo_subset_Icc_self hx)))
      (sub_nonneg.mpr hx.1.le))
  have u := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hu
    (g := fun x ↦ (b + r - x)*d x + F x) (fun x hx ↦ (right x hx).continuousAt.continuousWithinAt)
    (g' := fun x ↦ (b + r - x)*j x) (φ := fun x ↦ (b + r - x)*f x)
    (fun x hx ↦ (right x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (((continuousOn_const.sub continuousOn_id).mul (hc.mono h₂)).integrableOn_Icc)
    (fun x hx ↦ mul_le_mul_of_nonneg_left (hj x (h₂ (Ioo_subset_Icc_self hx)))
      (sub_nonneg.mpr hx.2.le))
  exact (add_le_add l u).trans_eq (by ring)

variable (N : ℕ) [NeZero N]
local notation "Y" => fun t : ℝ ↦ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq t (2 * N)
local notation "S" => slope N
local notation "𝓗" => C((Link3D (slice4 N) → SU2Group), ℝ)

/-- The curvature and slope terms paid by the second derivative of the potential. -/
def charge (t : ℝ) :=
  factor (Y t) * (weightedShift N t + S t ^ 2 / 2) + (Real.log (Y t) * S t) ^ 2 / 4

private theorem potential_test {b r : ℝ} (hb : r < b)
    (ha : ∀ x ∈ Icc (b - r) (b + r), Y x ∈ Ioc (0 : ℝ) (1 / 80))
    {f : ℝ → ℝ} (h : ∀ x ∈ Icc (b - r) (b + r), f x = charge N x) (hr : 0 < r) :
    tent b r f ≤ potential (Y (b - r)) + potential (Y (b + r)) - 2 * potential (Y b) := by
  let d := fun x ↦ factor (Y x) * S x
  let j := fun x ↦ (Real.log (Y x) ^ 2 + 2 * Real.log (Y x)) * S x ^ 2 +
    factor (Y x) * weightedShift N x
  have hy (x : ℝ) (hx : x ∈ Icc (b - r) (b + r)) : HasDerivAt Y (S x) x :=
    deriv_a N ((sub_pos.mpr hb).trans_le hx.1)
  have hc : ContinuousOn (charge N) (Icc (b - r) (b + r)) := by
    have hY : ContinuousOn Y (Icc (b - r) (b + r)) :=
      fun x hx ↦ (hy x hx).continuousAt.continuousWithinAt
    have hlog := hY.log (fun x hx ↦ (ha x hx).1.ne')
    exact ((hY.mul (hlog.pow 2)).mul ((continuous_shift N).continuousOn.add
      (((slope_cont N).continuousOn.pow 2).div_const 2))).add
        (((hlog.mul (slope_cont N).continuousOn).pow 2).div_const 4)
  apply tent_upper hr (F := fun x ↦ potential (Y x)) (d := d) (j := j)
  · intro x hx
    exact (potential_deriv (ha x hx).1).comp x (hy x hx)
  · intro x hx
    refine ((((factor_deriv (ha x hx).1).comp x (hy x hx)).mul
      (derivative N x))).congr_deriv ?_
    unfold j
    simp only [Function.comp_apply]
    ring
  · exact hc.congr (fun x hx ↦ h x hx)
  intro x hx
  rw [h x hx]
  simp only [j, charge]
  linarith only [mul_le_mul_of_nonneg_right (gradient_gain (ha x hx).1 (ha x hx).2)
    (sq_nonneg (S x))]

/-- Signed response including the exact complementary measurement contributions.
The measurement itself can be selected independently at every coupling. -/
theorem all_measurements (g : ℝ → 𝓗) {b r : ℝ} (hr : 0 < r) (hb : r < b)
    (ha : ∀ x ∈ Icc (b - r) (b + r), Y x ∈ Ioc (0 : ℝ) (1 / 80)) :
    tent b r (fun x ↦ factor (Y x) * signedSum N (g x) x +
      (Real.log (Y x) * S x) ^ 2 / 4) + 2 * potential (Y b) ≤
      (Y (b - r) * Real.log (Y (b - r))) ^ 2 + (Y (b + r) * Real.log (Y (b + r))) ^ 2 := by
  have h := potential_test N hb ha
    (f := fun x ↦ factor (Y x) * signedSum N (g x) x + (Real.log (Y x) * S x) ^ 2 / 4)
    (fun x hx ↦ by rw [signedSum_eq N ((sub_pos.mpr hb).trans_le hx.1)]; rfl) hr
  obtain ⟨hl,hl'⟩ := ha (b - r) (left_mem_Icc.mpr (by linarith))
  obtain ⟨hu,hu'⟩ := ha (b + r) (right_mem_Icc.mpr (by linarith))
  linarith only [h,(potential_bounds hl hl').2,(potential_bounds hu hu').2]

private theorem endpoint_cap {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 80) :
    (a * Real.log a) ^ 2 ≤ (1/16:ℝ) ^ 2 := by
  have hc : Real.log 80 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num),
      show (5:ℝ) = ↑(5:ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (80 : ℝ) ≤ (13/5:ℝ)^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] : 13/5 ≤ Real.exp 1) 5)
  have h := Real.log_le_sub_one_of_pos (show 0 < (80*a)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul (by norm_num) ha.ne', ← one_div, le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at h
  have hl := log_cold ha hu
  rw [← neg_sq (a * Real.log a)]
  apply pow_le_pow_left₀ (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))) _ 2
  linarith only [h,mul_le_mul_of_nonneg_right hc ha.le,hu]

private theorem tent_mono {b r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (b - r) (b + r))) (hg : ContinuousOn g (Icc (b - r) (b + r)))
    (h : ∀ t ∈ Icc (b - r) (b + r), f t ≤ g t) : tent b r f ≤ tent b r g := by
  have hl : b - r ≤ b := by linarith
  have hu : b ≤ b + r := by linarith
  have h₁ := Icc_subset_Icc (le_refl (b - r)) hu
  have h₂ := Icc_subset_Icc hl (le_refl (b + r))
  apply add_le_add
  · refine intervalIntegral.integral_mono_on hl ?_ ?_ (fun x hx ↦
      mul_le_mul_of_nonneg_left (h x (h₁ hx)) (sub_nonneg.mpr hx.1))
    · exact ((continuousOn_id.sub continuousOn_const).mul (hf.mono h₁)).intervalIntegrable_of_Icc hl
    · exact ((continuousOn_id.sub continuousOn_const).mul (hg.mono h₁)).intervalIntegrable_of_Icc hl
  · refine intervalIntegral.integral_mono_on hu ?_ ?_ (fun x hx ↦
      mul_le_mul_of_nonneg_left (h x (h₂ hx)) (sub_nonneg.mpr hx.2))
    · exact ((continuousOn_const.sub continuousOn_id).mul (hf.mono h₂)).intervalIntegrable_of_Icc hu
    · exact ((continuousOn_const.sub continuousOn_id).mul (hg.mono h₂)).intervalIntegrable_of_Icc hu

/-- A uniform upper bound for the signed triangular integral. The bound retains
a positive gradient term and is independent of both the side and the radius.
The integral has mass r² before division by the radius squared. -/
theorem tent_bound {b r : ℝ} (hr : 0 < r) (hb : r < b)
    (ha : ∀ x ∈ Icc (b - r) (b + r), Y x ∈ Ioc (0 : ℝ) (1 / 80)) :
    tent b r (fun x ↦ factor (Y x) * weightedShift N x +
        (Real.log (Y x) * S x) ^ 2 / 4) + 2 * potential (Y b) ≤
      min (1/128) ((Y (b - r) * Real.log (Y (b - r))) ^ 2 +
        (Y (b + r) * Real.log (Y (b + r))) ^ 2) := by
  have hy : ContinuousOn Y (Icc (b - r) (b + r)) :=
    fun x hx ↦ (deriv_a N ((sub_pos.mpr hb).trans_le hx.1)).continuousAt.continuousWithinAt
  have hl := hy.log (fun x hx ↦ (ha x hx).1.ne')
  have hf := hy.mul (hl.pow 2)
  have hs := (slope_cont N).continuousOn (s := Icc (b - r) (b + r))
  have h := tent_mono hr
    ((hf.mul (continuous_shift N).continuousOn).add (((hl.mul hs).pow 2).div_const 4))
    ((hf.mul ((continuous_shift N).continuousOn.add ((hs.pow 2).div_const 2))).add
      (((hl.mul hs).pow 2).div_const 4))
    (fun x hx ↦ add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg (S x)) (by norm_num : (0 : ℝ) ≤ 2)))
      (mul_nonneg (ha x hx).1.le (sq_nonneg (Real.log (Y x))))) (le_refl _))
  have hp := potential_test N hb ha (f := charge N) (fun _ _ ↦ rfl) hr
  obtain ⟨h₁,h₂⟩ := ha (b - r) (left_mem_Icc.mpr (by linarith))
  obtain ⟨h₃,h₄⟩ := ha (b + r) (right_mem_Icc.mpr (by linarith))
  have hc := add_le_add (potential_bounds h₁ h₂).2 (potential_bounds h₃ h₄).2
  have hh := (le_sub_iff_add_le.mp (h.trans hp)).trans hc
  exact le_min (hh.trans ((add_le_add (endpoint_cap h₁ h₂) (endpoint_cap h₃ h₄)).trans
    (by norm_num))) hh
end
end Aperanton.WilsonComplementary
