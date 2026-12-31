/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedCancellationOfComplementaryWilsonCuts4D
import Aperanton.SecondStatementInTheTheoryOwnMean4D
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# Width of positive peaks of the signed Wilson curvature

Write H and F for the action variances on the short and long circles.
Write W for the variance of the squared centered action, computed under
the Wilson measure of the indicated circle. The signed response Q = 2H-F
satisfies Q'' = -D - 2 (max Q 0)², where

  D = W_full - 2 W_half - (F-Q)² + 2 (min Q 0)².

The last two terms together are nonpositive, including when Q is negative.
Both the fourth cumulant comparison and the peak estimates below retain
the subtraction before bounding any term separately.

On 0 ≤ A ≤ u ≤ 1/80 throughout [b-r,b+r], either r² Q(b) ≤ 16u
or D exceeds Q(b)²/u at a point of the interval. This uses a centered
fourth-order comparison and a maximum weighted by distance to the ends.

For the full Wilson mean action μ put P = 2/w + μ(b+w) - μ(b-w).
On the middle quarter of a cold interval of radius w the drop
2Q(b) - Q(b-r) - Q(b+r) is at most 152 r² P⁴. The proof uses the
exponential tilt of the full Wilson action in both directions.
-/

namespace Aperanton.WilsonSpikeWidth

open Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D (ymExpect4D_exp_mul_plaqSum_eq)
open Aperanton.TraceRung (slice4)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative signed_variance continuous_shift)
open Aperanton.WilsonSmallSlope (factor factor_pos)
open Aperanton.WilsonComplementary (signedSum signedSum_eq tent)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.Klitys (plaqSum continuous_plaqSum actionVariance)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (defectCurvature_eq_two_mul_actionVariance_sub)
open private read from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open private tent_upper from Aperanton.SignedCancellationOfComplementaryWilsonCuts4D
open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D
open private deriv_a from Aperanton.SignedCurvatureAtVanishingWilsonDefectAndSlope4D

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
local notation "Q" => weightedShift N
local notation "A" => fun t : ℝ ↦ swapDefect4D G χ t (2 * N)

section Action
variable (k : ℕ) [NeZero k]
local notation "B" => cons4 k M
local notation "Ω" => (Link4D B → G)
local notation "𝓕" => C(Ω, ℝ)
local notation "X" => (plaqSum χ : Ω → ℝ)
local notation "V" => fun t : ℝ ↦ actionVariance χ t B

/-- Fluctuation of the squared deviation of the action from its Wilson mean. -/
def dispersion (t : ℝ) :=
  E t B (fun U ↦ ((X U - E t B X) ^ 2 - V t) ^ 2)

theorem dispersion_nonneg (t : ℝ) : 0 ≤ dispersion N k t :=
  ymExpect4D_nonneg G (continuous_charPlaq G R) t B (fun _ ↦ sq_nonneg _)

private def moment (j : ℕ) (t : ℝ) := E t B (fun U ↦ X U ^ j)

private theorem moment_step (j : ℕ) (t : ℝ) :
    HasDerivAt (moment N k j) (moment N k (j + 1) t - moment N k j t * E t B X) t := by
  have h := hasDerivAt_ymExpect4D (continuous_charPlaq G R) t B
    (show Continuous (fun U ↦ X U ^ j) from (continuous_plaqSum (continuous_charPlaq G R)).pow j)
  unfold moment
  simp only [pow_succ]
  exact h

/-- Third cumulant of the Wilson action. -/
def third (t : ℝ) :=
  moment N k 3 t - 3 * moment N k 2 t * E t B X + 2 * (E t B X) ^ 3

theorem variance_step (t : ℝ) : HasDerivAt V (third N k t) t := by
  have h := Klitys.hasDerivAt_ymExpect4D_plaqSum (continuous_charPlaq G R) t B
  refine ((moment_step N k 2 t).sub (h.pow 2)).congr_deriv ?_
  unfold third moment actionVariance
  ring

set_option maxHeartbeats 900000 in
-- Expand the action polynomial once, before applying linearity.
private theorem dispersion_expand (t : ℝ) :
    dispersion N k t =
      moment N k 4 t - 4 * E t B X * moment N k 3 t +
      6 * (E t B X) ^ 2 * moment N k 2 t - 3 * (E t B X) ^ 4 - (V t) ^ 2 := by
  let x : 𝓕 := ⟨X,continuous_plaqSum (continuous_charPlaq G R)⟩
  let m := read N t k
  let a := m x
  let v := m (x ^ 2) - a ^ 2
  let y := x ^ 4 - (4 * a) • (x ^ 3) + (6 * a ^ 2 - 2 * v) • (x ^ 2) +
    (4 * a * v - 4 * a ^ 3) • x + ((a ^ 2 - v) ^ 2) • (1 : 𝓕)
  have he : dispersion N k t = m y := by
    refine congrArg (E t B) ?_
    funext U
    change ((x U - a) ^ 2 - v) ^ 2 =
      x U ^ 4 - 4 * a * x U ^ 3 + (6 * a ^ 2 - 2 * v) * x U ^ 2 +
        (4 * a * v - 4 * a ^ 3) * x U + (a ^ 2 - v) ^ 2 * 1
    ring
  have ho : m 1 = 1 := ymExpect4D_one G (continuous_charPlaq G R) t B
  rw [he]
  change m y = m (x ^ 4) - 4 * a * m (x ^ 3) + 6 * a ^ 2 * m (x ^ 2) - 3 * a ^ 4 - v ^ 2
  simp only [y, map_add, map_sub, map_smul, smul_eq_mul, ho, v, a]
  ring

theorem third_step (t : ℝ) :
    HasDerivAt (third N k) (dispersion N k t - 2 * (V t) ^ 2) t := by
  have h := Klitys.hasDerivAt_ymExpect4D_plaqSum (continuous_charPlaq G R) t B
  refine (((moment_step N k 3 t).sub (((moment_step N k 2 t).const_mul 3).mul h)).add
    ((h.pow 3).const_mul 2)).congr_deriv ?_
  rw [dispersion_expand]
  unfold moment actionVariance
  ring

end Action

local notation "F" => fun t : ℝ ↦ actionVariance χ t (cons4 L M)
local notation "J" => fun t : ℝ ↦ actionVariance χ t (cons4 H M)

def skew (t : ℝ) := 2 * third N H t - third N L t

/-- Full fourth cumulant less twice the half fourth cumulant. -/
def adverse (t : ℝ) :=
  (dispersion N L t - 2 * F t ^ 2) - 2 * (dispersion N H t - 2 * J t ^ 2)

/-- Keep the two squared-action fluctuations together. The correction for a
negative value of Q only consumes part of the subtracted square. -/
def excess (t : ℝ) :=
  dispersion N L t - 2 * dispersion N H t - (F t - Q t) ^ 2 + 2 * (min (Q t) 0) ^ 2

private theorem comparison {t : ℝ} (ht : 0 < t) : Q t = 2 * J t - F t := by
  rw [signed_variance]
  exact defectCurvature_eq_two_mul_actionVariance_sub G R ht N

theorem curvature_step {t : ℝ} (ht : 0 < t) : HasDerivAt Q (skew N t) t := by
  apply (((variance_step N H t).const_mul 2).sub
    (variance_step N L t)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact comparison N hx

theorem skew_step (t : ℝ) : HasDerivAt (skew N) (-adverse N t) t := by
  refine (((third_step N H t).const_mul 2).sub (third_step N L t)).congr_deriv ?_
  unfold adverse
  ring

theorem adverse_eq {t : ℝ} (ht : 0 < t) :
    adverse N t = excess N t + 2 * (max (Q t) 0) ^ 2 := by
  unfold adverse excess
  rcases le_total (Q t) 0 with h|h
  · rw [min_eq_left h, max_eq_right h, comparison N ht]
    ring
  rw [min_eq_right h, max_eq_left h, comparison N ht]
  ring

theorem excess_le {t : ℝ} (ht : 0 < t) : excess N t ≤ dispersion N L t := by
  have hj : 0 ≤ J t :=
    Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D.actionVariance_nonneg
      G (continuous_charPlaq G R) t _
  unfold excess
  rcases le_total (Q t) 0 with h|h
  · rw [min_eq_left h]
    have hh : 2 * (-Q t) ≤ F t - Q t := by linarith only [comparison N ht,hj]
    nlinarith only [dispersion_nonneg N H t, pow_le_pow_left₀
      (by linarith : 0 ≤ 2 * (-Q t)) hh 2, sq_nonneg (Q t)]
  rw [min_eq_right h]
  nlinarith only [dispersion_nonneg N H t, sq_nonneg (F t - Q t)]

/-- The same function, computed by the complementary score at each coupling.
There is no continuity requirement on the choice of measurement. -/
def measured (g : ℝ → C((Link3D M → G), ℝ)) (t : ℝ) :=
  signedSum N (g t) t - slope N t ^ 2 / 2

theorem measured_eq (g : ℝ → C((Link3D M → G), ℝ)) {t : ℝ} (ht : 0 < t) :
    measured N g t = Q t := by
  rw [measured, signedSum_eq N ht, add_sub_cancel_right]

private theorem midpoint {b r : ℝ} (hr : 0 < r) {f d j : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (b - r) (b + r), HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc (b - r) (b + r), HasDerivAt d (j x) x)
    (hj : ∀ x ∈ Icc (b - r) (b + r), 0 ≤ j x) :
    2 * f b ≤ f (b - r) + f (b + r) := by
  have h := tent_upper hr hf hd (f := fun _ ↦ 0) continuousOn_const hj
  simpa [tent, sub_nonneg] using h

/-- Compare the central curvature with the two shoulders by retaining
the sign of the fourth response on the interval. -/
theorem shoulder {b r : ℝ} (hr : 0 < r) (hb : r < b) {K : ℝ}
    (hk : ∀ x ∈ Icc (b - r) (b + r), adverse N x ≤ K) :
    2 * Q b ≤ Q (b - r) + Q (b + r) + K * r ^ 2 := by
  let f := fun x ↦ Q x + K * (x - b) ^ 2 / 2
  let d := fun x ↦ skew N x + K * (x - b)
  have h := midpoint hr (b := b) (f := f) (d := d) (j := fun x ↦ K - adverse N x)
    (by
      intro x hx
      refine ((curvature_step N ((sub_pos.mpr hb).trans_le hx.1)).add
        (((((hasDerivAt_id' x).sub_const b).pow 2).const_mul K).div_const 2)).congr_deriv ?_
      unfold d
      ring)
    (by
      intro x _
      refine ((skew_step N x).add (((hasDerivAt_id' x).sub_const b).const_mul K)).congr_deriv ?_
      ring)
    (fun x hx ↦ sub_nonneg.mpr (hk x hx))
  unfold f at h
  linarith only [h]

private theorem support {b r K : ℝ} (hb : r < b)
    (hk : ∀ x ∈ Icc (b - r) (b + r), adverse N x ≤ K)
    {x : ℝ} (hx : x ∈ Icc (b - r) (b + r)) :
    Q b + (x - b) * skew N b - K * (x - b) ^ 2 / 2 ≤ Q x := by
  let f := fun y ↦ Q y + (x - y) * skew N y - K * (x - y) ^ 2 / 2
  let d := fun y ↦ (x - y) * (K - adverse N y)
  have hd (y : ℝ) (hy : y ∈ Icc (b - r) (b + r)) : HasDerivAt f (d y) y := by
    have h := (hasDerivAt_id' y).const_sub x
    refine (((curvature_step N ((sub_pos.mpr hb).trans_le hy.1)).add
      (h.mul (skew_step N y))).sub (((h.pow 2).const_mul K).div_const 2)).congr_deriv ?_
    unfold d
    ring
  have hc : ContinuousOn f (Icc (b - r) (b + r)) :=
    fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  have hfx : f x = Q x := by simp [f]
  change f b ≤ Q x
  rw [← hfx]
  rcases lt_trichotomy b x with h|h|h
  · have sub : Icc b x ⊆ Icc (b - r) (b + r) :=
      Icc_subset_Icc (by linarith [hx.2]) hx.2
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f d h (hc.mono sub)
      fun y hy ↦ hd y (sub (Ioo_subset_Icc_self hy))
    have hn : 0 ≤ d y := mul_nonneg (sub_nonneg.mpr hy.2.le)
      (sub_nonneg.mpr (hk y (sub (Ioo_subset_Icc_self hy))))
    rw [he] at hn
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hn]
  · rw [h]
  have sub : Icc x b ⊆ Icc (b - r) (b + r) :=
    Icc_subset_Icc hx.1 (by linarith [hx.1])
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f d h (hc.mono sub)
    fun y hy ↦ hd y (sub (Ioo_subset_Icc_self hy))
  have hn : d y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.1.le)
    (sub_nonneg.mpr (hk y (sub (Ioo_subset_Icc_self hy))))
  rw [he] at hn
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hn]

set_option maxHeartbeats 800000 in
-- Keep both odd powers until the last step, where the two evaluations cancel them.
/-- Fourth-order centered comparison, with no coldness hypothesis. -/
theorem comparison_at_radius {b r : ℝ} (hr : 0 < r) (hb : r < b) {K : ℝ}
    (hk : ∀ x ∈ Icc (b - r) (b + r), adverse N x ≤ K) :
    r ^ 2 * Q b ≤ A (b - r) + A (b + r) - 2 * A b + K * r ^ 4 / 12 := by
  let f := fun x ↦ A x - Q b * (x - b) ^ 2 / 2 -
    skew N b * (x - b) ^ 3 / 6 + K * (x - b) ^ 4 / 24
  let d := fun x ↦ slope N x - Q b * (x - b) -
    skew N b * (x - b) ^ 2 / 2 + K * (x - b) ^ 3 / 6
  let j := fun x ↦ Q x - Q b - (x - b) * skew N b + K * (x - b) ^ 2 / 2
  have h := midpoint hr (b := b) (f := f) (d := d) (j := j)
    (by
      intro x hx
      have h := (hasDerivAt_id' x).sub_const b
      have hc (n : ℕ) (a c : ℝ) := (((h.pow n).const_mul a).div_const c)
      refine ((((deriv_a N ((sub_pos.mpr hb).trans_le hx.1)).sub (hc 2 (Q b) 2)).sub
        (hc 3 (skew N b) 6)).add (hc 4 K 24)).congr_deriv ?_
      unfold d
      ring)
    (by
      intro x _
      have h := (hasDerivAt_id' x).sub_const b
      refine ((((derivative N x).sub (h.const_mul (Q b))).sub
        (((h.pow 2).const_mul (skew N b)).div_const 2)).add
        (((h.pow 3).const_mul K).div_const 6)).congr_deriv ?_
      unfold j
      ring)
    (by
      intro x hx
      unfold j
      linarith only [support N hb hk hx])
  unfold f at h
  linarith only [h]

/-- At an actual peak with two half-height shoulders, a narrow width
forces a signed excess at a coupling between those shoulders. -/
theorem narrow {b r : ℝ} (hr : 0 < r) (hb : r < b) (hq : 0 < Q b)
    (hm : ∀ t ∈ Icc (b - r) (b + r), Q t ≤ Q b)
    (hs : Q (b - r) + Q (b + r) ≤ Q b) (hw : r ^ 2 * Q b ≤ 1 / 4) :
    ∃ t ∈ Icc (b - r) (b + r), Q b < 3 * r ^ 2 * excess N t := by
  by_contra! hn
  have hr₂ : 0 < r ^ 2 := by positivity
  have hk (t : ℝ) (ht : t ∈ Icc (b - r) (b + r)) :
      adverse N t ≤ (5 * Q b / 6) / r ^ 2 := by
    rw [adverse_eq N ((sub_pos.mpr hb).trans_le ht.1), le_div_iff₀ hr₂]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) (max_le (hm t ht) hq.le) 2) hr₂.le
    linarith only [h,hn t ht,mul_le_mul_of_nonneg_right hw hq.le]
  have he := shoulder N hr hb hk
  rw [div_mul_cancel₀ _ hr₂.ne'] at he
  linarith only [hs,he,hq]

private theorem pick {q : ℝ → ℝ} (hc : Continuous q) {b r : ℝ}
    (hr : 0 < r) (hq : 0 < q b) :
    ∃ x d : ℝ, 0 < d ∧ q b ≤ q x ∧ r ^ 2 * q b ≤ d ^ 2 * q x ∧
      ∀ y ∈ Icc (x - d / 2) (x + d / 2),
        y ∈ Icc (b - r) (b + r) ∧ q y ≤ 4 * q x := by
  let d := fun t : ℝ ↦ r - |t - b|
  have hd : Continuous d := by unfold d; fun_prop
  have hb : b ∈ Icc (b - r) (b + r) := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨b,hb⟩
    (((hd.pow 2).mul hc).continuousOn)
  have hy : r ^ 2 * q b ≤ d x ^ 2 * q x := by
    have he : d b ^ 2 * q b ≤ d x ^ 2 * q x := hm hb
    simpa [d] using he
  have hp : 0 < d x := by
    have hn : 0 ≤ d x := sub_nonneg.mpr (abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    exact hn.lt_of_ne (by
      intro he
      rw [← he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hy
      exact (by positivity : 0 < r ^ 2 * q b).not_ge hy)
  have hxq : q b ≤ q x := by
    apply le_of_mul_le_mul_left _ (show 0 < d x ^ 2 by positivity)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le (sub_le_self r (abs_nonneg (x - b))) 2) hq.le).trans hy
  refine ⟨x,d x,hp,hxq,hy,?_⟩
  intro y h
  have hh := abs_sub_le y x b
  have he : |y - x| ≤ d x / 2 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hdy : d x / 2 ≤ d y := by unfold d at *; linarith only [hh,he]
  have hc' : y ∈ Icc (b - r) (b + r) := by
    have hl := (half_pos hp).le.trans hdy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (sub_nonneg.mp hl)
    exact ⟨by linarith,by linarith⟩
  refine ⟨hc',?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos ((half_pos hp).trans_le hdy) 2)
  have ha : d y ^ 2 * q y ≤ d x ^ 2 * q x := hm hc'
  linarith only [ha, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (half_pos hp).le hdy 2) (hq.le.trans hxq)]

private theorem large_at_scale {x h u : ℝ}
    (hh : 0 < h) (hx : h < x) (hu : 0 < u) (hu' : u ≤ 1 / 80)
    (hk : h ^ 2 * Q x = 4 * u)
    (ha : ∀ y ∈ Icc (x - h) (x + h), A y ≤ u ∧ Q y ≤ 4 * Q x) :
    ∃ y ∈ Icc (x - h) (x + h), Q x ^ 2 < u * excess N y := by
  by_contra! hn
  have hq : 0 < Q x := pos_of_mul_pos_right (by linarith only [hk,hu]) (sq_nonneg h)
  let K := Q x ^ 2 / u + 32 * Q x ^ 2
  have hc (y : ℝ) (hy : y ∈ Icc (x - h) (x + h)) : adverse N y ≤ K := by
    rw [adverse_eq N ((sub_pos.mpr hx).trans_le hy.1)]
    have h₁ : excess N y ≤ Q x ^ 2 / u := (le_div_iff₀ hu).mpr
      (by linarith only [hn y hy])
    have h₂ := pow_le_pow_left₀ (le_max_right _ _)
      (max_le (ha y hy).2 (by positivity)) 2
    unfold K
    linarith only [h₁,h₂]
  have hb : 0 ≤ A x := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have hK : K * h ^ 4 = 16 * u + 512 * u ^ 2 := by
    calc
      _ = (h ^ 2 * Q x) ^ 2 / u + 32 * (h ^ 2 * Q x) ^ 2 := by unfold K; ring
      _ = _ := by rw [hk]; field_simp; ring
  have he := comparison_at_radius N hh hx hc
  rw [hk,hK] at he
  linarith only [he,hb,hu,mul_le_mul_of_nonneg_left hu' hu.le,
    (ha (x - h) (left_mem_Icc.mpr (by linarith))).1,
    (ha (x + h) (right_mem_Icc.mpr (by linarith))).1]

/-- A pointwise test at any coupling inside a cold interval. If the central
curvature exceeds the inverse square of the available width times 16u,
the squared-action excess on the interval exceeds the square of that
curvature divided by u. No extremum or slope hypothesis occurs. -/
theorem interior_peak {b r u : ℝ} (hr : 0 < r) (hb : r < b) (hu : 0 < u)
    (hu' : u ≤ 1 / 80) (ha : ∀ t ∈ Icc (b - r) (b + r), A t ≤ u) :
    r ^ 2 * Q b ≤ 16 * u ∨
      ∃ t ∈ Icc (b - r) (b + r), Q b ^ 2 < u * excess N t := by
  rcases le_or_gt (r ^ 2 * Q b) (16 * u) with h|h
  · exact Or.inl h
  right
  have hq : 0 < Q b := pos_of_mul_pos_right (by linarith only [hu,h]) (sq_nonneg r)
  obtain ⟨x,d,hd,hx,hm,hp⟩ := pick (continuous_shift N) hr hq
  have hx' := hq.trans_le hx
  let s := Real.sqrt (4 * u / Q x)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have he : s ^ 2 * Q x = 4 * u := by
    rw [show s ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 4 * u / Q x),
      div_mul_cancel₀ _ hx'.ne']
  have hd' : s ≤ d / 2 := by
    apply (pow_le_pow_iff_left₀ hs.le (half_pos hd).le (by decide : 2 ≠ 0)).mp
    apply le_of_mul_le_mul_right _ hx'
    linarith only [hm,h,he]
  have sub : Icc (x - s) (x + s) ⊆ Icc (x - d / 2) (x + d / 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hxs : s < x := by
    have hy := (hp (x - s) (sub (left_mem_Icc.mpr (by linarith)))).1.1
    linarith only [hy,hb]
  obtain ⟨y,hy,hy'⟩ := large_at_scale N hs hxs hu hu' he (fun y hy ↦
    ⟨ha y (hp y (sub hy)).1,(hp y (sub hy)).2⟩)
  exact ⟨y,(hp y (sub hy)).1,(pow_le_pow_left₀ hq.le hx 2).trans_lt hy'⟩

section FullBox
local notation "B" => cons4 L M
local notation "Ω" => (Link4D B → G)
local notation "𝓕" => C(Ω, ℝ)
local notation "X" => (plaqSum χ : Ω → ℝ)
local notation "μ" => fun t : ℝ ↦ E t B X
local notation "Z" => fun t : ℝ ↦ wilsonPartition4D G χ t B

/-- Inverse half-width of the comparison interval plus the measured increase
of the full Wilson mean action across it. -/
def pace (b w : ℝ) := 2 / w + (μ (b + w) - μ (b - w))

private theorem pace_lower {b w : ℝ} (hw : 0 < w) : 2 / w ≤ pace N b w :=
  le_add_of_nonneg_right (sub_nonneg.mpr
    (Klitys.ymExpect4D_plaqSum_mono (continuous_charPlaq G R) (by linarith) _))

private theorem tilted {t s : ℝ} (h : s * (μ (t + s) - μ t) ≤ 1) :
    E t B (fun U ↦ Real.exp (s * (X U - μ t))) ≤ 3 := by
  have hc := continuous_charPlaq G R
  have he : (fun U ↦ Real.exp (s * (X U - μ t))) =
      (fun U ↦ Real.exp (-(s * μ t)) * Real.exp (s * X U)) := by
    funext U
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,ymExpect4D_const_mul,ymExpect4D_exp_mul_plaqSum_eq]
  have hz : 0 < Z t := wilsonPartition4D_pos G hc t B
  have hz' : 0 < Z (t + s) := wilsonPartition4D_pos G hc (t + s) B
  have ht := Klitys.log_wilsonPartition4D_tangent hc (t + s) t B
  refine le_trans ?_ Real.exp_one_lt_three.le
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (Real.exp_pos _).ne'
    (div_pos hz' hz).ne',Real.log_exp,Real.log_div hz'.ne' hz.ne']
  linarith only [h,ht]

private theorem dispersion_le_fourth (t : ℝ) :
    dispersion N L t ≤ E t B (fun U ↦ (X U - μ t) ^ 4) := by
  let x : 𝓕 := ⟨X,continuous_plaqSum (continuous_charPlaq G R)⟩
  let m := read N t L
  let a := m x
  let y := x - a • (1 : 𝓕)
  let v := F t
  have ho : m 1 = 1 := ymExpect4D_one G (continuous_charPlaq G R) t B
  have he : y ^ 2 = x ^ 2 - (2 * a) • x + (a ^ 2) • (1 : 𝓕) := by
    ext U
    change (x U - a * 1) ^ 2 = x U ^ 2 - 2 * a * x U + a ^ 2 * 1
    ring
  have h₁ : m (y ^ 2) = v := by
    rw [he,map_add,map_sub,map_smul,map_smul,ho]
    change m (x ^ 2) - 2 * a * m x + a ^ 2 * 1 = m (x ^ 2) - a ^ 2
    unfold a
    ring
  have h₂ : dispersion N L t = m (y ^ 4 - (2 * v) • (y ^ 2) + (v ^ 2) • (1 : 𝓕)) := by
    refine congrArg (E t B) ?_
    funext U
    change ((x U - a) ^ 2 - v) ^ 2 =
      (x U - a * 1) ^ 4 - 2 * v * (x U - a * 1) ^ 2 + v ^ 2 * 1
    ring
  have h₃ : E t B (fun U ↦ (X U - μ t) ^ 4) = m (y ^ 4) := by
    refine congrArg (E t B) ?_
    funext U
    change (x U - a) ^ 4 = (x U - a * 1) ^ 4
    rw [mul_one]
  rw [h₂,h₃,map_add,map_sub,map_smul,map_smul,h₁,ho]
  simp only [smul_eq_mul]
  nlinarith only [sq_nonneg v]

private theorem power_four (x : ℝ) :
    x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  rw [show (4 : ℕ).factorial = 24 by decide, Even.pow_abs (by decide : Even 4)] at h
  push_cast at h
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    linarith only [h,Real.exp_pos (-x)]
  rw [abs_of_nonpos hx] at h
  linarith only [h,Real.exp_pos x]

/-- An estimate at every interior coupling, using only the two endpoint
means on the full torus. There is no hypothesis on the heat capacity. -/
theorem full_dispersion {b w : ℝ} (hw : 0 < w) {t : ℝ}
    (ht : t ∈ Icc (b - w / 2) (b + w / 2)) :
    dispersion N L t ≤ 144 * pace N b w ^ 4 := by
  have hc := continuous_charPlaq G R
  let p := pace N b w
  have hp := pace_lower N (b := b) hw
  have hpos : 0 < p := lt_of_lt_of_le (by positivity : 0 < 2 / w) hp
  let s := 1 / p
  have hs : 0 < s := by unfold s; positivity
  have he : s * p = 1 := one_div_mul_cancel hpos.ne'
  have hw' : s ≤ w / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hh : 2 ≤ p * w := (div_le_iff₀ hw).mp hp
    linarith only [mul_le_mul_of_nonneg_left hh hs.le,
      congrArg (· * w) he]
  have hm : Monotone μ := fun x y h ↦ Klitys.ymExpect4D_plaqSum_mono hc h _
  have mass : μ (b + w) - μ (b - w) ≤ p :=
    le_add_of_nonneg_left (by positivity : 0 ≤ 2 / w)
  have hp₁ := tilted N (t := t) (s := s) (by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (le_trans
      (sub_le_sub (hm (show t + s ≤ b + w by linarith [ht.2]))
        (hm (show b - w ≤ t by linarith [ht.1]))) mass) hs.le)
  have hp₂ := tilted N (t := t) (s := -s) (by
    rw [neg_mul,← mul_neg,neg_sub,← he]
    exact mul_le_mul_of_nonneg_left (le_trans
      (sub_le_sub (hm (show t ≤ b + w by linarith [ht.2]))
        (hm (show b - w ≤ t + -s by linarith [ht.1]))) mass) hs.le)
  let a := fun U ↦ (X U - μ t) ^ 4
  let f := fun (v : ℝ) (U : Ω) ↦ Real.exp (v * (X U - μ t))
  have hX : Continuous X := continuous_plaqSum hc
  have h₁ : Continuous a := (hX.sub continuous_const).pow 4
  have h₂ (v : ℝ) : Continuous (f v) :=
    Real.continuous_exp.comp (continuous_const.mul (hX.sub continuous_const))
  have hz := ymExpect4D_mono G hc t B
    (show Continuous (fun U ↦ s ^ 4 * a U) from continuous_const.mul h₁)
    (show Continuous (fun U ↦ 24 * (f s U + f (-s) U)) from
      continuous_const.mul ((h₂ s).add (h₂ (-s)))) (by
      intro U
      unfold a f
      rw [← mul_pow,neg_mul]
      exact power_four _)
  rw [ymExpect4D_const_mul,ymExpect4D_const_mul,ymExpect4D_add G hc t B
    (h₂ s) (h₂ (-s))] at hz
  have he₁ : E t B (f s) ≤ 3 := hp₁
  have he₂ : E t B (f (-s)) ≤ 3 := hp₂
  refine (dispersion_le_fourth N t).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hs 4)
  have he₃ : s ^ 4 * (144 * pace N b w ^ 4) = 144 := by
    change s ^ 4 * (144 * p ^ 4) = _
    rw [mul_left_comm,← mul_pow,he]
    norm_num
  rw [he₃]
  change s ^ 4 * E t B a ≤ 144
  linarith only [hz,he₁,he₂]

end FullBox

private theorem point {b w : ℝ} (hw : 0 < w) (hb : w < b)
    (ha : ∀ x ∈ Icc (b - w) (b + w), A x ≤ 1 / 80)
    {y : ℝ} (hy : y ∈ Icc (b - w / 4) (b + w / 4)) :
    Q y ≤ 2 * pace N b w ^ 2 := by
  have hsub (x : ℝ) (hx : x ∈ Icc (y - w / 4) (y + w / 4)) :
      x ∈ Icc (b - w / 2) (b + w / 2) :=
    ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  have h := interior_peak N (b := y) (r := w / 4) (by positivity)
    (by linarith [hy.1]) (by norm_num : (0 : ℝ) < 1 / 80) le_rfl (fun x hx ↦
      ha x (Icc_subset_Icc (by linarith) (by linarith) (hsub x hx)))
  have hl := pace_lower N (b := b) hw
  rcases h with h|⟨x,hx,hx'⟩
  · have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      ((div_le_iff₀ hw).mp hl) 2
    apply le_of_mul_le_mul_right _ (pow_pos hw 2)
    linarith only [h,h₁]
  have hd := (excess_le N (show 0 < x by linarith [hx.1,hy.1])).trans
    (full_dispersion N hw (hsub x hx))
  by_contra! hq
  have hh := pow_lt_pow_left₀ hq (by positivity) (by decide : 2 ≠ 0)
  linarith only [hx',hd,hh,show 0 ≤ pace N b w ^ 4 by positivity]

/-- The signed curvature cannot fall from its central value faster in
symmetric average than the square of the displacement times the fourth
power of the inverse width plus the measured increase of the mean action. -/
theorem second_difference {b w r : ℝ} (hw : 0 < w) (hb : w < b)
    (ha : ∀ x ∈ Icc (b - w) (b + w), A x ≤ 1 / 80)
    (hr : 0 < r) (hrw : r ≤ w / 4) :
    2 * Q b - Q (b - r) - Q (b + r) ≤ 152 * r ^ 2 * pace N b w ^ 4 := by
  have hk (x : ℝ) (hx : x ∈ Icc (b - r) (b + r)) :
      adverse N x ≤ 152 * pace N b w ^ 4 := by
    have hx' : x ∈ Icc (b - w / 4) (b + w / 4) :=
      Icc_subset_Icc (by linarith) (by linarith) hx
    have ht : 0 < x := by linarith [hx'.1]
    have hf := (excess_le N ht).trans (full_dispersion N (b := b) hw
      (Icc_subset_Icc (by linarith) (by linarith) hx'))
    have hq := pow_le_pow_left₀ (le_max_right _ _)
      (max_le (point N hw hb ha hx') (by positivity)) 2
    rw [adverse_eq N ht]
    linarith only [hf,hq]
  linarith only [shoulder N hr (by linarith) hk]

/-- A bound on A log²(A) Q at a peak from its two shoulders, with the original
signs of the two projected measurements. It holds with any choice of the
continuous slice function at each coupling. -/
theorem measured_width (g : ℝ → C((Link3D M → G), ℝ)) {b w r : ℝ}
    (hw : 0 < w) (hb : w < b) (ha : ∀ x ∈ Icc (b - w) (b + w), A x ≤ 1 / 80)
    (hr : 0 < r) (hrw : r ≤ w / 4)
    (hs : measured N g (b - r) + measured N g (b + r) ≤ measured N g b) :
    factor (A b) * Q b ≤ 152 * r ^ 2 * factor (A b) * pace N b w ^ 4 := by
  rw [measured_eq N g (by linarith : 0 < b - r),measured_eq N g (by linarith : 0 < b + r),
    measured_eq N g (by linarith : 0 < b)] at hs
  have hf : 0 ≤ factor (A b) := mul_nonneg
    (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) (sq_nonneg _)
  have h : Q b ≤ 152 * r ^ 2 * pace N b w ^ 4 := by
    linarith only [hs,second_difference N hw hb ha hr hrw]
  linarith only [mul_le_mul_of_nonneg_left h hf]

/-- Uniform exclusion of narrow positive peaks at the scale determined by
the full-box action increment. Neither a power of the side nor a separate
bound on any susceptibility occurs. -/
theorem narrow_uniform {b w r : ℝ} (hw : 0 < w) (hb : w < b)
    (ha : ∀ x ∈ Icc (b - w) (b + w), A x ≤ 1 / 80)
    (hr : 0 < r) (hrw : r ≤ w / 4) (hs : Q (b - r) + Q (b + r) ≤ Q b)
    (hscale : r * pace N b w ^ 2 ≤ 1) :
    factor (A b) * Q b ≤ 152 := by
  have h := second_difference N hw hb ha hr hrw
  have h₁ := pow_le_pow_left₀ (by positivity) hscale 2
  have h₂ : Q b ≤ 152 := by linarith only [h,hs,h₁]
  have h₃ : 0 ≤ A b := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have h₄ := ha b ⟨by linarith,by linarith⟩
  have hf : 0 ≤ factor (A b) := mul_nonneg h₃ (sq_nonneg _)
  have hf' : factor (A b) ≤ 1 := by
    rcases h₃.eq_or_lt with h₅|h₅
    · rw [factor,← h₅]
      norm_num
    exact weight_le h₅ (by linarith only [h₄])
  exact (mul_le_mul_of_nonneg_left h₂ hf).trans (by linarith only [hf'])

end
end Aperanton.WilsonSpikeWidth
