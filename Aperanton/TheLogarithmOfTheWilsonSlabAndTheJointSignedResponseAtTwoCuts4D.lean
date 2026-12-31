/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.CancellationOfSingleEndpointEnergiesInTheSignedWilsonTail4D

/-!
# The normalized slab logarithm in the signed Wilson curvature

Let p and q be the laws of two cuts N layers apart in the circles of
lengths 2N and 4N. Let r be the product of the first marginal of p
and the second marginal of q. Write v = √(r/p), d = q/p and c = exp(a/2).

Split the three-arc kernel against a one-arc row and a two-arc row.
Cauchy–Schwarz gives d ≤ c v at each pair of endpoints. E_p[v²] = 1.
The scalar inequality v log²(v) ≤ (v − 1)² then gives

    E_q[log²(v)] + E_p[(c − d/v)(1 + v²)] ≤ 2(c − 1).

After averaging the two orientations, the logarithm is an additive
endpoint field minus log K, with K the N-layer Wilson slab. The
difference of the two logarithms supplies another nonnegative term.

Use this endpoint field plus an arbitrary continuous k in the exact
reflection identity. Write m for the symmetrized conditional mean of
the centered arc and V for the symmetrized conditional variance.
The remaining interaction uses b = m − log K − k(x) − k(y) and the
symmetrized logarithm l, with all three contributions kept together

    d (b² − 2 l b) − (d − 1) (V + 2 m²).

The square of l has uniform weighted cost at most 10 throughout the
cold test. The estimate retains the signed mean of the interaction.
-/

namespace Aperanton.WilsonSlabLog

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (rows_total)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (cuts contrast integral_cuts circle circle_pos closed_square)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.WilsonCutVariance Aperanton.WilsonCutRows
open Aperanton.WilsonMixedCuts Aperanton.WilsonArcBalance
open private cut_form from
  Aperanton.CancellationOfSingleEndpointEnergiesInTheSignedWilsonTail4D
open private energy_cont from
  Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open private ratio periods from
  Aperanton.TheVarianceSharedByWilsonArcsAtOneFixedCut4D
open private read delta_cont response_cont from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "W" => su2GaugeCarrier
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * H)
local notation "P" => cons4 H M
local notation "Ω" => (Link4D P → G)
local notation "Ξ" => (Link3D M → G)
local notation "μ" => sliceHaar3D G M
local notation "i₀" => (N - 1)
local notation "i₁" => (i₀ + i₀ + 1)
local notation "slabs" => (fun b : ℝ ↦ wilsonSlab W b M)
local notation "Z" => (fun b : ℝ ↦ circle W b M)

local notation "i₂" => (3 * i₀ + 2)

private theorem kernel_pos (t : ℝ) (i : ℕ) (p : Ξ × Ξ) :
    0 < slabs t i p.1 p.2 :=
  slab_pos μ (wilsonLayer_continuous W t M) (wilsonLayer_pos W t M) i _ _

private theorem comp_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {w j : X → X → ℝ}
    (hw : Continuous (Function.uncurry w)) (hj : Continuous (Function.uncurry j))
    (hs : ∀ y z, j y z = j z y) (x y : X) :
    joinSlabs ν w j x y ^ 2 ≤ (∫ z, w x z ^ 2 ∂ν) * (∫ z, j y z ^ 2 ∂ν) := by
  have hf : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (j y) := hj.comp (continuous_const.prodMk continuous_id)
  have e : joinSlabs ν w j x y = ∫ z, w x z * j y z ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (w x z * ·) (hs z y))
  rw [e]
  simpa only [← sq] using integral_mul_sq_le ν hf hg

/-- Split the three-arc propagator into the two different rows that
will be used in the product of the marginal laws. -/
theorem three_sq (t : ℝ) (x y : Ξ) :
    slabs t i₂ x y ^ 2 ≤ row N t i₀ x * row N t i₁ y := by
  have hc := wilsonLayer_continuous W t M
  have hb : Continuous (Function.uncurry (slabs t i₀)) := continuous_slab μ hc i₀
  have hj : Continuous (Function.uncurry (slabs t i₁)) := continuous_slab μ hc i₁
  have hs (y z : Ξ) : slabs t i₁ y z = slabs t i₁ z y :=
    slab_symm μ hc (wilsonLayer_symm W t M) i₁ y z
  have e : joinSlabs μ (slabs t i₀) (slabs t i₁) = slabs t i₂ := by
    have hj' : joinSlabs μ (slabs t i₀) (slabs t i₁) = slabs t (i₀ + i₁ + 1) :=
      join_slab μ hc i₀ i₁
    rw [hj', show i₀ + i₁ + 1 = i₂ by omega]
  have h := comp_sq μ hb hj hs x y
  rw [e] at h
  exact h

/-- Product of the short and long first marginals divided by the
short joint density. -/
def independent (t : ℝ) (p : Ξ × Ξ) :=
  row N t i₀ p.1 * row N t i₁ p.2 / (Z t L * slabs t i₀ p.1 p.2 ^ 2)

theorem independent_pos (t : ℝ) (p : Ξ × Ξ) : 0 < independent N t p :=
  div_pos (mul_pos (row_pos N t _ _) (row_pos N t _ _))
    (mul_pos (circle_pos W t M L) (pow_pos (kernel_pos N t _ p) _))

theorem independent_cont (t : ℝ) : Continuous (independent N t) :=
  ((row_cont N t i₀ |>.comp continuous_fst).mul
    ((row_cont N t i₁).comp continuous_snd)).div
      (continuous_const.mul ((continuous_slab μ (wilsonLayer_continuous W t M) i₀).pow 2))
        fun p ↦ (mul_pos (circle_pos W t M L) (pow_pos (kernel_pos N t i₀ p) 2)).ne'

def scale (t : ℝ) (U : Ω) := Real.sqrt (independent N t (cuts M i₀ H U))

theorem scale_pos (t : ℝ) (U : Ω) : 0 < scale N t U :=
  Real.sqrt_pos.mpr (independent_pos N t _)

theorem scale_cont (t : ℝ) : Continuous (scale N t) :=
  ((independent_cont N t).comp ((continuous_sliceAt 0).prodMk (continuous_sliceAt _))).sqrt

theorem scale_square (t : ℝ) :
    E t P (fun U ↦ scale N t U ^ 2) = 1 := by
  have hc := wilsonLayer_continuous W t M
  have hp := circle_pos W t M H
  have hq := circle_pos W t M L
  have hb (U : Ω) : scale N t U ^ 2 = independent N t (cuts M i₀ H U) :=
    Real.sq_sqrt (independent_pos N t _).le
  simp_rw [hb]
  refine (integral_cuts W t M i₀ H (periods N).1 (independent_cont N t)).trans ?_
  have ht (p : Ξ × Ξ) : slabs t i₀ p.1 p.2 ^ 2 * independent N t p =
      row N t i₀ p.1 * row N t i₁ p.2 / Z t L := by
    have := kernel_pos N t i₀ p
    unfold independent
    field_simp
  have hr : (∫ x, row N t i₀ x ∂μ) = Z t H :=
    (rows_total μ (continuous_slab μ hc i₀)).trans
      (closed_square W t M i₀ H (periods N).1).symm
  have hs : (∫ y, row N t i₁ y ∂μ) = Z t L :=
    (rows_total μ (continuous_slab μ hc i₁)).trans
      (closed_square W t M i₁ L (periods N).2).symm
  change (∫ p : Ξ × Ξ, slabs t i₀ p.1 p.2 ^ 2 * independent N t p ∂(μ).prod μ) / Z t H = 1
  simp_rw [ht]
  rw [integral_div, integral_prod_mul (row N t i₀) (row N t i₁), hr, hs]
  field_simp

theorem density_pos (t : ℝ) (U : Ω) : 0 < 1 + delta N t U := by
  let p := cuts M i₀ H U
  rw [delta, contrast, add_comm, sub_add_cancel]
  exact mul_pos (div_pos (circle_pos W t M H) (circle_pos W t M L))
    (div_pos (kernel_pos N t i₂ p) (kernel_pos N t i₀ p))

theorem pointwise {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (U : Ω) :
    1 + delta N t U ≤ Real.exp (a / 2) * scale N t U := by
  let p := cuts M i₀ H U
  have hp := circle_pos W t M H
  have hq := circle_pos W t M L
  have hk := kernel_pos N t i₀ p
  have hc := three_sq N t p.1 p.2
  apply le_of_sq_le_sq _ (mul_pos (Real.exp_pos _) (scale_pos N t U)).le
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, ← ratio N ht he,
    delta, contrast, add_comm 1, sub_add_cancel, scale, Real.sq_sqrt (independent_pos N t _).le]
  change (Z t H / Z t L * (slabs t i₂ p.1 p.2 / slabs t i₀ p.1 p.2)) ^ 2 ≤
    Z t H ^ 2 / Z t L * (row N t i₀ p.1 * row N t i₁ p.2 / (Z t L * slabs t i₀ p.1 p.2 ^ 2))
  field_simp
  nlinarith only [hc]

private theorem log_sq {v : ℝ} (hv : 0 < v) :
    v * Real.log v ^ 2 ≤ (v - 1) ^ 2 := by
  let x := Real.log v / 2
  have hs : x ^ 2 ≤ Real.sinh x ^ 2 := by
    rcases le_total 0 x with h|h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) _
    · simpa only [Real.sinh_neg, neg_sq] using
        pow_le_pow_left₀ (neg_nonneg.mpr h) (Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)) 2
  have h : Real.log v ^ 2 ≤ 2 * Real.cosh (Real.log v) - 2 := by
    have h₂ := Real.cosh_two_mul x
    rw [show 2 * x = Real.log v by unfold x; ring] at h₂
    have h₃ := Real.cosh_sq_sub_sinh_sq x
    unfold x at *
    linarith
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hv] at h
  have hp := mul_le_mul_of_nonneg_left h hv.le
  field_simp at hp
  linarith

/-- Pointwise cost of the normalized logarithm, including the slack
in the three-arc inequality. -/
private theorem log_compare {d c v : ℝ} (hd : 0 < d) (hv : 0 < v) (h : d ≤ c * v) :
    d * Real.log v ^ 2 + (c - d / v) * (1 + v ^ 2) ≤ c * (1 + v ^ 2) - 2 * d ∧
      0 ≤ (c - d / v) * (1 + v ^ 2) := by
  refine ⟨?_, mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hv).mpr h)) (by positivity)⟩
  have h₁ := mul_le_mul_of_nonneg_left (log_sq hv) hd.le
  field_simp
  linarith only [h₁]

def density (t : ℝ) (U : Ω) := 1 + delta N t U

def slack (t a : ℝ) (U : Ω) :=
  (Real.exp (a / 2) - density N t U / scale N t U) * (1 + scale N t U ^ 2)

private theorem density_ct (t : ℝ) : Continuous (density N t) :=
  continuous_const.add (delta_cont N t)

private theorem slack_ct (t a : ℝ) : Continuous (slack N t a) :=
  (continuous_const.sub ((density_ct N t).div (scale_cont N t)
    (fun U ↦ (scale_pos N t U).ne'))).mul (continuous_const.add ((scale_cont N t).pow 2))

private theorem density_mean (t : ℝ) : E t P (density N t) = 1 := by
  have hs := continuous_charPlaq G su2FundRep
  unfold density
  rw [ymExpect4D_add G hs t P (F := fun _ ↦ 1) continuous_const (delta_cont N t),
    delta_mean, add_zero]
  exact ymExpect4D_const G hs t P _

theorem scale_log_ct (t : ℝ) : Continuous (fun U ↦ Real.log (scale N t U)) :=
  (scale_cont N t).log fun U ↦ (scale_pos N t U).ne'

theorem logarithm {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) :
    E t P (fun U ↦ density N t U * Real.log (scale N t U) ^ 2) + E t P (slack N t a) ≤
      2 * (Real.exp (a / 2) - 1) ∧ 0 ≤ E t P (slack N t a) := by
  have hs := continuous_charPlaq G su2FundRep
  have hm (U : Ω) := log_compare (density_pos N t U) (scale_pos N t U) (pointwise N ht he U)
  have hg : Continuous (fun U ↦ density N t U * Real.log (scale N t U) ^ 2) :=
    (density_ct N t).mul ((scale_log_ct N t).pow 2)
  have hh : Continuous (fun U ↦ 1 + scale N t U ^ 2) :=
    continuous_const.add ((scale_cont N t).pow 2)
  have hc := slack_ct N t a
  have hd : Continuous (fun U ↦ 2 * density N t U) := continuous_const.mul (density_ct N t)
  refine ⟨?_, ymExpect4D_nonneg G hs t P (fun U ↦ (hm U).2)⟩
  rw [← ymExpect4D_add G hs t P hg hc]
  have hm' : Continuous (fun U ↦ Real.exp (a / 2) * (1 + scale N t U ^ 2)) :=
    continuous_const.mul hh
  refine (ymExpect4D_mono G hs t P
    (F' := fun U ↦ Real.exp (a / 2) * (1 + scale N t U ^ 2) - 2 * density N t U)
    (hg.add hc) (hm'.sub hd) (fun U ↦ (hm U).1)).trans ?_
  rw [ymExpect4D_sub G hs t P (F := fun U ↦ Real.exp (a / 2) * (1 + scale N t U ^ 2))
    (continuous_const.mul hh) hd,
    ymExpect4D_const_mul, ymExpect4D_const_mul,
    ymExpect4D_add G hs t P (F := fun _ ↦ 1) (F' := fun U ↦ scale N t U ^ 2)
      continuous_const ((scale_cont N t).pow 2),
    scale_square, density_mean, ymExpect4D_const G hs]
  exact le_of_eq (by ring)

/-- The additive contribution from the two distinct row laws. -/
def endField (t : ℝ) (x : Ξ) :=
  (Real.log (row N t i₀ x) + Real.log (row N t i₁ x) - Real.log (Z t L)) / 4

theorem endField_cont (t : ℝ) : Continuous (endField N t) :=
  ((((row_cont N t i₀).log (fun x ↦ (row_pos N t i₀ x).ne')).add
    ((row_cont N t i₁).log (fun x ↦ (row_pos N t i₁ x).ne'))).sub continuous_const).div_const 4

def angular (t : ℝ) (U : Ω) :=
  (Real.log (scale N t U) + Real.log (scale N t (turn N U))) / 2

theorem angular_eq (t : ℝ) (U : Ω) :
    let x := leftCut N U
    let y := leftCut N (turn N U)
    angular N t U = endField N t x + endField N t y - Real.log (slabs t i₀ x y) := by
  have h (V : Ω) : Real.log (scale N t V) =
      (Real.log (row N t i₀ (leftCut N V)) + Real.log (row N t i₁ (leftCut N (turn N V))) -
        (Real.log (Z t L) + 2 * Real.log (slabs t i₀ (leftCut N V) (leftCut N (turn N V))))) /
          2 := by
    rw [scale, Real.log_sqrt (independent_pos N t _).le, cut_form, independent]
    have hz := (circle_pos W t M L).ne'
    have hk := (kernel_pos N t i₀ (leftCut N V, leftCut N (turn N V))).ne'
    have ha := (row_pos N t i₀ (leftCut N V)).ne'
    have hb := (row_pos N t i₁ (leftCut N (turn N V))).ne'
    rw [Real.log_div (mul_ne_zero ha hb) (mul_ne_zero hz (pow_ne_zero 2 hk)),
      Real.log_mul ha hb, Real.log_mul hz (pow_ne_zero 2 hk), Real.log_pow]
    norm_num
  have hs : slabs t i₀ (leftCut N (turn N U)) (leftCut N U) =
      slabs t i₀ (leftCut N U) (leftCut N (turn N U)) :=
    slab_symm μ (wilsonLayer_continuous W t M) (wilsonLayer_symm W t M)
    i₀ (leftCut N (turn N U)) (leftCut N U)
  dsimp only
  rw [angular, h, h, back, hs]
  unfold endField
  ring

def rowLoss (t : ℝ) (U : Ω) :=
  density N t U * ((Real.log (scale N t U) - Real.log (scale N t (turn N U))) / 2) ^ 2

private theorem angular_ct (t : ℝ) : Continuous (angular N t) :=
  ((scale_log_ct N t).add ((scale_log_ct N t).comp (turn_cont N))).div_const 2

private theorem density_turn (t : ℝ) (U : Ω) : density N t (turn N U) = density N t U := by
  rw [density, delta_turn, density]

private theorem rowLoss_ct (t : ℝ) : Continuous (rowLoss N t) :=
  (density_ct N t).mul ((((scale_log_ct N t).sub
    ((scale_log_ct N t).comp (turn_cont N))).div_const 2).pow 2)

/-- The logarithm of the actual N-layer kernel after the additive
endpoint terms are removed. Both losses on the left are nonnegative. -/
theorem angular_le {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) :
    E t P (fun U ↦ density N t U * angular N t U ^ 2) + E t P (rowLoss N t) +
      E t P (slack N t a) ≤ 2 * (Real.exp (a / 2) - 1) := by
  let b : C(Ω, ℝ) := ⟨fun U ↦ density N t U * Real.log (scale N t U) ^ 2,
    (density_ct N t).mul ((scale_log_ct N t).pow 2)⟩
  let c : C(Ω, ℝ) := ⟨fun U ↦ b (turn N U), b.continuous.comp (turn_cont N)⟩
  let j : C(Ω, ℝ) := ⟨fun U ↦ density N t U * angular N t U ^ 2,
    (density_ct N t).mul ((angular_ct N t).pow 2)⟩
  let k : C(Ω, ℝ) := ⟨rowLoss N t, rowLoss_ct N t⟩
  have hc : read N t H c = read N t H b := turn_mean N t b
  have e : j + k = (1 / 2 : ℝ) • (b + c) := by
    ext U
    change density N t U * angular N t U ^ 2 + rowLoss N t U =
      1 / 2 * (density N t U * Real.log (scale N t U) ^ 2 +
        density N t (turn N U) * Real.log (scale N t (turn N U)) ^ 2)
    rw [density_turn]
    unfold angular rowLoss
    ring
  have h := congrArg (read N t H) e
  rw [map_add, map_smul, map_add, smul_eq_mul, hc] at h
  have hv : read N t H b + E t P (slack N t a) ≤ _ := (logarithm N ht he).1
  change read N t H j + read N t H k + E t P (slack N t a) ≤ _
  linarith only [hv, h]

open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.WilsonSmallSlope (factor)

def mid (t : ℝ) (U : Ω) := (reading N t U + reading N t (turn N U)) / 2

def field (t : ℝ) (k : Ξ → ℝ) (x : Ξ) := endField N t x + k x

def drift (t : ℝ) (k : Ξ → ℝ) (U : Ω) :=
  mid N t U - field N t k (leftCut N U) - field N t k (leftCut N (turn N U)) +
    angular N t U

theorem drift_eq (t : ℝ) (k : Ξ → ℝ) (U : Ω) :
    let x := leftCut N U
    let y := leftCut N (turn N U)
    drift N t k U = mid N t U - Real.log (slabs t i₀ x y) - k x - k y := by
  dsimp only
  rw [drift, angular_eq]
  unfold field
  ring

def second (t : ℝ) (U : Ω) :=
  (fluctuation N t U + fluctuation N t (turn N U)) / 2 + 2 * mid N t U ^ 2

/-- Retain the cross term with the logarithm and the sign of the
whole second response, for every size and every value at the cuts. -/
def coupled (t : ℝ) (k : Ξ → ℝ) (U : Ω) :=
  density N t U * (drift N t k U ^ 2 - 2 * angular N t U * drift N t k U) -
    delta N t U * second N t U

private def net (t : ℝ) (k : Ξ → ℝ) (U : Ω) :=
  density N t U * energy N t (field N t k) U - delta N t U * response N t U

private theorem contact_value (t : ℝ) (U : Ω) :
    response N t U = fluctuation N t U + 2 * reading N t U ^ 2 := by
  have h := contact_eq N t U
  rw [contactRest, energy_zero] at h
  linarith only [h]

private theorem net_eq (t : ℝ) (k : Ξ → ℝ) (U : Ω) :
    (net N t k U + net N t k (turn N U)) / 2 - gap N t U / 2 =
      density N t U * angular N t U ^ 2 + coupled N t k U -
        density N t U * gap N t U / 4 := by
  have hs (V : Ω) : energy N t (field N t k) V =
      (reading N t V - field N t k (leftCut N V) - field N t k (leftCut N (turn N V))) ^ 2 :=
    by rw [energy, reading_form, cut_form]
  rw [net, net, hs, hs, back, density_turn, delta_turn, contact_value, contact_value]
  unfold coupled second drift mid density gap
  ring

private theorem field_ct (t : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    Continuous (field N t k) := (endField_cont N t).add hk

private theorem mid_ct (t : ℝ) : Continuous (mid N t) :=
  ((reading_ct N t).add ((reading_ct N t).comp (turn_cont N))).div_const 2

private theorem coupled_ct (t : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    Continuous (coupled N t k) := by
  have h : Continuous (fun U ↦ field N t k (leftCut N U)) :=
    (field_ct N t hk).comp (continuous_sliceAt _)
  have hb : Continuous (drift N t k) :=
    (((mid_ct N t).sub h).sub (h.comp (turn_cont N))).add (angular_ct N t)
  have hv := fluctuation_cont N t
  have hs : Continuous (second N t) :=
    ((hv.add (hv.comp (turn_cont N))).div_const 2).add (continuous_const.mul ((mid_ct N t).pow 2))
  exact ((density_ct N t).mul ((hb.pow 2).sub
    ((continuous_const.mul (angular_ct N t)).mul hb))).sub ((delta_cont N t).mul hs)

private theorem net_ct (t : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    Continuous (net N t k) :=
  ((density_ct N t).mul (energy_cont N t (field_ct N t hk))).sub
    ((delta_cont N t).mul (response_cont N t))

private theorem net_balance (t : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    E t P (net N t k) = balance N t (field N t k) := by
  let e : C(Ω, ℝ) := ⟨energy N t (field N t k), energy_cont N t (field_ct N t hk)⟩
  let d : C(Ω, ℝ) := ⟨delta N t, delta_cont N t⟩
  let r : C(Ω, ℝ) := ⟨response N t, response_cont N t⟩
  have h : net N t k = ⇑(e - d * (r - e)) := by
    funext U
    change (1 + d U) * e U - d U * r U = e U - d U * (r U - e U)
    ring
  rw [h]
  exact map_sub (read N t H) e (d * (r - e))

theorem coupling_identity {t : ℝ} (ht : 0 < t) {k : Ξ → ℝ} (hk : Continuous k) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) +
      4 * (oppositePair N t 0 + oppositePair N t 1) + surplus N t (field N t k) +
      E t P (fun U ↦ density N t U * gap N t U) =
    4 * (E t P (fun U ↦ density N t U * angular N t U ^ 2) + E t P (coupled N t k)) := by
  let p : C(Ω, ℝ) := ⟨net N t k, net_ct N t hk⟩
  let q : C(Ω, ℝ) := ⟨fun U ↦ p (turn N U), p.continuous.comp (turn_cont N)⟩
  let g : C(Ω, ℝ) := ⟨gap N t,
    ((reading_ct N t).sub ((reading_ct N t).comp (turn_cont N))).pow 2⟩
  let d : C(Ω, ℝ) := ⟨density N t, density_ct N t⟩
  let u : C(Ω, ℝ) := ⟨fun U ↦ density N t U * angular N t U ^ 2,
    (density_ct N t).mul ((angular_ct N t).pow 2)⟩
  let v : C(Ω, ℝ) := ⟨coupled N t k, coupled_ct N t hk⟩
  have hq : read N t H q = read N t H p := turn_mean N t p
  have hp : read N t H p = balance N t (field N t k) := net_balance N t hk
  have hz : (1 / 2 : ℝ) • (p + q) - (1 / 2 : ℝ) • g =
      u + v - (1 / 4 : ℝ) • (d * g) := by
    ext U
    change 1 / 2 * (p U + q U) - 1 / 2 * g U = u U + v U - 1 / 4 * (d U * g U)
    rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div]
    exact net_eq N t k U
  have h := congrArg (read N t H) hz
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hq, hp] at h
  have hf := short_identity N ht (field_ct N t hk)
  rw [overlap_eq] at hf
  change _ + (2 * read N t H g + _) + _ = _ at hf
  change _ + read N t H (d * g) = 4 * (read N t H u + read N t H v)
  linarith only [h, hf]

/-- All the nonnegative terms in this inequality come from the two
physical circles. No bound on a conditional response enters. -/
theorem signed {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    {k : Ξ → ℝ} (hk : Continuous k) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) +
      4 * (oppositePair N t 0 + oppositePair N t 1) + surplus N t (field N t k) +
      E t P (fun U ↦ density N t U * gap N t U) +
      4 * (E t P (rowLoss N t) + E t P (slack N t a)) ≤
    8 * (Real.exp (a / 2) - 1) + 4 * E t P (coupled N t k) := by
  linarith only [coupling_identity N ht hk, angular_le N ht.le he]

private theorem exp_small {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 80) :
    Real.exp (a / 2) - 1 ≤ a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a / 2)))
    (Real.exp_pos (a / 2)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < -(a / 2) + 1 by linarith)
  nlinarith only [h, mul_nonneg ha.le (show 0 ≤ 1 - a by linarith)]

theorem weighted_cost {t a : ℝ} (ht : 1 / 10 ≤ t) (ha : 0 < a) (hu : a ≤ 1 / 80) :
    factor a / t ^ 2 * (8 * (Real.exp (a / 2) - 1)) ≤ 10 := by
  have hb : 0 < t := by linarith
  have hf := WilsonSmallSlope.factor_pos ha (by linarith)
  have hw : factor a ≤ 1 :=
    CurvatureOfTheSwapDefectThroughThePinnedBlock4D.mul_log_sq_le_one ha (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hb)]
  have h := mul_le_mul_of_nonneg_left (exp_small ha hu) hf.le
  have hm := mul_le_mul_of_nonneg_right hw ha.le
  nlinarith only [h, hm, hu, ht, sq_nonneg (t - 1 / 10)]

theorem weighted_signed (hn : 2 ≤ N) {t a : ℝ} (ht : 1 / 10 ≤ t)
    (he : A t H = a) (ha : 0 < a) (hu : a ≤ 1 / 80)
    {k : Ξ → ℝ} (hk : Continuous k) :
    factor a * (weightedShift N t + slope N t ^ 2 / 2) ≤
      10 + 4 * (factor a / t ^ 2) * E t P (coupled N t k) := by
  have hp : 0 < t := by linarith
  have hf := WilsonSmallSlope.factor_pos ha (by linarith)
  have hs := continuous_charPlaq G su2FundRep
  have hg : 0 ≤ E t P (fun U ↦ density N t U * gap N t U) :=
    ymExpect4D_nonneg G hs t P (fun U ↦ mul_nonneg (density_pos N t U).le (sq_nonneg _))
  have hr : 0 ≤ E t P (rowLoss N t) :=
    ymExpect4D_nonneg G hs t P (fun U ↦ mul_nonneg (density_pos N t U).le (sq_nonneg _))
  have hv : t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) ≤
      8 * (Real.exp (a / 2) - 1) + 4 * E t P (coupled N t k) := by
    have ho (i : ℕ) : 0 ≤ oppositePair N t i := opposite N t hp.le hn i
    linarith only [signed N hp he hk, ho 0, ho 1,
      surplus_nonneg N t (field_ct N t hk), hg, hr, (logarithm N hp.le he).2]
  have h := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ factor a / t ^ 2)
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')] at h
  linarith only [h, weighted_cost ht ha hu]

end
end Aperanton.WilsonSlabLog
