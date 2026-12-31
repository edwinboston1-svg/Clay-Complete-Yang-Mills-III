/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.TheLogarithmOfTheWilsonSlabAndTheJointSignedResponseAtTwoCuts4D

/-!
# One open slab in the signed Wilson curvature test

Write p and q for the laws of the cuts N layers apart in the short
and long circles. Let K be the N-layer kernel and R its squared row
norm. Replace the second marginal of the comparison by the short
marginal as well. The result is a pointwise bound

    d = q/p ≤ exp(3a/4) w,    w = √(R(x) R(y) / Z_short) / K(x,y).

The weight w p contains one copy of K with separate endpoint weights.
Its mass is at most one and the mass deficit is E_p[(w−1)²]/2.

Let m and V be the conditional mean and variance of the centered arc,
each averaged over the two orientations. With H = h(x)+h(y) put

    B = E_p[V + 2m²] − V − (m + H)² + 2H².

The signed identity gives 4 E_q B after including the reflection
terms. Apply the pointwise estimate only to the nonnegative part of
B+r. This keeps every positive value of B at full strength for r ≥ 0.
The open mean retains the mass deficit with coefficient −r. At
r = t² / (a² log² a) the cost of this replacement in the weighted
upper bound is at most four, for all t > 0 and 0 < a ≤ 1/80.
-/

namespace Aperanton.WilsonOpenTest

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (rows_total)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (cuts integral_cuts circle circle_pos closed_square)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.WilsonCutVariance Aperanton.WilsonCutRows
open Aperanton.WilsonMixedCuts Aperanton.WilsonArcBalance
open private cut_form from
  Aperanton.CancellationOfSingleEndpointEnergiesInTheSignedWilsonTail4D
open Aperanton.WilsonSlabLog
open private density_mean density_ct field_ct mid_ct kernel_pos coupled_ct angular_ct from
  Aperanton.TheLogarithmOfTheWilsonSlabAndTheJointSignedResponseAtTwoCuts4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open private periods from
  Aperanton.TheVarianceSharedByWilsonArcsAtOneFixedCut4D
open private read from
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

/-- Density of a single slab with endpoint factors given by
the square roots of the two short row energies, relative to two slabs. -/
def kernelRatio (t : ℝ) (p : Ξ × Ξ) :=
  Real.sqrt (row N t i₀ p.1 * row N t i₀ p.2 / Z t H) / slabs t i₀ p.1 p.2

def bridge (t : ℝ) (U : Ω) := kernelRatio N t (cuts M i₀ H U)

theorem kernelRatio_ct (t : ℝ) : Continuous (kernelRatio N t) :=
  ((((row_cont N t i₀).comp continuous_fst).mul
    ((row_cont N t i₀).comp continuous_snd)).div_const (Z t H)).sqrt.div
      (continuous_slab μ (wilsonLayer_continuous W t M) i₀)
        (fun p ↦ (kernel_pos N t i₀ p).ne')

theorem bridge_ct (t : ℝ) : Continuous (bridge N t) :=
  (kernelRatio_ct N t).comp ((continuous_sliceAt 0).prodMk (continuous_sliceAt _))

theorem bridge_pos (t : ℝ) (U : Ω) : 0 < bridge N t U :=
  div_pos (Real.sqrt_pos.mpr (div_pos (mul_pos (row_pos N t _ _) (row_pos N t _ _))
    (circle_pos W t M H))) (kernel_pos N t i₀ _)

theorem open_integral (t : ℝ) {g : Ξ × Ξ → ℝ} (hg : Continuous g) :
    E t P (fun U ↦ bridge N t U * g (cuts M i₀ H U)) =
      (∫ p : Ξ × Ξ, slabs t i₀ p.1 p.2 *
        Real.sqrt (row N t i₀ p.1 * row N t i₀ p.2 / Z t H) * g p ∂(μ).prod μ) / Z t H := by
  refine (integral_cuts W t M i₀ H (periods N).1
    (F := fun p ↦ kernelRatio N t p * g p) ((kernelRatio_ct N t).mul hg)).trans ?_
  refine congrArg (· / Z t H) (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
  have := kernel_pos N t i₀ p
  dsimp only [kernelRatio]
  field_simp

theorem bridge_square (t : ℝ) : E t P (fun U ↦ bridge N t U ^ 2) = 1 := by
  have hp := circle_pos W t M H
  have hr : (∫ x, row N t i₀ x ∂μ) = Z t H :=
    (rows_total μ (continuous_slab μ (wilsonLayer_continuous W t M) i₀)).trans
      (closed_square W t M i₀ H (periods N).1).symm
  refine (integral_cuts W t M i₀ H (periods N).1
    (F := fun p ↦ kernelRatio N t p ^ 2) ((kernelRatio_ct N t).pow 2)).trans ?_
  have hx (p : Ξ × Ξ) : slabs t i₀ p.1 p.2 ^ 2 * kernelRatio N t p ^ 2 =
      row N t i₀ p.1 * row N t i₀ p.2 / Z t H := by
    have := kernel_pos N t i₀ p
    have hy := div_pos (mul_pos (row_pos N t i₀ p.1) (row_pos N t i₀ p.2)) hp
    rw [kernelRatio, div_pow, Real.sq_sqrt hy.le]
    field_simp
  change (∫ p : Ξ × Ξ, slabs t i₀ p.1 p.2 ^ 2 * kernelRatio N t p ^ 2 ∂(μ).prod μ) / Z t H = 1
  simp_rw [hx]
  rw [integral_div, integral_prod_mul (row N t i₀) (row N t i₀), hr]
  field_simp

theorem bridge_deficit (t : ℝ) :
    1 - E t P (bridge N t) = E t P (fun U ↦ (bridge N t U - 1) ^ 2) / 2 := by
  let b : C(Ω, ℝ) := ⟨bridge N t, bridge_ct N t⟩
  have ho : read N t H 1 = 1 :=
    ymExpect4D_const G (continuous_charPlaq G su2FundRep) t P 1
  have hb : read N t H (b ^ 2) = 1 := bridge_square N t
  have eq : (b - 1) ^ 2 = b ^ 2 - (2 : ℝ) • b + 1 := by
    ext U
    change (b U - 1) ^ 2 = b U ^ 2 - 2 * b U + 1
    ring
  change 1 - read N t H b = read N t H ((b - 1) ^ 2) / 2
  rw [eq, map_add, map_sub, map_smul, smul_eq_mul, ho, hb]
  ring

theorem bridge_mass (t : ℝ) : E t P (bridge N t) ≤ 1 := by
  have h := ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t P
    (F := fun U ↦ (bridge N t U - 1) ^ 2) (fun U ↦ sq_nonneg _)
  linarith only [bridge_deficit N t, h]

private theorem change_law (t : ℝ) (U : Ω) :
    scale N t U ^ 2 = bridge N t U ^ 2 *
      (1 + shift N t (cuts M i₀ H U).2) := by
  let p := cuts M i₀ H U
  have hk := kernel_pos N t i₀ p
  have hp := circle_pos W t M H
  have hq := circle_pos W t M L
  have hr := row_pos N t i₀ p.2
  have hy := div_pos (mul_pos (row_pos N t i₀ p.1) hr) hp
  change Real.sqrt (independent N t p) ^ 2 =
    kernelRatio N t p ^ 2 * (1 + shift N t p.2)
  rw [Real.sq_sqrt (independent_pos N t p).le, kernelRatio, div_pow, Real.sq_sqrt hy.le,
    shift, add_comm 1, sub_add_cancel, independent]
  field_simp

/-- The same short row occurs at both ends. -/
theorem bridge_dominates {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (U : Ω) :
    density N t U ≤ Real.exp (3 * a / 4) * bridge N t U := by
  have hv : 1 + shift N t (cuts M i₀ H U).2 ≤ Real.exp (a / 2) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [sq (Real.exp _), ← Real.exp_add, add_halves]
    exact shift_square N ht he _
  have hx : scale N t U ≤ Real.exp (a / 4) * bridge N t U := by
    apply le_of_sq_le_sq _ (mul_pos (Real.exp_pos _) (bridge_pos N t U)).le
    rw [change_law, mul_pow, sq (Real.exp _), ← Real.exp_add,
      show a / 4 + a / 4 = a / 2 by ring, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  refine (pointwise N ht he U).trans ?_
  rw [show 3 * a / 4 = a / 2 + a / 4 by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le

def ends (h : Ξ → ℝ) (U : Ω) :=
  h (leftCut N U) + h (leftCut N (turn N U))

def variance (t : ℝ) (U : Ω) :=
  (fluctuation N t U + fluctuation N t (turn N U)) / 2

/-- Center the contact before changing the law. The score and its two
endpoint fields now occur inside a negative square. -/
def deficit (t : ℝ) (h : Ξ → ℝ) (U : Ω) :=
  E t P (second N t) - variance N t U - (mid N t U + ends N h U) ^ 2 + 2 * ends N h U ^ 2

theorem deficit_eq (t : ℝ) (h : Ξ → ℝ) (U : Ω) :
    deficit N t h U = (mid N t U - ends N h U) ^ 2 -
      (second N t U - E t P (second N t)) := by
  unfold deficit variance second
  ring

private theorem second_ct (t : ℝ) : Continuous (second N t) := by
  have hv := fluctuation_cont N t
  exact ((hv.add (hv.comp (turn_cont N))).div_const 2).add
    (continuous_const.mul ((mid_ct N t).pow 2))

theorem deficit_ct (t : ℝ) {h : Ξ → ℝ} (hh : Continuous h) :
    Continuous (deficit N t h) := by
  have hc : Continuous (fun U ↦ h (leftCut N U)) := hh.comp (continuous_sliceAt _)
  have he : Continuous (ends N h) := hc.add (hc.comp (turn_cont N))
  rw [show deficit N t h = fun U ↦ (mid N t U - ends N h U) ^ 2 -
      (second N t U - E t P (second N t)) from funext (deficit_eq N t h)]
  exact (((mid_ct N t).sub he).pow 2).sub ((second_ct N t).sub continuous_const)

private theorem centred (t : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    E t P (fun U ↦ density N t U * deficit N t (field N t k) U) =
      E t P (fun U ↦ density N t U * angular N t U ^ 2) + E t P (coupled N t k) := by
  let d : C(Ω, ℝ) := ⟨density N t, density_ct N t⟩
  let z : C(Ω, ℝ) := ⟨second N t, second_ct N t⟩
  let r : C(Ω, ℝ) := ⟨deficit N t (field N t k), deficit_ct N t (field_ct N t hk)⟩
  let u : C(Ω, ℝ) := ⟨fun U ↦ density N t U * angular N t U ^ 2,
    (density_ct N t).mul ((angular_ct N t).pow 2)⟩
  let v : C(Ω, ℝ) := ⟨coupled N t k, coupled_ct N t hk⟩
  have hd : read N t H d = 1 := density_mean N t
  have e : d * r = u + v + read N t H z • d - z := by
    ext U
    change density N t U * deficit N t (field N t k) U =
      density N t U * angular N t U ^ 2 + coupled N t k U +
        E t P (second N t) * density N t U - second N t U
    rw [deficit_eq]
    unfold coupled drift ends density
    ring
  change read N t H (d * r) = read N t H u + read N t H v
  rw [e, map_sub, map_add, map_add, map_smul, smul_eq_mul, hd]
  ring

theorem signed_identity_at_field {t : ℝ} (ht : 0 < t) {h : Ξ → ℝ} (hh : Continuous h) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) +
      4 * (oppositePair N t 0 + oppositePair N t 1) + surplus N t h +
      E t P (fun U ↦ density N t U * gap N t U) =
      4 * E t P (fun U ↦ density N t U * deficit N t h U) := by
  let k := fun x ↦ h x - endField N t x
  have hk : Continuous k := hh.sub (endField_cont N t)
  have e : field N t k = h := by
    funext x
    unfold field k
    ring
  have hv := coupling_identity N ht hk
  rw [← centred N t hk, e] at hv
  exact hv

/-- Signed open-slab mean. The lower truncation applies after
combining the two responses. For r ≥ 0 all positive values are kept. -/
def openMean (t : ℝ) (h : Ξ → ℝ) (r : ℝ) :=
  E t P (fun U ↦ bridge N t U * max (deficit N t h U) (-r)) -
    r * (1 - E t P (bridge N t))

/-- For every lower truncation, the cost is at most its magnitude
times the excess mass of the dominating law. -/
theorem change_upper {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) {h : Ξ → ℝ}
    (hh : Continuous h) (r : ℝ) :
    E t P (fun U ↦ density N t U * deficit N t h U) ≤
      Real.exp (3 * a / 4) * openMean N t h r + (Real.exp (3 * a / 4) - 1) * r := by
  let c := Real.exp (3 * a / 4)
  let b : C(Ω, ℝ) := ⟨bridge N t, bridge_ct N t⟩
  let d : C(Ω, ℝ) := ⟨density N t, density_ct N t⟩
  let z : C(Ω, ℝ) := ⟨deficit N t h, deficit_ct N t hh⟩
  let f : C(Ω, ℝ) := ⟨fun U ↦ max (z U) (-r), z.continuous.max continuous_const⟩
  have hv : read N t H (d * z) ≤
      read N t H (c • (b * f) + r • (c • b - d)) := by
    refine ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t P
      (d * z).continuous (c • (b * f) + r • (c • b - d)).continuous ?_
    intro U
    have h₁ : d U ≤ c * b U := bridge_dominates N ht he U
    have h₂ : 0 ≤ d U := (density_pos N t U).le
    have h₃ : z U ≤ f U := le_max_left _ _
    have hf : -r ≤ f U := le_max_right _ _
    have h₄ : 0 ≤ f U + r := by linarith only [hf]
    change d U * z U ≤ c * (b U * f U) + r * (c * b U - d U)
    linarith only [mul_le_mul_of_nonneg_right h₁ h₄, mul_le_mul_of_nonneg_left h₃ h₂]
  have hd : read N t H d = 1 := density_mean N t
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hd] at hv
  change read N t H (d * z) ≤ c * (read N t H (b * f) - r * (1 - read N t H b)) +
    (c - 1) * r
  linarith only [hv]

theorem open_estimate {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    {h : Ξ → ℝ} (hh : Continuous h) (r : ℝ) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) +
      4 * (oppositePair N t 0 + oppositePair N t 1) + surplus N t h +
      E t P (fun U ↦ density N t U * gap N t U) ≤
      4 * (Real.exp (3 * a / 4) * openMean N t h r + (Real.exp (3 * a / 4) - 1) * r) := by
  rw [signed_identity_at_field N ht hh]
  exact mul_le_mul_of_nonneg_left (change_upper N ht.le he hh r) (by norm_num)

def depth (t a : ℝ) := t ^ 2 / (a * factor a)

private theorem excess_cost {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hu : a ≤ 1 / 80) :
    factor a / t ^ 2 * ((Real.exp (3 * a / 4) - 1) * depth t a) ≤ 1 := by
  have hf := WilsonSmallSlope.factor_pos ha (by linarith)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(3 * a / 4)))
    (Real.exp_pos (3 * a / 4)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hh : Real.exp (3 * a / 4) - 1 ≤ a := by
    apply le_of_mul_le_mul_left _ (show 0 < -(3 * a / 4) + 1 by linarith)
    nlinarith only [h, mul_nonneg ha.le (show 0 ≤ 1 / 4 - 3 * a / 4 by linarith)]
  unfold depth
  field_simp
  linarith only [hh]

/-- The error in using one open slab is at most four in the weighted
test, even when the favorable response has no pointwise upper bound. -/
theorem weighted_open (hn : 2 ≤ N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (hu : a ≤ 1 / 80) {h : Ξ → ℝ} (hh : Continuous h) :
    factor a * (weightedShift N t + slope N t ^ 2 / 2) ≤
      4 + 4 * (factor a / t ^ 2) * Real.exp (3 * a / 4) * openMean N t h (depth t a) := by
  have hf := WilsonSmallSlope.factor_pos ha (by linarith)
  have ho (i : ℕ) : 0 ≤ oppositePair N t i := opposite N t ht.le hn i
  have hg : 0 ≤ E t P (fun U ↦ density N t U * gap N t U) :=
    ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t P
      (fun U ↦ mul_nonneg (density_pos N t U).le (sq_nonneg _))
  have hv : t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) ≤
      4 * (Real.exp (3 * a / 4) * openMean N t h (depth t a) +
        (Real.exp (3 * a / 4) - 1) * depth t a) := by
    linarith only [open_estimate N ht he hh (depth t a), ho 0, ho 1,
      surplus_nonneg N t hh, hg]
  have hx := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ factor a / t ^ 2)
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')] at hx
  linarith only [hx, excess_cost ht ha hu]

end
end Aperanton.WilsonOpenTest
