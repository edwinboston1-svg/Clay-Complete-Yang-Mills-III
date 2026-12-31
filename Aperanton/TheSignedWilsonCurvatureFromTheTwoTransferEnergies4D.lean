/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedSecondContactAndTheWilsonCovarianceAtAllCutoffs4D
import Aperanton.CurvatureLimitFromThePolynomialWilsonTransferTraces4D
import Aperanton.TheSignedWilsonCovarianceFromTheDefectOnASusceptibilityInterval4D
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Signed curvature from the two Wilson circle energies

Pass the estimates on both transfer lengths to the Wilson measure, using
concavity to pass through the cutoff limit. On the rising part of the
comparison the logarithmic slope term has favorable sign. Combine this
pointwise estimate with the real interval estimate.
-/

namespace Aperanton.WilsonCurvature

set_option autoImplicit false
noncomputable section

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.WilsonEndDisc (height)
open Aperanton.WilsonLimit (polyLog su2_log_curvature)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (card_link3D_and_plaquette3D_slice4)
open private high lower_slope from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

private theorem translate {f : ℝ → ℝ} {t v w : ℝ}
    (h1 : HasDerivAt (fun r ↦ f (t + r)) v 0)
    (h2 : HasDerivAt (deriv (fun r ↦ f (t + r))) w 0) :
    HasDerivAt f v t ∧ HasDerivAt (deriv f) w t := by
  have h {g : ℝ → ℝ} {u : ℝ} (hd : HasDerivAt (fun r ↦ g (t + r)) u 0) :
      HasDerivAt g u t := by
    have h' : HasDerivAt (fun r ↦ g (t + r)) u (t + -t) := by simpa using hd
    apply (h'.comp_add_const t (-t)).congr_of_eventuallyEq
    filter_upwards with y
    congr 1
    ring
  refine ⟨h h1,h ?_⟩
  rw [show deriv (fun r ↦ f (t + r)) = fun r ↦ deriv f (t + r) from
    funext (fun r ↦ deriv_comp_const_add f t r)] at h2
  exact h2

variable (N : ℕ) [NeZero N]

/-- The signed logarithmic second derivative at the Wilson measure,
with no restriction on the size of the defect or the sign of its slope. -/
theorem logarithmic {β : ℝ} (hb : 1 / 10 ≤ β) :
    β ^ 2 * weightedShift N β + β * slope N β ≤
      (40000 * β * (N : ℝ) ^ 4) ^ 2 * (A β (2 * N) + 1 / 2 ^ (2 * N)) := by
  have hp : 0 < β := by linarith
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h3 : 1 ≤ (N : ℝ)^3 := one_le_pow₀ hn
  have hn3 : (N : ℝ) ≤ (N : ℝ)^3 := by
    simpa using pow_le_pow_right₀ hn (show 1 ≤ 3 by decide)
  have ha := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (N : ℝ)^3)
  have he : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t < 2 :=
    Real.continuous_exp.continuousAt.tendsto.eventually
      (eventually_lt_nhds (by norm_num : Real.exp 0 < 2))
  apply su2_log_curvature N hp (by positivity)
  filter_upwards [he] with t ht
  intro k
  let L := 2000 * β * (N : ℝ)^3
  have hsize : β * Real.exp t * (2 * (2 : ℝ) + 1) * (192 * (N : ℝ)^3) +
      ((2 * (2 * N + 1) : ℕ) : ℝ) ≤ L := by
    unfold L
    push_cast
    linarith only [mul_le_mul_of_nonneg_left ht.le (by positivity : 0 ≤ β * (N : ℝ)^3),
      ha,hn,hn3,h3]
  have hN0 := NeZero.pos N
  obtain ⟨hc,hd⟩ := card_link3D_and_plaquette3D_slice4 N
  have h := WilsonHessian.polynomial SU2Group (slice4 N) su2FundRep k
    (mul_pos hp (Real.exp_pos t)) (show 2 ≤ 2 * N by omega) (L := L)
    (by
      rw [hd]
      push_cast
      have hle := (le_add_of_nonneg_right
        (Nat.cast_nonneg (α := ℝ) (2 * (2 * N + 1)))).trans hsize
      exact hle)
    (by rw [hc]; push_cast at hsize ⊢; exact hsize)
  have hs : (fun u ↦ polyAxis0Defect SU2Group su2FundRep (β * Real.exp t * Real.exp u)
      k (2 * N) (slice4 N)) = fun u ↦ polyLog N β k (t + u) := by
    funext u
    rw [polyLog,Real.exp_add,mul_assoc]
  dsimp only at h
  rw [hs] at h
  obtain ⟨v,q,hv,hq,hub⟩ := h
  have hboth := translate (f := polyLog N β k) (t := t) hv hq
  refine ⟨v,q,hboth.1,hboth.2,?_⟩
  rw [Real.exp_zero, mul_one, show 10 * (↑(2 * N) : ℝ) * L = 40000 * β * (N : ℝ)^4 by
    unfold L; push_cast; ring] at hub
  exact hub

/-- In the interior the result has one full power of the defect. -/
theorem rising {β a : ℝ} (hb : 1 / 10 ≤ β) (he : A β (2 * N) = a)
    (ha : 0 < a) (hn : height a ≤ N) (hs : 0 ≤ slope N β) :
    weightedShift N β ≤ 3200000000 * (N : ℝ)^8 * a := by
  have hp : 0 < β := by linarith
  have h2 : 1 / (2:ℝ) ^ (2 * N) ≤ a := by
    rw [← Real.log_le_log_iff (by positivity) ha, one_div, Real.log_inv, Real.log_pow]
    push_cast
    unfold height at hn
    linarith only [hn,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) N)]
  have hh := logarithmic N hb
  rw [he] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hh, mul_nonneg hp.le hs,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (40000 * β * (N : ℝ)^4))]

/-- No sign condition on the slope. -/
theorem interior {β a : ℝ} (hb : 1 / 10 ≤ β) (he : A β (2 * N) = a)
    (ha : 0 < a) (hu : a ≤ 1 / 40) (hn : height a ≤ N) :
    weightedShift N β ≤ 3200153600 * (N : ℝ)^8 * a := by
  have hp : 0 < β := by linarith
  have h2 : 1 / (2:ℝ) ^ (2 * N) ≤ a := by
    rw [← Real.log_le_log_iff (by positivity) ha, one_div, Real.log_inv, Real.log_pow]
    push_cast
    unfold height at hn
    linarith only [hn,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) N)]
  have hh := logarithmic N hb
  have hS := lower_slope N hp
  rw [he] at hh hS
  have h₀ := OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul ha.le hu
  have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 7680 * (N : ℝ)^4)
  have h₂ : -15360 * (N : ℝ)^4 * a ≤ slope N β := by linarith only [h₁,hS]
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h₃ := pow_le_pow_right₀ hn1 (show 4 ≤ 8 by decide)
  have h₄ := mul_le_mul hb h₃ (by positivity : 0 ≤ (N : ℝ)^4) hp.le
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hh, mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hp.le ha.le),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (40000 * β * (N : ℝ)^4))]

/-- Simultaneous pointwise and susceptibility interval bounds. -/
theorem weighted {β a : ℝ} (hb : 1 / 10 ≤ β) (he : A β (2 * N) = a) (ha : 0 < a)
    (hu : a ≤ 1 / 40) (ht : 8 ≤ height a) (hn : height a ≤ N) :
    factor a * weightedShift N β ≤
      min (3200153600 * ((N : ℝ)^4 * a * Real.log a)^2)
        (2 * Real.exp 10 * 10 ^ 20 *
          ((N : ℝ)^8 * a * WilsonSignedWindow.maximum N β (height a) / height a)) := by
  refine le_min ?_ (WilsonSignedWindow.weighted N hb he ha ht hn)
  have hh := mul_le_mul_of_nonneg_left (interior N hb he ha hu hn)
    (by unfold factor; positivity : 0 ≤ factor a)
  refine hh.trans_eq ?_
  unfold factor
  ring

/-- All small defects at every side N ≥ 8, without a slope restriction. -/
theorem signed (hN : 8 ≤ N) {β a : ℝ} (hb : 1 / 10 ≤ β)
    (he : A β (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40) :
    factor a * weightedShift N β ≤
      max (10 ^ 24 * factor a) (3200153600 * ((N : ℝ)^4 * a * Real.log a)^2) := by
  have hf : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  rcases le_total (N : ℝ) (height a) with hn | hn
  · refine le_trans ?_ (le_max_left _ _)
    rw [mul_comm (10 ^ 24 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (high N (by linarith) he ha hu hn hN)) hf
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left (interior N hb he ha hu hn) hf).trans_eq ?_
  unfold factor
  ring

end
end Aperanton.WilsonCurvature
