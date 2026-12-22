/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D

/-!
# The signed comparison after a polynomial change of interaction

Keep the exact density of retained links at a coupling a. Multiply
it at every cover link by the exponential of the negative upper
polynomial for the change from a to b. This defines a positive
integral involving only the retained fields and one finite polynomial
per star.

The local error may be large at individual fields. Use its sign and
the logarithmic inequality at the exact endpoint b to charge it to
the mean of a high power under the Wilson measure at b. No lower
bound on the probability of the change of measure is required.
Cancel the full bulk term between the two volumes before taking
absolute values.
-/

namespace Aperanton.TheFullPeriodicWilsonRatioWithAPolynomialChangeOfInteraction4D

open Finset hiding box
open MeasureTheory Set
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2OneLinkSharpRow4D (continuous_chi)
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (at_real radius radius_range radius_cont)
open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D
  (bulk_identity cover_count)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (half_side full_side half_even full_even real_factor J J_pos)
open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
  (stars box box_mul)
open Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
  (two_costs allowance margin margin_pos priceBound uniform_cost sizes speed_positive major)
open Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D
  (action upper upper_cont interaction_bounds)
open Aperanton.HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D
  (power power_cont box_power degree)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor tailCost)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

section Change

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem total_pos {f : Y → ℝ} (hc : Continuous f) (hp : ∀ y, 0 < f y) :
    0 < ∫ y, f y ∂μ := by
  refine (integral_pos_iff_support_of_nonneg (fun y ↦ (hp y).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun y ↦ (hp y).ne',
    measure_univ]
  exact zero_lt_one

theorem tangent {x y u v c p : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : Real.log x - Real.log y ≤ c + p) :
    (1 + (Real.log u - Real.log v - c)) * x - x * p ≤ u / v * y := by
  have he := Real.log_le_sub_one_of_pos (div_pos (mul_pos (div_pos hu hv) hy) hx)
  rw [Real.log_div (by positivity) hx.ne', Real.log_mul (by positivity) hy.ne',
    Real.log_div hu.ne' hv.ne'] at he
  rw [← div_le_div_iff_of_pos_right hx]
  rw [sub_div, mul_div_cancel_right₀ _ hx.ne',mul_div_cancel_left₀ _ hx.ne']
  linarith only [he,h]

theorem signed_log {f g p : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : Continuous p) (hf' : ∀ y, 0 < f y) (hg' : ∀ y, 0 < g y)
    {c : ℝ} (h : ∀ y, Real.log (f y) - Real.log (g y) ∈ Icc c (c + p y)) :
    Real.log (∫ y, f y ∂μ) - Real.log (∫ y, g y ∂μ) - c ∈
      Icc (0 : ℝ) ((∫ y, f y * p y ∂μ) / ∫ y, f y ∂μ) := by
  let u := ∫ y, f y ∂μ
  let v := ∫ y, g y ∂μ
  have hu : 0 < u := total_pos μ hf hf'
  have hv : 0 < v := total_pos μ hg hg'
  have hi {k : Y → ℝ} (hk : Continuous k) : Integrable k μ :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · have hfg (y : Y) : Real.exp c * g y ≤ f y := by
      apply (Real.log_le_log_iff (by have := hg' y; positivity) (hf' y)).mp
      rw [Real.log_mul (Real.exp_pos _).ne' (hg' y).ne',Real.log_exp]
      linarith only [(h y).1]
    have h' := integral_mono (hi (continuous_const.mul hg)) (hi hf) hfg
    simp only [Pi.mul_apply,integral_const_mul] at h'
    have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hv) h'
    rw [Real.log_mul (Real.exp_pos _).ne' hv.ne',Real.log_exp] at hl
    exact sub_nonneg.mpr (le_sub_iff_add_le.mpr hl)
  · let d := Real.log u - Real.log v - c
    have hi' : Integrable (fun y ↦ (1 + d) * f y - f y * p y) μ :=
      hi ((continuous_const.mul hf).sub (hf.mul hp))
    have hi'' : Integrable (fun y ↦ u / v * g y) μ := hi (continuous_const.mul hg)
    have h' := integral_mono hi' hi'' fun y ↦
      tangent (hf' y) (hg' y) hu hv (h y).2
    rw [integral_sub (f := fun y ↦ (1 + d) * f y) (g := fun y ↦ f y * p y)
      (hi (continuous_const.mul hf)) (hi (hf.mul hp)),integral_const_mul,integral_const_mul] at h'
    change (1 + d) * u - (∫ y, f y * p y ∂μ) ≤ u / v * v at h'
    rw [div_mul_cancel₀ _ hv.ne'] at h'
    change d ≤ _ / u
    rw [le_div_iff₀ hu]
    linarith only [h']

end Change

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "Y" => (KeptLink N → G)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ probHaar G)
local notation "Z" => wilsonPartition4D G χ

def bulk (t : ℝ) := Real.log (2 / Real.pi * J (t * 6))

def charges (hN : ∀ i, 2 ≤ N i) (f : ℝ → ℝ) (U : Y) :=
  ∑ e : CoverLink N, f (radius hN U e)

theorem charges_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous (charges hN f) :=
  continuous_finsetSum _ fun e _ ↦ hf.comp (radius_cont hN hE e)

theorem true_log (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) (U : Y) :
    Real.log (decimatedWeight χ t U) =
      (↑(∏ i, N i) : ℝ) * bulk t - charges hN (action t) U := by
  rw [decimatedWeight_eq_prod hN hE]
  simp_rw [real_factor hN]
  rw [Real.log_prod]
  · unfold charges action
    rw [sum_sub_distrib,sum_const,card_univ,cover_count hN hE,nsmul_eq_mul]
    unfold bulk
    ring
  exact fun e _ ↦ (mul_pos (div_pos (by norm_num) Real.pi_pos) (J_pos _)).ne'

def changed (hN : ∀ i, 2 ≤ N i) (n : ℕ) (a b : ℝ) (U : Y) :=
  decimatedWeight χ a U * Real.exp (-charges hN (upper n a b) U)

theorem changed_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (n : ℕ) (a b : ℝ) :
    Continuous (changed hN n a b) :=
  (continuous_decimatedWeight continuous_chi a).mul
    (Real.continuous_exp.comp (charges_cont hN hE (upper_cont n a b)).neg)

theorem changed_pos (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (n : ℕ) (a b : ℝ) (U : Y) :
    0 < changed hN n a b U := mul_pos (at_real hN hE U a) (Real.exp_pos _)

def total (hN : ∀ i, 2 ≤ N i) (n : ℕ) (a b : ℝ) :=
  ∫ U : Y, changed hN n a b U ∂σ

theorem total_positive (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (n : ℕ) (a b : ℝ) :
    0 < total hN n a b :=
  total_pos σ (changed_cont hN hE n a b) (changed_pos hN hE n a b)

def toll (n : ℕ) (a b r : ℝ) := 12 * (b - a) * power (n+1) r

theorem toll_cont (n : ℕ) (a b : ℝ) : Continuous (toll n a b) :=
  continuous_const.mul (power_cont _)

def bulkChange (N : Fin 4 → ℕ) (a b : ℝ) := (↑(∏ i, N i) : ℝ) * (bulk b - bulk a)

theorem comparison (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (U : Y) :
    Real.log (decimatedWeight χ b U) - Real.log (changed hN n a b U) ∈
      Icc (bulkChange N a b) (bulkChange N a b + charges hN (toll n a b) U) := by
  rw [changed,Real.log_mul (at_real hN hE U a).ne' (Real.exp_pos _).ne',Real.log_exp,
    true_log hN hE,true_log hN hE]
  let d (e : CoverLink N) := upper n a b (radius hN U e) -
    (action b (radius hN U e) - action a (radius hN U e))
  have hd (e : CoverLink N) : d e ∈ Icc (0 : ℝ) (toll n a b (radius hN U e)) := by
    obtain ⟨h₁,h₂,h₃⟩ := interaction_bounds n ha hab (radius_range hN U e)
    exact ⟨sub_nonneg.mpr h₂, (sub_le_sub le_rfl h₁).trans h₃⟩
  have l : 0 ≤ ∑ e, d e := sum_nonneg fun e _ ↦ (hd e).1
  have u : ∑ e, d e ≤ charges hN (toll n a b) U := sum_le_sum fun e _ ↦ (hd e).2
  simp only [d,sum_sub_distrib,charges] at l u
  unfold bulkChange charges
  constructor <;> linarith only [l,u]

theorem true_vs_total (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (Z b N) - Real.log (total hN n a b) - bulkChange N a b ∈
      Icc (0 : ℝ) (12 * (b-a) * box hN b (power (n+1))) := by
  have h := signed_log σ (continuous_decimatedWeight continuous_chi b)
    (changed_cont hN hE n a b) (charges_cont hN hE (toll_cont n a b))
    (fun U ↦ at_real hN hE U b) (changed_pos hN hE n a b) (comparison hN hE n ha hab)
  rw [← box_mul, box,wilsonPartition4D_eq_integral_decimated continuous_chi]
  exact h

theorem full_cost (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 288 * b ≤ n) :
    let h₂ := fun i ↦ (by decide : 2 ≤ 5).trans (hN i)
    Real.log (Z b N) - Real.log (total h₂ n a b) - bulkChange N a b ∈
      Icc (0 : ℝ) (12 * (b-a) * ymExpect4D G χ b N (major b)) := by
  intro h₂
  obtain ⟨h₁,h₂'⟩ := true_vs_total h₂ hE n ha hab
  have hn' : 288 * b ≤ (↑(n+1 : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨h₁,h₂'.trans (mul_le_mul_of_nonneg_left (box_power hN hE (ha.trans hab) hn')
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)))⟩

theorem bulk_cancel (L : ℕ) (a b : ℝ) :
    2 * bulkChange (boxHalf4D (2 * L)) a b = bulkChange (boxFull4D (2 * L)) a b := by
  rw [bulkChange,bulkChange,bulk_identity]
  push_cast
  ring

def comparisonAt (L : ℕ) [NeZero L] (n : ℕ) (a b : ℝ) :=
  2 * Real.log (total (half_side L) n a b) - Real.log (total (full_side L) n a b)

theorem ratio_bound {C : ℝ} (hC : priceBound C) (B j L : ℕ) [NeZero L]
    (hd : 8 ∣ L) (hL : 2 * L ≤ 2 ^ j * B) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : speed * j ≤ b) {n : ℕ} (hn : 288 * b ≤ n) :
    |swapDefect4D G χ b (2 * L) - comparisonAt L n a b| ≤ 12 * (b-a) * allowance C B j := by
  obtain ⟨hh,hf,-⟩ := sizes L hd
  obtain ⟨h₁,h₂⟩ := two_costs hC B L j hd hL hb
  obtain ⟨h₃,h₄⟩ := full_cost hh (half_even L) ha hab hn
  obtain ⟨h₅,h₆⟩ := full_cost hf (full_even L) ha hab hn
  have hp : 0 ≤ 12 * (b-a) := mul_nonneg (by norm_num) (sub_nonneg.mpr hab)
  have h₇ := mul_le_mul_of_nonneg_left h₁ hp
  have h₈ := mul_le_mul_of_nonneg_left h₂ hp
  have h₉ := bulk_cancel L a b
  have hl : 0 < 2 * L := by have := NeZero.pos L; omega
  rw [swapDefect4D,dite_eq_left hl, max_eq_left (ha.trans hab),comparisonAt,abs_le]
  exact ⟨by linarith only [h₃,h₆,h₈,h₉],by linarith only [h₄,h₅,h₇,h₉]⟩

theorem sum_cost (C : ℝ) (B : ℕ) :
    Summable (fun j : ℕ ↦ 12 * (j : ℝ) * allowance C B j) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 1 margin_pos).mul_left
    (12 * Real.exp C * (2 * (B : ℝ)) ^ 4)
  refine h.congr fun j ↦ ?_
  rw [allowance,tailCost,mul_comm (-margin),pow_one]
  ring

/-- The same error estimate works from zero or from any intermediate
    coupling, uniformly on the two-loop interval and on both volumes. -/
theorem full_comparison (B : ℕ) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ j ≥ 120, ∀ b ∈ band j, ∀ a ∈ Icc (0 : ℝ) b,
      ∀ L : ℕ, ∀ [NeZero L], 8 ∣ L → 2 * L ≤ 2 ^ j * B →
      |swapDefect4D G χ b (2 * L) - comparisonAt L (44 * j) a b| ≤ e j := by
  obtain ⟨C,hC⟩ := uniform_cost
  refine ⟨_,sum_cost C B,?_⟩
  intro j hj b hb a ha L _ hd hL
  refine (ratio_bound hC B j L hd hL ha.1 ha.2 (band_floor hb) (degree hj hb)).trans ?_
  have hn : 0 ≤ allowance C B j := by unfold allowance tailCost; positivity
  refine mul_le_mul_of_nonneg_right ?_ hn
  linarith only [(band_bound hj hb).2,ha.1,Nat.cast_nonneg (α := ℝ) j]

/-- With a = 0 the entire weight is the exponential of a sum of
    polynomials in the spreads. No initial density remains. -/
def polynomialTotal (hN : ∀ i, 2 ≤ N i) (n : ℕ) (b : ℝ) :=
  ∫ U : Y, Real.exp (-charges hN (upper n 0 b) U) ∂σ

theorem total_zero (hN : ∀ i, 2 ≤ N i) (n : ℕ) (b : ℝ) :
    total hN n 0 b = polynomialTotal hN n b := by
  have hz (U : Y) : decimatedWeight χ 0 U = 1 := by
    simp [decimatedWeight,wilsonBoltzmann4D_beta_zero]
  unfold total polynomialTotal changed
  simp_rw [hz,one_mul]

def polynomialRatio (L : ℕ) [NeZero L] (n : ℕ) (b : ℝ) :=
  2 * Real.log (polynomialTotal (half_side L) n b) -
    Real.log (polynomialTotal (full_side L) n b)

theorem polynomial_comparison (B : ℕ) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ j ≥ 120, ∀ b ∈ band j,
      ∀ L : ℕ, ∀ [NeZero L], 8 ∣ L → 2 * L ≤ 2 ^ j * B →
      |swapDefect4D G χ b (2 * L) - polynomialRatio L (44 * j) b| ≤ e j := by
  obtain ⟨e,he,h⟩ := full_comparison B
  refine ⟨e,he,?_⟩
  intro j hj b hb L _ hd hL
  have hz := h j hj b hb 0 ⟨le_rfl,(band_bound hj hb).1.le⟩ L hd hL
  rw [comparisonAt,total_zero,total_zero] at hz
  exact hz

end
end Aperanton.TheFullPeriodicWilsonRatioWithAPolynomialChangeOfInteraction4D
