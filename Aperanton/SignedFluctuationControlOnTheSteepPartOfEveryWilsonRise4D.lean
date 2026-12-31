/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConcentrationOfThePositiveNonlinearWilsonHeatResponseAtEveryFiniteStall4D
import Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D

/-!
# The signed fluctuation on the steep part of a Wilson rise

Test the signed variation of the slope with a continuously differentiable
function of the amount by which the slope exceeds a threshold. An exponential
weight in the defect allows subtraction of any fixed positive multiple of
the square of that excess. The derivative of the test vanishes up to the
threshold. The boundary term vanishes at both ends of the interval from the
fixed base coupling to the first cold boundary.

The resulting integrand uses the signed shift in covariance between the
two actual Wilson boxes. Its multiplier is bounded independently of both
boxes. The final comparison keeps only the part of the signed curvature
that exceeds the quadratic term on steep slopes.
-/

namespace Aperanton.SignedFluctuationControlOnTheSteepPartOfEveryWilsonRise4D

open Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first first_eq lastCap cap cap_lt least ascent dyadic_start doubled closed_interval)
open Aperanton.Klitys (hasDerivAt_swapDefect4D)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope curvature)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift continuous_shift derivative signed_variance cold_slope decay decay_total)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D (slope_cont)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (signed_equation forcing damping damping_min)
open Aperanton.ConcentrationOfThePositiveNonlinearWilsonHeatResponseAtEveryFiniteStall4D
  (cost high high_sq_le small_error)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (nonlinear signed_uniform)
open Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D
  (response_measurable square_integral_error radius_fits)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "D" => ((1 : ℝ) / 80 - cap)
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

def test (z : ℝ) := max z 0 ^ 2 / (1 + max z 0)

def response (z : ℝ) := 1 - 1 / (1 + max z 0) ^ 2

theorem response_range (z : ℝ) : response z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 ≤ max z 0 := le_max_right _ _
  have ha : 1 ≤ (1 + max z 0) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right h)
  exact ⟨sub_nonneg.mpr (div_le_self zero_le_one ha), sub_le_self _ (by positivity)⟩

theorem test_deriv (z : ℝ) : HasDerivAt test (response z) z := by
  have hp (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun y : ℝ ↦ y ^ 2 / (1 + y)) (response x) x := by
    have h := ((hasDerivAt_id' x).pow 2).div ((hasDerivAt_id' x).const_add 1)
      (by positivity)
    refine h.congr_deriv ?_
    rw [response, max_eq_left hx, Pi.pow_apply]
    field_simp
    ring
  have hn (x : ℝ) (hx : x ≤ 0) : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (response x) x := by
    simpa [response, max_eq_right hx] using (hasDerivAt_const x (0 : ℝ))
  rcases lt_trichotomy z 0 with h|rfl|h
  · apply (hn z h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [test, max_eq_right hx.le]
  · have h₁ : HasDerivWithinAt test (response 0) (Set.Iic 0) 0 :=
      (hn 0 le_rfl).hasDerivWithinAt.congr_of_mem
        (fun _ hx ↦ by simp [test, max_eq_right (Set.mem_Iic.mp hx)]) Set.self_mem_Iic
    have h₂ : HasDerivWithinAt test (response 0) (Set.Ici 0) 0 :=
      (hp 0 le_rfl).hasDerivWithinAt.congr_of_mem
        (fun _ hx ↦ by rw [test, max_eq_left (Set.mem_Ici.mp hx)]) Set.self_mem_Ici
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using h₁.union h₂
  apply (hp z h.le).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with x hx
  rw [test, max_eq_left hx.le]

theorem test_lower {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    max (s - p) 0 ^ 2 ≤ s * test (s - p) := by
  rcases le_total s p with h|h
  · simp [test, max_eq_right (sub_nonpos.mpr h)]
  have hh := sub_nonneg.mpr h
  rw [test, max_eq_left hh, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linear_combination (s - p) ^ 2 * hp

def weight (c y : ℝ) := (Real.exp (c * (1 / 80 - y)) - 1) / c

theorem weight_range {c y : ℝ} (hc : 0 < c) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 80)) :
    weight c y ∈ Set.Icc 0 (weight c 0) := by
  unfold weight
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc.le
    (sub_nonneg.mpr hy.2)))) hc.le, div_le_div_of_nonneg_right
      (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl hy.1) hc.le)) le_rfl) hc.le⟩

variable (L : ℕ) [NeZero L]
local notation "S" => slope L

def boundary (p c t : ℝ) := weight c (A t (2 * L)) * test (S t - p)

def signedCost (p c t : ℝ) :=
  weight c (A t (2 * L)) * response (S t - p) *
    (weightedShift L t - c * max (S t - p) 0 ^ 2)

def steep (p t : ℝ) := max (S t - p) 0 ^ 2

def flux (p c t : ℝ) :=
  -(Real.exp (c * (1 / 80 - A t (2 * L))) * S t) * test (S t - p) +
    weight c (A t (2 * L)) * (response (S t - p) * weightedShift L t)

theorem boundary_deriv (p : ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (boundary L p c) (flux L p c t) t := by
  have ha : HasDerivAt (fun u ↦ A u (2 * L)) (S t) t :=
    hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht (NeZero.pos _)
  have hw : HasDerivAt (fun u ↦ weight c (A u (2 * L)))
      (-(Real.exp (c * (1 / 80 - A t (2 * L))) * S t)) t := by
    have h := ((((ha.const_sub (1 / 80)).const_mul c).exp).sub_const 1).div_const c
    refine h.congr_deriv ?_
    field_simp
  have hd := (test_deriv (S t - p)).comp t ((derivative L t).sub_const p)
  exact hw.mul hd

omit [NeZero L] in
theorem flux_le {p c t : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    (hy : A t (2 * L) ∈ Set.Icc (0 : ℝ) (1 / 80)) :
    flux L p c t ≤ signedCost L p c t - steep L p t := by
  have h := test_lower hp (S t)
  have h₁ := (weight_range hc hy).1
  have h₂ := (response_range (S t - p)).2
  have he : Real.exp (c * (1 / 80 - A t (2 * L))) = 1 + c * weight c (A t (2 * L)) := by
    rw [weight, mul_div_cancel₀ _ hc.ne']
    ring
  unfold flux signedCost steep
  rw [he]
  have hh : 0 ≤ c * weight c (A t (2 * L)) := mul_nonneg hc.le h₁
  linear_combination h + mul_le_mul_of_nonneg_left h hh +
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hh (sq_nonneg (max (S t - p) 0)))

omit [NeZero L] in
theorem signedCost_cont (p c : ℝ) : Continuous (signedCost L p c) := by
  have ha := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * L)
  have hs := slope_cont L
  have hw := continuous_shift L
  have hr : Continuous (fun x ↦ response (S x - p)) := by
    have h (t : ℝ) : 0 < 1 + max (S t - p) 0 :=
      add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _)
    unfold response
    exact continuous_const.sub (continuous_const.div
      ((continuous_const.add ((hs.sub continuous_const).max continuous_const)).pow 2)
      (fun t ↦ (pow_pos (h t) 2).ne'))
  unfold signedCost weight
  exact ((((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub ha))).sub
    continuous_const).div_const c).mul hr).mul
      (hw.sub (continuous_const.mul (((hs.sub continuous_const).max continuous_const).pow 2)))

omit [NeZero L] in
/-- The coefficient of the signed variance vanishes at and below the threshold. -/
theorem signedCost_off {p t : ℝ} (c : ℝ) (h : S t ≤ p) : signedCost L p c t = 0 := by
  simp [signedCost, response, max_eq_right (sub_nonpos.mpr h)]

/-- The entire diagonal cancellation is kept in the signed source. -/
theorem signedCost_forcing (p c : ℝ) {t : ℝ} (ht : 0 < t) :
    signedCost L p c t =
      weight c (A t (2 * L)) * response (S t - p) *
        (forcing L t - damping L t * S t - c * max (S t - p) 0 ^ 2) := by
  rw [signedCost, signed_variance, ← signed_equation L ht, add_sub_cancel_right]

/-- The two endpoint terms vanish for different reasons. At the base the
slope is below the threshold. At the top the remaining rise is zero. -/
theorem signed_rise (hs : A base L ≤ 1 / 80) {p c : ℝ} (hp : 1 ≤ p)
    (hc : 0 < c) (hi : S base ≤ p) :
    (∫ t in lastCap L..first (2 * L), steep L p t) ≤
      ∫ t in base..first (2 * L), signedCost L p c t := by
  have hl := NeZero.pos L
  obtain ⟨ha,hb,_,_⟩ := ascent hl hs
  have ha' : base ≤ lastCap L := (least hl).1.1.trans ha
  have hab := ha'.trans hb.le
  have h0 : 0 < base := by norm_num
  have hf := first_eq (Nat.mul_pos two_pos hl) ((doubled hs).trans cap_lt.le)
  have hf' : boundary L p c (first (2 * L)) = 0 := by simp [boundary, weight, hf]
  have hbase : boundary L p c base = 0 := by
    simp [boundary, test, max_eq_right (sub_nonpos.mpr hi)]
  have hs' : Continuous (steep L p) :=
    (((slope_cont L).sub continuous_const).max continuous_const).pow 2
  have ht := signedCost_cont L p c
  have h : boundary L p c (first (2 * L)) - boundary L p c base ≤
      ∫ t in base..first (2 * L), signedCost L p c t - steep L p t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := boundary L p c)
      (g' := flux L p c) hab
      (fun t he ↦ (boundary_deriv L p hc (h0.trans_le he.1)).continuousAt.continuousWithinAt)
      (fun t he ↦ (boundary_deriv L p hc (h0.trans he.1)).hasDerivWithinAt)
      (ht.sub hs').continuousOn.integrableOn_Icc ?_
    intro t he
    exact flux_le L hp hc ⟨su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _,
      closed_interval (Nat.mul_pos two_pos hl) ((doubled hs).trans cap_lt.le)
        (Set.Ioo_subset_Icc_self he)⟩
  rw [hf', hbase, sub_zero, intervalIntegral.integral_sub (ht.intervalIntegrable _ _)
    (hs'.intervalIntegrable _ _)] at h
  refine le_trans ?_ (sub_nonneg.mp h)
  exact intervalIntegral.integral_mono_interval ha' hb.le le_rfl
    (Filter.Eventually.of_forall fun t ↦ sq_nonneg _) (hs'.intervalIntegrable _ _)

variable (N : ℕ) [NeZero N]

theorem base_slope (hs : A base N ≤ 1 / 80) :
    ∀ᶠ k : ℕ in atTop, slope (dyadicConfBase N k) base ≤ (k : ℝ) - 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (512 * (N : ℝ) ^ 4 * 39 + 1))] with k hk
  have hh : decay k ≤ 39 :=
    (Finset.single_le_sum (f := decay) (fun i _ ↦ by unfold decay; positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (decay_total (k + 1))
  refine (le_abs_self _).trans ((cold_slope N (NeZero.pos N) k (by norm_num) hs).trans ?_)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_sub_iff_add_le.mpr hk)

/-- An upper bound for the actual nonlinear heat integral with any positive
quadratic subtraction coefficient. No condition on the crossing lengths. -/
theorem nonlinear_cost (hs : A base N ≤ 1 / 80) :
    ∀ᶠ k : ℕ in atTop, ∀ c : ℝ, 0 < c →
      cost N k ≤ ∫ t in base..first (2 * dyadicConfBase N k),
        signedCost (dyadicConfBase N k) ((k : ℝ) - 1) c t := by
  filter_upwards [radius_fits N (NeZero.pos N), small_error N, base_slope N hs,
    eventually_ge_atTop 2] with k hr he hi hk
  intro c hc
  let M := dyadicConfBase N k
  have hp : 1 ≤ (k : ℝ) - 1 := le_sub_iff_add_le.mpr (by exact_mod_cast hk)
  refine le_trans ?_ (signed_rise M (dyadic_start hs k) hp hc hi)
  have hl : 0 < M := dyadicConfBase_pos (NeZero.pos N) k
  obtain ⟨ha,hb,_,_⟩ := ascent hl (dyadic_start hs k)
  have h0 : base ≤ lastCap M := (least hl).1.1.trans ha
  have hu : 2 ≤ 2 * M := by omega
  have hv : 2 * (2 * M) ≤ 2 ^ k * (4 * N) := by unfold M dyadicConfBase; exact le_of_eq (by ring)
  have hr' := hr.trans (show M ≤ 2 * M by omega)
  have hint := (square_integral_error _ k _ hu hr' hv h0 hb.le).1
  have hsq : IntervalIntegrable (fun t ↦ high N k t ^ 2) volume (lastCap M) (first (2 * M)) := by
    have hm : Measurable (high N k) :=
      ((response_measurable (2 * M) k).sub measurable_const).max measurable_const
    apply hint.mono_fun' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact high_sq_le N k t
  have hs' : Continuous (steep M ((k : ℝ) - 1)) :=
    (((slope_cont M).sub continuous_const).max continuous_const).pow 2
  refine intervalIntegral.integral_mono_on hb.le hsq (hs'.intervalIntegrable _ _) ?_
  intro t ht
  have hh : -1 ≤ slope M t - nonlinear (2 * M) k t :=
    (neg_le_neg he).trans
      (abs_le.mp (signed_uniform hu hr' hv (by linarith only [h0, ht.1] : 1 / 10 ≤ t))).1
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (show nonlinear (2 * M) k t - (k : ℝ) ≤ slope M t - (k - 1 : ℝ) by
      linarith only [hh]) le_rfl) 2

/-- At any rate c, a sufficiently short rise forces a covariance spike
above c times the square of the slope while the slope itself exceeds p. -/
theorem spike_on_short_rise (hs : A base L ≤ 1 / 80) {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (hd : p * (first (2 * L) - lastCap L) < Real.exp (-c / 80) * D) :
    ∃ t ∈ Set.Ioo 0 (first (2 * L)), p < S t ∧ c * S t ^ 2 < weightedShift L t ∧
      c * S t ^ 2 + 3 / t * S t < forcing L t := by
  have hl := NeZero.pos L
  obtain ⟨ha,hb,hcap,hy⟩ := ascent hl hs
  have hp₀ : 0 < lastCap L := lt_of_lt_of_le (by norm_num : 0 < base) ((least hl).1.1.trans ha)
  have hf := first_eq (Nat.mul_pos two_pos hl) ((doubled hs).trans cap_lt.le)
  have hA := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * L)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun t ↦ A t (2 * L)) S hb hA.continuousOn
    (fun _ ht ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hp₀.trans ht.1) (NeZero.pos _))
  rw [hf, hcap] at he
  have hu₀ := hp₀.trans hu.1
  let g (t : ℝ) := Real.exp (-c * A t (2 * L)) * S t
  let dg (t : ℝ) := Real.exp (-c * A t (2 * L)) * (weightedShift L t - c * S t ^ 2)
  have hcont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul hA)).mul (slope_cont L)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g (dg t) t := by
    have hh : HasDerivAt (fun y ↦ A y (2 * L)) (S t) t :=
      hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht (NeZero.pos _)
    refine (((hh.const_mul (-c)).exp).mul (derivative L t)).congr_deriv ?_
    unfold dg
    ring
  have h0 : g 0 ≤ p := by
    have hz : S 0 = 0 := WiderColdInterval.slope_zero su2GaugeCarrier
      (Nat.mul_pos (by decide) hl)
    simpa [g,hz] using hp
  have h1 : p < g u := by
    have hx : -c / 80 ≤ -c * A u (2 * L) := by linear_combination c * (hy u hu).2.le
    unfold g
    rw [he, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hb)]
    exact hd.trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx)
      (sub_nonneg.mpr cap_lt.le))
  let T := Set.Icc (0 : ℝ) u ∩ {t | g t ≤ p}
  have hn : T.Nonempty := ⟨0,⟨le_rfl,hu₀.le⟩,h0⟩
  have ht : IsCompact T := isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  have hmax : IsGreatest T (sSup T) :=
    ⟨ht.isClosed.csSup_mem hn ht.bddAbove, fun _ h ↦ le_csSup ht.bddAbove h⟩
  have hm : g (sSup T) ≤ p := hmax.1.2
  have hm' : sSup T < u := hmax.1.1.2.lt_of_ne (by
    intro e
    rw [e] at hm
    exact h1.not_ge hm)
  obtain ⟨t,ht',he'⟩ := exists_hasDerivAt_eq_slope g dg hm' hcont.continuousOn
    (fun t he ↦ hg t (hmax.1.1.1.trans_lt he.1))
  have hpos := hmax.1.1.1.trans_lt ht'.1
  have hgt : p < g t := lt_of_not_ge fun h ↦
    ht'.1.not_ge (hmax.2 ⟨⟨hpos.le,ht'.2.le⟩,h⟩)
  have hp' : p < S t := by
    have hn' : 0 ≤ A t (2 * L) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
    have hle : Real.exp (-c * A t (2 * L)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hn')
    exact hgt.trans_le (mul_le_of_le_one_left
      (pos_of_mul_pos_right (hp.trans_lt hgt) (Real.exp_pos _).le).le hle)
  have hv : 0 < dg t := he'.symm ▸ div_pos (sub_pos.mpr (hm.trans_lt h1)) (sub_pos.mpr hm')
  have hx : c * S t ^ 2 < weightedShift L t :=
    sub_pos.mp (pos_of_mul_pos_right hv (Real.exp_pos _).le)
  refine ⟨t,⟨hpos, ht'.2.trans hu.2⟩, hp', hx, ?_⟩
  rw [← signed_equation L hpos, ← signed_variance L t]
  exact add_lt_add_of_lt_of_le hx (mul_le_mul_of_nonneg_right (damping_min L hpos)
    (hp.trans hp'.le))

end
end Aperanton.SignedFluctuationControlOnTheSteepPartOfEveryWilsonRise4D
