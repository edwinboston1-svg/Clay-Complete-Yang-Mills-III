/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D

/-!
# The force correction in the projected Wilson seam

On every cold interval the change of the force coefficient inside
the signed seam integral costs at most the reciprocal drop divided by
640. The two endpoint estimates use the defect and its complement.
Neither estimate takes the absolute value of the slope inside the integral.

On a full two-loop advance subtract the leading cooling rate and
its first correction from the magnetic integral. The remaining error
in the comparison with the Wilson increment has a uniform inverse-square
bound, including the term from multiplying the two first corrections.
-/

namespace Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt coefficients successor dyadic_start closed_interval doubled)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos field field_cont energy flux energy_deriv)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D
  (remainder remainder_cont weight_lt)
open Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
  (slope_split)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D (contrast)
open Aperanton.SignedAlignmentAndTheCutDifferenceOfTheProjectedWilsonSeam4D
  (adjusted adjusted_pair)
open Aperanton.Klitys (defectSlope)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment increment_pos)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight
local notation "q" => ((1 : ℝ) / 8)
local notation "U" => increment base

def forceFactor (u : ℝ) := 1 + 1 / (8 * u)

def seam (m n a b : ℕ) (hp : 0 < m) (t : ℝ) :=
  -(16 * ((m + 1 : ℕ) : ℝ) ^ 4) *
    ymExpect4D G χ t (cons4 (m + 1) (spaceSides m)) (fun W ↦
      contrast su2GaugeCarrier t (spaceSides m) n (m + 1) W * adjusted hp n a b t W)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

def magnetic (k : ℕ) (t : ℝ) := field N k t + remainder N k t

def work (k : ℕ) (u v : ℝ) := ∫ t in u..v, magnetic N k t

def cooling (k : ℕ) (u : ℝ) := A u (L k) - A u (2 * L k)

def excess (k : ℕ) (u v : ℝ) :=
  work N k u v - (v-u) * (1 + (q-w)/u) * cooling N k u / speed

theorem magnetic_cont (k : ℕ) : Continuous (magnetic N k) :=
  (field_cont N k).add (remainder_cont N k)

theorem magnetic_eq (k : ℕ) {t : ℝ} (ht : 0 < t) :
    magnetic N k t = forceFactor t * defectSlope χ t (2 * L k) := by
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  exact (slope_split (by omega : 2 ≤ 2 * L k) ht k k k k).symm

theorem projected {k m n a b : ℕ} (hm : m = n + n + 1) (hp : 0 < m)
    (hL : m + 1 = 2 * L k) (ha : 0 < a) (ha' : a ≤ n) (hb : 0 < b) (hb' : b ≤ n)
    {t : ℝ} (ht : 0 < t) :
    magnetic N k t = forceFactor t * seam m n a b hp t := by
  rw [magnetic_eq N k ht,← hL,adjusted_pair hm hp ha ha' hb hb' ht.le]
  rfl

theorem work_projected {k m n a b : ℕ} (hm : m = n + n + 1) (hp : 0 < m)
    (hL : m + 1 = 2 * L k) (ha : 0 < a) (ha' : a ≤ n) (hb : 0 < b) (hb' : b ≤ n)
    {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    work N k u v = ∫ t in u..v, forceFactor t * seam m n a b hp t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hv] at ht
  exact projected N hm hp hL ha ha' hb hb' (hu.trans_le ht.1)

theorem cold_segment (hs : A base N ≤ 1 / 80) {k : ℕ} {t : ℝ}
    (ht : base ≤ t) (hv : t ≤ x (k + 1)) : A t (2 * L k) ≤ 1 / 80 := by
  rw [← successor]
  exact closed_interval (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs _)
    (show t ∈ Set.Icc base (x (k + 1)) from ⟨ht,hv⟩)

/-- Two endpoint inequalities. The remaining integral lies between zero
and the whole reciprocal allowance, with the sign fixed. -/
theorem work_sandwich (hs : A base N ≤ 1 / 80) {k : ℕ} {u v : ℝ}
    (hu : base ≤ u) (hv : u ≤ v) (hx : v ≤ x (k + 1)) :
    energy N k v - energy N k u ≤ work N k u v ∧
    work N k u v ≤ energy N k v - energy N k u + (1/u - 1/v)/640 := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) hu
  have hd (t : ℝ) (ht : t ∈ Set.Icc u v) := energy_deriv N k (hp.trans_le ht.1)
  have eq (t : ℝ) (ht : t ∈ Set.Ioo u v) :
      flux N k t = magnetic N k t - 8/(8*t)^2 * A t (2 * L k) := by
    rw [magnetic_eq N k (hp.trans ht.1)]
    rfl
  constructor
  · refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := energy N k) (g' := flux N k) hv
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (magnetic_cont N k).continuousOn.integrableOn_Icc ?_
    intro t ht
    rw [eq t ht]
    exact sub_le_self _ (mul_nonneg (by positivity)
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _))
  let g (t : ℝ) := (1 + 1/(8*t)) * (1/80) - energy N k t
  let p (t : ℝ) := -(8/(8*t)^2) * (1/80) - flux N k t
  have hd' (t : ℝ) (ht : t ∈ Set.Icc u v) : HasDerivAt g (p t) t := by
    have ht' := hp.trans_le ht.1
    have hf := (((hasDerivAt_const t (1:ℝ)).div
      ((hasDerivAt_id' t).const_mul 8) (by positivity)).const_add 1).mul_const (1/80)
    convert hf.sub (hd t ht) using 1
    unfold p
    ring
  have h : g v - g u ≤ ∫ t in u..v, -magnetic N k t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g) (g' := p) hv
      (fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd' t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (magnetic_cont N k).neg.continuousOn.integrableOn_Icc ?_
    intro t ht
    have ha := cold_segment N hs (hu.trans ht.1.le) (ht.2.le.trans hx)
    unfold p
    rw [eq t ht]
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8/(8*t)^2)]
  rw [intervalIntegral.integral_neg] at h
  unfold work
  unfold g at h
  linear_combination h

theorem contact_error (hs : A base N ≤ 1 / 80) {k : ℕ} {u v : ℝ}
    (hu : base ≤ u) (hv : u ≤ v) (hx : v ≤ x (k + 1)) :
    |forceFactor u * (A v (2 * L k) - A u (2 * L k)) - work N k u v| ≤
      (1/u - 1/v)/640 := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) hu
  have hn := sub_nonneg.mpr (one_div_le_one_div_of_le hp hv)
  have ha : 0 ≤ A v (2 * L k) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have hb := cold_segment N hs (hu.trans hv) hx
  obtain ⟨h₁,h₂⟩ := work_sandwich N hs hu hv hx
  unfold energy at h₁ h₂
  unfold forceFactor
  rw [abs_le]
  constructor
  · linear_combination h₂ + mul_nonneg hn ha / 8
  linear_combination h₁ + mul_le_mul_of_nonneg_left hb hn / 8

theorem cooling_bounds (hs : A base N ≤ 1 / 80) {k : ℕ} {u : ℝ}
    (hu : base ≤ u) (hx : u ≤ x k) :
    A u (L k) / 2 ≤ cooling N k u ∧ cooling N k u ≤ 1 / 80 := by
  have ha := closed_interval (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k)
    (show u ∈ Set.Icc base (x k) from ⟨hu,hx⟩)
  have hd := ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D.wilson_double_sq
    su2GaugeCarrier ha
  have hn : 0 ≤ A u (L k) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  unfold cooling
  refine ⟨?_,(sub_le_self _ (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)).trans ha⟩
  nlinarith only [hd,mul_le_mul_of_nonneg_right ha hn,hn]

private theorem product_terms (k : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ 2 * forceFactor u * (A (target u) (2 * L k) - A u (L k)) -
        (u ^ 2 * excess N k u (target u) + w * (q-w) * cooling N k u) =
      u ^ 2 * (forceFactor u * (A (target u) (2 * L k) - A u (2 * L k)) -
        work N k u (target u)) := by
  have hh := coefficients.2
  have h : u ^ 2 * ((target u-u) * (1+(q-w)/u) / speed - forceFactor u) = w * (q-w) := by
    rw [target_eq,forceFactor]
    field_simp
    ring
  unfold excess cooling
  linear_combination (A u (L k) - A u (2 * L k)) * h

/-- No bound on the total variation of the Wilson response is needed.
The signed coefficient on the left includes the product of the
logarithmic and force corrections. -/
theorem two_loop_error (hs : A base N ≤ 1 / 80) {k : ℕ} {u : ℝ}
    (hu : base ≤ u) (hx : target u ≤ x (k + 1)) :
    |u ^ 2 * forceFactor u * (A (target u) (L (k + 1)) - A u (L k)) -
      (u ^ 2 * excess N k u (target u) + w * (q-w) * cooling N k u)| ≤
        (target u-u)/640 := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) hu
  have hh := target_gt hp
  have hv := hp.trans hh
  rw [successor,product_terms N k hp,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (contact_error N hs hu hh.le hx) (sq_nonneg u)).trans ?_
  field_simp
  exact hh.le

theorem step_length {u : ℝ} (hu : base ≤ u) :
    target u - u ≤ U := by
  obtain ⟨hw,hv⟩ := coefficients
  rw [target_eq,increment]
  linear_combination mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hw.le (by norm_num : 0 < base) hu) hv.le

def errorBound := U / 640 + w * (q-w) / 80

theorem errorBound_pos : 0 < errorBound := by
  have h := increment_pos (by norm_num : (0:ℝ) < base)
  have hh := sub_pos.mpr weight_lt
  have hw := coefficients.1
  unfold errorBound
  positivity

/-- A uniform inverse-square bound on the difference between the
force-weighted two-box increment and the interacting excess. -/
theorem inverse_square_error (hs : A base N ≤ 1 / 80) {k : ℕ} {u : ℝ}
    (hu : base ≤ u) (hl : u ≤ x k) (hx : target u ≤ x (k + 1)) :
    |forceFactor u * (A (target u) (L (k + 1)) - A u (L k)) - excess N k u (target u)| ≤
      errorBound / u ^ 2 := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) hu
  have hw := mul_pos coefficients.1 (sub_pos.mpr weight_lt)
  have h := two_loop_error N hs hu hx
  have hh := cooling_bounds N hs hu hl
  have hn : 0 ≤ cooling N k u :=
    (div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg u (L k))
      (by norm_num : (0:ℝ) ≤ 2)).trans hh.1
  rw [le_div_iff₀' (by positivity),← abs_of_nonneg (sq_nonneg u),← abs_mul]
  rw [abs_le] at h ⊢
  unfold errorBound
  constructor
  · linear_combination h.1 + step_length hu / 640 + mul_nonneg hw.le hn + hw.le / 80
  linear_combination h.2 + step_length hu / 640 + mul_le_mul_of_nonneg_left hh.2 hw.le

/-- The upper estimate charges only positive displacement.
A signed bound on the interacting excess passes through unchanged. -/
theorem upper (hs : A base N ≤ 1 / 80) {k : ℕ} {u B : ℝ}
    (hu : base ≤ u) (hl : u ≤ x k) (hx : target u ≤ x (k + 1))
    (hB : 0 ≤ B) (he : u ^ 2 * excess N k u (target u) ≤ B) :
    u ^ 2 * (A (target u) (L (k + 1)) - A u (L k)) ≤ B + errorBound := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) hu
  rcases le_total (A (target u) (L (k + 1)) - A u (L k)) 0 with hh|hh
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh).trans
      (add_nonneg hB errorBound_pos.le)
  have h := (le_div_iff₀' (by positivity : 0 < u ^ 2)).mp
    (abs_le.mp (inverse_square_error N hs hu hl hx)).2
  have hm : 1 ≤ forceFactor u := by
    unfold forceFactor
    exact le_add_of_nonneg_right (by positivity)
  linear_combination h + he + mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm hh) (sq_nonneg u)

end
end Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
