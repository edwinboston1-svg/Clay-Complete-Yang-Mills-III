/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CumulativeControlOfTheSignedAngularTrialOnTheWilsonCrossings4D
import Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D

/-!
# Signed magnetic area between consecutive first Wilson crossings

Use the entire interval, including the portion before the last ascent.
The action multiplied by the force factor has a derivative bounded above
by the signed magnetic differences plus the retained energy. The other
term in the derivative is nonpositive. The defect at the starting end
lies strictly below the cap. Spend any fixed positive fraction of that
reserve on the retained field and the change of clock. The remaining
error telescopes along the actual consecutive intervals.
-/

namespace Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys (defectSlope hasDerivAt_swapDefect4D)
open Aperanton.Psychrotes (carrier_defect_continuous)
open Aperanton.PlaquetteSliceCumulant4D (continuous_ymExpect4D_param)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt rate samples first least first_eq dyadic_start coefficients successor
   credit credit_nonneg first_pos growth time_deriv)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (logWeight lowerClock speed)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (margin margin_pos start_below)
open Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D
  (best best_range quadratic elapsed elapsed_eq)
open Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
  (spread differences differences_cont slope_split)
open Aperanton.CumulativeControlOfTheSignedAngularTrialOnTheWilsonCrossings4D
  (scale retained rate_cost duration_sum angularRate angular_error charge
   clippedTime magneticTrial price)
open Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D
  (allowance allowance_summable)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)

def critical := δ / speed

theorem critical_pos : 0 < critical := div_pos (sub_pos.mpr cap_lt) coefficients.2

private theorem speed_lt : speed < 1 := by
  unfold speed
  have hx := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
  linarith only [faithfulOneLoopSlope_le_window su2F rfl,
    mul_lt_mul_of_pos_left Real.log_two_lt_d9 hx]

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N

def start (k : ℕ) := first (L k)
def spanTime (k : ℕ) := lowerClock (start N (k+1)) - lowerClock (start N k)
def reserve (k : ℕ) := cap - A (start N k) (2 * L k)
def field (k : ℕ) (t : ℝ) := spread (2 * L k) t k k k k
def area (k : ℕ) := ∫ t in start N k..start N (k+1), (field N k t - critical)

theorem start_floor (k : ℕ) : base ≤ start N k :=
  (least (dyadicConfBase_pos (NeZero.pos N) k)).1.1

theorem start_pos (k : ℕ) : 0 < start N k :=
  first_pos (dyadicConfBase_pos (NeZero.pos N) k)

theorem start_growth (hb : A base N ≤ 1 / 80) (k : ℕ) : start N k < start N (k+1) := by
  unfold start
  rw [successor]
  exact growth (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)

theorem reserve_floor (hb : A base N ≤ 1 / 80) (k : ℕ) : margin ≤ reserve N k :=
  le_sub_comm.mp (start_below (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k))

theorem field_cont (k : ℕ) : Continuous (field N k) := by
  have h (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] :=
    continuous_ymExpect4D_param (continuous_charPlaq G su2FundRep) P
      (fun _ ↦ differences k k) ((differences_cont k k).comp continuous_snd)
  exact (h (boxFull4D (2 * L k))).sub (continuous_const.mul (h (boxHalf4D (2 * L k))))

def energy (k : ℕ) (t : ℝ) := (1 + 1/(8*t)) * A t (2 * L k)

def flux (k : ℕ) (t : ℝ) :=
  (1 + 1/(8*t)) * defectSlope χ t (2 * L k) - 8/(8*t)^2 * A t (2 * L k)

theorem energy_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energy N k) (flux N k t) t := by
  have hp := dyadicConfBase_pos (NeZero.pos N) k
  have hh := hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht
    (show 0 < 2 * L k by omega)
  have hd := (((hasDerivAt_const t (1:ℝ)).div
    ((hasDerivAt_id' t).const_mul 8) (by positivity)).const_add 1).mul hh
  convert hd using 1
  · rfl
  simp only [Pi.div_apply]
  change (1+1/(8*t)) * defectSlope χ t (2*L k) - _ =
    _ * A t (2 * L k) + _ * defectSlope χ t (2*L k)
  ring

theorem flux_upper (hN : 2 ≤ N) (k : ℕ) {t : ℝ} (ht : start N k ≤ t) :
    flux N k t ≤ field N k t + scale N / start N k := by
  have hx := start_pos N k
  have hp := hx.trans_le ht
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  have ha : 0 ≤ A t (2 * L k) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  unfold flux field
  rw [slope_split (by omega : 2 ≤ 2 * L k) hp k k k k]
  refine (sub_le_self _ (mul_nonneg (by positivity) ha)).trans (add_le_add le_rfl ?_)
  exact (le_abs_self _).trans ((retained N hN k hp).trans
    (div_le_div_of_nonneg_left (by unfold scale; positivity) hx ht))

theorem area_floor (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (k : ℕ) :
    let x := start N k
    let y := start N (k+1)
    δ + reserve N k ≤ area N k + critical * (y-x) + (scale N + 1) * (y-x) / x := by
  intro x y
  have hx : 0 < x := start_pos N k
  have hy : 0 < y := start_pos N _
  have hh : x ≤ y := (start_growth N hb k).le
  have ha : A y (2 * L k) = 1 / 80 := by
    unfold y start
    rw [successor]
    exact first_eq (by have := dyadicConfBase_pos (NeZero.pos N) k; omega)
      (by rw [← successor]; exact dyadic_start hb (k+1))
  have hu : A x (2 * L k) ≤ 1/80 :=
    (start_below (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)).trans
      ((sub_le_self _ margin_pos.le).trans cap_lt.le)
  have hl : δ + reserve N k ≤ energy N k y - energy N k x + (y-x)/x := by
    unfold energy reserve
    rw [ha]
    change δ + (cap - A x _) ≤ _
    have hf : (1/80:ℝ) / (8*x) - (1/80:ℝ) / (8*y) ≤ (y-x)/x := by
      have hs : base ≤ y := start_floor N _
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 640*y - 1 by linarith only [hs])]
    linear_combination hf + mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / (8*x))
  have hd (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 < t := by
    rw [Set.uIcc_of_le hh] at ht
    exact hx.trans_le ht.1
  have hi : IntervalIntegrable (flux N k) volume x y := by
    have hf : ContinuousOn (flux N k) (Set.uIcc x y) := by
      have hi := (Klitys.continuous_defectSlope (continuous_charPlaq G su2FundRep) (2*L k))
      have hj := carrier_defect_continuous su2GaugeCarrier (2*L k)
      have hm : ContinuousOn (fun t : ℝ ↦ 8*t) (Set.uIcc x y) :=
        (continuous_const.mul continuous_id').continuousOn
      have hn (t : ℝ) (ht : t ∈ Set.uIcc x y) : 8*t ≠ 0 := by have := hd t ht; positivity
      exact ((continuousOn_const.add (continuousOn_const.div hm hn)).mul hi.continuousOn).sub
        ((continuousOn_const.div (hm.pow 2) (fun t ht ↦ pow_ne_zero _ (hn t ht))).mul
          hj.continuousOn)
    exact hf.intervalIntegrable
  have hc : IntervalIntegrable (fun t ↦ field N k t - critical) volume x y :=
    ((field_cont N k).sub continuous_const).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hh hi
    (hc.add (intervalIntegrable_const (c := critical + scale N / x))) fun t ht ↦ by
      change flux N k t ≤ field N k t - critical + (critical + scale N / x)
      linarith only [flux_upper N hN k (t := t) ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ energy_deriv N k (hd t ht)) hi,
    intervalIntegral.integral_add hc intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at h
  change _ ≤ area N k + _ at h
  linear_combination h + hl

private theorem clock (hb : A base N ≤ 1 / 80) (k : ℕ) :
    let x := start N k
    let y := start N (k+1)
    (y-x)/2 ≤ spanTime N k ∧ y-x ≤ spanTime N k + (y-x)/x := by
  intro x y
  have hx : 0 < x := start_pos N k
  have hl : base ≤ x := start_floor N k
  have hh : x < y := start_growth N hb k
  have hw := coefficients.1
  have hb' : logWeight ≤ base := by
    unfold logWeight
    linarith only [faithfulOneLoopSlope_le_window su2F rfl]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun u ↦ u / (u + logWeight)) hh
    (fun u hu ↦ (time_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ time_deriv (hx.trans hu.1))
  have hp := hx.trans ht.1
  have hc : 1/2 ≤ t / (t+logWeight) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hb',hl,ht.1])
  have hd : 1 - t / (t+logWeight) ≤ 1/x := by
    field_simp
    linarith only [ht.1,hw,mul_le_mul_of_nonneg_right hb' hx.le,hx]
  have h := (eq_div_iff (sub_pos.mpr hh).ne').mp he
  change _ = spanTime N k at h
  rw [← h]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hh.le)]
  · linear_combination mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hh.le)

private theorem short_price {x y D a : ℝ} (hx : base ≤ x) (hy : x < y)
    (hl : y - x ≤ 2) (ha : 0 < a) :
    D * (y-x)/x ≤ a + 6*D^2/a * (1/x - 1/y) := by
  have hp : 0 < x := by linarith only [hx]
  have hq := hp.trans hy
  have hc : (y-x)/x^2 ≤ 12 * (1/x - 1/y) := by
    field_simp
    linarith only [hl,hx]
  have hd : D/x ≤ a/2 + D^2/(2*a) / x^2 := by
    field_simp
    nlinarith only [sq_nonneg (D-a*x)]
  have ha' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a/2)
  have hb' := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hy.le)
  have hc' := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ D^2/(2*a))
  linear_combination ha' + hb' + hc'

def drop (k : ℕ) := 1 / start N k - 1 / start N (k+1)

def cost (ε : ℝ) := 6 * (scale N + 1 + critical)^2 / (ε * margin) / critical

def surplus (ε : ℝ) (k : ℕ) :=
  (area N k - (1 - ε) * reserve N k) / critical

def account (ε : ℝ) (k : ℕ) := min speed (max (speed - 1) (surplus N ε k))

theorem drop_nn (hb : A base N ≤ 1 / 80) (k : ℕ) : 0 ≤ drop N k :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (start_pos N k) (start_growth N hb k).le)

theorem drop_sum (hb : A base N ≤ 1 / 80) (I : Finset ℕ) :
    ∑ k ∈ I, drop N k ≤ 1 / base := by
  let n := I.sup id + 1
  have hi : I ⊆ range n := fun k h ↦ mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) h))
  refine (sum_le_sum_of_subset_of_nonneg hi (fun k _ _ ↦ drop_nn N hb k)).trans ?_
  unfold drop
  rw [sum_range_sub' (fun k ↦ 1 / start N k)]
  exact (sub_le_self _ (by have := start_pos N n; positivity)).trans
    (one_div_le_one_div_of_le (by norm_num) (start_floor N 0))

omit [NeZero N] in
theorem cost_nn {ε : ℝ} (he : 0 < ε) : 0 ≤ cost N ε := by
  have hc := critical_pos
  have hm := margin_pos
  unfold cost
  positivity

theorem short_bound (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    {ε : ℝ} (he : 0 < ε) (k : ℕ) (hk : spanTime N k ≤ 1) :
    speed - spanTime N k ≤ surplus N ε k + cost N ε * drop N k := by
  let x := start N k
  let y := start N (k+1)
  obtain ⟨h₁,h₂⟩ := clock N hb k
  have hu : y-x ≤ 2 := by linarith only [h₁,hk]
  have hc := critical_pos
  have hs : critical * speed = δ := div_mul_cancel₀ _ coefficients.2.ne'
  have hp := short_price (D := scale N + 1 + critical)
    (start_floor N k) (start_growth N hb k) hu (mul_pos he margin_pos)
  have hr := mul_le_mul_of_nonneg_left (reserve_floor N hb k) he.le
  have hh := area_floor N hN hb k
  have hl := mul_le_mul_of_nonneg_left h₂ hc.le
  unfold surplus cost drop
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add critical (_ / _) _,mul_div_cancel₀ _ hc.ne',
    ← mul_assoc critical (_ / critical) _,mul_div_cancel₀ _ hc.ne']
  linear_combination hh + hl + hp + hr + hs

theorem account_upper (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    speed - min 1 (spanTime N k) ≤ account N ε k + cost N ε * drop N k := by
  have hn := mul_nonneg (cost_nn N he) (drop_nn N hb k)
  have h₀ : 0 ≤ spanTime N k := le_trans
    (div_nonneg (sub_nonneg.mpr (start_growth N hb k).le) (by norm_num)) (clock N hb k).1
  unfold account
  rw [← sub_le_iff_le_add]
  refine le_min ((sub_le_self _ hn).trans (sub_le_self _ (le_min zero_le_one h₀))) ?_
  rw [sub_le_iff_le_add]
  rcases le_total (spanTime N k) 1 with ht|ht
  · rw [min_eq_right ht]
    exact (short_bound N hN hb he k ht).trans (add_le_add (le_max_right _ _) le_rfl)
  · rw [min_eq_left ht]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right hn)

/-- No condition on any sample or magnetic value. The positive excess
of the clock deficit over the signed area bound has a finite total. -/
theorem clock_excess (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    {ε : ℝ} (he : 0 < ε) (I : Finset ℕ) :
    ∑ k ∈ I, max (speed - spanTime N k - account N ε k) 0 ≤ cost N ε * (1 / base) := by
  have h := mul_le_mul_of_nonneg_left (drop_sum N hb I) (cost_nn N he)
  rw [mul_sum] at h
  refine le_trans (sum_le_sum fun k _ ↦ max_le ?_ (mul_nonneg (cost_nn N he)
    (drop_nn N hb k))) h
  linarith only [account_upper N hN hb he k,min_le_right (1:ℝ) (spanTime N k)]

private theorem best_upper {r : ℝ} (hr : 0 < r) :
    quadratic r (best 1 r) ≤ speed - min 1 (δ / r) := by
  have hd := sub_pos.mpr cap_lt
  unfold quadratic best
  rw [one_mul]
  generalize δ = d at hd ⊢
  split_ifs with h
  · rw [min_eq_left ((le_div_iff₀ hr).mpr (by simpa using h))]
    field_simp
    linarith
  · rw [min_eq_right ((div_le_iff₀ hr).mpr (by simpa using le_of_not_ge h))]
    exact le_of_eq (by field_simp; ring)

variable (z : ℕ → ℝ)

def actualCharge (k : ℕ) :=
  quadratic (rate (L k) (z k)) (magneticTrial N z k) - credit (L k)

private theorem sample_upper (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    quadratic (rate (L k) (z k)) (clippedTime N z k) - credit (L k) ≤
      speed - min 1 (spanTime N k) := by
  have hc := credit_nonneg (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
  have he : spanTime N k = elapsed N z k + credit (L k) := (elapsed_eq N z hs k).symm
  have ha : quadratic (rate (L k) (z k)) (clippedTime N z k) ≤
      speed - min 1 (elapsed N z k) := best_upper (hs k).2.2.1
  rw [he]
  rcases le_total 1 (elapsed N z k) with h|h
  · rw [min_eq_left h] at ha
    linarith only [ha,hc,min_le_left (1:ℝ) (elapsed N z k + credit (L k))]
  · rw [min_eq_right h] at ha
    linarith only [ha,min_le_right (1:ℝ) (elapsed N z k + credit (L k))]

def total (N : ℕ) (ε : ℝ) := price N * (7/base) + cost N ε * (1/base)

theorem actual_excess (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {ε : ℝ} (he : 0 < ε) (I : Finset ℕ) :
    ∑ k ∈ I, max (actualCharge N z k - account N ε k) 0 ≤ total N ε := by
  have hd := sub_pos.mpr cap_lt
  have hp : 0 ≤ price N := by unfold price; positivity
  have hx (k : ℕ) (_ : k ∈ I) :
      max (actualCharge N z k - account N ε k) 0 ≤
        price N * (clippedTime N z k / (z k)^2) + cost N ε * drop N k := by
    have hq : 0 < clippedTime N z k ∧ clippedTime N z k ≤ 1 := best_range one_pos _
    refine max_le ?_ (add_nonneg (mul_nonneg hp (div_nonneg hq.1.le (sq_nonneg _)))
      (mul_nonneg (cost_nn N he) (drop_nn N hb k)))
    unfold actualCharge
    linarith only [rate_cost N z hN hb hs k hq.1.le hq.2,sample_upper N z hb hs k,
      account_upper N hN hb he k]
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (duration_sum N z hb hs I) hp)
    (mul_le_mul_of_nonneg_left (drop_sum N hb I) (cost_nn N he))

def angularTotal (N : ℕ) (ε : ℝ) :=
  total N ε + 2 / δ * ∑' k, allowance (4*N) k

/-- The charges use the actual normalized two-cut angular integral. -/
theorem signed_angular_excess (hN : 2 ≤ N) :
    ∃ j : ℕ, ∀ y : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y →
      ∀ I : Finset ℕ, (∀ k ∈ I, j ≤ k ∧ y k ≤ k) → ∀ ε : ℝ, 0 < ε →
        ∑ k ∈ I, max (charge N y k (magneticTrial N y k) - account N ε k) 0 ≤
          angularTotal N ε := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (angular_error N)
  refine ⟨j,fun y hb hs I hi ε he ↦ ?_⟩
  have hd := sub_pos.mpr cap_lt
  have ha (k : ℕ) (hk : k ∈ I) :
      max (charge N y k (magneticTrial N y k) - account N ε k) 0 ≤
        max (actualCharge N y k - account N ε k) 0 + 2 / δ * allowance (4*N) k := by
    have hq : 0 < magneticTrial N y k ∧ magneticTrial N y k ≤ 1 := best_range one_pos _
    have hl : 0 ≤ allowance (4*N) k := by unfold allowance; positivity
    have hh := (abs_le.mp (hj k (hi k hk).1 y hb hs (hi k hk).2)).2
    have hp : (magneticTrial N y k)^2 / δ ≤ 1 / δ :=
      div_le_div_of_nonneg_right (pow_le_one₀ hq.1.le hq.2) hd.le
    have hu := mul_le_mul_of_nonneg_left hh
      (div_nonneg (sq_nonneg (magneticTrial N y k)) hd.le)
    have hv := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2 * allowance (4*N) k)
    refine max_le (le_trans ?_ (add_le_add (le_max_left _ _) le_rfl))
      (add_nonneg (le_max_right _ _) (by positivity))
    unfold charge actualCharge quadratic
    linear_combination hu + hv
  refine (sum_le_sum ha).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (actual_excess N y hN hb hs he I)
    (mul_le_mul_of_nonneg_left ((allowance_summable (4*N)).sum_le_tsum I
      (fun _ _ ↦ by unfold allowance; positivity)) (by positivity))

/-- Includes exact critical readings and excursions arbitrarily far above
critical. The test concerns the signed area on the entire interval. -/
theorem angular_sum_of_area (hN : 2 ≤ N) :
    ∃ j : ℕ, ∀ y : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y →
      ∀ I : Finset ℕ, (∀ k ∈ I, j ≤ k ∧ y k ≤ k) → ∀ ε : ℝ, 0 < ε →
        (∀ k ∈ I, area N k ≤ (1 - ε) * reserve N k) →
        ∑ k ∈ I, max (charge N y k (magneticTrial N y k)) 0 ≤ angularTotal N ε := by
  obtain ⟨j,hj⟩ := signed_angular_excess N hN
  refine ⟨j,fun y hb hs I hi ε he ha ↦ ?_⟩
  refine le_trans (sum_le_sum ?_) (hj y hb hs I hi ε he)
  intro k hk
  have h : account N ε k ≤ 0 := (min_le_right _ _).trans (max_le
    (sub_nonpos.mpr speed_lt.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha k hk)) critical_pos.le))
  exact max_le_max (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h)) le_rfl


end
end Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
