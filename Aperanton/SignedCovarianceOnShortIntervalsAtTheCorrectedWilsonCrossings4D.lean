import Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# Signed covariance on short intervals at the corrected Wilson crossings

Measure the excess above the corrected allowance by starting at the last
point where the signed action difference was below or at the allowed slope.
Retain the entire deficit when the sampled slope is below its allowance.

The positive term is the signed integral of twice the half-box action
variance minus the full-box action variance, times the two-loop step.
The slope exceeds 1/30 throughout the interval and its length is below
3/8. The lengths reaching back through any earlier first crossing sum
to at most 1/4. After logarithmically many additional doublings none
of the intervals reaches that crossing.

The portions through the first crossing of the base box cost at most
3900 N^4 in total on every prefix, even for varying upper limits.
Removing them and passing to the shifted sum changes the corrected
quantity by at most 3900 N^4 + 3/512. The remaining signed integral
after that crossing is the term that still requires an upper bound.
-/

noncomputable section

open Set Filter MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Psychrotes (carrier_defect_continuous)
open Aperanton.Klitys
  (hasDerivAt_swapDefect4D hasDerivAt_defectSlope analyticAt_defectSlope continuous_defectSlope)
open Aperanton.WiderColdInterval (slope_zero wilson_slope_and_sqrt)
open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_dyadic_le)
open Aperanton.DefectCurvatureSeamCovariance4D (localCovShift defectCurvature_eq_localCovShift)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight target target_eq target_gt)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap first first_eq least successor growth ascent closed_interval samples starting_sides
   dyadic_start can_sample
   coefficients excess tangent)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D
  (shiftedSum sample_floor)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (slope curvature paired can_pair factor factor_pos minimumTime minimum_pos earlyTime
   exact_endpoints endpoints wall1_with_early_time)
open SwapDefectSpine

namespace Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

def step (t : ℝ) := target t - t

def due (m : ℝ) := δ + m / factor

def threshold (t m : ℝ) := due m / step t

theorem step_range {t : ℝ} (ht : base ≤ t) : 0 < step t ∧ step t ≤ 19 / 100 := by
  have ht' : 0 < t := by linarith only [ht]
  refine ⟨sub_pos.mpr (target_gt ht'),?_⟩
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hs : speed ≤ 13 / 100 := by
    unfold speed
    have hp := Aperanton.ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  have hr : logWeight ≤ 8 / 100 := by unfold logWeight; linarith only [hu]
  have he : speed * logWeight / t ≤ 6 / 100 := by
    apply (div_le_iff₀ ht').mpr
    linarith only [ht,mul_le_mul hs hr coefficients.1.le (by norm_num)]
  unfold step
  rw [target_eq]
  linarith only [hs,he]

theorem threshold_floor {t m : ℝ} (ht : base ≤ t) (hm : 0 ≤ m) :
    1 / 30 < threshold t m := by
  apply (lt_div_iff₀ (step_range ht).1).mpr
  unfold due cap
  linarith only [(step_range ht).2,div_nonneg hm factor_pos.le]

def start (L : ℕ) (t m : ℝ) :=
  sSup (Icc (0 : ℝ) t ∩ {x | slope L x ≤ threshold t m})

/-- This interval degenerates to one point whenever the allowance is met. -/
theorem locate {L : ℕ} (hL : 0 < L) {t m : ℝ} (ht : base ≤ t) (hm : 0 ≤ m) :
    start L t m ∈ Icc (0 : ℝ) t ∧
    slope L (start L t m) = min (slope L t) (threshold t m) ∧
    (∀ x ∈ Ioc (start L t m) t, threshold t m < slope L x) ∧
    (∀ x ∈ Icc (0 : ℝ) t, slope L x ≤ threshold t m → x ≤ start L t m) := by
  let S := Icc (0 : ℝ) t ∩ {x | slope L x ≤ threshold t m}
  have hc : Continuous (slope L) :=
    continuous_defectSlope su2GaugeCarrier.continuous_wilsonPlaq _
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hz : slope L 0 = 0 := slope_zero su2GaugeCarrier (by omega)
  have hn : S.Nonempty :=
    ⟨0,⟨le_rfl,by linarith only [ht]⟩,show slope L 0 ≤ threshold t m by
      linarith only [hz,threshold_floor ht hm]⟩
  have hg : IsGreatest S (start L t m) :=
    ⟨hk.isClosed.csSup_mem hn hk.bddAbove,fun _ h ↦ le_csSup hk.bddAbove h⟩
  have hlo := hg.1.1.1
  have hhi := hg.1.1.2
  have hv : slope L (start L t m) ≤ threshold t m := hg.1.2
  refine ⟨hg.1.1,?_,fun x hx ↦ lt_of_not_ge fun h ↦
    hx.1.not_ge (hg.2 ⟨⟨hlo.trans hx.1.le,hx.2⟩,h⟩),fun x hx h ↦ hg.2 ⟨hx,h⟩⟩
  rcases le_total (slope L t) (threshold t m) with h|h
  · have he := hg.2 (show t ∈ S from ⟨⟨hlo.trans hhi,le_rfl⟩,h⟩)
    rw [le_antisymm hhi he,min_eq_left h]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hhi hc.continuousOn
    (show threshold t m ∈ Icc _ _ from ⟨hv,h⟩)
  have hh := hg.2 (show x ∈ S from ⟨⟨hlo.trans hx.1,hx.2⟩,he.le⟩)
  rw [min_eq_right h,le_antisymm hx.1 hh,he]

theorem short {L : ℕ} (hL : 0 < L) {t m : ℝ} (ht : base ≤ t) (hm : 0 ≤ m)
    (ha : A t (2 * L) < 1 / 80) :
    t - start L t m < 3 / 8 ∧
    ∀ x ∈ Ioc (start L t m) t,
      x - start L t m < 30 * (A x (2 * L) - A (start L t m) (2 * L)) := by
  obtain ⟨hs,_,h,_⟩ := locate hL ht hm
  have hr (x : ℝ) (hx : x ∈ Ioc (start L t m) t) :
      x - start L t m < 30 * (A x (2 * L) - A (start L t m) (2 * L)) := by
    obtain ⟨a,ha',he⟩ := exists_hasDerivAt_eq_slope
      (fun b ↦ A b (2 * L)) (slope L) hx.1
      (carrier_defect_continuous su2GaugeCarrier _).continuousOn
      (fun _ hu ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
        (hs.1.trans_lt hu.1) (by omega))
    have hh := (threshold_floor ht hm).trans (h a ⟨ha'.1,ha'.2.le.trans hx.2⟩)
    rw [he] at hh
    linarith only [(lt_div_iff₀ (sub_pos.mpr hx.1)).mp hh]
  refine ⟨?_,hr⟩
  rcases hs.2.eq_or_lt with he|he
  · rw [he]; norm_num
  have hn : 0 ≤ A (start L t m) (2 * L) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  linarith only [hr t ⟨he,le_rfl⟩,ha,hn]

def weightedShift (L : ℕ) (x : ℝ) :=
  16 * ((2 * L : ℕ) : ℝ) ^ 4 * localCovShift SU2Group su2GaugeCarrier.wilsonPlaq x (2 * L)

theorem signed_variance (L : ℕ) (x : ℝ) : weightedShift L x = curvature L x :=
  (defectCurvature_eq_localCovShift su2GaugeCarrier.continuous_wilsonPlaq x (2 * L)).symm

theorem derivative (L : ℕ) (x : ℝ) : HasDerivAt (slope L) (weightedShift L x) x := by
  rw [signed_variance]
  exact hasDerivAt_defectSlope su2GaugeCarrier.continuous_wilsonPlaq x (2 * L)

theorem continuous_shift (L : ℕ) : Continuous (weightedShift L) := by
  have hd : weightedShift L = deriv (slope L) := funext fun x ↦ (derivative L x).deriv.symm
  rw [hd]
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have ha : AnalyticAt ℝ (slope L) t :=
    analyticAt_defectSlope su2GaugeCarrier.continuous_wilsonPlaq t (2 * L)
  exact ha.deriv.continuousAt

theorem integrated (L : ℕ) (a b : ℝ) :
    (∫ x in a..b, weightedShift L x) = slope L b - slope L a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ derivative L x)
    ((continuous_shift L).intervalIntegrable a b)

def charge (L : ℕ) (t m : ℝ) :=
  step t * ∫ x in start L t m..t, weightedShift L x

def saving (L : ℕ) (t m : ℝ) :=
  max 0 (due m - tangent L t)

theorem charge_eq {L : ℕ} (hL : 0 < L) {t m : ℝ} (ht : base ≤ t) (hm : 0 ≤ m) :
    charge L t m = max 0 (tangent L t - due m) := by
  have hp := (step_range ht).1
  rw [charge,integrated,(locate hL ht hm).2.1]
  change step t * _ = max 0 (step t * slope L t - due m)
  unfold threshold
  rw [mul_sub,mul_min_of_nonneg _ _ hp.le,mul_div_cancel₀ _ hp.ne']
  rcases le_total (step t * slope L t) (due m) with h|h
  · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

/-- The number of previous dyadic crossings needed on the k-th box. -/
def reach (N k : ℕ) := Nat.clog 2 (5 * k + 4 * Nat.clog 2 N + 22)

private lemma geom {k q d : ℕ} (h : 5 * k + 4 * q + 22 ≤ 2 ^ d) :
    3072 * ((2 : ℝ) ^ (k + q)) ^ 4 * (1 / 2) ^ (2 ^ d) ≤
      (1 / 2 : ℝ) ^ k / 1024 := by
  have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  refine (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 3072 * ((2 : ℝ) ^ (k + q)) ^ 4)).trans ?_
  rw [show 5 * k + 4 * q + 22 = (k + q) * 4 + k + 22 by omega,
      pow_add (1 / 2 : ℝ) _ 22,pow_add (1 / 2 : ℝ) _ k]
  rw [← pow_mul,one_div,inv_pow,inv_pow,inv_pow]
  field_simp
  norm_num

theorem remote_slope {N i k : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    (hi : i + reach N k ≤ k) {x : ℝ} (hx : x ∈ Icc base (first (dyadicConfBase N i))) :
    |slope (dyadicConfBase N k) x| ≤ (1 / 2 : ℝ) ^ k / 1024 := by
  let d := k - i
  let q := Nat.clog 2 N
  have hd : 5 * k + 4 * q + 22 ≤ 2 ^ d := by
    apply (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp
    change reach N k ≤ k - i
    omega
  have hl : 2 ^ (d + 1) * dyadicConfBase N i = 2 * dyadicConfBase N k := by
    have he : d + 1 + i = k + 1 := by unfold d; omega
    unfold dyadicConfBase
    rw [← mul_assoc,← pow_add,he,pow_succ]
    ring
  have ha := closed_interval (dyadicConfBase_pos hN i) (dyadic_start hb i) hx
  have hh := forty_mul_swapDefect4D_dyadic_le su2GaugeCarrier x ha (d + 1)
  rw [hl,pow_succ 2 d,pow_mul] at hh
  have hn : 0 ≤ A x (2 * dyadicConfBase N k) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have hr : Real.sqrt (A x (2 * dyadicConfBase N k)) ≤ (1 / 2 : ℝ) ^ (2 ^ d) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [hh,hn]⟩
  have hj := dyadicConfBase_pos hN k
  have hp : 0 ≤ x := by linarith only [hx.1]
  have he := (wilson_slope_and_sqrt su2GaugeCarrier (show 0 < 2 * dyadicConfBase N k by
    omega)).1 x hp
  have hb' : (dyadicConfBase N k : ℝ) ≤ 2 ^ (k + q) := by
    exact_mod_cast (show dyadicConfBase N k ≤ 2 ^ (k + q) by
      rw [dyadicConfBase,pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) N))
  refine he.trans (le_trans ?_ (geom hd))
  apply mul_le_mul _ hr (Real.sqrt_nonneg _) (by positivity)
  push_cast
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hb' 4]

theorem remote_variance {N i k : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    (hi : i + reach N k ≤ k) {x : ℝ} (hx : x ∈ Icc base (first (dyadicConfBase N i))) :
    |∫ t in (0 : ℝ)..x, weightedShift (dyadicConfBase N k) t| ≤
      (1 / 2 : ℝ) ^ k / 1024 := by
  have hp := dyadicConfBase_pos hN k
  have hz : slope (dyadicConfBase N k) 0 = 0 := slope_zero su2GaugeCarrier (by omega)
  rw [integrated,hz,sub_zero]
  exact remote_slope hN hb hi hx

theorem before_start {N i k : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    (hi : i + reach N k ≤ k) {t m : ℝ} (ht : base ≤ t) (hm : 0 ≤ m)
    (ht' : first (dyadicConfBase N i) ≤ t) :
    first (dyadicConfBase N i) ≤ start (dyadicConfBase N k) t m := by
  have hp := dyadicConfBase_pos hN i
  have hx : base ≤ first (dyadicConfBase N i) :=
    (least hp).1.1
  apply (locate (dyadicConfBase_pos hN k) ht hm).2.2.2 _ ⟨by linarith only [hx],ht'⟩
  have hh := remote_slope hN hb hi (x := first (dyadicConfBase N i)) ⟨hx,le_rfl⟩
  refine (le_abs_self _).trans (hh.trans ?_)
  have he := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)
  linarith only [threshold_floor ht hm,he]

private lemma geometric (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [div_eq_mul_inv _ ((1 / 2 : ℝ) - 1),show ((1 / 2 : ℝ) - 1)⁻¹ = -2 by norm_num]
  linarith only [hp]

/-- The entire discarded signed covariance integral is uniformly
summable, even if the earlier observation on each box varies. -/
theorem remote_total {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    (x : ℕ → ℝ) (hx : ∀ k, x k = 0 ∨
      ∃ i, i + reach N k ≤ k ∧ x k ∈ Icc base (first (dyadicConfBase N i))) (n : ℕ) :
    ∑ k ∈ Finset.range n, |∫ t in (0 : ℝ)..x k, weightedShift (dyadicConfBase N k) t| ≤
      1 / 512 := by
  refine le_trans (b := ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k / 1024) ?_ ?_
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases hx k with hk|⟨i,hi,he⟩
    · rw [hk,intervalIntegral.integral_same,abs_zero]
      positivity
    exact remote_variance hN hb hi he
  rw [← Finset.sum_div]
  linarith only [geometric n]

variable (N : ℕ) [NeZero N] (z u : ℕ → ℝ)

def left (N : ℕ) (z u : ℕ → ℝ) (k : ℕ) :=
  start (dyadicConfBase N k) (z k) (minimumTime N u k)

omit [NeZero N] in
private lemma higher (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) {i k : ℕ} (hi : i ≤ k) :
    first (dyadicConfBase N i) < z k := by
  have hm : StrictMono (fun j ↦ first (dyadicConfBase N j)) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [successor]
    exact growth
      (dyadicConfBase_pos hN j) (dyadic_start hb j)
  have hl := ascent
    (dyadicConfBase_pos hN k) (dyadic_start hb k)
  exact (hm.monotone hi).trans_lt (hl.1.trans_lt (hs k).1.1)

theorem support_window (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    (k : ℕ) :
    z k - left N z u k < 3 / 8 ∧
    (∀ i, i + reach N k ≤ k → first (dyadicConfBase N i) ≤ left N z u k) ∧
    (∀ t ∈ Ioc (left N z u k) (z k), 1 / 30 < slope (dyadicConfBase N k) t) := by
  have ht := sample_floor N z hb hs k
  have hp := (minimum_pos N u hu k).le
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  refine ⟨(short hl ht hp (hs k).2.1.2).1,fun i hi ↦ ?_,fun t h ↦
    (threshold_floor ht hp).trans ((locate hl ht hp).2.2.1 t h)⟩
  exact before_start (NeZero.pos N) hb hi ht hp
    (higher N z (NeZero.pos N) hb hs (by omega)).le

/-- The intersection with any earlier crossing has length bounded
by a doubly exponential sequence in the number of intervening scales. -/
theorem penetration (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    (i j : ℕ) :
    max 0 (first (dyadicConfBase N i) - left N z u (i + j)) ≤
      3 / 4 * (1 / 2 : ℝ) ^ (2 ^ (j + 1)) := by
  apply max_le (by positivity)
  rcases le_or_gt (first (dyadicConfBase N i)) (left N z u (i + j)) with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have hN := NeZero.pos N
  have hh := forty_mul_swapDefect4D_dyadic_le su2GaugeCarrier _
    (first_eq (dyadicConfBase_pos hN i) (dyadic_start hb i)).le (j + 1)
  rw [show 2 ^ (j + 1) * dyadicConfBase N i = 2 * dyadicConfBase N (i + j) by
    unfold dyadicConfBase; rw [pow_succ,pow_add]; ring] at hh
  have hr := (short (dyadicConfBase_pos hN (i + j)) (sample_floor N z hb hs _)
    (minimum_pos N u hu _).le (hs (i + j)).2.1.2).2 _
      ⟨h,(higher N z hN hb hs (Nat.le_add_right i j)).le⟩
  have hn : 0 ≤ A (left N z u (i + j)) (2 * dyadicConfBase N (i + j)) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  unfold left at hn ⊢
  linarith only [hr,hn,hh]

theorem aggregate_penetration (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    (i n : ℕ) :
    ∑ j ∈ Finset.range n, max 0 (first (dyadicConfBase N i) - left N z u (i + j)) ≤
      1 / 4 := by
  have hpow (j : ℕ) : 2 * j + 2 ≤ 2 ^ (j + 1) := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ _ (j + 1)]; omega
  refine le_trans (b := ∑ j ∈ Finset.range n, 3 / 16 * (1 / 4 : ℝ) ^ j) ?_ ?_
  · refine Finset.sum_le_sum fun j _ ↦ (penetration N z u hb hs hu i j).trans ?_
    have he := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hpow j)
    rw [pow_add (1 / 2 : ℝ) (2 * j) 2,pow_mul (1 / 2 : ℝ) 2 j] at he
    norm_num at he
    linarith only [he]
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  rw [div_eq_mul_inv _ ((1 / 4 : ℝ) - 1),show ((1 / 4 : ℝ) - 1)⁻¹ = -4 / 3 by norm_num]
  linarith only [show 0 ≤ (1 / 4 : ℝ) ^ n by positivity]

def positivePart (N : ℕ) (z u : ℕ → ℝ) (k : ℕ) :=
  charge (dyadicConfBase N k) (z k) (minimumTime N u k)

def negativePart (N : ℕ) (z u : ℕ → ℝ) (k : ℕ) :=
  saving (dyadicConfBase N k) (z k) (minimumTime N u k)

def net (N : ℕ) (z u : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (positivePart N z u k - negativePart N z u k)

theorem exact_net (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) (n : ℕ) :
    net N z u n = excess N z n - earlyTime N u n / factor := by
  unfold net excess earlyTime
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold positivePart negativePart saving
  rw [charge_eq (dyadicConfBase_pos (NeZero.pos N) k) (sample_floor N z hb hs k)
    (minimum_pos N u hu k).le]
  rcases le_total (tangent (dyadicConfBase N k) (z k)) (due (minimumTime N u k)) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    unfold due
    ring
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    unfold due
    ring

theorem comparison (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) (n : ℕ) :
    |shiftedSum N z n 128 - earlyTime N u n / factor - net N z u n| ≤ 3 / 512 := by
  rw [exact_net N z u hb hs hu n,sub_sub_sub_cancel_right,abs_sub_comm,
    exact_endpoints N z hs]
  exact endpoints N z hb hs n

theorem corrected_iff (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) :
    (∃ B : ℝ, ∀ n, shiftedSum N z n 128 ≤ B + earlyTime N u n / factor) ↔
      ∃ C : ℝ, ∀ n, net N z u n ≤ C := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B + 3 / 512,fun n ↦ by
      linarith only [hB n,(abs_le.mp (comparison N z u hb hs hu n)).1]⟩
  · rintro ⟨C,hC⟩
    exact ⟨C + 3 / 512,fun n ↦ by
      linarith only [hC n,(abs_le.mp (comparison N z u hb hs hu n)).2]⟩

theorem wall1_of_integrated_covariance (hb : A base N ≤ 1 / 80)
    (hs : samples N z) (hu : paired N u) {C : ℝ} (hC : ∀ n, net N z u n ≤ C) : Goal₁ := by
  obtain ⟨_,h⟩ := (corrected_iff N z u hb hs hu).mpr ⟨C,hC⟩
  exact (wall1_with_early_time N z u hb hs hu h).2

/-- Cap the covariance integral at a coupling x, with zero if x lies
to the left of the interval. -/
def through (L : ℕ) (t m x : ℝ) :=
  step t * ∫ y in start L t m..max (start L t m) (min x t), weightedShift L y

def decay (k : ℕ) := (16 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 ^ k)

theorem decay_total (n : ℕ) : ∑ k ∈ Finset.range n, decay k ≤ 39 := by
  have hs (k : ℕ) : decay (k + 4) ≤ (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num [decay]
    | succ k ih =>
      have h : (1 / 2 : ℝ) ^ (2 ^ (k + 4)) ≤ 1 / 32 := by
        have he : 5 ≤ 2 ^ (k + 4) :=
          (show 5 ≤ 2 ^ 4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
        exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          he).trans (by norm_num)
      rw [show k + 1 + 4 = k + 4 + 1 by omega,decay,pow_succ,pow_succ 2 (k + 4),pow_mul,
        pow_succ _ k]
      unfold decay at ih
      convert mul_le_mul ih (show 16 * (1 / 2 : ℝ) ^ (2 ^ (k + 4)) ≤ 1 / 2 by
        linarith only [h]) (by positivity) (by positivity) using 1
      ring
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show n ≤ 4 + n by omega)) (f := decay)
    (fun k _ _ ↦ by unfold decay; positivity)).trans ?_
  rw [Finset.sum_range_add]
  have h₁ : ∑ k ∈ Finset.range 4, decay k = 73 / 2 := by
    norm_num [Finset.sum_range_succ,decay]
  have h₂ : ∑ k ∈ Finset.range n, decay (4 + k) ≤ 2 := by
    refine (Finset.sum_le_sum (fun k _ ↦ ?_)).trans (geometric n)
    rw [Nat.add_comm 4 k]
    exact hs k
  linarith only [h₁,h₂]

omit [NeZero N] in
theorem cold_slope (hN : 0 < N) (k : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (ha : A x N ≤ 1 / 80) :
    |slope (dyadicConfBase N k) x| ≤ 512 * (N : ℝ) ^ 4 * decay k := by
  have hh := forty_mul_swapDefect4D_dyadic_le su2GaugeCarrier x ha (k + 1)
  rw [show 2 ^ (k + 1) * N = 2 * dyadicConfBase N k by
    unfold dyadicConfBase; ring,pow_succ 2 k,pow_mul] at hh
  have hn : 0 ≤ A x (2 * dyadicConfBase N k) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have hr : Real.sqrt (A x (2 * dyadicConfBase N k)) ≤ (1 / 2 : ℝ) ^ (2 ^ k) / 6 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [hh,hn]⟩
  have hj := dyadicConfBase_pos hN k
  have he := (wilson_slope_and_sqrt su2GaugeCarrier (show 0 < 2 * dyadicConfBase N k by
    omega)).1 x hx
  refine he.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_)
  unfold dyadicConfBase decay
  push_cast
  rw [mul_pow,mul_pow,← pow_mul,mul_comm k 4,pow_mul]
  norm_num
  ring

theorem through_bounds (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc base (first N)) :
    0 ≤ through (dyadicConfBase N k) (z k) (minimumTime N u k) x ∧
    through (dyadicConfBase N k) (z k) (minimumTime N u k) x ≤
      100 * (N : ℝ) ^ 4 * decay k := by
  have hN := NeZero.pos N
  have ht := sample_floor N z hb hs k
  have hp := (minimum_pos N u hu k).le
  have hx' : x ≤ z k := by
    have hh := higher N z hN hb hs (Nat.zero_le k)
    simpa only [dyadicConfBase,pow_zero,one_mul] using
      (show x ≤ first (dyadicConfBase N 0) from by simpa [dyadicConfBase] using hx.2).trans hh.le
  rw [through,min_eq_left hx',integrated]
  rcases le_total x (left N z u k) with hh|hh
  · unfold left at hh
    rw [max_eq_left hh,sub_self,mul_zero]
    exact ⟨le_rfl,by unfold decay; positivity⟩
  unfold left at hh
  rw [max_eq_right hh]
  rcases hh.eq_or_lt with he|he
  · rw [he,sub_self,mul_zero]
    exact ⟨le_rfl,by unfold decay; positivity⟩
  have hl := locate (dyadicConfBase_pos hN k) ht hp
  have hv := hl.2.2.1 x ⟨he,hx'⟩
  have hz : 0 < slope (dyadicConfBase N k) (z k) := by
    have h' := (hs k).2.2.1
    have hz' : 0 < z k := by linarith only [ht]
    exact pos_of_mul_pos_right h' (add_pos one_pos (div_pos coefficients.1 hz')).le
  rw [hl.2.1]
  have hn := lt_min hz (lt_trans (by norm_num : (0 : ℝ) < 1 / 30) (threshold_floor ht hp))
  have hi := (min_le_right (slope (dyadicConfBase N k) (z k)) _).trans hv.le
  have hcost := cold_slope N hN k (show 0 ≤ x by linarith only [hx.1]) (closed_interval hN hb hx)
  refine ⟨mul_nonneg (step_range ht).1.le (sub_nonneg.mpr hi),?_⟩
  have hh' := (sub_le_self _ hn.le).trans ((le_abs_self _).trans hcost)
  refine (mul_le_mul (step_range ht).2 hh' (sub_nonneg.mpr hi) (by norm_num)).trans ?_
  linarith only [show 0 ≤ (N : ℝ) ^ 4 * decay k by unfold decay; positivity]

theorem uniform_through_first (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    (x : ℕ → ℝ) (hx : ∀ k, x k ∈ Icc base (first N)) (n : ℕ) :
    ∑ k ∈ Finset.range n, |through (dyadicConfBase N k) (z k) (minimumTime N u k) (x k)| ≤
      3900 * (N : ℝ) ^ 4 := by
  refine le_trans (b := ∑ k ∈ Finset.range n, 100 * (N : ℝ) ^ 4 * decay k) ?_ ?_
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨hp,hu'⟩ := through_bounds N z u hb hs hu k (hx k)
    rwa [abs_of_nonneg hp]
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (decay_total n) (show 0 ≤ (N : ℝ) ^ 4 by positivity)]

/-- Only the parts strictly beyond the first crossing of the base
box remain, with all negative contributions still included. -/
def beyond (N : ℕ) (z u : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (step (z k) *
    (∫ y in max (left N z u k) (first N)..z k, weightedShift (dyadicConfBase N k) y) -
     negativePart N z u k)

theorem remove_first (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) (n : ℕ) :
    |shiftedSum N z n 128 - earlyTime N u n / factor - beyond N z u n| ≤
      3900 * (N : ℝ) ^ 4 + 3 / 512 := by
  have hi : first N ∈ Icc base (first N) := ⟨(least (NeZero.pos N)).1.1,le_rfl⟩
  have he : net N z u n - beyond N z u n =
      ∑ k ∈ Finset.range n, through (dyadicConfBase N k) (z k) (minimumTime N u k) (first N) := by
    unfold net beyond
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hh : first N ≤ z k := by
      simpa [dyadicConfBase] using (higher N z (NeZero.pos N) hb hs (Nat.zero_le k)).le
    unfold positivePart charge through left
    rw [min_eq_left hh,integrated,integrated,integrated]
    ring
  have hle := (Finset.abs_sum_le_sum_abs _ _).trans
    (uniform_through_first N z u hb hs hu (fun _ ↦ first N) (fun _ ↦ hi) n)
  rw [← he] at hle
  have ht := abs_le.mp (comparison N z u hb hs hu n)
  exact abs_le.mpr ⟨by linarith only [ht.1,(abs_le.mp hle).1],
    by linarith only [ht.2,(abs_le.mp hle).2]⟩

theorem beyond_iff (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) :
    (∃ B : ℝ, ∀ n, shiftedSum N z n 128 ≤ B + earlyTime N u n / factor) ↔
      ∃ C : ℝ, ∀ n, beyond N z u n ≤ C := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B + 3900 * (N : ℝ) ^ 4 + 3 / 512,fun n ↦ by
      linarith only [hB n,(abs_le.mp (remove_first N z u hb hs hu n)).1]⟩
  · rintro ⟨C,hC⟩
    exact ⟨C + 3900 * (N : ℝ) ^ 4 + 3 / 512,fun n ↦ by
      linarith only [hC n,(abs_le.mp (remove_first N z u hb hs hu n)).2]⟩

theorem actual_crossings :
    ∀ᶠ M : ℕ in atTop, ∃ _hM : NeZero M, (∃ y, samples M y) ∧ (∃ v, paired M v) ∧
      ∀ y v, samples M y → paired M v →
        (∀ n, |shiftedSum M y n 128 - earlyTime M v n / factor - beyond M y v n| ≤
          3900 * (M : ℝ) ^ 4 + 3 / 512) ∧
        ((∃ C : ℝ, ∀ n, beyond M y v n ≤ C) → Goal₁) := by
  filter_upwards [starting_sides] with M hM
  let _ : NeZero M := ⟨hM.1.ne'⟩
  refine ⟨inferInstance,can_sample hM.1 hM.2,can_pair M hM.2,fun y v hy hv ↦
    ⟨remove_first M y v hM.2 hy hv,fun h ↦ ?_⟩⟩
  obtain ⟨_,hh⟩ := (beyond_iff M y v hM.2 hy hv).mpr h
  exact (wall1_with_early_time M y v hM.2 hy hv hh).2

end Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
