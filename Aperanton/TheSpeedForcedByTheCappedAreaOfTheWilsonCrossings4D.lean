import Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

/-!
# The speed forced by a bound on the capped Wilson areas

Retain the full saving from the damping estimate and the upper bound on
the two-loop step. The reciprocal estimate then gives a lower bound on
the capped area of the actual first crossings in terms of their speed.

The bound with coefficient 3/2500 forces at least 241/240 of the
one-loop speed, up to a fixed additive constant. The last-cold
summable two-loop law on any positive dyadic base implies both Wall 1
and divergence of the excess over 3n/2500. This law enters explicitly
as a hypothesis.

The finite-volume alternative is unconditional on every sequence of
crossing samples. At every sufficiently large n, either the excess
exceeds a fixed positive multiple of n or all the Wilson defects on
sides at least 2^n satisfy a doubly exponential estimate throughout
a coupling interval extending past the two-loop schedule.
-/

noncomputable section
set_option autoImplicit false

namespace Aperanton.TheSpeedForcedByTheCappedAreaOfTheWilsonCrossings4D

open Finset hiding Icc Ioo Ioc
open Filter Set
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first least first_eq closed_interval cap cap_lt samples tangent tangent_eq coefficients
   rate credit credit_nonneg successor dyadic_start drift time_identity one_multiplier via_collars)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope factor factor_pos)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (step step_range)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D (sample_floor)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (payment payment_sum duration_pos clipped_gap damping damping_min)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D
  (area_bound terminal short lastLow late_damping late_step charge charge_nonneg
   earlyBound bill capped payment_nn)
open SwapDefectSpine

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "ε" => ((3 : ℝ) / 2500)
local notation "limit" => ((1 : ℝ) / 125)
local notation "p" => ((1301 : ℝ) / 10000 * (10 / 239))

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

variable (N : ℕ) [NeZero N] (z : ℕ → ℝ)

private theorem early {L : ℕ} [NeZero L] {t : ℝ} (ht : base ≤ t) (he : t < 331)
    (ha : A t (2 * L) < 1 / 80) (h : δ + 1 < tangent L t) :
    tangent L t ≤ charge L t := by
  have hp : 0 < t := by linarith
  have hd (x : ℝ) (hx : x ∈ Ioo (lastLow L t) t) :
      239 / 10 ≤ damping L x + 239 / 10 := by
    have hx' := (terminal L hp).1.1.trans hx.1
    exact le_add_of_nonneg_left
      ((div_nonneg (by norm_num) hx'.le).trans (damping_min L hx'))
  have hh := mul_le_mul_of_nonneg_left (area_bound L hp ha (by norm_num) hd)
    (step_range ht).1.le
  change δ + 1 < step t * slope L t at h
  change step t * slope L t ≤ _
  rw [charge, ite_eq_left he]
  unfold cap at h
  linarith only [hh,h,(step_range ht).2]

theorem tangent_budget (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (k : ℕ) :
    tangent (dyadicConfBase N k) (z k) ≤ p + bill N z k + 2 * payment N 1 331 k := by
  have hz := sample_floor N z hb hs k
  have hp := payment_nn N (NeZero.pos N) hb k
  have ha := (hs k).2.1.2
  have hL : 2 ≤ dyadicConfBase N k := hN.trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  rcases lt_or_ge (z k) 331 with ht|ht
  · by_cases hc : tangent (dyadicConfBase N k) (z k) ≤ δ + 1
    · have hx := clipped_gap _ one_pos (dyadicConfBase_pos (NeZero.pos N) k)
        (dyadic_start hb k) (hs k) ht hc
      have hw := mul_le_mul_of_nonneg_left hx (div_pos one_pos (duration_pos one_pos)).le
      rw [div_mul_cancel₀ _ (duration_pos one_pos).ne'] at hw
      have hq : 0 ≤ bill N z k := charge_nonneg _ hz
      rw [payment, successor]
      unfold cap at hc
      linarith only [hc,hw,hq]
    exact (early hz ht ha (lt_of_not_ge hc)).trans
      (show bill N z k ≤ _ by linarith only [hp])
  have he : 0 < z k := by linarith only [ht]
  have hd (x : ℝ) (hx : x ∈ Ioo (lastLow (dyadicConfBase N k) (z k)) (z k)) :
      239 / 10 ≤ damping (dyadicConfBase N k) x + 0 := by
    rw [add_zero]
    exact late_damping _ hL (by linarith only [ht,short _ he ha,hx.1])
  have hh := mul_le_mul_of_nonneg_left (area_bound _ he ha le_rfl hd) (step_range hz).1.le
  change step (z k) * slope (dyadicConfBase N k) (z k) ≤ _
  rw [bill,charge,ite_eq_right ht.not_gt]
  linarith only [hh,late_step ht,hp]

private theorem reciprocal {r : ℝ} (hr : 0 < r) :
    speed - δ / r ≤ factor * (speed * r - δ) := by
  have hp := sub_pos.mpr cap_lt
  unfold factor
  generalize (1 / 80 - cap) = d at hp ⊢
  field_simp
  linarith only [sq_nonneg (speed * r - d)]

/-- The charge can be clipped even below 1/125, at twice the rise minus p. -/
theorem price (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    speed - δ / rate (dyadicConfBase N k) (z k) ≤
      factor * (min (2 * δ - p) (bill N z k) - (δ - p) + 2 * payment N 1 331 k) := by
  have hr := (hs k).2.2.1
  rcases le_total (2 * δ - p) (bill N z k) with h|h
  · rw [min_eq_left h]
    refine (sub_le_self _ (div_nonneg (sub_nonneg.mpr cap_lt.le) hr.le)).trans ?_
    have he : factor * δ = speed := div_mul_cancel₀ _ (sub_pos.mpr cap_lt).ne'
    exact he.symm.le.trans (mul_le_mul_of_nonneg_left
      (by linarith only [payment_nn N (NeZero.pos N) hb k]) factor_pos.le)
  rw [min_eq_right h]
  have h₁ := tangent_budget N z hN hb hs k
  rw [tangent_eq] at h₁
  exact (reciprocal hr).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h₁]) factor_pos.le)

theorem clock_margin (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (n : ℕ) :
    drift N z n ≤ factor * (capped N z n - (δ - p) * n + 2 * earlyBound) := by
  have h (k : ℕ) : speed - δ / rate (dyadicConfBase N k) (z k) -
      credit (dyadicConfBase N k) ≤
      factor * (min limit (bill N z k) - (δ - p) + 2 * payment N 1 331 k) := by
    have hh := credit_nonneg (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
    refine (sub_le_self _ hh).trans ((price N z hN hb hs k).trans ?_)
    have hl : min (2 * δ - p) (bill N z k) ≤ min limit (bill N z k) :=
      min_le_min (by norm_num [cap]) le_rfl
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) factor_pos.le
  have hh := sum_le_sum (s := range n) fun k _ ↦ h k
  change drift N z n ≤ ∑ k ∈ range n,
    factor * (min limit (bill N z k) - (δ - p) + 2 * payment N 1 331 k) at hh
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum] at hh
  have hp : ∑ k ∈ range n, payment N 1 331 k ≤ earlyBound :=
    payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ factor_pos.le)
  unfold capped
  linarith only [hp]

local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

/-- Sufficient allowance including the full damping margin. -/
theorem wall_of_margin (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {D : ℝ} (h : ∀ n, capped N z n ≤ (δ - p) * n + D) : Goal₁ := by
  apply via_collars
  apply one_multiplier (NeZero.pos N) hb hs (B := factor * (D + 2 * earlyBound))
  intro n
  exact (clock_margin N z hN hb hs n).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h n]) factor_pos.le)

def offset (L : ℕ) : ℝ :=
  factor * (2 * earlyBound) - lowerClock (first L) - logWeight * Real.log (base + logWeight)

/-- Finite-prefix inequality on every sample choice. It does not require
the first crossings to tend to infinity. -/
theorem capped_floor (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    241 / 240 * speed * n ≤ first (dyadicConfBase N n) + offset N +
      factor * (capped N z n - ε * n) := by
  have hc := clock_margin N z hN hb hs n
  rw [time_identity hs] at hc
  have hl : base ≤ first (dyadicConfBase N n) :=
    (least (dyadicConfBase_pos (NeZero.pos N) n)).1.1
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_log
    (add_pos (by norm_num : 0 < base) coefficients.1)
    (add_le_add hl (le_refl logWeight))) coefficients.1.le
  have he : factor * δ = speed := div_mul_cancel₀ _ (sub_pos.mpr cap_lt).ne'
  have hh : 241 / 240 * speed ≤ speed + factor * (δ - p - ε) := by
    rw [← he]
    unfold cap
    linarith only [factor_pos]
  have ha := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)
  unfold offset
  unfold lowerClock at hc ⊢
  linarith only [ha,hm,hc]

theorem first_margin (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B : ℝ} (h : ∀ n, capped N z n ≤ ε * n + B) (n : ℕ) :
    241 / 240 * speed * n - (offset N + factor * B) ≤ first (dyadicConfBase N n) := by
  have ht := mul_le_mul_of_nonneg_left (h n) factor_pos.le
  linarith only [ht,capped_floor N z hN hb hs n]

open Aperanton.SimpleLieMatrixReduction4D (le_lastColdOf lastColdOf_le_far)
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
  (dyadicLastColdSchedule)
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
  (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D (starting_sides)

local notation "S" => su2IsCompactConnectedSimpleLieGroup
local notation "Y" => dyadicLastColdSchedule SU2Group S
local notation "c₁" => faithfulOneLoopSlope su2F
local notation "c₂" => ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2)

omit [NeZero N] in
theorem compare_sides (hN : 0 < N) (hb : A base N ≤ 1 / 80) {M : ℕ} (hM : 0 < M)
    (n : ℕ) :
    first (dyadicConfBase N n) ≤ Y M (n + 32 * N) := by
  have hp := dyadicConfBase_pos hN n
  have he := first_eq hp (dyadic_start hb n)
  refine (le_lastColdOf SU2Group S hp he.le).trans (lastColdOf_le_far SU2Group S hp ?_)
  have hu : 32 * N ≤ 2 ^ (32 * N) * M :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hM)
  unfold dyadicConfBase
  rw [pow_add, mul_assoc, show 32 * (2 ^ n * N) = 2 ^ n * (32 * N) by ring]
  exact Nat.mul_le_mul_left _ hu

private theorem linear_ceiling {v : ℝ} (y : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, y (n + 1) - y n ≤ v) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, y n ≤ v * n + D := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 h
  refine ⟨y j - v * j, eventually_atTop.2 ⟨j,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | «base» => linarith
  | succ i hi ih =>
    rw [Nat.cast_succ]
    linarith only [ih,hj i hi]

/-- A one-sided ceiling on last-cold increments, even with a fixed
relative error of 1/480, forces linear divergence of the proposed excess. -/
theorem excess_at_top (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {M : ℕ} (hM : 0 < M)
    (h : ∀ᶠ n : ℕ in atTop, Y M (n + 1) - Y M n ≤ 481 / 480 * speed) :
    Tendsto (fun n : ℕ ↦ capped N z n - ε * n) atTop atTop := by
  obtain ⟨D,hD⟩ := linear_ceiling (Y M) h
  have hx : Tendsto (fun n : ℕ ↦ n + 32 * N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (32 * N)) tendsto_id
  have hp : Tendsto (fun n : ℕ ↦ speed / 480 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos coefficients.2 (by norm_num))
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hx.eventually hD, hp.eventually (eventually_ge_atTop
    (factor * b + offset N + 481 / 480 * speed * (32 * (N : ℝ)) + D))] with n hn hn'
  apply le_of_mul_le_mul_left _ factor_pos
  have hl := (compare_sides N (NeZero.pos N) hb hM n).trans hn
  push_cast at hl
  linarith only [hl,hn',capped_floor N z hN hb hs n]

theorem last_floor {M : ℕ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, c₁ ≤ Y M n := by
  have hx : Tendsto (dyadicConfBase M) atTop atTop :=
    tendsto_atTop_mono (fun n ↦
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hM)) tendsto_id
  filter_upwards [hx.eventually starting_sides] with n hn
  exact (faithfulOneLoopSlope_le_window su2F rfl).trans
    (le_lastColdOf SU2Group S hn.1 hn.2)

/-- Incompatibility with the exact summable two-loop hypothesis for the
last cold coupling, on every positive dyadic base. -/
theorem excess_of_last_cold_steps (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) {M : ℕ} (hM : 0 < M) {err : ℕ → ℝ} (hsum : Summable err)
    (hstep : ∀ᶠ n : ℕ in atTop,
      |Y M (n + 1) - Y M n - c₁ * Real.log 2 - c₂ / Y M n| ≤ err n) :
    Tendsto (fun n : ℕ ↦ capped N z n - ε * n) atTop atTop := by
  obtain ⟨_,htop,_⟩ := exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps
    su2F one_pos hM (Y M) err (last_floor hM) hstep hsum
  have ht : Tendsto (fun n ↦ c₂ / Y M n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hp : 0 < speed / 960 := div_pos coefficients.2 (by norm_num)
  apply excess_at_top N z hN hb hs hM
  filter_upwards [hstep,ht.eventually (gt_mem_nhds hp),
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hp)] with n hn hu he
  change c₂ / Y M n < speed / 960 at hu
  change err n < speed / 960 at he
  change |Y M (n + 1) - Y M n - speed - c₂ / Y M n| ≤ err n at hn
  linarith only [(abs_le.mp hn).2,hu,he]

open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
  (dyadicLastColdSchedule_cold)
open Aperanton.TwoWallsToClayMillennium4D (SummableTwoLoopColdChain twoLoopStep)

/-- The same last-cold hypothesis gives Wall 1 while making the proposed
capped bound impossible. The starting side for the last cold schedule
is independent of the starting side for the first crossings. -/
theorem wall_and_no_cap_of_last_cold_steps (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) {M : ℕ} (hM : 0 < M) {err : ℕ → ℝ} (hsum : Summable err)
    (hstep : ∀ᶠ n : ℕ in atTop,
      |Y M (n + 1) - Y M n - c₁ * Real.log 2 - c₂ / Y M n| ≤ err n) :
    Goal₁ ∧ ¬ ∃ B : ℝ, ∀ n, capped N z n ≤ ε * n + B := by
  constructor
  · obtain ⟨_,htop,_⟩ := exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps
      su2F one_pos hM (Y M) err (last_floor hM) hstep hsum
    obtain ⟨i,hi⟩ := eventually_atTop.1 ((last_floor hM).and hstep)
    have hh (k : ℕ) := hi (k + i) (Nat.le_add_left _ _)
    have he (k : ℕ) : |Y M (k + 1 + i) - twoLoopStep c₁ (Y M (k + i))| ≤ err (k + i) := by
      rw [show k + 1 + i = k + i + 1 by omega]
      unfold twoLoopStep
      rw [show Y M (k + i + 1) - (Y M (k + i) + c₁ * Real.log 2 + c₂ / Y M (k + i)) =
        Y M (k + i + 1) - Y M (k + i) - c₁ * Real.log 2 - c₂ / Y M (k + i) by ring]
      exact (hh k).2
    refine .from_summable_cold_chain ⟨{
      M := dyadicConfBase M i
      hM := dyadicConfBase_pos hM i
      y := fun k ↦ Y M (k + i)
      err := fun k ↦ err (k + i)
      herr_nn := fun k ↦ (abs_nonneg _).trans (he k)
      herr_sum := (summable_nat_add_iff i).2 hsum
      hy_ge := fun k ↦ (hh k).1
      hcold := ?_
      hstep := he
      hy_top := htop.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right k i) tendsto_id)
    }⟩
    intro k
    rw [show 2 ^ k * dyadicConfBase M i = dyadicConfBase M (k + i) by
      unfold dyadicConfBase; rw [pow_add,mul_assoc]]
    exact dyadicLastColdSchedule_cold SU2Group S hM _
  rintro ⟨B,hB⟩
  obtain ⟨n,hn⟩ := ((excess_of_last_cold_steps N z hN hb hs hM hsum hstep).eventually
    (eventually_gt_atTop B)).exists
  exact (not_lt_of_ge (sub_le_iff_le_add'.mpr (hB n))) hn

open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_le_of_far)

theorem capped_mono (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    Monotone (capped N z) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun k _ _ ↦ le_min (by norm_num) (charge_nonneg _ (sample_floor N z hb hs k)))

/-- Unconditional alternative on the actual SU(2) law at every sufficiently
late scale. If the capped sum has even a small linear excess budget left,
the defect on *all* sides at least 2^n is doubly exponentially small
through the entire indicated interval of couplings. -/
theorem finite_volume_alternative (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) :
    ∀ᶠ n : ℕ in atTop,
      (∀ z, samples N z → speed / 1000 * n < factor * (capped N z n - ε * n)) ∨
      ∀ t : ℝ, base ≤ t → t ≤ 481 / 480 * speed * n → ∀ L : ℕ, 2 ^ n ≤ L →
        40 * A t L ≤ (1 / 2 : ℝ) ^ (2 ^ (n / 4000)) := by
  have hp : Tendsto (fun n : ℕ ↦ speed / 20000 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos coefficients.2 (by norm_num))
  filter_upwards [hp.eventually (eventually_ge_atTop (offset N)),
    eventually_ge_atTop (4000 * (32 * N))] with n hn hn'
  apply or_iff_not_imp_left.mpr
  intro hnz t ht hu L hL
  obtain ⟨z, hz⟩ := not_forall.mp hnz
  obtain ⟨hs,h⟩ := not_imp.mp hz
  let j := n / 4000
  let m := n - 2 * j
  have hmn : m ≤ n := Nat.sub_le _ _
  have hrel : 1999 * n ≤ 2000 * m := by unfold m j; omega
  have hmn' := mul_le_mul_of_nonneg_left
    (show 1999 * (n : ℝ) ≤ 2000 * (m : ℝ) by exact_mod_cast hrel) coefficients.2.le
  have hv := mul_le_mul_of_nonneg_left (capped_mono N z hb hs hmn) factor_pos.le
  have he : factor * δ = speed := div_mul_cancel₀ _ (sub_pos.mpr cap_lt).ne'
  have he' : factor * ε ≤ speed := he ▸
    mul_le_mul_of_nonneg_left (by norm_num [cap] : ε ≤ δ) factor_pos.le
  have hd := mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr
    (show (m : ℝ) ≤ n by exact_mod_cast hmn))
  have hf : t ≤ first (dyadicConfBase N m) := by
    change offset N ≤ speed / 20000 * (n : ℝ) at hn
    linarith only [capped_floor N z hN hb hs m,hv,hd,hu,hn,not_lt.mp h,hmn',
      mul_nonneg coefficients.2.le (Nat.cast_nonneg (α := ℝ) n)]
  have hpos := dyadicConfBase_pos (NeZero.pos N) m
  have hc := closed_interval hpos (dyadic_start hb m) ⟨ht,hf⟩
  apply forty_mul_swapDefect4D_le_of_far su2GaugeCarrier t hpos hc j
  have hj : 32 * N ≤ 2 ^ j := (show 32 * N ≤ j by unfold j; omega).trans Nat.lt_two_pow_self.le
  calc
    32 * (2 ^ j * dyadicConfBase N m) = 2 ^ j * 2 ^ m * (32 * N) := by
      unfold dyadicConfBase; ring
    _ ≤ 2 ^ j * 2 ^ m * 2 ^ j := Nat.mul_le_mul_left _ hj
    _ = 2 ^ n := by rw [← pow_add,← pow_add,show j + m + j = n by unfold m j; omega]
    _ ≤ L := hL

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D (can_sample)

/-- No assumptions. The choice of samples is nonempty and the same
alternative holds simultaneously for every choice at each late scale. -/
theorem actual_alternative :
    ∀ᶠ L : ℕ in atTop, ∃ hL : NeZero L, (∃ y, samples L y) ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ y, samples L y → speed / 1000 * n < factor * (@capped L hL y n - ε * n)) ∨
        ∀ t : ℝ, base ≤ t → t ≤ 481 / 480 * speed * n → ∀ K : ℕ, 2 ^ n ≤ K →
          40 * A t K ≤ (1 / 2 : ℝ) ^ (2 ^ (n / 4000)) := by
  filter_upwards [starting_sides,eventually_ge_atTop 2] with L hb hL
  let _ : NeZero L := ⟨hb.1.ne'⟩
  exact ⟨inferInstance,can_sample hb.1 hb.2,finite_volume_alternative L hL hb.2⟩

theorem uniform_decay_of_cap (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) {B : ℝ} (h : ∀ n, capped N z n ≤ ε * n + B) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, base ≤ t → t ≤ 481 / 480 * speed * n →
      ∀ L : ℕ, 2 ^ n ≤ L → 40 * A t L ≤ (1 / 2 : ℝ) ^ (2 ^ (n / 4000)) := by
  have hp : Tendsto (fun n : ℕ ↦ speed / 1000 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos coefficients.2 (by norm_num))
  filter_upwards [finite_volume_alternative N hN hb,
    hp.eventually (eventually_ge_atTop (factor * B))] with n hn ht
  exact hn.resolve_left fun hf ↦ (not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (h n)) factor_pos.le).trans ht)) (hf z hs)

/-- The implication holds for every summable cold chain in the definition
of Wall 1. Its boxes can be enlarged arbitrarily at the same coupling. -/
theorem all_chains_of_cap (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) {B : ℝ} (h : ∀ n, capped N z n ≤ ε * n + B)
    (ch : SummableTwoLoopColdChain A c₁) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 2 ^ n ≤ L →
      40 * A (ch.y n) L ≤ (1 / 2 : ℝ) ^ (2 ^ (n / 4000)) := by
  have ht : Tendsto (fun n ↦ c₂ / ch.y n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ch.hy_top
  have hp : 0 < speed / 1920 := div_pos coefficients.2 (by norm_num)
  have hstep : ∀ᶠ n : ℕ in atTop, ch.y (n + 1) - ch.y n ≤ 961 / 960 * speed := by
    filter_upwards [ht.eventually (gt_mem_nhds hp),
      ch.herr_sum.tendsto_atTop_zero.eventually (gt_mem_nhds hp)] with n hu he
    change c₂ / ch.y n < speed / 1920 at hu
    change ch.err n < speed / 1920 at he
    have hh : ch.y (n + 1) - (ch.y n + speed + c₂ / ch.y n) ≤ ch.err n :=
      (abs_le.mp (ch.hstep n)).2
    linarith only [hh,hu,he]
  obtain ⟨D,hD⟩ := linear_ceiling ch.y hstep
  have hg : Tendsto (fun n : ℕ ↦ speed / 960 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos coefficients.2 (by norm_num))
  filter_upwards [uniform_decay_of_cap N z hN hb hs h, hD, hg.eventually (eventually_ge_atTop D),
    ch.hy_top.eventually (eventually_ge_atTop base)] with n hn hd hg' hf
  exact hn _ hf (by linarith only [hd,hg'])

end Aperanton.TheSpeedForcedByTheCappedAreaOfTheWilsonCrossings4D
