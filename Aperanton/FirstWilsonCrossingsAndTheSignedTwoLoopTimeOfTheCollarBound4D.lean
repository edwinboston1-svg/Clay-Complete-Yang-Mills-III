import Aperanton.LocalizingWilsonPatchDependenceToTheRetainedCollars4D
import Aperanton.SU2HotWitness
import Aperanton.SwapDefectSlope4D

/-!
# First Wilson crossings and the signed two-loop time of the collar bound

Use the first crossing of 1/80 above 187/1000 on each dyadic side.
This gives an entire interval of cold couplings on that side. No
monotonicity in the coupling is required. At the preceding crossing the
doubled box is below the explicit cap 7459/1280000. Start the final
ascent at the last return to that cap.

In the coordinate t - r log (t + r), Cauchy's mean value theorem gives
the exact duration of the ascent in terms of a positive Wilson energy
difference strictly inside it. Keep the time before the ascent as well.
The signed differences from the two-loop speed then telescope.

The estimate at_scale uses four further doublings to reach 1/101
simultaneously for the entire band and all dispersed families whenever
the cumulative time loss stays within the fixed budget. The alternative
and necessary theorems locate the obstruction on ordered samples.
The theorem action_test takes a bound on the cumulative excess of
signed Wilson tangents over 8541/1280000 as an explicit hypothesis.
-/

noncomputable section

open Set Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Psychrotes (carrier_defect_continuous)
open Aperanton.Klitys (defectSlope hasDerivAt_swapDefect4D)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.SU2HotWitness (su2_hot_witness_charPlaq)
open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D (su2_window_1870267)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
  (su2F wilson_double_cap)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock clock clock_full_step clock_lower)
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
  (reference reference_linear reference_pos reference_floor interval_strict)

namespace Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D

local notation "C" => su2GaugeCarrier
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "c₁" => faithfulOneLoopSlope su2F
local notation "base" => (187 / 1000 : ℝ)

def cap : ℝ := 7459 / 1280000

theorem cap_lt : cap < 1 / 80 := by norm_num [cap]

theorem doubled {N : ℕ} {x : ℝ} (hx : A x N ≤ 1 / 80) : A x (2 * N) ≤ cap := by
  exact (wilson_double_cap C hx).trans (by norm_num [cap])

/-- First threshold on a single side. -/
def first (L : ℕ) : ℝ := sInf (Ici base ∩ {t | 1 / 80 ≤ A t L})

theorem least {L : ℕ} (hL : 0 < L) :
    IsLeast (Ici base ∩ {t | 1 / 80 ≤ A t L}) (first L) := by
  let S := Ici base ∩ {t | 1 / 80 ≤ A t L}
  have hc : IsClosed S :=
    isClosed_Ici.inter (isClosed_le continuous_const (carrier_defect_continuous C L))
  have hb : BddBelow S := ⟨base,fun _ ht ↦ ht.1⟩
  obtain ⟨t,ht,ha⟩ := su2_hot_witness_charPlaq L hL base
  exact ⟨hc.csInf_mem ⟨t,ht,ha⟩ hb,fun _ hu ↦ csInf_le hb hu⟩

theorem before {L : ℕ} (hL : 0 < L) {x : ℝ} (hb : base ≤ x) (hx : x < first L) :
    A x L < 1 / 80 :=
  lt_of_not_ge fun ha ↦ hx.not_ge ((least hL).2 ⟨hb,ha⟩)

theorem first_eq {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    A (first L) L = 1 / 80 := by
  obtain ⟨⟨hl,ha⟩,hmin⟩ := least hL
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show base ≤ first L from hl)
    (carrier_defect_continuous C L).continuousOn (show (1 / 80 : ℝ) ∈ _ from ⟨hb,ha⟩)
  have h := hmin (show x ∈ _ from ⟨hx.1,he.ge⟩)
  rwa [le_antisymm h hx.2]

theorem closed_interval {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80)
    {x : ℝ} (hx : x ∈ Icc base (first L)) : A x L ≤ 1 / 80 := by
  rcases hx.2.eq_or_lt with h|h
  · exact h ▸ (first_eq hL hb).le
  exact (before hL hx.1 h).le

theorem starting_sides :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ A base N ≤ 1 / 80 := by
  obtain ⟨n,hn⟩ := su2_window_1870267
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with N hN hp
  exact ⟨hp,hn N hN _ (by norm_num) (by norm_num)⟩

theorem dyadic_start {N : ℕ} (hb : A base N ≤ 1 / 80) (k : ℕ) :
    A base (dyadicConfBase N k) ≤ 1 / 80 := by
  induction k with
  | zero => simpa [dyadicConfBase] using hb
  | succ k ih =>
    rw [show dyadicConfBase N (k + 1) = 2 * dyadicConfBase N k by
      unfold dyadicConfBase; ring]
    exact (doubled ih).trans cap_lt.le

theorem growth {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80) :
    first N < first (2 * N) := by
  by_contra! h
  have hd := least (show 0 < 2 * N by omega)
  exact cap_lt.not_ge (hd.1.2.trans (doubled (closed_interval hN hb ⟨hd.1.1,h⟩)))

/-- The final point of the lower sublevel before the first upper crossing. -/
def lastCap (N : ℕ) :=
  sSup (Icc (first N) (first (2 * N)) ∩ {t | A t (2 * N) ≤ cap})

theorem ascent {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80) :
    first N ≤ lastCap N ∧ lastCap N < first (2 * N) ∧ A (lastCap N) (2 * N) = cap ∧
    ∀ t ∈ Ioo (lastCap N) (first (2 * N)), A t (2 * N) ∈ Ioo cap (1 / 80) := by
  let S := Icc (first N) (first (2 * N)) ∩ {t | A t (2 * N) ≤ cap}
  have hc := carrier_defect_continuous C (2 * N)
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hn : S.Nonempty := ⟨first N,⟨le_rfl,(growth hN hb).le⟩,doubled (first_eq hN hb).le⟩
  have hm : IsGreatest S (lastCap N) :=
    ⟨hk.isClosed.csSup_mem hn hk.bddAbove,fun _ ht ↦ le_csSup hk.bddAbove ht⟩
  have h₂ : 0 < 2 * N := by omega
  have he := first_eq h₂ ((doubled hb).trans cap_lt.le)
  have h₁ : A (lastCap N) (2 * N) ≤ cap := hm.1.2
  have hl := hm.1.1.1
  have hu := hm.1.1.2
  have ht := hu.lt_of_ne (by intro e; rw [e,he] at h₁; exact cap_lt.not_ge h₁)
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hu hc.continuousOn
    (show cap ∈ _ from ⟨h₁,he.symm ▸ cap_lt.le⟩)
  have hmax := hm.2 (show x ∈ S from ⟨⟨hl.trans hx.1,hx.2⟩,hx'.le⟩)
  refine ⟨hl,ht,by rwa [le_antisymm hx.1 hmax],fun t h ↦ ?_⟩
  have hnt := hl.trans h.1.le
  exact ⟨lt_of_not_ge (fun ha ↦ h.1.not_ge (hm.2 ⟨⟨hnt,h.2.le⟩,ha⟩)),
    before h₂ ((show base ≤ first N from (least hN).1.1).trans hnt) h.2⟩

open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)

theorem coefficients : 0 < logWeight ∧ 0 < speed := by
  have hc := faithfulOneLoopSlope_pos su2F
  exact ⟨mul_pos (by norm_num) hc,mul_pos hc (Real.log_pos (by norm_num))⟩

theorem time_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt lowerClock (x / (x + logWeight)) x := by
  have hd := add_pos hx coefficients.1
  have h := (hasDerivAt_id' x).sub
    ((((hasDerivAt_id' x).add_const logWeight).log hd.ne').const_mul logWeight)
  rw [show 1 - logWeight * (1 / (x + logWeight)) = x / (x + logWeight) by
    field_simp; ring] at h
  exact h

theorem time_mono {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    lowerClock x < lowerClock y := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun t ↦ t / (t + logWeight)) hxy
    (fun _ ht ↦ (time_deriv (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht ↦ time_deriv (hx.trans ht.1))
  have hp := hx.trans hz.1
  have h := (div_pos hp (add_pos hp coefficients.1))
  rw [he] at h
  have hh := (lt_div_iff₀ (sub_pos.mpr hxy)).mp h
  rw [zero_mul] at hh
  exact sub_pos.mp hh

/-- The signed Wilson derivative, with the exact two-loop correction. -/
def rate (N : ℕ) (t : ℝ) :=
  (1 + logWeight / t) * defectSlope su2GaugeCarrier.wilsonPlaq t (2 * N)

def sample (N : ℕ) (t : ℝ) : Prop :=
  t ∈ Ioo (lastCap N) (first (2 * N)) ∧ A t (2 * N) ∈ Ioo cap (1 / 80) ∧
  0 < rate N t ∧
  lowerClock (first (2 * N)) - lowerClock (lastCap N) = (1 / 80 - cap) / rate N t

theorem first_pos {N : ℕ} (hN : 0 < N) : 0 < first N :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < base) (least hN).1.1

set_option maxHeartbeats 600000 in
-- Cauchy's theorem requires reducing both carrier projections in the action derivative.
theorem exists_sample {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80) :
    ∃ t, sample N t := by
  obtain ⟨hlo,hlt,hcap,hband⟩ := ascent hN hb
  have hp := (first_pos hN).trans_le hlo
  have h₂ : 0 < 2 * N := by omega
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun u ↦ A u (2 * N)) (fun u ↦ defectSlope su2GaugeCarrier.wilsonPlaq u (2 * N))
    hlt (carrier_defect_continuous C _).continuousOn
    (fun _ hu ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hp.trans hu.1) h₂)
    lowerClock (fun u ↦ u / (u + logWeight))
    (fun _ hu ↦ (time_deriv (hp.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu ↦ time_deriv (hp.trans hu.1))
  rw [first_eq h₂ ((doubled hb).trans cap_lt.le),hcap] at he
  have ht₀ := hp.trans ht.1
  have hd := add_pos ht₀ coefficients.1
  have hmul : (lowerClock (first (2 * N)) - lowerClock (lastCap N)) *
      rate N t = 1 / 80 - cap := by
    unfold rate
    rw [mul_comm (1 + _),← mul_assoc,he,mul_assoc,
      show t / (t + logWeight) * (1 + logWeight / t) = 1 by field_simp, mul_one]
  have hpos : 0 < rate N t :=
    pos_of_mul_pos_right (hmul.symm ▸ sub_pos.mpr cap_lt) (sub_nonneg.mpr (time_mono hp hlt).le)
  exact ⟨t,ht,hband t ht,hpos,(eq_div_iff hpos.ne').mpr hmul⟩

/-- One choice of mean-value points on the whole ladder. -/
def samples (N : ℕ) (z : ℕ → ℝ) : Prop := ∀ k, sample (dyadicConfBase N k) (z k)

theorem successor (N k : ℕ) :
    dyadicConfBase N (k + 1) = 2 * dyadicConfBase N k := by
  unfold dyadicConfBase
  ring

theorem can_sample {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80) :
    ∃ z, samples N z := by
  choose z hz using fun k ↦ exists_sample (dyadicConfBase_pos hN k) (dyadic_start hb k)
  exact ⟨z,hz⟩

theorem ordered {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) : StrictMono z := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have ha := (ascent (dyadicConfBase_pos hN (k+1)) (dyadic_start hb (k+1))).1
  have hx := (hz k).1.2
  rw [← successor] at hx
  exact hx.trans (ha.trans_lt (hz (k+1)).1.1)

/-- Time before the final ascent is credited to the same doubling. -/
def credit (L : ℕ) : ℝ := lowerClock (lastCap L) - lowerClock (first L)

theorem credit_nonneg {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    0 ≤ credit L := by
  apply sub_nonneg.mpr
  rcases (ascent hL hb).1.eq_or_lt with h|h
  · exact le_of_eq (congrArg lowerClock h)
  exact (time_mono (first_pos hL) h).le

def drift (N : ℕ) (z : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (speed - (1 / 80 - cap) / rate (dyadicConfBase N k) (z k) -
    credit (dyadicConfBase N k))

theorem time_identity {N : ℕ} {z : ℕ → ℝ} (hz : samples N z) (n : ℕ) :
    drift N z n = lowerClock (first N) + n * speed - lowerClock (first (dyadicConfBase N n)) := by
  induction n with
  | zero => simp [drift,dyadicConfBase]
  | succ n ih =>
    unfold drift at ih ⊢
    rw [Finset.sum_range_succ,ih,← (hz n).2.2.2,credit,successor,Nat.cast_succ]
    ring

theorem reference_time (j : ℕ) :
    clock (reference j) ≤ clock base + j * speed := by
  induction j with
  | zero => simp [reference]
  | succ j ih =>
    have hm := clock_lower (reference_floor (j + 1)) (interval_strict j).le
    have ht := clock_full_step (reference_floor j)
    rw [Nat.cast_succ]
    linarith only [ih,hm,ht,interval_strict j]

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_dyadic_le)
open Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
  (variation variation_nonneg defect_to_variation)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
  (patches unseen dispersed covers exists_centres)
open Aperanton.LocalizingWilsonPatchDependenceToTheRetainedCollars4D
  (residual every_interval allowance_small criterion low_of_criterion)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (wall1_of_low)

theorem band_time {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    lowerClock t ≤ clock base + (j + 1 : ℕ) * speed := by
  have hm := (reference_floor (j+1)).trans ht.1
  have hp : 0 < t - logWeight := by
    unfold logWeight
    linarith only [hm,faithfulOneLoopSlope_pos su2F]
  have h := Real.log_le_log hp (show t - logWeight ≤ t + logWeight by
    linarith only [coefficients.1])
  have hh : lowerClock t ≤ clock t :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left h coefficients.1.le) _
  have hu := clock_lower hm ht.2
  have hg := clock_full_step (reference_floor j)
  have hk := reference_time j
  rw [Nat.cast_succ]
  linarith only [hh,hu,hg,hk,ht.2]

/-- The total allowed signed drift for q extra dyadic doublings. -/
def budget (N q : ℕ) := lowerClock (first N) - clock base + ((q : ℝ) - 1) * speed

theorem safe_prefix {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) {j q : ℕ} (hd : drift N z (j + q) ≤ budget N q)
    {t : ℝ} (ht : t ∈ band j) : A t (dyadicConfBase N (j + q)) ≤ 1 / 80 := by
  have ht₀ : base ≤ t := by
    have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) (j + 1)) coefficients.2.le
    linarith only [reference_linear (j+1),ht.1,hx]
  refine closed_interval (dyadicConfBase_pos hN _) (dyadic_start hb _) ⟨ht₀,?_⟩
  by_contra! h
  have hs := time_mono (first_pos (dyadicConfBase_pos hN _)) h
  rw [time_identity hz,budget,Nat.cast_add] at hd
  have hu := band_time ht
  rw [Nat.cast_succ] at hu
  linarith only [hs,hd,hu]

/-- Four extra dyadic doublings leave room for the collar error. -/
theorem sixteen {L m : ℕ} {t : ℝ} (ht : 0 ≤ t) (hc : A t L ≤ 1 / 80)
    (hm : 2 * (m + 1) = 16 * L) : variation t m ≤ 1 / 500 := by
  have ha := forty_mul_swapDefect4D_dyadic_le C t hc 4
  have hv := defect_to_variation t m ht
  have he := Real.add_one_le_exp (-(A t (2 * (m + 1))))
  rw [hm] at hv he
  norm_num at ha
  apply (sq_le_sq₀ (variation_nonneg t m) (by norm_num : (0 : ℝ) ≤ 1 / 500)).mp
  linarith only [ha,hv,he]

/-- The bound here holds simultaneously at every coupling and for every
dispersed choice, including any maximal covering. -/
def uniform (M j : ℕ) : Prop :=
  ∀ t ∈ band j, ∀ m, 2 * (m + 1) = 2 ^ j * M →
    ∀ s, dispersed m j s →
      unseen m t (patches m j s) + residual m j t s Finset.univ ≤ 1 / 101

theorem at_scale {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) (q : ℕ) :
    ∀ᶠ j in atTop, drift N z (j + q) ≤ budget N q →
      uniform (16 * dyadicConfBase N q) j := by
  let M := 16 * dyadicConfBase N q
  have hp := dyadicConfBase_pos hN q
  have hM : NeZero M := ⟨by unfold M; omega⟩
  filter_upwards [every_interval M,allowance_small
    (show (0 : ℝ) < 1 / 101 - 1 / 500 by norm_num)] with j hj he hd t ht m hm s hs
  have hlen : 2 * (m + 1) = 16 * dyadicConfBase N (j + q) := by
    rw [hm]
    unfold dyadicConfBase
    rw [pow_add]
    ring
  have hv := sixteen ((reference_pos _).le.trans ht.1) (safe_prefix hN hb hz hd ht) hlen
  have ha := (LocalizingWilsonPatchDependenceToTheRetainedCollars4D.transfer m j t s).trans
    (hj t ht m hm s hs Finset.univ)
  linarith only [hv,he,(abs_le.mp ha).1]

/-- A sum of signed differences of mean Wilson actions. Its fluctuation term is subtracted,
so alternating large and small rates need not be paid for twice. -/
def work (N : ℕ) (z : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n,
    (speed ^ 2 * rate (dyadicConfBase N k) (z k) / (1 / 80 - cap) - speed)

def refund (L : ℕ) (t : ℝ) :=
  (speed * rate L t - (1 / 80 - cap)) ^ 2 / ((1 / 80 - cap) * rate L t) + credit L

theorem balance {N : ℕ} {z : ℕ → ℝ} (hz : samples N z) (n : ℕ) :
    work N z n =
      drift N z n + ∑ k ∈ Finset.range n, refund (dyadicConfBase N k) (z k) := by
  unfold work drift
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp := (hz k).2.2.1
  have hd := sub_pos.mpr cap_lt
  unfold refund
  generalize (1 / 80 - cap) = d at hd ⊢
  field_simp
  ring

theorem net_le_work {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) (n : ℕ) : drift N z n ≤ work N z n := by
  rw [balance hz]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
  exact add_nonneg (div_nonneg (sq_nonneg _) (mul_pos (sub_pos.mpr cap_lt)
    (hz k).2.2.1).le) (credit_nonneg (dyadicConfBase_pos hN k) (dyadic_start hb k))

theorem enough {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) (q : ℕ)
    (hd : ∀ᶠ j in atTop, drift N z (j + q) ≤ budget N q) :
    criterion (16 * dyadicConfBase N q) := by
  filter_upwards [at_scale hN hb hz q,hd] with j hj he
  let P := 2 ^ j * dyadicConfBase N q
  have hp : 0 < P := Nat.mul_pos (Nat.two_pow_pos _) (dyadicConfBase_pos hN _)
  let m := 8 * P - 1
  have hm : 2 * (m + 1) = 2 ^ j * (16 * dyadicConfBase N q) := by
    calc
      _ = 16 * P := by unfold m; omega
      _ = _ := by unfold P; ring
  obtain ⟨s,hs,hc⟩ := exists_centres m j
  have ht : reference (j + 1) ∈ band j := ⟨le_rfl,(interval_strict j).le⟩
  exact ⟨_,ht,m,hm,s,hs,hc,hj he _ ht m hm s hs⟩

theorem choose_budget (N : ℕ) (B : ℝ) : ∃ q, B ≤ budget N q := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((B - lowerClock (first N) + clock base) / speed + 1)
  refine ⟨q,?_⟩
  have hh := (div_lt_iff₀ coefficients.2).mp (lt_sub_iff_add_lt.mpr hq)
  unfold budget
  linarith only [hh]

theorem one_multiplier {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) {B : ℝ} (hB : ∀ n, drift N z n ≤ B) :
    ∃ M : ℕ, ∃ _hM : NeZero M, criterion M := by
  obtain ⟨q,hq⟩ := choose_budget N B
  have hp := dyadicConfBase_pos hN q
  exact ⟨16 * dyadicConfBase N q,⟨by omega⟩,
    enough hN hb hz q (Eventually.of_forall fun _ ↦ (hB _).trans hq)⟩

local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) c₁

theorem via_collars (h : ∃ M : ℕ, ∃ _hM : NeZero M, criterion M) : Goal₁ := by
  obtain ⟨M,hM,hh⟩ := h
  exact wall1_of_low M (low_of_criterion M hh)

theorem wall1_of_work {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) {B : ℝ} (hB : ∀ n, work N z n ≤ B) : Goal₁ :=
  via_collars (one_multiplier hN hb hz (fun n ↦ (net_le_work hN hb hz n).trans (hB n)))

/-- A consecutive interval of samples. -/
def compensation (N : ℕ) (z : ℕ → ℝ) (i n : ℕ) :=
  ∑ k ∈ Finset.Ico i n, refund (dyadicConfBase N k) (z k)

theorem slice_identity {N : ℕ} {z : ℕ → ℝ} (hz : samples N z) {i n : ℕ} (h : i ≤ n) :
    work N z n - work N z i =
      drift N z n - drift N z i + compensation N z i n := by
  rw [balance hz,balance hz,← Finset.sum_range_add_sum_Ico _ h,compensation]
  ring

/-- Missing a fixed multiplier forces arbitrarily high records of the
signed loss. Every suffix ending at a first record exceeds its own
fluctuation and pre-ascent terms. The same sequence z works for all B. -/
def records (N : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ n : ℕ, 0 < n ∧
    B + compensation N z 0 n < work N z n ∧
    ∀ i < n, compensation N z i n < work N z n - work N z i

theorem record_of_unbounded {N : ℕ} {z : ℕ → ℝ} (hz : samples N z)
    (hu : ∀ B : ℝ, ∃ n, B < drift N z n) : records N z := by
  classical
  intro B hB
  let n := Nat.find (hu B)
  have h : B < drift N z n := Nat.find_spec (hu B)
  have h₀ : drift N z 0 = 0 := by simp [drift]
  have hw : work N z 0 = 0 := by simp [work]
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro he
    rw [he,h₀] at h
    exact hB.not_gt h)
  refine ⟨n,hn,?_,fun i hi ↦ ?_⟩
  · linarith only [h,h₀,hw,slice_identity hz hn.le]
  · have he : drift N z i ≤ B := le_of_not_gt (Nat.find_min (hu B) hi)
    linarith only [he,h,slice_identity hz hi.le]

/-- On each sufficiently large starting side there is one strictly
increasing sequence of actual Wilson couplings, and every such choice
satisfies the following alternative. -/
theorem alternative :
    ∀ᶠ N : ℕ in atTop, (∃ z, samples N z) ∧
      ∀ z, samples N z → StrictMono z ∧
        ((∃ M : ℕ, ∃ _hM : NeZero M, criterion M) ∨ records N z) := by
  filter_upwards [starting_sides] with N hN
  refine ⟨can_sample hN.1 hN.2,fun z hz ↦ ⟨ordered hN.1 hN.2 hz,?_⟩⟩
  by_cases h : ∃ B : ℝ, ∀ n, drift N z n ≤ B
  · obtain ⟨_,hh⟩ := h
    exact Or.inl (one_multiplier hN.1 hN.2 hz hh)
  push Not at h
  exact Or.inr (record_of_unbounded hz h)

theorem necessary (h : ¬ Goal₁) :
    ∀ᶠ N : ℕ in atTop, ∃ z, samples N z ∧ StrictMono z ∧ records N z := by
  filter_upwards [alternative] with N hN
  obtain ⟨z,hz⟩ := hN.1
  obtain ⟨hm,hr⟩ := hN.2 z hz
  exact ⟨z,hz,hm,hr.resolve_left (fun hh ↦ h (via_collars hh))⟩

open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (target target_eq)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos)

/-- Linear response to one full two-loop step at the sampled coupling. -/
def tangent (L : ℕ) (t : ℝ) :=
  (target t - t) * defectSlope su2GaugeCarrier.wilsonPlaq t (2 * L)

theorem actual_action {L : ℕ} (hL : 0 < L) (t : ℝ) :
    letI : NeZero (2 * L) := ⟨by omega⟩
    tangent L t = (target t - t) *
      (2 * ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq t (boxHalf4D (2 * L))
        (plaqSum su2GaugeCarrier.wilsonPlaq) -
        ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq t (boxFull4D (2 * L))
          (plaqSum su2GaugeCarrier.wilsonPlaq)) := by
  have hp : 0 < 2 * L := by omega
  rw [tangent,defectSlope,meanActionHalf_of_pos _ t hp,meanActionFull_of_pos _ t hp]

theorem tangent_eq (L : ℕ) (t : ℝ) : tangent L t = speed * rate L t := by
  unfold tangent rate
  rw [target_eq]
  ring

def excess (N : ℕ) (z : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (tangent (dyadicConfBase N k) (z k) - (1 / 80 - cap))

theorem excess_eq (N : ℕ) (z : ℕ → ℝ) (n : ℕ) :
    work N z n = speed / (1 / 80 - cap) * excess N z n := by
  unfold work excess
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangent_eq]
  have hd := sub_pos.mpr cap_lt
  generalize (1 / 80 - cap) = d at hd ⊢
  field_simp

/-- A bounded cumulative excess, with no bound on the individual terms,
suffices for one fixed multiplier and hence for the Wilson cold route. -/
theorem action_test {N : ℕ} (hN : 0 < N) (hb : A base N ≤ 1 / 80)
    {z : ℕ → ℝ} (hz : samples N z) {B : ℝ} (he : ∀ n, excess N z n ≤ B) :
    (∃ M : ℕ, ∃ _hM : NeZero M, criterion M) ∧ Goal₁ := by
  have hd (n : ℕ) : drift N z n ≤ speed / (1 / 80 - cap) * B := by
    refine (net_le_work hN hb hz n).trans ?_
    rw [excess_eq]
    exact mul_le_mul_of_nonneg_left (he n) (div_pos coefficients.2 (sub_pos.mpr cap_lt)).le
  have hh := one_multiplier hN hb hz hd
  exact ⟨hh,via_collars hh⟩

end Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
