import Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
import Aperanton.SwapDefectEnlargement

/-!
# A lower bound for the adaptive coupling from fixed Wilson intervals

Use the reference step y ↦ y + a + ar/(y+r), with the SU(2) coefficients
a = c₁ log 2 and r = 51 c₁/121. It leaves a positive interval below the
full step. The change in log(y+2r) gives the exact logarithmic coefficient
in the lower bound. The reference intervals are fixed before evaluating
any Wilson integral.

The finite-horizon bound below counts how many extra doublings the actual
box tests require. The uniformity of that count is a separate question.
-/

noncomputable section

open Set Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.SwapDefectEnlargement
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D
open Aperanton.ClayYangMillsDefs

namespace Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "c₁" => faithfulOneLoopSlope su2F

private lemma coeff :
    0 < logWeight ∧ 0 < speed ∧ 3 * logWeight ≤ 2 * speed ∧
      speed ≤ c₁ ∧ c₁ ≤ 187 / 1000 := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hlo := mul_lt_mul_of_pos_left Real.log_two_gt_d9 hc
  have hhi := mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc
  unfold logWeight speed
  refine ⟨by positivity, ?_, ?_, ?_, faithfulOneLoopSlope_le_window su2F rfl⟩ <;>
    linarith only [hc, hlo, hhi]

/-- An explicit sequence, independent of side and of any choice of Wilson boxes. -/
def reference : ℕ → ℝ
  | 0 => 187 / 1000
  | j + 1 => reference j + speed + speed * logWeight / (reference j + logWeight)

theorem reference_linear (j : ℕ) :
    187 / 1000 + j * speed ≤ reference j := by
  obtain ⟨hr, ha, -⟩ := coeff
  induction j with
  | zero => simp [reference]
  | succ j ih =>
    have hj : 0 < reference j := lt_of_lt_of_le (by positivity) ih
    rw [reference, Nat.cast_succ]
    linarith only [ih, div_pos (mul_pos ha hr) (add_pos hj hr)]

theorem reference_floor (j : ℕ) : c₁ ≤ reference j := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) coeff.2.1.le
  linarith only [h, reference_linear j, coeff.2.2.2.2]

theorem reference_pos (j : ℕ) : 0 < reference j :=
  (faithfulOneLoopSlope_pos su2F).trans_le (reference_floor j)

theorem target_order {x y : ℝ} (hx : c₁ ≤ x) (hxy : x ≤ y) : target x ≤ target y := by
  obtain ⟨hr, ha, hr₃, hac, -⟩ := coeff
  have hx' := ha.trans_le (hac.trans hx)
  have hy := hx'.trans_le hxy
  have h : speed * logWeight ≤ x * y :=
    mul_le_mul (hac.trans hx) (by linarith only [hr₃, ha, hac, hx, hxy]) hr.le hx'.le
  have he : target y - target x =
      (y - x) * (1 - speed * logWeight / (x * y)) := by
    rw [target_eq, target_eq]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr ((div_le_one (mul_pos hx' hy)).mpr h))

/-- The positive width is on the scale of an inverse square. -/
theorem interval_width (j : ℕ) :
    target (reference j) - reference (j + 1) =
      speed * logWeight ^ 2 / (reference j * (reference j + logWeight)) := by
  have hr := coeff.1
  have hp := reference_pos j
  rw [target_eq, reference]
  field_simp
  ring

theorem interval_strict (j : ℕ) : reference (j + 1) < target (reference j) := by
  obtain ⟨hr, ha, -⟩ := coeff
  have hp := reference_pos j
  apply sub_pos.mp
  rw [interval_width]
  positivity

/-- The opposite shift by twice r makes the step ratio exactly 1 + a/(y+r). -/
theorem reference_log (j : ℕ) :
    187 / 1000 + j * speed + logWeight *
      (Real.log (reference j + 2 * logWeight) - Real.log (187 / 1000 + 2 * logWeight)) ≤
    reference j := by
  obtain ⟨hr, ha, -⟩ := coeff
  induction j with
  | zero => simp [reference]
  | succ j ih =>
    have hp := reference_pos j
    have hp' := reference_pos (j + 1)
    have he : (reference (j + 1) + 2 * logWeight) / (reference j + 2 * logWeight) =
        1 + speed / (reference j + logWeight) := by
      rw [reference]
      field_simp
      ring
    have h := Real.log_le_sub_one_of_pos (div_pos
      (by positivity : 0 < reference (j + 1) + 2 * logWeight)
      (by positivity : 0 < reference j + 2 * logWeight))
    rw [Real.log_div (by positivity) (by positivity), he, add_sub_cancel_left] at h
    have hl := mul_le_mul_of_nonneg_left h hr.le
    rw [← mul_div_assoc, mul_comm logWeight speed] at hl
    rw [Nat.cast_succ]
    linarith only [ih, hl, reference.eq_2 j]

private lemma initial_log_cost :
    logWeight * (Real.log (187 / 1000 + 2 * logWeight) - Real.log speed) ≤ 187 / 1000 := by
  obtain ⟨hr, ha, h₃, hac, hc⟩ := coeff
  have hp : 0 < 187 / 1000 + 2 * logWeight := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne', div_sub_one ha.ne'] at h
  refine (mul_le_mul_of_nonneg_left h hr.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ ha]
  have hb : 187 / 1000 + 2 * logWeight - speed ≤ 3 / 2 * (187 / 1000) := by
    linarith only [h₃, hac, hc]
  linarith only [mul_le_mul_of_nonneg_left hb hr.le, h₃]

theorem reference_lower (j : ℕ) :
    j * speed + logWeight * Real.log (j + 1) ≤ reference j := by
  obtain ⟨hr, ha, -, hac, hc⟩ := coeff
  have he : speed * ((j : ℝ) + 1) ≤ reference j + 2 * logWeight := by
    linarith only [reference_linear j, hr, hac, hc]
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_mul ha.ne' (by positivity)] at h
  linarith only [reference_log j, initial_log_cost, mul_le_mul_of_nonneg_left h hr.le]

/-! ## From any qualifying side to the next adaptive endpoint -/

/-- All sides through the cutoff are available. The comparison is evaluated
only on the explicit interval of index j. -/
def witness (M k j : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ 256 * L ≤ dyadicConfBase M k ∧
    ∃ z ∈ Icc (reference (j + 1)) (target (reference j)), A z L ≤ 1 / 45

theorem small_box_gain {M k L : ℕ} (hL : 0 < L) (hsize : 256 * L ≤ dyadicConfBase M k)
    {z : ℝ} (hz : A z L ≤ 1 / 45) :
    A z (2 * dyadicConfBase M k) - A (adaptiveOrbit M k) (2 * dyadicConfBase M k) ≤
      1 / 150 := by
  have h₁ : A z (16 * L) ≤ 1 / 80 :=
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group su2FundRep z L hz
  have h₂ : A z (2 * dyadicConfBase M k) ≤ 1 / 700 :=
    (carrier_far su2GaugeCarrier z (by omega : 0 < 16 * L) h₁ (by omega)).2
  have hn := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg
    (adaptiveOrbit M k) (2 * dyadicConfBase M k)
  linarith only [h₂, hn]

theorem advance {M k j : ℕ} (hy : reference j ≤ adaptiveOrbit M k)
    (hw : witness M k j) : reference (j + 1) ≤ adaptiveOrbit M (k + 1) := by
  obtain ⟨L, hL, hsize, z, ⟨hz, ht⟩, ha⟩ := hw
  rcases le_total z (adaptiveOrbit M k) with h | h
  · exact (hz.trans h).trans ((orbit_strict M) (Nat.lt_succ_self k)).le
  · have he := ht.trans (target_order (reference_floor j) hy)
    exact hz.trans ((next_spec _ (orbit_pos M k)).2
      ⟨⟨h, he⟩, small_box_gain hL hsize ha⟩)

/-- In particular, a rejected coupling has defect strictly above 1/45
simultaneously on every side through one 256th of the current side. -/
theorem rejection_all_sides {M k L : ℕ} (hL : 0 < L)
    (hsize : 256 * L ≤ dyadicConfBase M k) {z : ℝ}
    (hz : adaptiveOrbit M (k + 1) < z) (ht : z ≤ target (adaptiveOrbit M k)) :
    1 / 45 < A z L := by
  by_contra! h
  exact (not_le_of_gt (rejection (N := dyadicConfBase M k) (orbit_pos M k) hz ht))
    (small_box_gain hL hsize h)

/-- If the path converges to a finite coupling, even boxes of sides outside
the dyadic sequence are hot throughout the interval above the limit. -/
theorem finite_limit_all_sides {M : ℕ} (hM : 0 < M) {u : ℝ}
    (hlim : Tendsto (adaptiveOrbit M) atTop (𝓝 u))
    {z : ℝ} (hz : z ∈ Ioo u (target u)) {L : ℕ} (hL : 0 < L) : 1 / 45 < A z L := by
  by_contra! h
  have h₁ : A z (16 * L) ≤ 1 / 80 :=
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group su2FundRep z L h
  let j := 32 * (16 * L)
  have hm : 32 * (16 * L) ≤ dyadicConfBase M j := by
    change j ≤ 2 ^ j * M
    exact (Nat.lt_two_pow_self : j < 2 ^ j).le.trans (Nat.le_mul_of_pos_right _ hM)
  have h₂ := (carrier_far su2GaugeCarrier z (by omega : 0 < 16 * L) h₁ hm).2
  linarith only [h₂, permanent_hot_of_finite_limit hlim j hz]

/-- If every interval through j has a witness after q extra doublings,
the adaptive path reaches the j-th reference value by time q+j. -/
theorem reach {M q j : ℕ} (hw : ∀ i < j, witness M (q + i) i) :
    reference j ≤ adaptiveOrbit M (q + j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero]
    exact (orbit_strict M).monotone (Nat.zero_le q)
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact advance (ih fun i hi ↦ hw i (Nat.lt_succ_of_lt hi)) (hw j (Nat.lt_succ_self j))

/-! ## Finite-horizon lower bound with the exact two-loop coefficients -/

/-- The least extra number of doublings that suffices for the first n−q
intervals by horizon n. Taking q=n always supplies the empty list. -/
private lemma has_budget (M n : ℕ) :
    ∃ q : ℕ, ∀ j < n - q, witness M (q + j) j :=
  ⟨n, fun _ h ↦ by omega⟩

open Classical in
def extra (M n : ℕ) : ℕ := Nat.find (has_budget M n)

theorem extra_le (M n : ℕ) : extra M n ≤ n := by
  classical
  exact Nat.find_min' (has_budget M n) (show ∀ j < n - n, witness M (n + j) j from
    fun _ h ↦ by omega)

theorem reference_reached (M n : ℕ) :
    reference (n - extra M n) ≤ adaptiveOrbit M n := by
  classical
  have h := reach (M := M) (q := extra M n) (j := n - extra M n)
    (Nat.find_spec (has_budget M n))
  rw [Nat.add_sub_of_le (extra_le M n)] at h
  exact h

private lemma log_cost (n q : ℕ) :
    Real.log (n + 1) ≤ Real.log ((↑(n - q) : ℝ) + 1) + q := by
  have h : (n : ℝ) + 1 ≤ ((↑(n - q) : ℝ) + 1) * ((q : ℝ) + 1) := by
    have h' : (n : ℝ) ≤ (↑(n - q) : ℝ) + q := by
      exact_mod_cast (by omega : n ≤ n - q + q)
    linarith only [h', mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - q)) (Nat.cast_nonneg q)]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at he
  linarith only [he, Real.log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) + 1)]

theorem adaptive_lower (M n : ℕ) :
    n * speed + logWeight * Real.log (n + 1) ≤
      adaptiveOrbit M n + (speed + logWeight) * extra M n := by
  have h := (reference_lower (n - extra M n)).trans (reference_reached M n)
  have hl := mul_le_mul_of_nonneg_left (log_cost n (extra M n)) coeff.1.le
  rw [Nat.cast_sub (extra_le M n)] at h hl
  linarith only [h, hl]

/-- A test at an independent physical size. The definition has no
adaptive couplings, no two-loop step errors and no varying base side. -/
def intervalTest (B j : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ L ≤ 2 ^ j * B ∧
    ∃ z ∈ Icc (reference (j + 1)) (target (reference j)), A z L ≤ 1 / 45

theorem extra_bound {M B q : ℕ} (hs : 256 * B ≤ 2 ^ q * M)
    (hw : ∀ j, intervalTest B j) (n : ℕ) : extra M n ≤ q := by
  classical
  refine Nat.find_min' (has_budget M n) (m := q) ?_
  intro j _
  obtain ⟨L, hL, hl, h⟩ := hw j
  refine ⟨L, hL, ?_, h⟩
  calc
    256 * L ≤ 256 * (2 ^ j * B) := Nat.mul_le_mul_left _ hl
    _ = 2 ^ j * (256 * B) := by ring
    _ ≤ 2 ^ j * (2 ^ q * M) := Nat.mul_le_mul_left _ hs
    _ = dyadicConfBase M (q + j) := by unfold dyadicConfBase; rw [pow_add]; ring

/-- Uniformly bounded extra doublings are equivalent to a fixed size
constant for the independent interval tests. -/
theorem extra_bounded_iff {M : ℕ} (hM : 0 < M) :
    (∃ q, ∀ n, extra M n ≤ q) ↔ ∃ B, ∀ j, intervalTest B j := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨2 ^ q * M, fun j ↦ ?_⟩
    let n := j + q + 1
    have he := hq n
    have hj : j < n - extra M n := by unfold n at *; omega
    have hw : ∀ i < n - extra M n, witness M (extra M n + i) i :=
      Nat.find_spec (has_budget M n)
    obtain ⟨L, hL, hl, h⟩ := hw j hj
    refine ⟨L, hL, ?_, h⟩
    calc
      L ≤ 256 * L := by omega
      _ ≤ dyadicConfBase M (extra M n + j) := hl
      _ ≤ dyadicConfBase M (q + j) :=
        Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right he j))
      _ = 2 ^ j * (2 ^ q * M) := by unfold dyadicConfBase; rw [pow_add]; ring
  · rintro ⟨B, hw⟩
    have hs : 256 * B ≤ 2 ^ (256 * B) * M :=
      (Nat.lt_two_pow_self : 256 * B < 2 ^ (256 * B)).le.trans (Nat.le_mul_of_pos_right _ hM)
    exact ⟨_, extra_bound hs hw⟩

theorem lower_of_interval_tests {M B : ℕ} (hM : 0 < M) (hw : ∀ j, intervalTest B j) :
    ∃ b : ℝ, ∀ n : ℕ, n * speed + logWeight * Real.log (n + 1) ≤ adaptiveOrbit M n + b := by
  obtain ⟨q, hq⟩ := (extra_bounded_iff hM).mpr ⟨B, hw⟩
  refine ⟨(speed + logWeight) * q, fun n ↦ (adaptive_lower M n).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq n))
    (add_pos coeff.2.1 coeff.1).le)


open Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D

/-- Every choice of endpoints inside these intervals has summable absolute
two-loop errors. There is no hypothesis about the Wilson measure here. -/
theorem error_summable_on_intervals (z : ℕ → ℝ)
    (hz : ∀ j, z j ∈ Icc (reference (j + 1)) (target (reference j))) :
    Summable (su2StepError z) := by
  have hf (j : ℕ) : c₁ ≤ z j := (reference_floor _).trans (hz j).1
  have hstep (j : ℕ) : z (j + 1) ≤ target (z j) :=
    (hz (j + 1)).2.trans (target_order (reference_floor _) (hz j).1)
  have hsum (n : ℕ) : 19 / 70 * (∑ j ∈ Finset.range n, su2StepError z j) ≤
      clock (z 0) + n * speed - clock (z n) := by
    induction n with
    | zero => simp
    | succ j ih =>
      have he : su2StepError z j = target (z j) - z (j + 1) := by
        unfold su2StepError
        rw [show z (j + 1) - z j - c₁ * Real.log 2 -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / z j =
            -(target (z j) - z (j + 1)) by
              rw [target_eq]
              unfold speed logWeight
              ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hstep j))]
      rw [Finset.sum_range_succ, Nat.cast_succ, he]
      linarith only [ih, clock_lower (hf (j + 1)) (hstep j), clock_full_step (hf j)]
  refine summable_of_sum_range_le
    (c := 70 / 19 * (clock (z 0) + logWeight * Real.log (187 / 1000 + 2 * logWeight)))
    (fun j ↦ abs_nonneg _) fun n ↦ ?_
  have hp : 0 < reference (n + 1) - logWeight := by
    unfold logWeight
    linarith only [reference_floor (n + 1), faithfulOneLoopSlope_pos su2F]
  have hl := Real.log_le_log hp (show reference (n + 1) - logWeight ≤
      reference (n + 1) + 2 * logWeight by linarith only [coeff.1])
  have hc := clock_lower (reference_floor (n + 1)) (hz n).1
  have hb := reference_log (n + 1)
  rw [Nat.cast_succ] at hb
  have hn := hsum n
  unfold clock at hc hn ⊢
  linarith only [hn, hc, hb, (hz n).1, coeff.2.1, mul_le_mul_of_nonneg_left hl coeff.1.le]

/-- For Wall 1 the box tests may start arbitrarily late. A cold point
in each sufficiently late interval can be chosen independently. -/
theorem wall1_of_eventual_interval_tests {B : ℕ} (hw : ∀ᶠ j in atTop, intervalTest B j) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D SU2Group su2F.wilsonPlaq) c₁ := by
  classical
  let M := 512 * B + 1
  have he (j : ℕ) : ∃ z ∈ Icc (reference (j + 1)) (target (reference j)),
      intervalTest B j → A z (dyadicConfBase M j) ≤ 1 / 80 := by
    by_cases hj : intervalTest B j
    · obtain ⟨L, hL, hs, z, hz, ha⟩ := hj
      have h₁ : A z (16 * L) ≤ 1 / 80 :=
        swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group su2FundRep z L ha
      have hm : 32 * (16 * L) ≤ dyadicConfBase M j := by
        calc
          _ ≤ 32 * (16 * (2 ^ j * B)) := by omega
          _ = 2 ^ j * (512 * B) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact ⟨z, hz, fun _ ↦ (carrier_far su2GaugeCarrier z (by omega) h₁ hm).2.trans
        (by norm_num)⟩
    · exact ⟨reference (j + 1), ⟨le_rfl, (interval_strict j).le⟩, fun h ↦ (hj h).elim⟩
  choose z hz ha using he
  refine (wall1_iff_exists_coldSequence su2F).mpr
    ⟨M, Nat.succ_pos _, z, su2StepError z, error_summable_on_intervals z hz,
      Eventually.of_forall fun j ↦ (reference_floor _).trans (hz j).1,
      Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
  exact hw.mono fun j hj ↦ ha j hj

/-- A failure of Wall 1 forces arbitrarily late, whole intervals of
excessive comparisons simultaneously on every side through B * 2^j. -/
theorem late_hot_intervals_of_failure
    (h : ¬ TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) c₁) (B K : ℕ) :
    ∃ j ≥ K, ∀ L : ℕ, 0 < L → L ≤ 2 ^ j * B →
      ∀ z ∈ Icc (reference (j + 1)) (target (reference j)), 1 / 45 < A z L := by
  have hn : ¬ ∀ j ≥ K, intervalTest B j :=
    fun hw ↦ h (wall1_of_eventual_interval_tests (eventually_atTop.2 ⟨K, hw⟩))
  obtain ⟨j, hj⟩ := not_forall.mp hn
  have hK : K ≤ j := le_of_not_gt fun hl ↦ hj fun hk ↦ (hl.not_ge hk).elim
  exact ⟨j, hK, fun L hL hs z hz ↦ lt_of_not_ge fun ha ↦ hj fun _ ↦
    ⟨L, hL, hs, z, hz, ha⟩⟩

end Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
