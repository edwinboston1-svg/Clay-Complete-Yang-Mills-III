import Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D

/-!
# The adaptive SU(2) trajectory and its signed Wilson area

At each doubling take the last admissible coupling in the two-loop interval.
Compactness selects it even if the admissible set has several components.
The resulting path stays cold. The integral over the omitted part of each
interval gives a telescoping comparison with a primitive of the normalized
replica response. Two shifted logarithms bound the accumulated error from
both sides by the discrepancy at the last endpoint, up to fixed constants.
The cofinal endpoint condition is equivalent to summability on this path.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open Aperanton.ClayYangMillsDefs Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D
open SwapDefectSpine SwapDefectChain

namespace Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D

local notation "C" => su2GaugeCarrier
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "c₁" => faithfulOneLoopSlope su2F

/-- Full attempted two-loop endpoint. -/
def target (y : ℝ) : ℝ := twoLoopStep c₁ y

theorem target_gt {y : ℝ} (hy : 0 < y) : y < target y := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold target twoLoopStep
  exact lt_trans (lt_add_of_pos_right _ (mul_pos hc hl)) (lt_add_of_pos_right _ (by positivity))

/-- The gain is measured on the doubled box, with the same side in both terms. -/
def allowed (N : ℕ) (y : ℝ) : Set ℝ :=
  Icc y (target y) ∩ {z | A z (2 * N) - A y (2 * N) ≤ 1 / 150}

def nextCoupling (N : ℕ) (y : ℝ) : ℝ := sSup (allowed N y)

theorem next_spec (N : ℕ) {y : ℝ} (hy : 0 < y) :
    IsGreatest (allowed N y) (nextCoupling N y) := by
  have hc : Continuous (fun z ↦ A z (2 * N) - A y (2 * N)) :=
    (carrier_defect_continuous C _).sub continuous_const
  have hk : IsCompact (allowed N y) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hmem : y ∈ allowed N y := ⟨⟨le_rfl, (target_gt hy).le⟩, by simp⟩
  obtain ⟨z, hz⟩ := hk.exists_isGreatest ⟨y, hmem⟩
  unfold nextCoupling
  rw [hz.csSup_eq]
  exact hz

theorem next_strict (N : ℕ) {y : ℝ} (hy : 0 < y) :
    y < nextCoupling N y := by
  have hc : Continuous (fun z ↦ A z (2 * N) - A y (2 * N)) :=
    (carrier_defect_continuous C _).sub continuous_const
  have h : ∀ᶠ z in 𝓝 y, A z (2 * N) - A y (2 * N) < 1 / 150 :=
    (hc.tendsto y).eventually (gt_mem_nhds (by simp))
  have he : ∀ᶠ z in 𝓝[>] y, y < z ∧ z < target y ∧
      A z (2 * N) - A y (2 * N) < 1 / 150 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (target_gt hy)),
      mem_nhdsWithin_of_mem_nhds h] with z hz ht hg
    exact ⟨hz, ht, hg⟩
  obtain ⟨z, hyz, hzt, hzg⟩ := he.exists
  exact hyz.trans_le ((next_spec N hy).2 ⟨⟨hyz.le, hzt.le⟩, hzg.le⟩)

def adaptiveOrbit (M : ℕ) : ℕ → ℝ
  | 0 => 187 / 1000
  | k + 1 => nextCoupling (dyadicConfBase M k) (adaptiveOrbit M k)

theorem orbit_pos (M k : ℕ) : 0 < adaptiveOrbit M k := by
  induction k with
  | zero => norm_num [adaptiveOrbit]
  | succ k ih => exact ih.trans (next_strict _ ih)

theorem orbit_strict (M : ℕ) : StrictMono (adaptiveOrbit M) :=
  strictMono_nat_of_lt_succ fun k ↦ next_strict _ (orbit_pos M k)

theorem orbit_gain {M : ℕ} (hM : 0 < M) (k : ℕ) :
    rungGain C hM (adaptiveOrbit M) k ≤ 1 / 150 := by
  rw [rungGain_eq C hM k (orbit_pos M k).le ((orbit_strict M) (Nat.lt_succ_self k)).le,
    show dyadicConfBase M (k + 1) = 2 * dyadicConfBase M k by unfold dyadicConfBase; ring]
  exact (next_spec _ (orbit_pos M k)).1.2

/-- The full two-loop error is precisely the length skipped on this rung. -/
def delay (M k : ℕ) : ℝ := target (adaptiveOrbit M k) - adaptiveOrbit M (k + 1)

theorem delay_nonneg (M k : ℕ) : 0 ≤ delay M k :=
  sub_nonneg.mpr (next_spec _ (orbit_pos M k)).1.1.2

theorem error_eq_delay (M k : ℕ) : su2StepError (adaptiveOrbit M) k = delay M k := by
  unfold su2StepError
  rw [show adaptiveOrbit M (k + 1) - adaptiveOrbit M k - c₁ * Real.log 2 -
      ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / adaptiveOrbit M k = -delay M k by
    unfold delay target twoLoopStep
    ring, abs_neg, abs_of_nonneg (delay_nonneg M k)]

theorem orbit_cold {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80) (k : ℕ) :
    A (adaptiveOrbit M k) (dyadicConfBase M k) ≤ 1 / 80 := by
  induction k with
  | zero => simpa only [adaptiveOrbit, dyadicConfBase, pow_zero, one_mul, mul_one] using ha
  | succ k ih =>
    exact (cold_next_of_rungGain C hM k (orbit_pos M k).le
      ((orbit_strict M) (Nat.lt_succ_self k)).le ih (orbit_gain hM k)).le

/-! ## The cost of skipping an interval -/

/-- Normalized replica response at side `N`. -/
def response (N : ℕ) (x : ℝ) : ℝ := 1 - Real.exp (-A x N)

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

theorem response_eq_integral {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    response (2 * N) x =
      ∫ p, 2 * wilsonEta C x (N - 1) p ^ 2 / (1 + wilsonEta C x (N - 1) p ^ 2)
        ∂wilsonReplicaLaw C x (N - 1) := by
  rw [← normalized_replica_identity C x _ hx, Nat.sub_add_cancel hN]
  rfl

theorem response_continuous (N : ℕ) : Continuous (response N) :=
  continuous_const.sub (Real.continuous_exp.comp (carrier_defect_continuous C N).neg)

theorem response_nonneg (N : ℕ) (x : ℝ) : 0 ≤ response N x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg x N)))

theorem response_double {N : ℕ} {y : ℝ} (ha : A y N ≤ 1 / 80) :
    response (2 * N) y ≤ 1 / 160 := by
  unfold response
  linarith only [wilson_double_cap C ha, Real.add_one_le_exp (-A y (2 * N))]

/-- Every coupling strictly beyond the last admissible one consumes more than
the full signed gain allowance. This uses no monotonicity in the coupling. -/
theorem rejection {N : ℕ} {y x : ℝ} (hy : 0 < y) (hx : nextCoupling N y < x)
    (ht : x ≤ target y) : 1 / 150 < A x (2 * N) - A y (2 * N) := by
  by_contra! h
  exact (not_le_of_gt hx) ((next_spec N hy).2
    ⟨⟨((next_strict N hy).trans hx).le, ht⟩, h⟩)

/-- A rejection rules out coldness at that coupling on *every* earlier
dyadic side. The same coupling is tested throughout this implication. -/
theorem rejection_all_earlier {M j k : ℕ} {x : ℝ} (hjk : j ≤ k)
    (hx : adaptiveOrbit M (k + 1) < x) (ht : x ≤ target (adaptiveOrbit M k)) :
    1 / 80 < A x (dyadicConfBase M j) := by
  by_contra! hc
  have hprop (i : ℕ) (hi : j ≤ i) : A x (dyadicConfBase M i) ≤ 1 / 80 := by
    induction i, hi using Nat.le_induction with
    | base => exact hc
    | succ i _ ih =>
      rw [show dyadicConfBase M (i + 1) = 2 * dyadicConfBase M i by unfold dyadicConfBase; ring]
      exact (wilson_double_cap C ih).trans (by norm_num)
  have hg := rejection (N := dyadicConfBase M k) (orbit_pos M k) hx ht
  have hn := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg
    (adaptiveOrbit M k) (2 * dyadicConfBase M k)
  linarith only [hg, hn, wilson_double_cap C (hprop k hjk)]

/-- A finite limiting coupling forces a whole open interval of higher
couplings to be hot on every dyadic side, including the starting side. -/
theorem permanent_hot_of_finite_limit {M : ℕ} {u : ℝ}
    (hlim : Tendsto (adaptiveOrbit M) atTop (𝓝 u)) (j : ℕ)
    {x : ℝ} (hx : x ∈ Ioo u (target u)) : 1 / 80 < A x (dyadicConfBase M j) := by
  have hub (k : ℕ) : adaptiveOrbit M k ≤ u :=
    ge_of_tendsto hlim ((eventually_ge_atTop k).mono fun _ h ↦ (orbit_strict M).monotone h)
  have hu := (orbit_pos M 0).trans_le (hub 0)
  have hc : ContinuousAt target u := by
    unfold target twoLoopStep
    fun_prop (disch := exact hu.ne')
  have he : ∀ᶠ k in atTop, x < target (adaptiveOrbit M k) :=
    (hc.tendsto.comp hlim).eventually (lt_mem_nhds hx.2)
  obtain ⟨k, hj, hk⟩ := ((eventually_ge_atTop j).and he).exists
  exact rejection_all_earlier hj ((hub (k + 1)).trans_lt hx.1) hk.le

theorem rejection_response {N : ℕ} {y x : ℝ} (hy : 0 < y) (ha : A y N ≤ 1 / 80)
    (hx : nextCoupling N y < x) (ht : x ≤ target y) :
    1 / 152 < response (2 * N) x - response (2 * N) y := by
  have he : Real.exp (-(A x (2 * N) - A y (2 * N))) < 150 / 151 := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [rejection hy hx ht, Real.add_one_le_exp (A x (2 * N) - A y (2 * N))]
  have he' := mul_lt_mul_of_pos_left he (Real.exp_pos (-A y (2 * N)))
  rw [← Real.exp_add, show -A y (2 * N) + -(A x (2 * N) - A y (2 * N)) =
    -A x (2 * N) by ring] at he'
  have hb := response_double ha
  unfold response at hb ⊢
  linarith only [he', hb]

/-- Integrate the signed change in response over the rejected couplings. -/
def work (N : ℕ) (y : ℝ) : ℝ :=
  ∫ x in nextCoupling N y..target y, response (2 * N) x - response (2 * N) y

theorem work_lower {N : ℕ} {y : ℝ} (hy : 0 < y) (ha : A y N ≤ 1 / 80) :
    (target y - nextCoupling N y) / 152 ≤ work N y := by
  have hc : Continuous (fun x ↦ response (2 * N) x - response (2 * N) y) :=
    (response_continuous _).sub continuous_const
  calc
    _ = ∫ _x in nextCoupling N y..target y, (1 / 152 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo (next_spec N hy).1.1.2
      intervalIntegrable_const (hc.intervalIntegrable _ _)
      fun _ hx ↦ (rejection_response hy ha hx.1 hx.2.le).le

/-! ## A primitive shared by consecutive steps -/

def excess (N : ℕ) (x : ℝ) : ℝ := max 0 (response N x - 1 / 160)

def area (N : ℕ) (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, excess N x

theorem excess_continuous (N : ℕ) : Continuous (excess N) :=
  continuous_const.max ((response_continuous N).sub continuous_const)

theorem area_nonneg (N : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ area N y :=
  intervalIntegral.integral_nonneg hy fun _ _ ↦ le_max_left _ _

/-- Signed comparison at the full two-loop endpoint. Its definition does
not involve the location of the last admissible coupling. -/
def comparison (N : ℕ) (y : ℝ) : ℝ := area (2 * N) (target y) - area N y

theorem work_identity {N : ℕ} {y : ℝ} (hy : 0 < y) (ha : A y N ≤ 1 / 80) :
    work N y = area N y - area (2 * N) (nextCoupling N y) + comparison N y +
      (target y - nextCoupling N y) * (1 / 160 - response (2 * N) y) := by
  have hc := excess_continuous (2 * N)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (nextCoupling N y) (μ := volume))
    (hc.intervalIntegrable (nextCoupling N y) (target y))
  have hwork : work N y = ∫ x in nextCoupling N y..target y,
      excess (2 * N) x + (1 / 160 - response (2 * N) y) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (next_spec N hy).1.1.2 ?_
    intro x hx
    have h := rejection_response hy ha hx.1 hx.2.le
    have hp : 0 ≤ response (2 * N) x - 1 / 160 := by
      linarith only [h, response_nonneg (2 * N) y]
    dsimp only [excess]
    rw [max_eq_right hp]
    ring
  rw [hwork, intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold comparison area
  linarith only [hsplit]

/-! ## Telescoping along the adaptive path -/

def D (M n : ℕ) : ℝ := ∑ k ∈ Finset.range n, delay M k

def W (M n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, work (dyadicConfBase M k) (adaptiveOrbit M k)

def potential (M k : ℕ) : ℝ := area (dyadicConfBase M k) (adaptiveOrbit M k)

def signedSum (M n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, comparison (dyadicConfBase M k) (adaptiveOrbit M k)

def baseCorrection (M n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, delay M k * response (2 * dyadicConfBase M k) (adaptiveOrbit M k)

theorem D_nonneg (M n : ℕ) : 0 ≤ D M n :=
  Finset.sum_nonneg fun k _ ↦ delay_nonneg M k

theorem W_lower {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80) (n : ℕ) :
    D M n / 152 ≤ W M n := by
  unfold D W
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun k _ ↦ work_lower (orbit_pos M k) (orbit_cold hM ha k)

theorem W_identity {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80) (n : ℕ) :
    W M n + potential M n + baseCorrection M n =
      potential M 0 + signedSum M n + D M n / 160 := by
  induction n with
  | zero => simp [W, D, signedSum, baseCorrection]
  | succ k ih =>
    have hs : potential M (k + 1) =
        area (2 * dyadicConfBase M k) (nextCoupling (dyadicConfBase M k) (adaptiveOrbit M k)) := by
      unfold potential
      rw [show dyadicConfBase M (k + 1) = 2 * dyadicConfBase M k by unfold dyadicConfBase; ring]
      rfl
    have hw := work_identity (orbit_pos M k) (orbit_cold hM ha k)
    rw [← hs] at hw
    change work _ _ = potential M k - potential M (k + 1) + comparison _ _ +
      delay M k * (1 / 160 - response _ _) at hw
    unfold W D signedSum baseCorrection at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hw]
    linarith only [ih]

theorem W_upper {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80) (n : ℕ) :
    W M n ≤ potential M 0 - potential M n + signedSum M n + D M n / 160 := by
  have hp : 0 ≤ baseCorrection M n :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (delay_nonneg M k) (response_nonneg _ _)
  linarith only [hp, W_identity hM ha n]

theorem delay_bound {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80) (n : ℕ) :
    D M n / 3040 + potential M n ≤ potential M 0 + signedSum M n := by
  linarith only [W_lower hM ha n, W_upper hM ha n]

/-- Doubling an anchor side makes the initial primitive exactly zero. -/
theorem adaptive_trajectory :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ hM : 0 < 2 * m,
      potential (2 * m) 0 = 0 ∧ StrictMono (adaptiveOrbit (2 * m)) ∧
      ∀ k, A (adaptiveOrbit (2 * m) k) (dyadicConfBase (2 * m) k) ≤ 1 / 80 ∧
        rungGain C hM (adaptiveOrbit (2 * m)) k ≤ 1 / 150 ∧
        replicaSecondMoment C (adaptiveOrbit (2 * m) k) (dyadicConfBase (2 * m) k - 1) <
          1 / 172 ∧
        D (2 * m) k / 152 ≤ W (2 * m) k ∧
        W (2 * m) k ≤ signedSum (2 * m) k + D (2 * m) k / 160 - potential (2 * m) k ∧
        D (2 * m) k ≤ 3040 * signedSum (2 * m) k := by
  obtain ⟨m₁, hm₁⟩ := su2_window_1870267
  refine ⟨m₁ + 1, fun m hm ↦ ?_⟩
  have hM : 0 < 2 * m := by omega
  have ha : A (187 / 1000) (2 * m) ≤ 1 / 80 :=
    hm₁ (2 * m) (by omega) _ (by norm_num) (by norm_num)
  have hz : potential (2 * m) 0 = 0 := by
    rw [potential, adaptiveOrbit, show dyadicConfBase (2 * m) 0 = 2 * m by simp [dyadicConfBase]]
    unfold area
    have h : EqOn (excess (2 * m)) (fun _ ↦ (0 : ℝ)) (Ioo 0 (187 / 1000)) := by
      intro x hx
      have hb : A x m ≤ 1 / 80 :=
        hm₁ m (by omega) x hx.1.le (hx.2.le.trans (by norm_num))
      exact max_eq_left (sub_nonpos.mpr (response_double hb))
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) h]
    simp
  refine ⟨hM, hz, orbit_strict _, fun k ↦ ?_⟩
  have hc := orbit_cold hM ha k
  have hp := area_nonneg (dyadicConfBase (2 * m) k) (orbit_pos (2 * m) k).le
  change 0 ≤ potential (2 * m) k at hp
  exact ⟨hc, orbit_gain hM k, replicaSecondMoment_double C (orbit_pos _ _).le
    (dyadicConfBase_pos hM k) hc, W_lower hM ha k,
    by linarith only [W_upper hM ha k, hz], by linarith only [delay_bound hM ha k, hz, hp]⟩

theorem wall1_of_delay {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80)
    (hs : Summable (delay M)) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D SU2Group su2F.wilsonPlaq) c₁ := by
  refine (wall1_iff_exists_coldSequence su2F).mpr
    ⟨M, hM, adaptiveOrbit M, delay M, hs, Eventually.of_forall fun k ↦ ?_,
      Eventually.of_forall fun k ↦ (error_eq_delay M k).le,
      Eventually.of_forall fun k ↦ orbit_cold hM ha k⟩
  exact (faithfulOneLoopSlope_le_window su2F rfl).trans
    ((orbit_strict M).monotone (Nat.zero_le k))

/-- A one-sided bound on the partial sums of the signed comparisons suffices.
Individual summands may have either sign. -/
theorem wall1_of_signedSum {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80)
    {B : ℝ} (hb : ∀ n, signedSum M n ≤ B) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D SU2Group su2F.wilsonPlaq) c₁ := by
  have hs : Summable (delay M) := by
    refine summable_of_sum_range_le (c := 3040 * (potential M 0 + B)) (delay_nonneg M) fun n ↦ ?_
    have hp : 0 ≤ potential M n := area_nonneg _ (orbit_pos M n).le
    change D M n ≤ _
    linarith only [hb n, hp, delay_bound hM ha n]
  exact wall1_of_delay hM ha hs

/-! ## An upper bound using only the terminal coupling

Write `a = c₁ log 2` and `r = 51 c₁ / 121`. The shift inside the logarithm
ensures that the change of `y - r log (y - r)` under the discrete two-loop
map is at most `a` with no Taylor remainder. -/

def speed : ℝ := c₁ * Real.log 2

def logWeight : ℝ := 51 / 121 * c₁

def clock (y : ℝ) : ℝ := y - logWeight * Real.log (y - logWeight)

theorem orbit_floor (M k : ℕ) : c₁ ≤ adaptiveOrbit M k :=
  (faithfulOneLoopSlope_le_window su2F rfl).trans ((orbit_strict M).monotone (Nat.zero_le k))

private lemma constants :
    0 < logWeight ∧ logWeight ≤ speed ∧ speed ≤ 2 * logWeight := by
  have hc := faithfulOneLoopSlope_pos su2F
  unfold logWeight speed
  exact ⟨by positivity, by linarith only [hc, mul_lt_mul_of_pos_left Real.log_two_gt_d9 hc],
    by linarith only [hc, mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc]⟩

private lemma log_increment {a r y t : ℝ} (hr : 0 < r) (hra : r ≤ a)
    (har : a ≤ 2 * r) (hy : 2 * r ≤ y) (ht : t = y + a + a * r / y) :
    a / y ≤ Real.log (t - r) - Real.log (y - r) := by
  have hp : 0 < y := by linarith
  have ha : 0 < a := hr.trans_le hra
  have h₀ : 0 < y - r := by linarith
  have h₁ : 0 < t - r := by rw [ht]; linarith only [h₀, ha, div_pos (mul_pos ha hr) hp]
  have hu : t - r - y ≤ a := by
    have h : a * r / y ≤ r := (div_le_iff₀ hp).mpr (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (har.trans hy) hr.le)
    linarith only [ht, h]
  have hprod : (a - r) * (t - r - y) ≤ a * r := by
    calc
      _ ≤ (a - r) * a := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hra)
      _ ≤ r * a := mul_le_mul_of_nonneg_right (by linarith only [har]) ha.le
      _ = _ := mul_comm _ _
  have h₃ : (a - r) / y ≤ 1 - y / (t - r) := by
    have ht' : (t - (y + a)) * y = a * r := by
      rw [ht, add_sub_cancel_left, div_mul_cancel₀ _ hp.ne']
    field_simp
    linarith only [ht', hprod]
  have h₄ : r / y = 1 - (y - r) / y := by field_simp; ring
  have h₅ := Real.log_le_sub_one_of_pos (div_pos hp h₁)
  have h₆ := Real.log_le_sub_one_of_pos (div_pos h₀ hp)
  rw [Real.log_div hp.ne' h₁.ne'] at h₅
  rw [Real.log_div h₀.ne' hp.ne'] at h₆
  rw [sub_div] at h₃
  linarith only [h₃, h₄, h₅, h₆]

theorem target_eq (y : ℝ) : target y = y + speed + speed * logWeight / y := by
  unfold target twoLoopStep speed logWeight
  ring

private lemma orbit_shift_pos (M n : ℕ) : 0 < adaptiveOrbit M n - logWeight := by
  unfold logWeight
  linarith only [faithfulOneLoopSlope_pos su2F, orbit_floor M n]

theorem clock_full_step {y : ℝ} (hy : c₁ ≤ y) :
    clock (target y) ≤ clock y + speed := by
  obtain ⟨hr, hra, har⟩ := constants
  have h : 2 * logWeight ≤ y := by
    unfold logWeight
    linarith only [hy, faithfulOneLoopSlope_pos su2F]
  have ht := target_eq y
  have hl := mul_le_mul_of_nonneg_left (log_increment hr hra har h ht) hr.le
  rw [← mul_div_assoc, mul_comm logWeight speed] at hl
  unfold clock
  linarith only [ht, hl]

theorem clock_lower {x z : ℝ} (hx : c₁ ≤ x) (hxz : x ≤ z) :
    19 / 70 * (z - x) ≤ clock z - clock x := by
  have hr := constants.1
  have hb : logWeight ≤ 51 / 70 * (x - logWeight) := by
    unfold logWeight
    linarith only [hx]
  have hp : 0 < x - logWeight := by linarith only [hr, hb]
  have hz : 0 < z - logWeight := by linarith only [hp, hxz]
  have h := Real.log_le_sub_one_of_pos (div_pos hz hp)
  rw [Real.log_div hz.ne' hp.ne', div_sub_one hp.ne', sub_sub_sub_cancel_right] at h
  have hu : logWeight * ((z - x) / (x - logWeight)) ≤ 51 / 70 * (z - x) := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hxz)]
  unfold clock
  linarith only [hu, mul_le_mul_of_nonneg_left h hr.le]

theorem D_clock_upper (M n : ℕ) :
    19 / 70 * D M n ≤ clock (187 / 1000) + n * speed - clock (adaptiveOrbit M n) := by
  induction n with
  | zero => simp [D, adaptiveOrbit]
  | succ k ih =>
    have hs := clock_lower (orbit_floor M (k + 1))
      (show adaptiveOrbit M (k + 1) ≤ target (adaptiveOrbit M k) from
        sub_nonneg.mp (delay_nonneg M k))
    unfold D at ih ⊢
    rw [Finset.sum_range_succ, Nat.cast_succ]
    unfold delay at ih ⊢
    linarith only [ih, hs, clock_full_step (orbit_floor M k)]

theorem W_le_D (M n : ℕ) : W M n ≤ D M n := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let N := dyadicConfBase M k
  let y := adaptiveOrbit M k
  have hc : Continuous (fun x ↦ response (2 * N) x - response (2 * N) y) :=
    (response_continuous _).sub continuous_const
  calc
    work N y ≤ ∫ _x in nextCoupling N y..target y, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (next_spec N (orbit_pos M k)).1.1.2
        (hc.intervalIntegrable _ _) intervalIntegrable_const fun x _ ↦ ?_
      have h : response (2 * N) x ≤ 1 := sub_le_self _ (Real.exp_pos _).le
      exact (sub_le_self _ (response_nonneg _ _)).trans h
    _ = delay M k := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; rfl

/-- The right hand side involves just the initial coupling, the number of
doublings and the terminal coupling. It applies even before proving coldness. -/
theorem W_clock_upper (M n : ℕ) :
    W M n ≤ 70 / 19 * (clock (187 / 1000) + n * speed - clock (adaptiveOrbit M n)) := by
  linarith only [W_le_D M n, D_clock_upper M n]

/-- Even a subcritical estimate at arbitrarily late horizons suffices. The
constants and the side stay fixed as the horizon varies. -/
theorem summable_iff_cofinal_W {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80) :
    Summable (delay M) ↔ ∃ b c q : ℝ, q < 1 / 152 ∧ ∀ k : ℕ, ∃ n ≥ k,
      W M n ≤ b + c * Real.sqrt (D M n) + q * D M n := by
  constructor
  · intro hs
    refine ⟨∑' i, delay M i, 0, 0, by norm_num, fun k ↦ ⟨k, le_rfl, ?_⟩⟩
    simpa only [zero_mul, add_zero] using
      (W_le_D M k).trans (hs.sum_le_tsum (Finset.range k) (fun i _ ↦ delay_nonneg M i))
  · rintro ⟨b, c, q, hq, hb⟩
    let u := 1 / 152 - q
    have hu : 0 < u := sub_pos.mpr hq
    refine summable_of_sum_range_le (c := (2 * u * b + c ^ 2) / u ^ 2)
      (delay_nonneg M) fun k ↦ ?_
    obtain ⟨n, hn, hw⟩ := hb k
    have hD : D M k ≤ D M n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun i _ _ ↦ delay_nonneg M i)
    refine hD.trans ((le_div_iff₀ (pow_pos hu 2)).mpr ?_)
    have h : u * D M n ≤ b + c * Real.sqrt (D M n) := by
      unfold u
      linarith only [W_lower hM ha n, hw]
    have hs := sq_nonneg (u * Real.sqrt (D M n) - c)
    rw [sub_sq, mul_pow, Real.sq_sqrt (D_nonneg M n)] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left h hu.le]

/-- The endpoint discrepancy of the adaptive sequence. -/
def lag (M n : ℕ) : ℝ := clock (187 / 1000) + n * speed - clock (adaptiveOrbit M n)

/-- The opposite logarithmic shift has an exact ratio under the full step. -/
def lowerClock (y : ℝ) : ℝ := y - logWeight * Real.log (y + logWeight)

theorem lowerClock_step {y : ℝ} (hy : 0 < y) :
    lowerClock y + speed ≤ lowerClock (target y) := by
  have hr := constants.1
  have ht := target_eq y
  have hp : 0 < target y := hy.trans (target_gt hy)
  have he : (target y + logWeight) / (y + logWeight) = 1 + speed / y := by
    rw [ht]
    field_simp
    ring
  have h := Real.log_le_sub_one_of_pos (div_pos (add_pos hp hr) (add_pos hy hr))
  rw [Real.log_div (add_pos hp hr).ne' (add_pos hy hr).ne', he, add_sub_cancel_left] at h
  have h' := mul_le_mul_of_nonneg_left h hr.le
  rw [← mul_div_assoc, mul_comm logWeight speed] at h'
  unfold lowerClock
  linarith only [h', ht]

theorem lag_upper (M n : ℕ) :
    lag M n ≤ D M n + (clock (187 / 1000) - lowerClock (187 / 1000)) := by
  have hr := constants.1
  have hlow : lowerClock (187 / 1000) + n * speed ≤ lowerClock (adaptiveOrbit M n) + D M n := by
    induction n with
    | zero => simp [D, adaptiveOrbit]
    | succ k ih =>
      have hstep := lowerClock_step (orbit_pos M k)
      have hle : adaptiveOrbit M (k + 1) ≤ target (adaptiveOrbit M k) :=
        sub_nonneg.mp (delay_nonneg M k)
      have hl := mul_le_mul_of_nonneg_left
        (Real.log_le_log (add_pos (orbit_pos M (k + 1)) hr)
          (add_le_add hle (le_refl logWeight))) hr.le
      unfold D at ih ⊢
      rw [Finset.sum_range_succ, Nat.cast_succ]
      unfold delay at ih ⊢
      unfold lowerClock at ih hstep ⊢
      linarith only [ih, hl, hstep]
  have hp := orbit_shift_pos M n
  have hc : lowerClock (adaptiveOrbit M n) ≤ clock (adaptiveOrbit M n) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log hp (by linarith only [hr])) hr.le) _
  unfold lag
  linarith only [hc, hlow]

/-- A single uniform bound along arbitrarily late endpoints is equivalent
to summability of all the two-loop errors of this trajectory. -/
theorem summable_iff_cofinal_lag (M : ℕ) :
    Summable (delay M) ↔ ∃ B : ℝ, ∀ k : ℕ, ∃ n ≥ k, lag M n ≤ B := by
  constructor
  · intro hs
    refine ⟨(∑' k, delay M k) + (clock (187 / 1000) - lowerClock (187 / 1000)), fun k ↦
      ⟨k, le_rfl, (lag_upper M k).trans ?_⟩⟩
    exact add_le_add (hs.sum_le_tsum (Finset.range k) (fun i _ ↦ delay_nonneg M i)) le_rfl
  · rintro ⟨B, hb⟩
    refine summable_of_sum_range_le (c := 70 / 19 * B) (delay_nonneg M) fun k ↦ ?_
    obtain ⟨n, hn, hl⟩ := hb k
    have hD : D M k ≤ D M n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun i _ _ ↦ delay_nonneg M i)
    change D M k ≤ _
    unfold lag at hl
    linarith only [hD, D_clock_upper M n, hl]

theorem wall1_of_cofinal_lag {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80)
    {B : ℝ} (hb : ∀ k : ℕ, ∃ n ≥ k, lag M n ≤ B) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D SU2Group su2F.wilsonPlaq) c₁ :=
  wall1_of_delay hM ha ((summable_iff_cofinal_lag M).mpr ⟨B, hb⟩)

theorem orbit_linear_upper (M n : ℕ) : adaptiveOrbit M n ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => norm_num [adaptiveOrbit]
  | succ n ih =>
    have hu := (next_spec (dyadicConfBase M n) (orbit_pos M n)).1.1.2
    change adaptiveOrbit M (n + 1) ≤ target (adaptiveOrbit M n) at hu
    have hr := constants.1
    have ha : speed ≤ 2 * logWeight := constants.2.2
    have hl : logWeight ≤ adaptiveOrbit M n := by
      unfold logWeight
      linarith only [orbit_floor M n, faithfulOneLoopSlope_pos su2F]
    have hb : speed * logWeight / adaptiveOrbit M n ≤ speed :=
      (div_le_iff₀ (orbit_pos M n)).mpr
        (mul_le_mul_of_nonneg_left hl (hr.trans_le constants.2.1).le)
    have hw : logWeight ≤ 1 / 4 := by
      unfold logWeight
      linarith only [faithfulOneLoopSlope_le_window su2F rfl]
    have ht := target_eq (adaptiveOrbit M n)
    rw [Nat.cast_succ]
    linarith only [hu, ht, ih, ha, hw, hb]

theorem W_endpoint_upper (M n : ℕ) :
    W M n ≤ 70 / 19 * (clock (187 / 1000) + n * speed +
      logWeight * Real.log (n + 1) - adaptiveOrbit M n) := by
  have hr := constants.1
  have hl := Real.log_le_log (orbit_shift_pos M n)
    ((sub_le_self _ hr.le).trans (orbit_linear_upper M n))
  refine (W_clock_upper M n).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold clock
  linarith only [mul_le_mul_of_nonneg_left hl hr.le]

/-- A lower bound at arbitrarily late indices with the exact linear and
logarithmic coefficients discharges the Wilson cold route on this side. -/
theorem wall1_of_cofinal_endpoints {M : ℕ} (hM : 0 < M) (ha : A (187 / 1000) M ≤ 1 / 80)
    {B : ℝ} (hb : ∀ k : ℕ, ∃ n ≥ k,
      n * speed + logWeight * Real.log (n + 1) ≤ adaptiveOrbit M n + B) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D SU2Group su2F.wilsonPlaq) c₁ := by
  refine wall1_of_cofinal_lag hM ha (B := clock (187 / 1000) + B) fun k ↦ ?_
  obtain ⟨n, hn, h⟩ := hb k
  have hr := constants.1
  have hp := orbit_shift_pos M n
  have hl := Real.log_le_log hp ((sub_le_self _ hr.le).trans (orbit_linear_upper M n))
  refine ⟨n, hn, ?_⟩
  unfold lag clock
  linarith only [h, mul_le_mul_of_nonneg_left hl hr.le]

end Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
