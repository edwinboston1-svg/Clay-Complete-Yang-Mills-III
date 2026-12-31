/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactWilsonTemporalTraceBetweenDyadicBoxes4D
import Aperanton.DirectionalCancellationOfTheWilsonContactOnOneStep4D
import Aperanton.DriftFieldOfTheStepWitnessAtTheMatchedOneLoopCouplingOfSU2AlongTheDoublingSchedule4D
import Aperanton.SignedWilsonIntervals4D
import Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D

/-!
# The signed Wilson strip on the defining SU(2) two-loop schedule

Fix one dyadic base M, not a separate choice at each height. Select the first
upper hit and the last lower hit preceding it. The signed hypothesis concerns
only those intervals, at the original size. The cold schedule uses base 4M.
The physical spacing in the trace bound is still ell / (2^i M).

The signed estimate remains a hypothesis. This file derives no continuum field
or reconstruction from finite traces.
-/

open Filter Topology Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.OccupiedStrip4D Aperanton.CommonWilsonSeed4D
open Aperanton.DirectionalWilsonContact4D Aperanton.WilsonBetweenBoxes4D
open Aperanton.SignedWilsonIntervals4D (ColdSchedule Windows windows_of_schedule)

namespace Aperanton.SignedWilsonSchedule4D

noncomputable section

def c : ℝ := faithfulOneLoopSlope su2F

def target (i : ℕ) : ℝ := faithfulTwoLoopBetaSchedule su2F (2 * c) (fun _ ↦ 0) i

def start : ℕ → ℝ
  | 0 => 0.32957
  | i + 1 => target i

abbrev base (j : ℕ) : ℕ := 2 ^ (22 + j)
abbrev side (j i : ℕ) : ℕ := 2 ^ i * base j

theorem slope_bounds : 0.185 ≤ c ∧ c ≤ 0.186 := by
  unfold c
  rw [Aperanton.MatchedDrift.faithfulOneLoopSlope_su2F]
  have hp : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2]
  · linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.1415) Real.pi_gt_d4.le 2]

theorem formula (i : ℕ) :
    target i = c * (2 + (i : ℝ) * Real.log 2 + 51 / 121 * Real.log (2 + (i : ℝ) * Real.log 2)) := by
  have hc : 0 < c := by linarith only [slope_bounds.1]
  change 2 * c + (i : ℝ) * (c * Real.log 2) +
    c * (51 / 121) * Real.log (2 * c / c + (i : ℝ) * Real.log 2) + 0 = _
  rw [mul_div_cancel_right₀ _ hc.ne']
  ring

theorem step_bounds (i : ℕ) :
    0.32957 ≤ start i ∧ start i ≤ target i ∧ target i - start i ≤ 0.157 := by
  obtain ⟨hcl, hcu⟩ := slope_bounds
  have hc : 0 < c := by linarith
  have hp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  have hz : c * Real.log 2 ≤ 0.186 * 0.694 :=
    mul_le_mul hcu hu hp.le (by norm_num)
  have h0 : 0.32957 ≤ target 0 ∧ target 0 - 0.32957 ≤ 0.157 := by
    rw [formula]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    constructor <;> linarith only [hcl, hcu, hz, mul_pos hc hp]
  have hs (m : ℕ) : target m ≤ target (m + 1) ∧ target (m + 1) - target m ≤ 0.157 := by
    let x := 2 + (m : ℝ) * Real.log 2
    have hx : 2 ≤ x := le_add_of_nonneg_right (by positivity)
    have hx0 : 0 < x := by linarith
    have hlog := Real.log_le_log hx0 (le_add_of_nonneg_right hp.le)
    have hq : (x + Real.log 2) / x ≤ 1 + 0.694 / 2 := by
      rw [div_le_iff₀ hx0]
      linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos (add_pos hx0 hp) hx0)
    rw [Real.log_div (by positivity) hx0.ne'] at h1
    have h2 : Real.log (x + Real.log 2) - Real.log x ≤ 0.694 / 2 := by linarith
    have he : target (m + 1) - target m = c * Real.log 2 +
        51 / 121 * (c * (Real.log (x + Real.log 2) - Real.log x)) := by
      rw [formula, formula, Nat.cast_add, Nat.cast_one,
        show 2 + ((m : ℝ) + 1) * Real.log 2 = x + Real.log 2 by unfold x; ring]
      unfold x
      ring
    constructor
    · linarith only [he, mul_pos hc hp, mul_nonneg hc.le (sub_nonneg.mpr hlog)]
    · linarith only [he, hz, mul_le_mul hcu h2 (sub_nonneg.mpr hlog) (by norm_num)]
  cases i with
  | zero => exact ⟨le_rfl, h0⟩
  | succ i =>
    have hmono : Monotone target := monotone_nat_of_le_succ fun m ↦ (hs m).1
    exact ⟨h0.1.trans (hmono (Nat.zero_le i)), hs i⟩

theorem side_large (j i : ℕ) : 2 ^ 22 ≤ side j i :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 22 j)).trans
    (Nat.le_mul_of_pos_left (base j) (by positivity))

theorem side_even (j i : ℕ) : Even (side j i) := by
  refine ⟨2 ^ i * (2 ^ 21 * 2 ^ j), ?_⟩
  unfold side base
  rw [pow_add, show (2 : ℕ) ^ 22 = 2 ^ 21 * 2 by rfl]
  ring

/-- The logarithmic cap holds from height zero. A tangent at 32 handles
the sublinear term on the entire unbounded half-line. -/
theorem log_cap (j i : ℕ) : target i ≤ 0.19 * Real.log (side j i) := by
  let x := 2 + (i : ℝ) * Real.log 2
  have hp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx : 2 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 : 0 < x := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hx0 (show (0 : ℝ) < 2 ^ 5 by norm_num))
  rw [Real.log_div hx0.ne' (by norm_num), Real.log_pow] at hl
  push_cast at hl
  have he : Real.log (side j i) = (i : ℝ) * Real.log 2 + (22 + (j : ℝ)) * Real.log 2 := by
    unfold side base
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    rfl
  rw [formula, he]
  change c * (x + 51 / 121 * Real.log x) ≤ _
  have hm : 0 ≤ x + 51 / 121 * Real.log x :=
    add_nonneg hx0.le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  refine (mul_le_mul_of_nonneg_right slope_bounds.2 hm).trans ?_
  unfold x at *
  linarith only [hl, Real.log_two_gt_d9, Real.log_two_lt_d9,
    mul_nonneg (Nat.cast_nonneg i) hp.le, mul_nonneg (Nat.cast_nonneg j) hp.le]

/-- A strict interior, with no prior upper hit in this step. -/
structure First (j i : ℕ) (l u : ℝ) : Prop where
  fromStart : start i ≤ l
  order : l < u
  toTarget : u ≤ target i
  low : A (side j i) l = 0.035
  high : A (side j i) u = 0.10
  before : ∀ t ∈ Ico (start i) u, A (side j i) t < 0.10
  after : ∀ t ∈ Ioc l u, 0.035 < A (side j i) t

variable {j i : ℕ} {l u : ℝ}

theorem First.width (h : First j i l u) : u - l ≤ 0.157 :=
  (sub_le_sub h.toTarget h.fromStart).trans (step_bounds i).2.2

theorem First.strip (h : First j i l u) : Strip (side j i) l u where
  size := side_large j i
  left := (step_bounds i).1.trans h.fromStart
  order := h.order.le
  right := h.toTarget.trans (log_cap j i)
  width := by linarith only [h.width]
  band := by
    intro t ht
    constructor
    · rcases ht.1.eq_or_lt with rfl | ht'
      · exact h.low.ge
      · exact (h.after t ⟨ht', ht.2⟩).le
    · rcases ht.2.eq_or_lt with rfl | ht'
      · exact h.high.le
      · exact (h.before t ⟨h.fromStart.trans ht.1, ht'⟩).le

theorem first_of_hit (ha : A (side j i) (start i) ≤ 0.035)
    {b : ℝ} (hb : b ∈ Icc (start i) (target i)) (hh : 0.10 ≤ A (side j i) b) :
    ∃ l u, First j i l u ∧ u ≤ b := by
  let f := A (side j i)
  have hc : Continuous f := Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group
    (continuous_charPlaq SU2Group su2FundRep) _
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hb.1 hc.continuousOn
    (show 0.10 ∈ Icc (f (start i)) (f b) from ⟨ha.trans (by norm_num), hh⟩)
  obtain ⟨u, ⟨hu, hu'⟩, hfirst⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hc (continuous_const (y := 0.10)))).exists_isLeast
      (show (Icc (start i) b ∩ {x | f x = 0.10}).Nonempty from ⟨v, hv, hv'⟩)
  change f u = 0.10 at hu'
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hu.1 hc.continuousOn
    (show 0.035 ∈ Icc (f (start i)) (f u) from ⟨ha, by rw [hu']; norm_num⟩)
  obtain ⟨l, ⟨hl, hl'⟩, hlast⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hc (continuous_const (y := 0.035)))).exists_isGreatest
      (show (Icc (start i) u ∩ {x | f x = 0.035}).Nonempty from ⟨w, hw, hw'⟩)
  change f l = 0.035 at hl'
  have hlu := hl.2.lt_of_ne (by rintro rfl; linarith only [hl', hu'])
  refine ⟨l, u, ⟨hl.1, hlu, hu.2.trans hb.2, hl', hu', ?_, ?_⟩, hu.2⟩
  · intro t ht
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc ht.1 hc.continuousOn
      (show 0.10 ∈ Icc (f (start i)) (f t) from ⟨ha.trans (by norm_num), h⟩)
    exact ht.2.not_ge (le_trans (hfirst ⟨⟨hz.1, hz.2.trans (ht.2.le.trans hu.2)⟩, hz'⟩) hz.2)
  · intro t ht
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc ht.2 hc.continuousOn
      (show 0.035 ∈ Icc (f t) (f u) from ⟨h, by rw [hu']; norm_num⟩)
    exact ht.1.not_ge (hz.1.trans (hlast ⟨⟨hl.1.trans (ht.1.le.trans hz.1), hz.2⟩, hz'⟩))

/-- The wider-strip exchange test (8) at a single fixed base. -/
def Exchange (j : ℕ) : Prop :=
  ∀ i l u, First j i l u → balance (side j i) l u ≤ 0.0099975

/-- A sufficient signed test without requiring the upper endpoint to be known. -/
def Contact (j : ℕ) : Prop :=
  ∀ i t, t ∈ Icc (start i) (target i) →
    A (side j i) t ∈ Icc (0.035 : ℝ) 0.10 →
      ∃ δ : ℝ, 0 ≤ δ ∧ δ * min (t / 2) (7 / 12) ≤ 7 / 640 ∧ Joint (side j i) t δ

theorem exchange_of_contact (hc : Contact j) : Exchange j := by
  intro i l u h
  exact step_exchange h.strip (side_even j i) h.width h.low fun t ht ↦
    hc i t ⟨h.fromStart.trans ht.1, ht.2.trans h.toTarget⟩ (h.strip.band t ht)

theorem contact_of_constant (hc : ∀ i t, t ∈ Icc (start i) (target i) →
    A (side j i) t ∈ Icc (0.035 : ℝ) 0.10 → Joint (side j i) t 0.01875) : Contact j :=
  fun i t ht ha ↦ ⟨0.01875, by norm_num, by
    linarith only [min_le_right (t / 2) (7 / 12)], hc i t ht ha⟩

theorem initial (j : ℕ) : A (side j 0) (start 0) ≤ 0.035 := by
  have hs := uniform_512 (β := 0.32957) (by norm_num) (by norm_num)
  have hp := stays_cold (N := 512) (β := 0.32957) (by norm_num)
    (by linarith only [hs]) (13 + j)
  have he : side j 0 = 2 ^ (13 + j) * 512 := by
    unfold side base
    rw [pow_zero, one_mul, pow_add, pow_add]
    ring
  rw [he]
  exact hp.trans (by linarith only [hs])

/-- Every step is controlled at every intermediate coupling. -/
theorem no_hit (h8 : Exchange j) (i : ℕ) :
    ∀ t ∈ Icc (start i) (target i), A (side j i) t < 0.10 := by
  have step (m : ℕ) (ha : A (side j m) (start m) ≤ 0.035) :
      ∀ t ∈ Icc (start m) (target m), A (side j m) t < 0.10 := by
    intro t ht
    by_contra! hh
    obtain ⟨l, u, h, -⟩ := first_of_hit ha ht hh
    exact excludes_crossing h.strip h.low (h8 m l u h) h.high
  induction i with
  | zero => exact step 0 (initial j)
  | succ i ih =>
    apply step
    have hi := step_bounds i
    have he : side j (i + 1) = 2 * side j i := by
      unfold side
      rw [pow_succ', mul_assoc]
    rw [he]
    exact wilson_double (by linarith only [hi.1, hi.2.1] : 0 ≤ target i)
      (by change A (side j i) (target i) < 1 / 10
          linarith only [ih _ ⟨hi.2.1, le_rfl⟩])

theorem quarter_scale (h8 : Exchange j) (i : ℕ) {t : ℝ} (ht : t ∈ Icc (start i) (target i)) :
    A (4 * side j i) t ≤ 49 / 6250 :=
  wilson_four (by linarith only [(step_bounds i).1, ht.1]) (by linarith only [no_hit h8 i t ht])

/-- No shifts of the coupling schedule, no finite-history hypothesis. -/
theorem cold_schedule (h8 : Exchange j) :
    ColdSchedule su2F (4 * base j) (2 * c) (fun _ ↦ 0) := by
  refine ⟨le_rfl, fun _ ↦ neg_nonpos.mpr (show 0 ≤ c by linarith only [slope_bounds.1]),
    tendsto_const_nhds, fun i ↦ ?_⟩
  change A (dyadicConfBase (4 * base j) i) (target i) ≤ 1 / 80
  rw [show dyadicConfBase (4 * base j) i = 4 * side j i by unfold dyadicConfBase side; ring]
  exact (quarter_scale h8 i (right_mem_Icc.mpr (step_bounds i).2.1)).trans (by norm_num)

theorem signed_windows (h8 : Exchange j) :
    Windows su2F (4 * base j) (2 * c) :=
  windows_of_schedule su2F (cold_schedule h8)

/-- In particular the base used for every rung is fixed before taking the limit. -/
theorem target_diverges : Tendsto target atTop atTop := by
  have hl : ∀ _ : ℕ, -faithfulOneLoopSlope su2F ≤ (0 : ℝ) := fun _ ↦
    neg_nonpos.mpr (show 0 ≤ c by linarith only [slope_bounds.1])
  exact (faithfulTwoLoopBetaSchedule_subseq_asymptotics su2F
    (ℓ_conf := 1) one_pos (M₀ := 1) one_pos (β_cross := 2 * c) le_rfl
    (δβ := fun _ ↦ 0) hl tendsto_const_nhds (ν := id) strictMono_id).2.2.1

/-- Every even spatial size beyond the fourfold enlargement, including the
non-dyadic ones. The excited trace and the Gram spectral conclusion are joint. -/
theorem schedule_trace (h8 : Exchange j) (i : ℕ) {t : ℝ} (ht : t ∈ Icc (start i) (target i))
    (H : ℕ) [NeZero H] (hH : 4 * side j i ≤ H) :
    CubeBound t (4 * side j i) H ((28 / 125) ^ 2) := by
  have h := quarter_scale h8 i ht
  exact all_sizes (by linarith only [(step_bounds i).1, ht.1]) (by positivity) hH
    (by linarith only [h]) (by norm_num) (by linarith only [h])

/-- The rate in physical units is independent of the rung and the spatial extent. -/
theorem physical_exponent (j i p : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (((28 : ℝ) / 125) ^ 2) ^ ((p : ℝ) / ((4 * side j i : ℕ) : ℝ)) =
      Real.exp (-(Real.log (125 / 28) / (2 * ℓ)) *
        ((p : ℝ) * twoLoopSpacing ℓ (base j) i)) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.log_pow,
    show (28 : ℝ) / 125 = (125 / 28 : ℝ)⁻¹ by norm_num, Real.log_inv]
  unfold twoLoopSpacing
  change Real.exp _ = Real.exp (-(Real.log (125 / 28) / (2 * ℓ)) * ((p : ℝ) * (ℓ / side j i)))
  congr 1
  push_cast
  have hn : (0 : ℝ) < side j i := by positivity
  field_simp
  ring

/-- An unconditional alternative on the physical laws. Failure of the trace and
cold-schedule conclusion requires both a complete signed overspend and a witness
against the collective star comparison on its actual first crossing. -/
theorem alternative (j : ℕ) :
    (ColdSchedule su2F (4 * base j) (2 * c) (fun _ ↦ 0) ∧
      Windows su2F (4 * base j) (2 * c) ∧
      ∀ i t, t ∈ Icc (start i) (target i) → ∀ (H : ℕ) [NeZero H], 4 * side j i ≤ H →
        CubeBound t (4 * side j i) H ((28 / 125) ^ 2)) ∨
    ∃ i l u, First j i l u ∧ 0.01132249 < balance (side j i) l u ∧
      ∃ t ∈ Icc l u, ¬ Joint (side j i) t 0.01875 := by
  by_cases h8 : Exchange j
  · exact Or.inl ⟨cold_schedule h8, signed_windows h8,
      fun i _ ht H _ hH ↦ schedule_trace h8 i ht H hH⟩
  right
  unfold Exchange at h8
  push Not at h8
  obtain ⟨i, l, u, hf, hh⟩ := h8
  refine ⟨i, l, u, hf, crossing_cost hf.strip hf.low hf.high, ?_⟩
  by_contra! hn
  exact hh.not_ge (constant_exchange hf.strip (side_even j i) hf.width hf.low hn)

open Aperanton.DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D

/-- The independent three-twist-averaging bound, in the same log units as A. -/
def twistCap (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  2 * Real.log (threeMeans (su2TorusZ t n)) -
    Real.log (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) t (boxFull4D n))

/-- A failed crossing test forces simultaneous failure of the two comparisons
at the SAME coupling, even when the successful test varies from point to point. -/
theorem simultaneous_failure (h : First j i l u) :
    ∃ t ∈ Ioo l u, 0.09 < twistCap (side j i) t + 0.350001 * (target i - t) ∧
      ¬ Joint (side j i) t 0.01875 := by
  let f (t : ℝ) := A (side j i) t + 0.350001 * (target i - t)
  have ha : Continuous (A (side j i)) := Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group
    (continuous_charPlaq SU2Group su2FundRep) _
  have hf : Continuous f := ha.add (continuous_const.mul (continuous_const.sub continuous_id'))
  have hf₀ : f l ≤ 0.09 := by
    unfold f
    linarith only [h.low, h.fromStart, (step_bounds i).2.2]
  have hf₁ : 0.09 < f u := by
    unfold f
    linarith only [h.high, h.toTarget]
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc h.order.le hf.continuousOn
    (show 0.09 ∈ Icc (f l) (f u) from ⟨hf₀, hf₁.le⟩)
  obtain ⟨x, ⟨hx, hx'⟩, hlast⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hf (continuous_const (y := 0.09)))).exists_isGreatest
      (show (Icc l u ∩ {t | f t = 0.09}).Nonempty from ⟨v, hv, hv'⟩)
  change f x = 0.09 at hx'
  have hxu := hx.2.lt_of_ne (by rintro rfl; exact hf₁.ne hx'.symm)
  have hp (t : ℝ) (ht : t ∈ Icc x u) : 0 < t := by
    linarith only [ht.1, hx.1, h.strip.left]
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope (A (side j i))
    (fun r ↦ Aperanton.Klitys.defectSlope (charPlaq SU2Group su2FundRep) r (side j i))
    hxu ha.continuousOn (fun r hr ↦ Aperanton.Klitys.hasDerivAt_swapDefect4D
      (continuous_charPlaq SU2Group su2FundRep) (hp r (Ioo_subset_Icc_self hr)) (NeZero.pos _))
  have ht0 := hp t (Ioo_subset_Icc_self ht)
  have hf' : 0.09 < f t := by
    by_contra! hn
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc ht.2.le hf.continuousOn
      (show 0.09 ∈ Icc (f t) (f u) from ⟨hn, hf₁.le⟩)
    exact ht.1.not_ge (hz.1.trans (hlast ⟨⟨hx.1.trans (ht.1.le.trans hz.1), hz.2⟩, hz'⟩))
  have hn := side_large j i
  refine ⟨t, ⟨hx.1.trans_lt ht.1, ht.2⟩, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := side_even j i
    have hm' : side j i = 2 * (m - 1 + 1) := by omega
    exact hf'.trans_le (add_le_add (su2_swapDefect4D_le_torus ht0.le hm') le_rfl)
  · intro hc
    have hs := joint_slope (by omega) (side_even j i) ht0
      (ht.2.le.trans h.strip.right) (by norm_num) hc
    have hh : (1000 : ℝ) ≤ side j i := by exact_mod_cast (show 1000 ≤ side j i by omega)
    have herr : 60 / (side j i : ℝ) ^ 3 ≤ 0.000001 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hh 3]
    rw [heq] at hs
    have hv : (A (side j i) u - A (side j i) x) / (u - x) ≤ 0.350001 := by
      linarith only [hs, herr, min_le_right (t / 2) (7 / 12)]
    rw [div_le_iff₀ (sub_pos.mpr hxu)] at hv
    unfold f at hx' hf₁
    linarith only [hv, hx', hf₁]

/-- Spend the signed contact estimate only where the twisted-torus upper
bound leaves insufficient room through the end of this step. -/
theorem exchange_of_twist_or_contact (hc : ∀ i t, t ∈ Icc (start i) (target i) →
    A (side j i) t ∈ Icc (0.035 : ℝ) 0.10 →
    0.09 < twistCap (side j i) t + 0.350001 * (target i - t) → Joint (side j i) t 0.01875) :
    Exchange j := by
  intro i l u h
  obtain ⟨t, ht, hcap, hbad⟩ := simultaneous_failure h
  exact (hbad (hc i t ⟨h.fromStart.trans ht.1.le, ht.2.le.trans h.toTarget⟩
    (h.strip.band t (Ioo_subset_Icc_self ht)) hcap)).elim

end

end Aperanton.SignedWilsonSchedule4D
