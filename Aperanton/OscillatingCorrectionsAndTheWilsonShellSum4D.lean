/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonShellEnergyFromOneSeparatedPair4D
import Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

/-!
# Oscillation of the coupling correction in the relative shell increments

Compare two sequences at even fine indices where they give exactly
the same Wilson integral. The product of the two growth bounds must
pay a diverging factor if one physical pair survives. Thus a bound
for all corrections tending to zero would conflict with the two-point
matching law even for a single schedule.

In the forward two-loop problem the correction has further structure.
Bound the entire change of the relative increments on replacing the
running coupling by the index plus one. This leaves the measure, the
restriction and all conditional projections unchanged.
-/

namespace Aperanton.OscillatingCorrectionsAndTheWilsonShellSum4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
open Aperanton.WilsonShellEnergyFromOneSeparatedPair4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

variable {M : ℕ} [NeZero M] {β r a ℓ : ℝ} {j n : ℕ}

/-! ## Two additive corrections agreeing on every even index -/

def level (i : ℕ) := 1 + Real.log ((i : ℝ) + 1)

theorem level_pos (i : ℕ) : 0 < level i :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by simp))

theorem level_mono : Monotone level := fun i j h ↦
  add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))

theorem level_top : Tendsto level atTop atTop := by
  have h : Tendsto (fun i : ℕ ↦ (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp h)

theorem level_step (i : ℕ) : level (i + 1) - level i ≤ 1 / ((i : ℝ) + 1) := by
  unfold level
  rw [add_sub_add_left_eq_sub, ← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

def scale (i : ℕ) := level ((i + 1) / 2) / level (i / 2)

theorem scale_ge (i : ℕ) : 1 ≤ scale i :=
  (one_le_div (level_pos _)).mpr (level_mono (by omega))

theorem scale_even (h : j % 2 = 0) : scale j = 1 := by
  rw [scale, show (j + 1) / 2 = j / 2 by omega, div_self (level_pos _).ne']

def lifted (b : ℕ → ℝ) (j : ℕ) := b j * scale j

theorem lifted_even (b : ℕ → ℝ) (hj : j % 2 = 0) : lifted b j = b j := by
  rw [lifted,scale_even hj,mul_one]

theorem lift_nonneg {b : ℕ → ℝ} (hp : ∀ i, 0 < b i) (j : ℕ) : 0 ≤ lifted b j - b j :=
  sub_nonneg.mpr (le_mul_of_one_le_right (hp j).le (scale_ge j))

theorem lift_bound {b : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) (i : ℕ) :
    lifted b i - b i ≤ 2 * A / level (i / 2) := by
  have h := level_pos (i / 2)
  have h₁ : level ((i + 1) / 2) - level (i / 2) ≤ 1 / (↑(i / 2) + 1 : ℝ) :=
    (sub_le_sub (level_mono (show (i + 1) / 2 ≤ i / 2 + 1 by omega)) le_rfl).trans
      (level_step _)
  have h₂ := mul_le_mul (hu i) h₁
    (sub_nonneg.mpr (level_mono (by omega))) (by positivity)
  have h₃ : (i : ℝ) + 1 ≤ 2 * (↑(i / 2) + 1 : ℝ) := by
    exact_mod_cast (show i + 1 ≤ 2 * (i / 2 + 1) by omega)
  have he : A * (i + 1 : ℝ) * (1 / (↑(i / 2) + 1 : ℝ)) ≤ 2 * A := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₃ ha.le]
  unfold lifted scale
  rw [← mul_div_assoc, div_sub' h.ne', div_le_div_iff_of_pos_right h]
  linarith only [h₂.trans he]

theorem lift_vanishes {b : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hp : ∀ i, 0 < b i) (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    Tendsto (fun i ↦ lifted b i - b i) atTop (𝓝 0) := by
  have hh : Tendsto (fun i : ℕ ↦ i / 2) atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [eventually_ge_atTop (2 * j)] with i hi
    omega
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (level_top.comp hh)) (lift_nonneg hp) (lift_bound ha hu)

def adjust (δ b : ℕ → ℝ) (j : ℕ) := δ j + (lifted b j - b j)

theorem adjust_spec {b₀ : ℝ} {δ : ℕ → ℝ} :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    faithfulTwoLoopBetaSchedule F₂ b₀ (adjust δ b) = lifted b := by
  intro b
  funext j
  unfold adjust lifted b faithfulTwoLoopBetaSchedule
  ring

/-! ## Both sums on the very same Wilson measure -/

theorem scale_row (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ)
    (hj : j % 2 = 0) (R k : ℕ) :
    row M ε (lifted b) j R k = scale (j - k) ^ 2 * row M ε b j R k := by
  unfold row running
  rw [lifted_even b hj,lifted,mul_pow]
  ring

theorem one_step (M : ℕ) [NeZero M] (ε : ℝ) {b : ℕ → ℝ} (hp : ∀ i, 0 < b i)
    (j R k : ℕ) :
    let u := row M ε b j R
    0 ≤ u k ∧ u (k + 1) ≤ (1 + loss u k) * u k := by
  intro u
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hS := (target_open M ε j R).measurableSet
  have hn : ∀ i, 0 ≤ u i := running_nonneg hs b j hS _
  have hz : ∀ i, u i = 0 → u (i + 1) = 0 := running_zero hs hp j hS
    (cube_continuous M j).measurable (cube_bounded M j)
  exact ⟨hn k, ((least_loss hn hz k (loss u k)).mp le_rfl).2⟩

def combined (u v : ℕ → ℝ) (k : ℕ) := loss u k + loss v k

theorem combined_pos (u v : ℕ → ℝ) (k : ℕ) : 0 ≤ combined u v k :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem weighted_step (M : ℕ) [NeZero M] (ε : ℝ) {b : ℕ → ℝ}
    (hp : ∀ i, 0 < b i) (hj : j % 2 = 0) (R : ℕ) {k : ℕ} (hk : k < j) :
    let u := row M ε b j R
    let v := row M ε (lifted b) j R
    u (k + 1) * level ((j - k) / 2) ^ 2 ≤
      ((1 + combined u v k) * u k) * level ((j - (k + 1)) / 2) ^ 2 := by
  intro u v
  obtain ⟨hn,hu⟩ := one_step M ε hp j R k
  have hm : ∀ i, 0 < lifted b i := fun i ↦ mul_pos (hp i)
    (zero_lt_one.trans_le (scale_ge i))
  have hv : v (k + 1) ≤ (1 + loss v k) * v k := (one_step M ε hm j R k).2
  have h₁ (i : ℕ) : v i = scale (j - i) ^ 2 * u i := scale_row M ε b hj R i
  by_cases h : (j - k) % 2 = 0
  · have hv' : v k = u k := by rw [h₁ k,scale_even h,one_pow,one_mul]
    have hq : u (k + 1) * level ((j - k) / 2) ^ 2 =
        v (k + 1) * level ((j - (k + 1)) / 2) ^ 2 := by
      rw [h₁ (k + 1),scale,show j - (k + 1) + 1 = j - k by omega,div_pow]
      have he := (level_pos ((j - (k + 1)) / 2)).ne'
      field_simp
    rw [hq]
    rw [hv'] at hv
    exact mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le_add_of_nonneg_left (le_max_left _ _))) hn)) (sq_nonneg _)
  · rw [show (j - k) / 2 = (j - (k + 1)) / 2 by omega]
    exact mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le_add_of_nonneg_right (le_max_left _ _))) hn)) (sq_nonneg _)

theorem telescoping {u w c : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 ≤ c i)
    (hh : ∀ i < n, u (i + 1) * w i ≤ ((1 + c i) * u i) * w (i + 1)) :
    u n * w 0 ≤ u 0 * Real.exp (∑ i ∈ Finset.range n, c i) * w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := ih (fun i hi ↦ hh i (by omega))
    have hn := mul_le_mul hs
      (show 1 + c n ≤ Real.exp (c n) from by rw [add_comm]; exact Real.add_one_le_exp _)
      (add_nonneg zero_le_one (hc n))
      (mul_nonneg (mul_nonneg (hu _) (Real.exp_pos _).le) (hw _).le)
    refine le_of_mul_le_mul_left ?_ (hw n)
    rw [Finset.sum_range_succ, Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right (hh n (Nat.lt_succ_self n)) (hw 0).le,
      mul_le_mul_of_nonneg_right hn (hw (n + 1)).le]

def total (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R n : ℕ) :=
  ∑ k ∈ Finset.range n, loss (row M ε b j R) k

/-- At an even index the two measures, sparse events and unnormalized
energies are identical. Only the running multipliers differ. -/
theorem joint_estimate (M : ℕ) [NeZero M] (ε : ℝ) {b : ℕ → ℝ} (hp : ∀ i, 0 < b i)
    (hj : j % 2 = 0) (R : ℕ) (hn : n ≤ j) :
    row M ε b j R n * level (j / 2) ^ 2 ≤
      row M ε b j R 0 * Real.exp (total M ε b j R n + total M ε (lifted b) j R n) *
        level ((j - n) / 2) ^ 2 := by
  let u := row M ε b j R
  let v := row M ε (lifted b) j R
  let w (k : ℕ) := level ((j - k) / 2) ^ 2
  have hh := telescoping (u := u) (w := w) (n := n)
    (fun i ↦ (one_step M ε hp j R i).1) (fun i ↦ sq_pos_of_pos (level_pos _))
    (combined_pos u v) (fun i hi ↦ weighted_step M ε hp hj R (hi.trans_le hn))
  unfold combined at hh
  rw [Finset.sum_add_distrib] at hh
  exact hh

/-! ## A curve tested on the even physical lattices -/

/-- A positive window and a uniform budget for the actual sum of
positive relative increments. -/
def BoundedSum (M : ℕ) [NeZero M] (ℓ ε : ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ D C : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
    2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 → (R : ℝ) * twoLoopSpacing ℓ M j ≤ D / 16 →
    ∀ n : ℕ, 2 ^ n ≤ R → total M ε b j R n ≤ C

theorem twice_top : Tendsto (fun i : ℕ ↦ 2 * i) atTop atTop :=
  tendsto_atTop_mono (fun i ↦ by change i ≤ _; omega) tendsto_id

theorem offset_top (p : ℕ) : Tendsto (fun i : ℕ ↦ 2 * p + 2 * i) atTop atTop :=
  tendsto_atTop_mono (fun i ↦ by change i ≤ _; omega) tendsto_id

theorem seed (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    {b : ℕ → ℝ} (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i) :
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      row M ε b j R 0 ≤ 32 / Real.exp 1 ^ 2 := by
  filter_upwards [uniform_start M he] with j hj
  intro R hR
  have h := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (slope_pos F₂).le).trans (hl j)
  simpa only [row,running,Nat.sub_zero,pow_zero] using hj _ h R hR

theorem divergence (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε) (hℓ : 0 < ℓ)
    {b : ℕ → ℝ} (hp : PairFloor M ℓ b) {A : ℝ} (hA : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ∀ᶠ p : ℕ in atTop, ∀ B : ℝ, ∀ᶠ i : ℕ in atTop,
      let j := 2 * p + 2 * i
      let n := 2 * i
      B < total M ε b j (2 ^ n) n + total M ε (lifted b) j (2 ^ n) n := by
  have hb (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  filter_upwards [twice_top.eventually (physical_floor M hℓ he hA hl hu hp)] with p hf
  intro B
  obtain ⟨c,hc,h⟩ := hf
  let K := (32 / Real.exp 1 ^ 2) * Real.exp B * level p ^ 2
  filter_upwards [twice_top.eventually h, (offset_top p).eventually (seed M he hl),
    twice_top.eventually (shifted_large (2 * p) hA hu),
    level_top.eventually_gt_atTop (K / c), level_top.eventually (eventually_ge_atTop 1)]
    with i h₁ h₂ h₃ he' hi
  intro j n
  have hn : n ≤ j := by unfold n j; omega
  have hj : j % 2 = 0 := by unfold j; omega
  have h₄ : c ≤ row M ε b j (2 ^ n) n := h₁
  have h₅ : row M ε b j (2 ^ n) 0 ≤ 32 / Real.exp 1 ^ 2 := h₂ _ h₃
  have h₆ := joint_estimate M ε hb hj (2 ^ n) hn
  rw [show (j - n) / 2 = p by unfold j n; omega] at h₆
  have hw : level i ≤ level (j / 2) := level_mono (by unfold j; omega)
  have hx := (div_lt_iff₀ hc).mp he'
  have hz : K < row M ε b j (2 ^ n) n * level (j / 2) ^ 2 := by
    refine hx.trans_le ?_
    rw [mul_comm]
    refine mul_le_mul h₄ ?_ (level_pos _).le (hc.le.trans h₄)
    rw [sq]
    exact hw.trans (le_mul_of_one_le_right (level_pos _).le (hi.trans hw))
  by_contra! hB
  exact (hz.trans_le (h₆.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₅ (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le (by positivity))
      (sq_nonneg _)))).false

/-- No finite budget can work for both corrections, even allowing
different positive windows and unrelated constants. -/
theorem incompatible (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε) (hℓ : 0 < ℓ)
    {b : ℕ → ℝ} (hp : PairFloor M ℓ b) {A : ℝ} (hA : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ¬(BoundedSum M ℓ ε b ∧ BoundedSum M ℓ ε (lifted b)) := by
  rintro ⟨⟨D,C,hD,H⟩,⟨D',C',hD',H'⟩⟩
  have ha := ((twoLoopSpacing_properties hℓ (NeZero.pos M)).2.2.2).comp twice_top
  obtain ⟨p,hp',h₁,h₂⟩ := ((divergence M he hℓ hp hA hl hu).and
    ((ha.eventually (Iic_mem_nhds (show 0 < D / 16 by positivity))).and
      (ha.eventually (Iic_mem_nhds (show 0 < D' / 16 by positivity))))).exists
  obtain ⟨i,hi,h₃,h₄,h₅⟩ := ((hp' (C + C')).and
    (((offset_top p).eventually H).and (((offset_top p).eventually H').and
      (twice_top.eventually (shifted_large (2 * p) hA hu))))).exists
  let j := 2 * p + 2 * i
  let R : ℕ := 2 ^ (2 * i)
  have heq : (R : ℝ) * twoLoopSpacing ℓ M j = twoLoopSpacing ℓ M (2 * p) := by
    unfold R j
    push_cast
    exact unit_shift M ℓ _ _
  have hR : 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 := h₅
  have hR' : 2 * lifted b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 := by
    rw [lifted_even b (show j % 2 = 0 by unfold j; omega)]
    exact hR
  exact (not_le.mpr hi) (add_le_add (h₃ R hR (heq.le.trans h₁) (2 * i) le_rfl)
    (h₄ R hR' (heq.le.trans h₂) (2 * i) le_rfl))

/-- An admissible additive correction with the same even couplings
can obstruct the uniform sum. The two-point match is required only
for the original schedule. No coldness assertion is made for the
perturbed odd couplings. -/
theorem no_unrestricted_corrections (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    (hℓ : 0 < ℓ) {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i) (ht : Tendsto δ atTop (𝓝 0))
    (hp : WilsonTwoLoopTwoPointMatch su2IsCompactConnectedSimpleLieGroup ℓ M (fun j ↦ j)
      (faithfulTwoLoopBetaSchedule F₂ b₀ δ)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∃ δ' : ℕ → ℝ, (∀ i, δ i ≤ δ' i) ∧ Tendsto δ' atTop (𝓝 0) ∧
      let b' := faithfulTwoLoopBetaSchedule F₂ b₀ δ'
      (∀ i : ℕ, b' (2 * i) = b (2 * i)) ∧
      ¬(BoundedSum M ℓ ε b ∧ BoundedSum M ℓ ε b') := by
  intro b
  obtain ⟨A,hA,hu⟩ := linear_cap hb hδ ht
  have hl := schedule_lower hb hδ
  have h (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  refine ⟨adjust δ b,fun i ↦ le_add_of_nonneg_right (lift_nonneg h i),?_,?_⟩
  · unfold adjust
    simpa only [add_zero] using ht.add (lift_vanishes (zero_lt_one.trans_le hA) h hu)
  · have hh : faithfulTwoLoopBetaSchedule F₂ b₀ (adjust δ b) = lifted b := adjust_spec
    rw [hh]
    exact ⟨fun i ↦ lifted_even b (by omega),incompatible M he hℓ (match_pair hp) hA hl hu⟩

/-! ## Forward two-loop control

The comparison above concerns arbitrary corrections tending to zero.
For a forward two-loop estimate the variation produced by the running
multipliers has a uniform budget. The measure always stays at b j.
-/

def rate (b : ℕ → ℝ) (i : ℕ) := b i / (i + 1 : ℝ)

def variation (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, |f (i + 1) - f i|

theorem rate_lower {b : ℕ → ℝ} {s : ℝ}
    (hl : ∀ i : ℕ, s * (i + 1 : ℝ) ≤ b i) (i : ℕ) : s ≤ rate b i :=
  (le_div_iff₀ (by positivity)).mpr (hl i)

theorem rate_step {b : ℕ → ℝ} {s D e : ℝ} (he : 0 ≤ e)
    (hl : s * (n + 1 : ℝ) ≤ b n)
    (hu : b (n + 1) - b n ≤ s + D / (n + 1 : ℝ) + e) :
    rate b (n + 1) - rate b n ≤
      D / (n + 1 : ℝ) - D / (↑(n + 1) + 1 : ℝ) + e := by
  let t := (n : ℝ) + 1
  have ht : 1 ≤ t := by unfold t; simp
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hh : rate b (n + 1) - rate b n ≤
      (s + D / t + e - rate b n) / (t + 1) := by
    have heq : rate b (n + 1) - rate b n =
        (b (n + 1) - b n - rate b n) / (t + 1) := by
      unfold rate
      rw [Nat.cast_add, Nat.cast_one]
      change b (n + 1) / (t + 1) - b n / t = (b (n + 1) - b n - b n / t) / (t + 1)
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (sub_le_sub hu le_rfl) (by positivity)
  have h : s ≤ rate b n := (le_div_iff₀ hp).mpr hl
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ D / t - D / (t + 1) + e
  refine hh.trans ((div_le_div_of_nonneg_right
    (show s + D / t + e - rate b n ≤ D / t + e by linarith only [h])
    (by positivity : 0 ≤ t + 1)).trans ?_)
  rw [add_div,show D / t / (t + 1) = D / t - D / (t + 1) by
    field_simp
    ring]
  exact add_le_add le_rfl (div_le_self he (by linarith))

theorem rate_budget {b err : ℕ → ℝ} {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (he : Summable err) (he' : ∀ i, 0 ≤ err i)
    (hl : ∀ i : ℕ, s * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b (i + 1) - b i ≤ s + D / (i + 1 : ℝ) + err i) (n : ℕ) :
    variation (rate b) n ≤ b 0 + 2 * (D + ∑' i, err i) := by
  have h : variation (rate b) n + rate b n + 2 * (D / (n + 1 : ℝ)) ≤
      b 0 + 2 * (D + ∑ i ∈ Finset.range n, err i) := by
    induction n with
    | zero => simp [variation,rate]
    | succ n ih =>
      have ht := rate_step (he' n) (hl n) (hu n)
      have he₀ := he' n
      have hv : D / (↑(n + 1) + 1 : ℝ) ≤ D / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_left hD (by positivity) (by push_cast; linarith)
      rw [variation, Finset.sum_range_succ, Finset.sum_range_succ]
      unfold variation at ih
      rcases le_total (rate b n) (rate b (n + 1)) with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [ht,ih]
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [he₀,hv,ih]
  have hn := hs.trans_le (rate_lower hl n)
  have hi := he.sum_le_tsum (Finset.range n) (fun i _ ↦ he' i)
  linarith only [h,hn,hi,div_nonneg hD (by positivity : (0 : ℝ) ≤ n + 1)]

theorem reverse_variation (f : ℕ → ℝ) (j n : ℕ) :
    ∑ k ∈ Finset.range n, |f (j - (k + 1)) - f (j - k)| ≤ variation f j := by
  have h : ∑ k ∈ Finset.range n, |f (j - (k + 1)) - f (j - k)| +
      variation f (j - n) = variation f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc]
      refine Eq.trans (congrArg (_ + ·) ?_) ih
      by_cases hn : n < j
      · rw [abs_sub_comm,show j - n = j - (n + 1) + 1 by omega]
        unfold variation
        rw [Finset.sum_range_succ,add_comm]
      · simp [Nat.sub_eq_zero_of_le (not_lt.mp hn),
          Nat.sub_eq_zero_of_le (show j ≤ n + 1 by omega)]
  exact le_of_le_of_eq (le_add_of_nonneg_right (show 0 ≤ variation f (j - n) from
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) h

/-- Keep the same coupling in both the integral and the conditional
means. The exterior multiplier alone is changed to the index plus one. -/
def linearRow (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R k : ℕ) :=
  ((↑(j - k) : ℝ) + 1) ^ 2 *
    signalEnergy F₂.wilsonPlaq (b j) (targetSet M ε j R) (cubeSource M j) (2 ^ k)

theorem row_eq (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R k : ℕ) :
    row M ε b j R k = rate b (j - k) ^ 2 * linearRow M ε b j R k := by
  unfold row running rate linearRow
  field_simp

theorem linear_growth (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R k : ℕ) :
    let v := linearRow M ε b j R
    0 ≤ v k ∧ v (k + 1) ≤ 256 * v k := by
  intro v
  let S := targetSet M ε j R
  have hs := (target_open M ε j R).measurableSet
  have hh (n : ℕ) : v n = ((↑(j - n) : ℝ) + 1) ^ 2 *
      (((2 : ℝ) ^ n) ^ 8 * raw (b j) S (2 ^ n)) := by
    have h := signal_factor cont (b j) (2 ^ n) S (cubeSource M j)
    push_cast at h
    exact congrArg (((↑(j - n) : ℝ) + 1) ^ 2 * ·) h
  rw [hh,hh,pow_succ' (2 : ℝ),mul_pow]
  have h₀ := raw_nonneg (b j) hs (2 ^ k)
  have h₁ := raw_nonneg (b j) hs (2 ^ (k + 1))
  have ht := raw_anti (b j) hs (Nat.pow_le_pow_right
    (show (0 : ℕ) < 2 by decide) (Nat.le_succ k))
  have hv : (↑(j - (k + 1)) : ℝ) + 1 ≤ (↑(j - k) : ℝ) + 1 :=
    add_le_add (Nat.cast_le.mpr (by omega)) le_rfl
  refine ⟨by positivity, ?_⟩
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hv 2)
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem positive_part (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  have h := abs_le.mp (le_refl |x - y|)
  have hp := abs_nonneg (x - y)
  rw [abs_le,max_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem scalar_change {u v : ℕ → ℝ} {k : ℕ} {s A p q : ℝ}
    (hs : 0 < s) (hp : s ≤ p) (hq : s ≤ q) (hp' : p ≤ A) (hq' : q ≤ A)
    (hv : 0 ≤ v k) (hv' : 0 ≤ v (k + 1)) (hg : v (k + 1) ≤ 256 * v k)
    (hu : u k = p ^ 2 * v k) (hu' : u (k + 1) = q ^ 2 * v (k + 1)) :
    |loss u k - loss v k| ≤ (512 * A / s ^ 2) * |q - p| := by
  have hp₀ := hs.trans_le hp
  have hq₀ := hs.trans_le hq
  have ha := hp₀.trans_le hp'
  unfold loss
  rw [hu,hu']
  refine (positive_part _ _).trans ?_
  by_cases hx : v k = 0
  · simp only [hx,mul_zero,div_zero,sub_self,abs_zero]
    positivity
  have hv₀ := lt_of_le_of_ne hv (Ne.symm hx)
  have he : (q ^ 2 * v (k + 1) - p ^ 2 * v k) / (p ^ 2 * v k) -
      (v (k + 1) - v k) / v k =
      ((q + p) / p ^ 2) * (v (k + 1) / v k) * (q - p) := by
    field_simp
    ring
  have hr : (q + p) / p ^ 2 ≤ (2 * A) / s ^ 2 :=
    div_le_div₀ (by positivity) (by linarith only [hp',hq']) (by positivity)
      (pow_le_pow_left₀ hs.le hp 2)
  have ht : v (k + 1) / v k ≤ 256 := (div_le_iff₀ hv₀).mpr hg
  rw [he, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (q + p) / p ^ 2 * (v (k + 1) / v k))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (mul_le_mul hr ht (by positivity) (by positivity)).trans_eq (by ring)

/-- Uniform over all radii, all sparse restrictions in the test, and
all lengths, including lengths past the base index. -/
theorem uniform_rate_change (M : ℕ) [NeZero M] (ε : ℝ)
    {b err : ℕ → ℝ} {s A D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (he : Summable err) (he' : ∀ i, 0 ≤ err i)
    (hl : ∀ i : ℕ, s * (i + 1 : ℝ) ≤ b i)
    (ha : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ))
    (hu : ∀ i : ℕ, b (i + 1) - b i ≤ s + D / (i + 1 : ℝ) + err i)
    (j R n : ℕ) :
    ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - loss (linearRow M ε b j R) k| ≤
      (512 * A / s ^ 2) * (b 0 + 2 * (D + ∑' i, err i)) := by
  have hA (i) : rate b i ≤ A := (div_le_iff₀ (by positivity)).mpr (ha i)
  have hA₀ := (hs.trans_le (rate_lower hl 0)).trans_le (hA 0)
  refine le_trans (b := ∑ k ∈ Finset.range n,
    512 * A / s ^ 2 * |rate b (j - (k + 1)) - rate b (j - k)|) ?_ ?_
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨hv,hg⟩ := linear_growth M ε b j R k
    exact scalar_change hs (rate_lower hl _) (rate_lower hl _) (hA _) (hA _)
      hv (linear_growth M ε b j R (k + 1)).1 hg
        (row_eq M ε b j R k) (row_eq M ε b j R (k + 1))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((reverse_variation _ _ _).trans
    (rate_budget hs hD he he' hl hu j)) (by positivity)

/-- A budget measured on the true fine law, simultaneously for all
base sides, restrictions and chain lengths. -/
def RateBudget (b : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (ε : ℝ) (j R n : ℕ),
    ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - loss (linearRow M ε b j R) k| ≤ C

theorem canonical_budget {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀) :
    RateBudget (faithfulTwoLoopBetaSchedule F₂ b₀ (fun _ ↦ 0)) := by
  let c := faithfulOneLoopSlope F₂
  let d := c * (51 / 121 : ℝ)
  have hc : 0 < c := by
    have := F₂.hc_R_pos
    unfold c faithfulOneLoopSlope
    positivity
  have hd : 0 < d := by unfold d; positivity
  have hδ : ∀ _ : ℕ, -faithfulOneLoopSlope F₂ ≤ (0 : ℝ) :=
    fun _ ↦ neg_nonpos.mpr hc.le
  let b := faithfulTwoLoopBetaSchedule F₂ b₀ (fun _ ↦ 0)
  obtain ⟨A,_,ha⟩ := linear_cap hb hδ tendsto_const_nhds
  have hu (i : ℕ) : b (i + 1) - b i ≤ slope F₂ + d / (i + 1 : ℝ) + 0 := by
    let t := b₀ / c + i * Real.log 2
    have h₀ : 2 ≤ b₀ / c := (le_div_iff₀ hc).mpr hb
    have hlog : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have ht : 0 < t := add_pos_of_pos_of_nonneg (by linarith only [h₀]) (by positivity)
    have hz : Real.log 2 * (i + 1 : ℝ) ≤ t := by
      unfold t
      linarith only [Real.log_two_lt_d9,h₀]
    have hx : Real.log (t + Real.log 2) - Real.log t ≤ 1 / (i + 1 : ℝ) := by
      rw [← Real.log_div (by positivity) ht.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ ht,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
      rw [add_comm t]
      exact add_le_add ((le_div_iff₀ (by positivity)).mpr hz) le_rfl
    change b₀ + (↑(i + 1) : ℝ) * (c * Real.log 2) + d *
      Real.log (b₀ / c + (↑(i + 1) : ℝ) * Real.log 2) + 0 -
      (b₀ + i * (c * Real.log 2) + d * Real.log t + 0) ≤
        c * Real.log 2 + d / (i + 1 : ℝ) + 0
    push_cast
    rw [show b₀ / c + (i + 1 : ℝ) * Real.log 2 = t + Real.log 2 by unfold t; ring]
    have hy := mul_le_mul_of_nonneg_left hx hd.le
    rw [← mul_div_assoc,mul_one] at hy
    linarith only [hy]
  refine ⟨_, fun M _ ε j R n ↦ uniform_rate_change M ε (slope_pos F₂) hd.le
    (show Summable (fun _ : ℕ ↦ (0 : ℝ)) from summable_zero) (fun _ ↦ le_rfl)
       (schedule_lower hb hδ) ha hu j R n⟩

open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

theorem budget_of_forward {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i)
    (ht : Tendsto δ atTop (𝓝 0)) {err : ℕ → ℝ} (he : Summable err) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    (∀ᶠ m : ℕ in atTop,
      |b (m + 1) - b m - faithfulOneLoopSlope F₂ * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F₂) ^ 2 * Real.log 2) / b m| ≤ err m) →
    RateBudget b := by
  intro b hstep
  obtain ⟨A,_,ha⟩ := linear_cap hb hδ ht
  have hs := slope_pos F₂
  let q := (51 / 121 : ℝ) * (faithfulOneLoopSlope F₂) ^ 2 * Real.log 2
  have hq : 0 ≤ q := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold q
    positivity
  let e (i : ℕ) := |b (i + 1) - b i - slope F₂ - q / b i|
  have he' : Summable e := by
    refine Summable.of_norm_bounded_eventually_nat he ?_
    filter_upwards [hstep] with i hi
    rw [Real.norm_of_nonneg (show 0 ≤ e i from abs_nonneg _)]
    exact hi
  have hl := schedule_lower hb hδ
  have hu (i : ℕ) : b (i + 1) - b i ≤ slope F₂ + (q / slope F₂) / (i + 1 : ℝ) + e i := by
    have hh : q / b i ≤ (q / slope F₂) / (i + 1 : ℝ) := by
      rw [← div_mul_eq_div_div]
      exact div_le_div_of_nonneg_left hq (by positivity) (hl i)
    unfold e
    linarith only [hh,le_abs_self (b (i + 1) - b i - slope F₂ - q / b i)]
  exact ⟨_, fun M _ ε j R n ↦ uniform_rate_change M ε hs (div_nonneg hq hs.le) he'
    (fun _ ↦ abs_nonneg _) hl ha hu j R n⟩

/-- Preserve forward control when passing to the shifted cold schedule
in the library's two-loop sequence theorem. -/
theorem cold_with_budget {M : ℕ} (h : ColdSequenceWithSummableTwoLoopSteps F₂ M) :
    ∃ (m₀ : ℕ) (b₀ : ℝ) (δ : ℕ → ℝ),
      2 * faithfulOneLoopSlope F₂ ≤ b₀ ∧
      (∀ i, -faithfulOneLoopSlope F₂ ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
      RateBudget b ∧ ∀ i, swapDefect4D SU2Group F₂.wilsonPlaq (b i)
        (dyadicConfBase (dyadicConfBase M m₀) i) ≤ 1 / 80 := by
  obtain ⟨hM,y,err,hsum,hfloor,hstep,hcold⟩ := h
  obtain ⟨Λ, ⟨hΛ,hasymp⟩, -⟩ :=
    (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps F₂ (ℓ_conf := 1) one_pos hM y err
      hfloor hstep hsum).2.2
  obtain ⟨m₀,b₀,δ,hb,hδ,ht,_,heq,hc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F₂ (ℓ_conf := 1) one_pos hM hΛ y hasymp
      hcold
  refine ⟨m₀,b₀,δ,hb,hδ,ht,?_⟩
  intro b
  have he : Summable (fun k ↦ err (k + m₀)) := (summable_nat_add_iff m₀).mpr hsum
  refine ⟨budget_of_forward hb hδ ht he ?_,hc⟩
  filter_upwards [(tendsto_add_atTop_nat m₀).eventually hstep] with k hk
  rw [heq,heq,show k + 1 + m₀ = k + m₀ + 1 by omega]
  exact hk

/-- With a rate budget the uniform bound is equivalent to its version
with multiplier (j-k+1)² on exactly the same group integrals. -/
theorem linear_iff (M : ℕ) [NeZero M] (ℓ ε : ℝ) {b : ℕ → ℝ} (h : RateBudget b) :
    BoundedSum M ℓ ε b ↔
      ∃ D C : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
        2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 → (R : ℝ) * twoLoopSpacing ℓ M j ≤ D / 16 →
        ∀ n : ℕ, 2 ^ n ≤ R → ∑ k ∈ Finset.range n, loss (linearRow M ε b j R) k ≤ C := by
  obtain ⟨K,hK⟩ := h
  have ht (j R n : ℕ) : |total M ε b j R n -
      ∑ k ∈ Finset.range n, loss (linearRow M ε b j R) k| ≤ K := by
    rw [total,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hK M ε j R n)
  constructor
  · rintro ⟨D,C,hD,H⟩
    refine ⟨D,C + K,hD,?_⟩
    filter_upwards [H] with j hj
    intro R hR hd n hn
    linarith only [hj R hR hd n hn,(abs_le.mp (ht j R n)).1]
  · rintro ⟨D,C,hD,H⟩
    refine ⟨D,C + K,hD,?_⟩
    filter_upwards [H] with j hj
    intro R hR hd n hn
    linarith only [hj R hR hd n hn,(abs_le.mp (ht j R n)).2]

end
end Aperanton.OscillatingCorrectionsAndTheWilsonShellSum4D
