/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheUniformSumAlongTheSparseTwoLoopWilsonSchedule4D
import Aperanton.OscillatingCorrectionsAndTheWilsonShellSum4D

/-!
# A limiting series for the increments of the conditional Wilson energy

The positive increments of the scaled harmonic kernel are summable.
In particular its values converge to a strictly positive limit and
the series of its positive relative increments converges.

In a finite Wilson box compare an entire vector of observed losses
with the corresponding initial segment of this fixed series. The
error counts the variation of the running multipliers separately.
On every faithful two-loop schedule the sum differs from the initial
segment by at most a constant divided by the largest comparison
radius. In particular the partial sums at any diverging cutoff in
this range converge to the same number, uniformly over sparse radii.
-/

namespace Aperanton.TheLimitingHarmonicSeriesOfWilsonShellLosses4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (charge amount amount_anti prob_nn raw_nonneg)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D (loss prob)
open Aperanton.OscillatingCorrectionsAndTheWilsonShellSum4D (positive_part)
open Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D (base)
open Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D
open Aperanton.UniformBoundForTheSumOfWilsonShellLossesOnAPowerWindow4D
open Aperanton.SU2StapledNormalizer4D (chi)

open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
  (eventually_faithfulTwoLoopStep_pos tendsto_faithfulTwoLoopStep)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (factor factor_nonneg loss_eq halfSide half_side linear_cap cont)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (row target_open targetSet schedule_lower)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)
open Aperanton.TheUniformSumAlongTheSparseTwoLoopWilsonSchedule4D (room torus_room little_factor)

set_option autoImplicit false
noncomputable section

def profile (k : ℕ) := scaled (2 ^ k)
def rise (k : ℕ) := max 0 (profile (k + 1) - profile k)
def series := loss profile
def value := ∑' k : ℕ, series k

theorem profile_floor (k : ℕ) : floorValue ≤ profile k :=
  scaled_floor (Nat.one_le_pow k 2 (by decide))

theorem profile_pos (k : ℕ) : 0 < profile k := floorValue_pos.trans_le (profile_floor k)

theorem rise_nonneg (k : ℕ) : 0 ≤ rise k := le_max_left _ _

theorem rise_summable : Summable rise := by
  have hb : Summable (fun k : ℕ ↦ 1 / (base k : ℝ)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) sum_weights
  refine Summable.of_nonneg_of_le (rise_nonneg) ?_
    (((hb.mul_left growth).add (summable_of_ne_finset_zero
      (s := Finset.range 5) (f := fun k ↦ if k < 5 then rise k else 0)
      (fun k hk ↦ ite_eq_right (fun h ↦ hk (Finset.mem_range.mpr h))))))
  intro k
  change rise k ≤ growth * (1 / (base k : ℝ)) + if k < 5 then rise k else 0
  by_cases hk : k < 5
  · rw [ite_eq_left hk]
    exact le_add_of_nonneg_left (mul_nonneg growth_nonneg (by positivity))
  rw [ite_eq_right hk,add_zero,← mul_div_assoc,mul_one]
  exact max_le (div_nonneg growth_nonneg (Nat.cast_nonneg _))
    (dyadic_increment k (le_of_not_gt hk))

theorem series_nn (k : ℕ) : 0 ≤ series k := le_max_left _ _

theorem series_eq (k : ℕ) : profile k * series k = rise k := by
  rw [series,loss,mul_max_of_nonneg _ _ (profile_pos k).le,mul_zero,
    mul_div_cancel₀ _ (profile_pos k).ne']
  rfl

theorem series_summable : Summable series := by
  refine Summable.of_nonneg_of_le series_nn (fun k ↦ ?_) (rise_summable.div_const floorValue)
  rw [le_div_iff₀ floorValue_pos,← series_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (profile_floor k) (series_nn k)

theorem value_limit :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, series k) atTop (𝓝 value) :=
  series_summable.hasSum.tendsto_sum_nat

theorem profile_limit : ∃ a : ℝ, floorValue ≤ a ∧ Tendsto profile atTop (𝓝 a) := by
  let w (n : ℕ) := profile n - ∑ k ∈ Finset.range n, rise k
  have hm : Antitone w := antitone_nat_of_succ_le fun n ↦ by
    unfold w
    rw [Finset.sum_range_succ]
    linarith only [show profile (n + 1) - profile n ≤ rise n from le_max_right _ _]
  have hb : BddBelow (Set.range w) := by
    refine ⟨floorValue - ∑' k, rise k,?_⟩
    rintro _ ⟨n,rfl⟩
    exact sub_le_sub (profile_floor n)
      (rise_summable.sum_le_tsum (Finset.range n) (fun k _ ↦ rise_nonneg k))
  have hw := (tendsto_atTop_ciInf hm hb).add rise_summable.hasSum.tendsto_sum_nat
  have h : Tendsto profile atTop (𝓝 ((⨅ n, w n) + ∑' k, rise k)) := by
    simpa only [w,sub_add_cancel] using hw
  exact ⟨_,ge_of_tendsto' h profile_floor,h⟩

theorem multiplier {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (c d : ℝ) :
    |charge c x y - charge d x y| ≤ |c - d| := by
  refine (positive_part _ _).trans ?_
  rcases (hy.trans hx).eq_or_lt with h|h
  · rw [← h,div_zero,div_zero,sub_zero,abs_zero]
    exact abs_nonneg _
  rw [← sub_div,sub_sub_sub_cancel_right,← sub_mul,abs_div,abs_mul,abs_of_nonneg hy,
    abs_of_pos h,div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem exact_charge {x y w : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (hw : 0 ≤ w) :
    w * x * charge 256 x y = max 0 (256 * w * y - w * x) := by
  rcases (hy.trans hx).eq_or_lt with h|h
  · have : y = 0 := le_antisymm (hx.trans_eq h.symm) hy
    rw [← h,this,mul_zero,zero_mul,mul_zero,sub_zero,max_self]
  unfold charge
  rw [mul_max_of_nonneg _ _ (mul_nonneg hw h.le),mul_zero,
    mul_assoc w,mul_div_cancel₀ _ h.ne']
  exact congrArg (max (0 : ℝ)) (by ring)

theorem comparison_loss {k : ℕ} {x y w e : ℝ}
    (hy : 0 ≤ y) (hx : y ≤ x) (hw : 0 ≤ w)
    (h₁ : |w * x - profile k| ≤ e) (h₂ : |256 * w * y - profile (k + 1)| ≤ e) :
    |charge 256 x y - series k| ≤ 257 * e / floorValue := by
  have hl : 0 ≤ charge 256 x y := le_max_left _ _
  have he := (abs_nonneg _).trans h₁
  have hA : |(profile k - w * x) * charge 256 x y| ≤ e * 255 := by
    rw [abs_mul,abs_sub_comm,abs_of_nonneg hl]
    exact mul_le_mul h₁ (elementary le_rfl hy hx) hl he
  have hB : |w * x * charge 256 x y - profile k * series k| ≤ e + e := by
    rw [exact_charge hy hx hw,series_eq,rise]
    refine (positive_part _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  rw [le_div_iff₀ floorValue_pos,mul_comm]
  refine (mul_le_mul_of_nonneg_right (profile_floor k) (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (profile_pos k),← abs_mul,mul_sub]
  rw [show profile k * charge 256 x y - profile k * series k =
      (profile k - w * x) * charge 256 x y +
        (w * x * charge 256 x y - profile k * series k) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

def rate := 257 * price / floorValue

theorem rate_pos : 0 < rate :=
  div_pos (mul_pos (by norm_num) price_pos) floorValue_pos

variable {M m t k : ℕ} [NeZero M] {β : ℝ}
variable {E : Set (Link4D (cube4 M) → SU2Group)}

def observed (β : ℝ) (E : Set (Link4D (cube4 M) → SU2Group)) (c : ℕ → ℝ) (k : ℕ) :=
  charge (c k) (amount β E (2 ^ k)) (amount β E (2 * 2 ^ k))

theorem term_error (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1)
    (c : ℕ → ℝ) (hk : 2 ^ (k + 1) ≤ t) :
    |observed β E c k - series k| ≤ |c k - 256| + rate / (t : ℝ) ^ 2 := by
  have hy : 0 ≤ amount β E (2 * 2 ^ k) := mul_nonneg hp.le (raw_nonneg β hE.measurableSet _)
  have hx : amount β E (2 * 2 ^ k) ≤ amount β E (2 ^ k) :=
    amount_anti β hE.measurableSet (by omega)
  have h (i : ℕ) (hi : 2 ^ i ≤ t) :
      |(↑(2 ^ i : ℕ) : ℝ) ^ 8 * β ^ 2 * amount β E (2 ^ i) - profile i| ≤
        price / (t : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact scaled_simultaneous he hm ht (by positivity) hi hM hb hE hp hq
  have h₁ := h k ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans hk)
  have h₂ := h (k + 1) hk
  rw [pow_succ' (2 : ℕ),
    show (↑(2 * 2 ^ k : ℕ) : ℝ) ^ 8 * β ^ 2 =
      256 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * β ^ 2) by push_cast; ring] at h₂
  have hh := comparison_loss hy hx (by positivity :
    0 ≤ (↑(2 ^ k : ℕ) : ℝ) ^ 8 * β ^ 2) h₁ h₂
  refine (abs_sub_le _ _ _).trans (add_le_add (multiplier hy hx (c k) 256) ?_)
  exact hh.trans_eq (by unfold rate; ring)

theorem total_error (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1)
    (c : ℕ → ℝ) {n : ℕ} (hn : 2 ^ n ≤ t) :
    ∑ k ∈ Finset.range n, |observed β E c k - series k| ≤
      (∑ k ∈ Finset.range n, |c k - 256|) + rate / t := by
  refine (Finset.sum_le_sum (s := Finset.range n) (fun k hk ↦
    term_error he hm ht hM hb hE hp hq c (k := k)
      ((Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hk)).trans hn))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hnt : n ≤ t := (Nat.lt_two_pow_self (n := n)).le.trans hn
  apply add_le_add le_rfl
  have hr := rate_pos
  exact (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ t by exact_mod_cast hnt)
    (by positivity : 0 ≤ rate / (t : ℝ) ^ 2)).trans_eq (by field_simp)

section Schedule

variable {b : ℕ → ℝ} {A ε : ℝ} {i j n : ℕ}

theorem cost_of_multiplier (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hi : ∀ m ≥ i, b m ≤ b (m + 1) ∧ b (m + 1) - b m ≤ 2 * slope F₂)
    (hj : n + i ≤ j) (hn : n + j / 2 ≤ j) (hk : k < n) :
    |factor b j k - 256| ≤ 2048 / ((j : ℝ) + 1) := by
  have hp (m) : 0 < b m := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl m)
  obtain ⟨hx,hx'⟩ := hi (j - (k + 1)) (by omega)
  rw [show j - (k + 1) + 1 = j - k by omega] at hx hx'
  have hh := little_factor hp (fun m hm ↦ (hi m hm).1) hj k hk
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh)]
  let x := b (j - k)
  let y := b (j - (k + 1))
  have h₀ : 0 < x := hp _
  have h₁ : x - y ≤ 2 * slope F₂ := hx'
  have h₂ : x + y ≤ 2 * x := by change y ≤ x at hx; linarith only [hx]
  have h₃ : slope F₂ * ((j : ℝ) + 1) ≤ 2 * x := by
    have h : (j : ℝ) + 1 ≤ 2 * ((↑(j - k : ℕ) : ℝ) + 1) :=
      by exact_mod_cast (show j + 1 ≤ 2 * (j - k + 1) by omega)
    have h' : slope F₂ * ((↑(j - k : ℕ) : ℝ) + 1) ≤ x := hl _
    linarith only [mul_le_mul_of_nonneg_left h (slope_pos F₂).le,h']
  have hd : x ^ 2 - y ^ 2 ≤ 4 * slope F₂ * x := by
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring]
    have h : 0 < y := hp _
    exact (mul_le_mul h₁ h₂ (by positivity) (mul_nonneg (by norm_num)
      (slope_pos F₂).le)).trans_eq (by ring)
  change 256 - 256 * y ^ 2 / x ^ 2 ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (j : ℝ) + 1 by positivity),mul_le_mul_of_nonneg_right h₃ h₀.le]

theorem multiplier_sum (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hu : ∀ m : ℕ, b m ≤ A * (m + 1 : ℝ))
    (hi : ∀ m ≥ i, b m ≤ b (m + 1) ∧ b (m + 1) - b m ≤ 2 * slope F₂)
    (hj : 2 * i ≤ j) (hA : 16 * A ≤ j)
    (hn : 2 ^ n ≤ t) (ht : (t : ℝ) ^ 300 ≤ b j) :
    ∑ k ∈ Finset.range n, |factor b j k - 256| ≤ 2048 * A / t := by
  have ht₀ : 1 ≤ t := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hn
  have h₀ : (1 : ℝ) ≤ t := by exact_mod_cast ht₀
  have hh : ((2 : ℝ) ^ n) ^ 300 ≤ b j :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn : (2 : ℝ) ^ n ≤ t) 300).trans ht
  have hm := room hj hA (hu j) hh
  have hm' := room (by omega : 2 * (j / 2) ≤ j) hA (hu j) hh
  have hnt : n ≤ t := (Nat.lt_two_pow_self (n := n)).le.trans hn
  have h := Finset.sum_le_sum (s := Finset.range n) (fun k hk ↦
    cost_of_multiplier hl hi hm hm' (Finset.mem_range.mp hk))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have h₁ : (t : ℝ) ^ 2 ≤ A * (j + 1 : ℝ) :=
    (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 300)).trans (ht.trans (hu j))
  have h₂ := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ t by exact_mod_cast hnt)
    (Nat.cast_nonneg t)
  refine h.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁,h₂]

theorem vector_bound (M : ℕ) [NeZero M] (he : 0 < ε)
    (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hu : ∀ m : ℕ, b m ≤ A * (m + 1 : ℝ))
    (hi : ∀ m ≥ i, b m ≤ b (m + 1) ∧ b (m + 1) - b m ≤ 2 * slope F₂) :
    ∀ᶠ j : ℕ in atTop, ∀ R n t : ℕ, 2 ≤ t → 2 ^ n ≤ t → (t : ℝ) ^ 300 ≤ b j →
      ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - series k| ≤
        (2048 * A + rate) / t := by
  have hp (m) : 0 < b m := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl m)
  filter_upwards [all_radii M he,eventually_ge_atTop (2 * i),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16 * A))]
      with j hE hj hj' hA
  intro R n t ht hn hb
  have hv : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl j)
  obtain ⟨h₁,h₂⟩ := hE _ hv R
  obtain ⟨hm,hM⟩ := torus_room M hj' hA (hu j) (by omega : 1 ≤ t) hb
  have hh := total_error rfl hm ht hM hb (target_open M ε j R) h₁ h₂ (factor b j) hn
  rw [add_div]
  refine le_trans (le_of_eq ?_) (hh.trans
    (add_le_add (multiplier_sum hl hu hi hj hA hn hb) le_rfl))
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun a ↦ |a - series k|) (loss_eq M ε hp j R k h₁)

theorem schedule_bound (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ R n t : ℕ, 2 ≤ t → 2 ^ n ≤ t → (t : ℝ) ^ 300 ≤ b j →
      ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - series k| ≤ C / t := by
  intro b
  obtain ⟨A,_,hcap⟩ := linear_cap hb hu ht
  have h : ∀ᶠ m : ℕ in atTop, b m ≤ b (m + 1) ∧ b (m + 1) - b m ≤ 2 * slope F₂ := by
    have hh := tendsto_faithfulTwoLoopStep F₂ hb ht
    have hl : faithfulOneLoopSlope F₂ * Real.log 2 < 2 * slope F₂ :=
      show slope F₂ < 2 * slope F₂ by linarith only [slope_pos F₂]
    filter_upwards [eventually_faithfulTwoLoopStep_pos F₂ hb ht,
      hh.eventually (gt_mem_nhds hl)] with m hm h'
    exact ⟨(sub_pos.mp hm).le,h'.le⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  exact ⟨_,vector_bound M he (schedule_lower hb hu) hcap hi⟩

/-- The limit is independent of the event radius, even if that radius
varies with the index or has no limit. -/
theorem uniform_limit (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hn : ∀ᶠ j : ℕ in atTop, ((2 : ℝ) ^ N j) ^ 300 ≤ faithfulTwoLoopBetaSchedule F₂ b₀ u j) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
      |(∑ k ∈ Finset.range (N j), loss (row M ε b j R) k) - value| < η := by
  intro b η hη
  obtain ⟨C,hC⟩ := schedule_bound M he hb hu ht
  have hh := half_pos hη
  have hn' : Tendsto (fun j ↦ ((↑(2 ^ N j : ℕ)) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp hN)
    intro j
    exact Nat.cast_le.mpr (Nat.lt_two_pow_self (n := N j)).le
  have ht' : Tendsto (fun j ↦ C / ((↑(2 ^ N j : ℕ)) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn'
  filter_upwards [hC,hn,hN.eventually (eventually_ge_atTop 1),
    ht'.eventually (gt_mem_nhds hh),(Metric.tendsto_nhds.mp (value_limit.comp hN) _ hh)]
      with j hc hj h₁ h₂ h₃
  intro R
  have hp : 2 ≤ (2 : ℕ) ^ N j :=
    (le_of_eq (pow_one (2 : ℕ)).symm).trans (Nat.pow_le_pow_right (by decide) h₁)
  have h := hc R _ _ hp (le_refl (2 ^ N j)) (by simpa using hj)
  rw [Real.dist_eq] at h₃
  refine (abs_sub_le _ (∑ k ∈ Finset.range (N j), series k) _).trans_lt ?_
  rw [← Finset.sum_sub_distrib]
  exact (add_lt_add ((Finset.abs_sum_le_sum_abs _ _).trans_lt (h.trans_lt h₂)) h₃).trans_eq
    (add_halves η)

end Schedule

end
end Aperanton.TheLimitingHarmonicSeriesOfWilsonShellLosses4D
