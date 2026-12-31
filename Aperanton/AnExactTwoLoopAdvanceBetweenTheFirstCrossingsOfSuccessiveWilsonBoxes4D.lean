/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D

/-!
# Exact two-loop advances at a loss of the Wilson crossing bound

Move the comparison backwards through the full two-loop map. Below
the old first crossing the quadratic Wilson doubling bound controls
every coupling. Above it an intermediate value supplies the predecessor
at the exact two-loop separation. The defect itself need not be monotone.
-/

namespace Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt first_eq coefficients successor dyadic_start doubled closed_interval before)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos)
open Aperanton.Klitys (defectSlope hasDerivAt_swapDefect4D continuous_defectSlope)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (path path_start path_step path_interval path_range across_scales corrected corrected_le
   increment increment_pos)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "D" => ((1 : ℝ) / 80 - cap)
local notation "U" => increment base

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

def room (k : ℕ) (u : ℝ) := u * (1 / 80 - A u (L k))

private theorem ordered (hs : A base N ≤ 1 / 80) : StrictMono (start N) :=
  strictMono_nat_of_lt_succ (start_growth N hs)

private theorem doubling_room (hs : A base N ≤ 1 / 80) {k : ℕ} {T v : ℝ}
    (ht : base ≤ T) (hv : T ≤ v) (hx : v ≤ x k) : T * D ≤ room N (k + 1) v := by
  have hc := closed_interval (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k)
    (show v ∈ Set.Icc base (x k) from ⟨ht.trans hv,hx⟩)
  have he : A v (L (k + 1)) ≤ cap := by rw [successor]; exact doubled hc
  exact mul_le_mul hv (sub_le_sub le_rfl he) (sub_pos.mpr cap_lt).le
    (le_trans (by norm_num : (0:ℝ) ≤ base) (ht.trans hv))

private theorem predecessor {T y v : ℝ} (ht : base ≤ T) (hy : T ≤ y)
    (hl : target T ≤ v) (hu : v ≤ target y) :
    ∃ u ∈ Set.Icc T y, target u = v := by
  have hc : ContinuousOn target (Set.Icc T y) := by
    have h (t : ℝ) (h : t ∈ Set.Icc T y) : t ≠ 0 :=
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < base) (ht.trans h.1)).ne'
    rw [show target = fun t ↦ t + speed + speed * logWeight / t from funext target_eq]
    exact (continuousOn_id.add continuousOn_const).add (continuousOn_const.div continuousOn_id h)
  exact intermediate_value_Icc hy hc (show v ∈ Set.Icc (target T) (target y) from ⟨hl,hu⟩)

private theorem path_above (hs : A base N ≤ 1 / 80) {i k : ℕ} (hik : i ≤ k) :
    x i ≤ path N i k := by
  induction k, hik using Nat.le_induction with
  | «base» => exact (path_start N le_rfl).ge
  | succ k hk ih => exact ih.trans (path_range N hs hk).1

theorem exact_step (hs : A base N ≤ 1 / 80)
    {i r : ℕ} (hir : i < r) (he : path N i r = x r)
    {T : ℝ} (ht : base ≤ T) (hh : target T ≤ x i) :
    ∃ k ∈ Ico i r, ∃ u : ℝ, T ≤ u ∧ u < x k ∧ x k < target u ∧ target u ≤ x (k + 1) ∧
      T * D ≤ room N k u ∧ room N (k + 1) (target u) < T * D := by
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
  have hbase := (target_gt hp).le.trans hh
  by_contra! bad
  have hprop (j : ℕ) (hj : i < j) (hj' : j ≤ r) :
      ∀ v : ℝ, T ≤ v → v ≤ path N i j → T * D ≤ room N j v := by
    change i + 1 ≤ j at hj
    induction j, hj using Nat.le_induction with
    | «base» =>
      intro v hv hv'
      rw [path_step N le_rfl,ite_eq_left (path_start N le_rfl)] at hv'
      exact doubling_room N hs ht hv hv'
    | succ k hk ih =>
      intro v hv hv'
      by_cases h : v ≤ x k
      · exact doubling_room N hs ht hv h
      have hk' : i ≤ k := by omega
      have hn : path N i k ≠ x k := by
        intro e
        rw [path_step N hk',ite_eq_left e] at hv'
        exact h hv'
      have hy := hbase.trans (path_above N hs hk')
      have ht' := hh.trans ((ordered N hs).monotone hk')
      obtain ⟨u,hu,eu⟩ := predecessor ht hy (ht'.trans (le_of_not_ge h))
        (hv'.trans (path_range N hs hk').2)
      have hu' := hu.2.trans_lt (lt_of_le_of_ne (path_interval N hs i k).2 hn)
      have hm := ih (by omega) u hu.1 hu.2
      have hw := bad k (mem_Ico.mpr ⟨hk',by omega⟩) u hu.1 hu'
      rw [eu] at hw
      exact hw (lt_of_not_ge h) (hv'.trans (path_interval N hs i _).2) hm
  have hr := hprop r hir le_rfl (x r) (hbase.trans ((ordered N hs).monotone hir.le)) he.ge
  have e : A (x r) (L r) = 1 / 80 :=
    first_eq (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs _)
  rw [room,e,sub_self,mul_zero] at hr
  exact (mul_pos hp (sub_pos.mpr cap_lt)).not_ge hr

/-- If the sum on an interval exceeds one maximal increment,
it requires a full two-loop advance across the old first crossing. -/
theorem full_advance (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {h n : ℕ} (hn : h ≤ n) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ Ico h n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k)
    {T : ℝ} (ht : base ≤ T) (hx : target T ≤ x h)
    (hu : U < ∑ k ∈ Ico h n, corrected N a b k) :
    ∃ k ∈ Ico h n, ∃ u : ℝ, T ≤ u ∧ u < x k ∧ x k < target u ∧ target u ≤ x (k + 1) ∧
      T * D ≤ room N k u ∧ room N (k + 1) (target u) < T * D := by
  obtain ⟨i,hi,r,hr,he,hc⟩ := across_scales N hN hs hn a b hab
  have hir : i < r := by
    rcases (mem_Icc.mp hr).1.eq_or_lt with h|h
    · rw [h] at hc
      simp only [Ico_self,sum_empty,mul_zero,add_zero] at hc
      exact (hu.not_ge hc).elim
    exact h
  have hil := (mem_Icc.mp hi).1
  obtain ⟨k,hk,hw⟩ := exact_step N hs hir he ht (hx.trans ((ordered N hs).monotone hil))
  exact ⟨k,mem_Ico.mpr ⟨hil.trans (mem_Ico.mp hk).1,
    (mem_Ico.mp hk).2.trans_le (mem_Icc.mp hr).2⟩,hw⟩

theorem signed_violation (hs : A base N ≤ 1 / 80)
    {k : ℕ} {T u : ℝ} (ht : base ≤ T) (hu : T ≤ u) (hl : u < x k)
    (hv : target u ≤ x (k + 1)) (he : T * D ≤ room N k u)
    (he' : room N (k + 1) (target u) < T * D) :
    A u (L k) < 1 / 80 ∧ cap < A (target u) (L (k + 1)) ∧
      A (target u) (L (k + 1)) ≤ 1 / 80 ∧
      T * D * (1/u - 1/target u) < A (target u) (L (k + 1)) - A u (L k) := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) (ht.trans hu)
  have hh := target_gt hp
  have hg := hp.trans hh
  have h₁ := before (dyadicConfBase_pos (NeZero.pos N) k) (ht.trans hu) hl
  have h₂ := closed_interval (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs (k + 1))
    (show target u ∈ Set.Icc base (x (k + 1)) from ⟨(ht.trans hu).trans hh.le,hv⟩)
  refine ⟨h₁,?_,h₂,?_⟩
  · by_contra! h
    exact he'.not_ge (mul_le_mul (hu.trans hh.le) (sub_le_sub le_rfl h)
      (sub_nonneg.mpr cap_lt.le) hg.le)
  unfold room at he he'
  have h₃ := (div_le_iff₀' hp).mpr he
  have h₄ := (lt_div_iff₀' hg).mpr he'
  linear_combination h₃ + h₄

private theorem rate {T u : ℝ} (ht : base ≤ T) (hu : T ≤ u) (hb : U ≤ T) :
    T * D * speed / 2 ≤ u^2 * (T * D * (1/u - 1/target u)) := by
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
  have hx := hp.trans_le hu
  have hy := hx.trans (target_gt hx)
  obtain ⟨hw,hv⟩ := coefficients
  have h₁ : target u ≤ 2*u := by
    rw [target_eq]
    unfold increment at hb
    have hd := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hw.le (by norm_num : 0 < base) (ht.trans hu)) hv.le
    linear_combination hd + hb + hu
  have h₂ : speed ≤ target u - u := by
    rw [target_eq]
    linarith only [show 0 ≤ speed * logWeight / u by positivity]
  have hd : speed / 2 ≤ u^2 * (1/u - 1/target u) := by
    field_simp
    linear_combination mul_le_mul_of_nonneg_left h₁ hv.le +
      2 * mul_le_mul_of_nonneg_left h₂ hx.le
  linear_combination mul_le_mul_of_nonneg_left hd (mul_nonneg hp.le (sub_nonneg.mpr cap_lt.le))

theorem signed_integral {k : ℕ} {u : ℝ} (hu : 0 < u) :
    (∫ t in u..target u, defectSlope su2GaugeCarrier.wilsonPlaq t (L (k + 1))) -
      (A u (L k) - A u (L (k + 1))) = A (target u) (L (k + 1)) - A u (L k) := by
  have hc := su2GaugeCarrier.continuous_wilsonPlaq
  have hh := dyadicConfBase_pos (NeZero.pos N) (k + 1)
  have h (t : ℝ) (ht : t ∈ Set.uIcc u (target u)) :=
    hasDerivAt_swapDefect4D hc (hu.trans_le
      ((Set.uIcc_of_le (target_gt hu).le ▸ ht : t ∈ Set.Icc u (target u))).1) hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_defectSlope hc _).intervalIntegrable _ _)]
  ring

/-- A loss on the interval forces a full step whose additive scaling
violation, multiplied by the square of its starting coupling, exceeds
an explicit multiple of T. Both endpoints are in the cold region. -/
theorem excess_forces_full_step (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {h n : ℕ} (hn : h ≤ n) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ Ico h n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k)
    {T : ℝ} (ht : base ≤ T) (hb : U ≤ T) (hx : target T ≤ x h)
    (hu : U < ∑ k ∈ Ico h n, corrected N a b k) :
    ∃ k ∈ Ico h n, ∃ u : ℝ, T ≤ u ∧ u < x k ∧ x k < target u ∧ target u ≤ x (k + 1) ∧
      A u (L k) < 1 / 80 ∧ cap < A (target u) (L (k + 1)) ∧ A (target u) (L (k + 1)) ≤ 1 / 80 ∧
      T * D * speed / 2 < u^2 * (A (target u) (L (k + 1)) - A u (L k)) := by
  obtain ⟨k,hk,u,he,hl,hh,hv,h₁,h₂⟩ := full_advance N hN hs hn a b hab ht hx hu
  obtain ⟨ha,hb',hc,hd⟩ := signed_violation N hs ht he hl hv h₁ h₂
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) (ht.trans he)
  exact ⟨k,hk,u,he,hl,hh,hv,ha,hb',hc,
    (rate ht he hb).trans_lt (mul_lt_mul_of_pos_left hd (by positivity))⟩

theorem critical_interval_bound (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {h n : ℕ} (hn : h ≤ n) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ Ico h n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k)
    {T : ℝ} (ht : base ≤ T) (hb : U ≤ T) (hx : target T ≤ x h)
    (hstep : ∀ k ∈ Ico h n, ∀ u : ℝ, T ≤ u → u < x k → x k < target u → target u ≤ x (k + 1) →
      A u (L k) < 1 / 80 → cap < A (target u) (L (k + 1)) → A (target u) (L (k + 1)) ≤ 1 / 80 →
      u^2 * (A (target u) (L (k + 1)) - A u (L k)) ≤ T * D * speed / 2) :
    (∑ k ∈ Ico h n, corrected N a b k) ≤ U := by
  by_contra! hu
  obtain ⟨k,hk,u,he,hl,hh,hv,h₁,h₂,h₃,h₄⟩ :=
    excess_forces_full_step N hN hs hn a b hab ht hb hx hu
  exact h₄.not_ge (hstep k hk u he hl hh hv h₁ h₂ h₃)

/-- The two obstructions use the same first crossings. If they escape
every finite coupling, then failure of the unrestricted bound requires
arbitrarily large inverse-square coefficients on exact two-loop steps
straddling the old first crossing, at arbitrarily late sides. -/
theorem obstruction (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) (a b : ℕ → ℕ)
    (hab : ∀ k, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k)
    (hu : ∀ B : ℝ, ∃ n, B < ∑ k ∈ range n, corrected N a b k) :
    (∃ M : ℝ, ∀ k, x k ≤ M) ∨
    ∀ (j : ℕ) (B C : ℝ), ∃ k ≥ j, ∃ u : ℝ, B ≤ u ∧ u < x k ∧
      x k < target u ∧ target u ≤ x (k + 1) ∧ A u (L k) < 1 / 80 ∧
      cap < A (target u) (L (k + 1)) ∧ A (target u) (L (k + 1)) ≤ 1 / 80 ∧
      C < u^2 * (A (target u) (L (k + 1)) - A u (L k)) := by
  by_cases hh : ∃ M : ℝ, ∀ k, x k ≤ M
  · exact Or.inl hh
  push Not at hh
  right
  intro j B C
  let T := max (max base U) (max B (2*C / (D * speed)))
  have ht : base ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hb : U ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hB : B ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ T * D * speed / 2 := by
    have hp := mul_pos (sub_pos.mpr cap_lt) coefficients.2
    have hv : 2*C / (D * speed) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linear_combination (div_le_iff₀ hp).mp hv / 2
  obtain ⟨m,hm⟩ := hh (target T)
  let h := max j m
  have hx := hm.le.trans ((ordered N hs).monotone (le_max_right j m))
  obtain ⟨n,hn⟩ := hu (h * speed + U)
  have hl (l : ℕ) : (∑ k ∈ range l, corrected N a b k) ≤ l * speed := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range l) (fun k _ ↦ corrected_le N hs (hab k))
  have hin : h ≤ n := by
    by_contra! e
    exact hn.not_ge (((hl n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.le)
      coefficients.2.le)).trans (le_add_of_nonneg_right (increment_pos (by norm_num)).le))
  rw [← sum_range_add_sum_Ico _ hin] at hn
  obtain ⟨k,hk,u,he,hq⟩ := excess_forces_full_step N hN hs hin a b (fun k _ ↦ hab k)
    ht hb hx (by linarith only [hn,hl h])
  obtain ⟨hp,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq
  exact ⟨k,(le_max_left j m).trans (mem_Ico.mp hk).1,u,hB.trans he,hp,h₁,h₂,h₃,h₄,h₅,
    hC.trans_lt h₆⟩

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (can_sample one_multiplier via_collars)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.SignedAlignmentAndTheCutDifferenceOfTheProjectedWilsonSeam4D (drift_bound)

/-- Only exact advances that pass the old first crossing and reach
above the doubled cap are tested. The threshold is an additive bound
on the two Wilson log ratios. -/
theorem uniform_and_wall (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {h : ℕ} {T : ℝ} (ht : base ≤ T) (hb : U ≤ T) (hx : target T ≤ x h)
    (hstep : ∀ k ≥ h, ∀ u : ℝ, T ≤ u → u < x k → x k < target u → target u ≤ x (k + 1) →
      A u (L k) < 1 / 80 → cap < A (target u) (L (k + 1)) → A (target u) (L (k + 1)) ≤ 1 / 80 →
      u^2 * (A (target u) (L (k + 1)) - A u (L k)) ≤ T * D * speed / 2) :
    (∀ n : ℕ, ∀ a b : ℕ → ℕ,
      (∀ k < n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) →
      (∑ k ∈ range n, corrected N a b k) ≤ h * speed + U) ∧
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  have bound (n : ℕ) (a b : ℕ → ℕ)
      (hab : ∀ k < n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
      (∑ k ∈ range n, corrected N a b k) ≤ h * speed + U := by
    have hd (m : ℕ) (hm : m ≤ n) : (∑ k ∈ range m, corrected N a b k) ≤ m * speed := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        sum_le_sum (s := range m) (fun k hk ↦ corrected_le N hs
          (hab k ((mem_range.mp hk).trans_le hm)))
    rcases le_total n h with e|e
    · exact ((hd n le_rfl).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e)
        coefficients.2.le)).trans (le_add_of_nonneg_right (increment_pos (by norm_num)).le)
    rw [← sum_range_add_sum_Ico _ e]
    exact add_le_add (hd h e) (critical_interval_bound N hN hs e a b
      (fun k hk ↦ hab k (mem_Ico.mp hk).2) ht hb hx (fun k hk ↦ hstep k (mem_Ico.mp hk).1))
  obtain ⟨z,hz⟩ := can_sample (NeZero.pos N) hs
  let a := fun _ : ℕ ↦ (1 : ℕ)
  have ha (k : ℕ) : 0 < a k ∧ a k < L k ∧ 0 < a k ∧ a k < L k := by
    have hl : 2 ≤ L k := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
    unfold a
    omega
  exact ⟨bound,via_collars (one_multiplier (NeZero.pos N) hs hz fun n ↦
    (drift_bound N hs hz n a a (fun k _ ↦ ha k)).trans (bound n a a fun k _ ↦ ha k))⟩

end
end Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D
