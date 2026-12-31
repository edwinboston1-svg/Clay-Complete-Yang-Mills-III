/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D

/-!
# Thresholds and full advances of the Wilson boxes

On a short crossing charge the magnetic excess at the two first
crossings. The charge may grow linearly in the dyadic index per
unit of coupling. Every index that meets this test earns an explicit
harmonic increment in the first crossing. The bound on their total
harmonic weight holds on an arbitrary finite selection of indices.

A single test on the signed integral includes both these short crossings
and full advances past a first crossing. The threshold in the full
advance argument then follows from the test on the short crossings.
-/

namespace Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt coefficients successor dyadic_start first_eq doubled)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D (weight_lt)
open Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D (endpoint)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment increment_pos corrected)
open Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D
  (uniform_and_wall)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
  (cooling work forceFactor excess contact_error cooling_bounds step_length errorBound
   errorBound_pos upper)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight
local notation "q" => ((1 : ℝ) / 8)
local notation "U" => increment base
local notation "D" => ((1 : ℝ) / 80 - cap)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

def rate := (1 + (q-w)/base) * (1/80) / speed + 1 / (640 * base ^ 2)

theorem rate_pos : 0 < rate := by
  have h := sub_pos.mpr weight_lt
  have hh := coefficients.2
  unfold rate
  positivity

private theorem elapsed {u v : ℝ} (hu : base ≤ u) (hv : u ≤ v) :
    (1/u - 1/v)/640 ≤ (v - u) * (1 / (640 * base ^ 2)) := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) hu
  have hv' := hp.trans_le hv
  have h : base ^ 2 ≤ u*v := by
    rw [sq]
    exact mul_le_mul hu (hu.trans hv) (by norm_num) hp.le
  calc
    _ = (v - u) * (1 / (640 * (u*v))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num)))
        (sub_nonneg.mpr hv)

/-- The minimum magnetic area required on a crossing. All terms use
the actual interacting measure, with the two retained energies signed. -/
theorem crossing_floor (hs : A base N ≤ 1 / 80) (k : ℕ) :
    D ≤ excess N k (x k) (x (k + 1)) + rate * (x (k + 1) - x k) := by
  have hf : A (x k) (L k) = 1/80 :=
    first_eq (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k)
  have hh := start_growth N hs k
  have hp := start_pos N k
  have hl := start_floor N k
  have hc : D ≤ cooling N k (x k) := by
    unfold cooling
    rw [hf]
    exact sub_le_sub le_rfl (doubled hf.le)
  have hd := (sub_pos.mpr cap_lt).trans_le hc
  have h : forceFactor (x k) * cooling N k (x k) - work N k (x k) (x (k + 1)) ≤
      (x (k + 1) - x k) * (1 / (640 * base ^ 2)) := by
    have he := (abs_le.mp (contact_error N hs hl hh.le le_rfl)).2
    rw [endpoint N hs k,← hf] at he
    exact he.trans (elapsed hl hh.le)
  have he := hc.trans (le_mul_of_one_le_left hd.le
    (show 1 ≤ forceFactor (x k) from le_add_of_nonneg_right
      (by positivity : 0 ≤ 1/(8*x k))))
  have ha := div_le_div_of_nonneg_left (sub_pos.mpr weight_lt).le (by norm_num) hl
  have hmax : (1 + (q-w)/x k) * cooling N k (x k) ≤ (1 + (q-w)/base) * (1/80) :=
    mul_le_mul (add_le_add le_rfl ha) (cooling_bounds N hs hl le_rfl).2 hd.le
      (by have := sub_pos.mpr weight_lt; positivity)
  unfold excess rate
  linear_combination h + he + mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hmax coefficients.2.le) (sub_nonneg.mpr hh.le)

def cost (B : ℝ) := rate + B / base ^ 2 + D / speed

theorem cost_pos {B : ℝ} (hB : 0 ≤ B) : 0 < cost B := by
  have hd := sub_pos.mpr cap_lt
  have hs := coefficients.2
  have hr := rate_pos
  unfold cost
  positivity

/-- The comparison is automatic if the crossings are a full step apart. -/
def shortTest (B : ℝ) (k : ℕ) : Prop :=
  x (k + 1) < target (x k) →
    (x k) ^ 2 * excess N k (x k) (x (k + 1)) ≤ B * ((k:ℝ) + 1) * (x (k + 1) - x k)

theorem crossing_increment (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B)
    {k : ℕ} (ht : shortTest N B k) :
    D * (1 / ((k:ℝ) + 1)) ≤ cost B * (x (k + 1) - x k) := by
  have hp := start_pos N k
  have hd := sub_pos.mpr cap_lt
  have hw := coefficients.1
  have hv := coefficients.2
  have hδ := sub_pos.mpr (start_growth N hs k)
  have h₁ : (1:ℝ) ≤ (k:ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have h₂ := rate_pos
  have h₃ : 0 ≤ B / base ^ 2 := by positivity
  have h₄ : 0 ≤ D / speed := by positivity
  by_cases e : x (k + 1) < target (x k)
  · have hh := (le_div_iff₀' (by positivity : 0 < (x k) ^ 2)).mpr (ht e)
    have hh' := div_le_div_of_nonneg_left
      (mul_nonneg (show 0 ≤ B * ((k:ℝ) + 1) by positivity) hδ.le)
      (by norm_num : 0 < base ^ 2)
      (pow_le_pow_left₀ (by norm_num) (start_floor N k) 2)
    have he := mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₂.le hδ.le)
    have hn := mul_nonneg (mul_nonneg h₄ hδ.le) (zero_le_one.trans h₁)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    unfold cost
    linear_combination crossing_floor N hs k + hh.trans hh' + he + hn
  have he : speed ≤ x (k + 1) - x k := by
    rw [target_eq] at e
    linarith only [le_of_not_gt e,show 0 ≤ speed * w / x k by positivity]
  have hle : 1 / ((k:ℝ) + 1) ≤ 1 := div_le_self zero_le_one h₁
  refine (mul_le_of_le_one_right hd.le hle).trans ?_
  calc
    D = D / speed * speed := (div_mul_cancel₀ _ hv.ne').symm
    _ ≤ cost B * (x (k + 1) - x k) :=
      mul_le_mul (le_add_of_nonneg_left (add_nonneg h₂.le h₃)) he hv.le (cost_pos hB).le

/-- An unconditional count of all short crossings with a controlled signed
area in any finite selection, together with all long crossings. -/
theorem harmonic_budget (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B)
    {n : ℕ} (I : Finset ℕ) (hin : I ⊆ range n) (ht : ∀ k ∈ I, shortTest N B k) :
    D * (∑ k ∈ I, 1 / ((k:ℝ) + 1)) ≤ cost B * (x n - x 0) := by
  rw [mul_sum]
  refine (sum_le_sum (fun k hk ↦ crossing_increment N hs hB (ht k hk))).trans ?_
  rw [← mul_sum,← sum_range_sub (start N) n]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hin fun k _ _ ↦
    (sub_pos.mpr (start_growth N hs k)).le) (cost_pos hB).le

theorem reach (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ᶠ k : ℕ in atTop, shortTest N B k) (Y : ℝ) (j : ℕ) :
    ∃ h ≥ j, Y ≤ x h := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  let f (k : ℕ) := 1 / ((k:ℝ) + 1)
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ range n, f k) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hd := sub_pos.mpr cap_lt
  obtain ⟨n,⟨hj,hn⟩,he⟩ := (((eventually_ge_atTop j).and (eventually_ge_atTop m)).and
    (hdiv.eventually (eventually_ge_atTop ((∑ k ∈ range m, f k) +
      cost B * (Y - x 0) / D)))).exists
  refine ⟨n,hj,?_⟩
  have hb := harmonic_budget N hs hB (n := n) (Ico m n)
    (fun k hk ↦ mem_range.mpr (mem_Ico.mp hk).2) (fun k hk ↦ hm k (mem_Ico.mp hk).1)
  rw [← sum_range_add_sum_Ico _ hn] at he
  have hi := (div_le_iff₀ hd).mp (le_of_add_le_add_left he)
  change D * (∑ k ∈ Ico m n, f k) ≤ _ at hb
  apply le_of_mul_le_mul_left _ (cost_pos hB)
  linear_combination hi + hb

/-- Only two kinds of intervals are tested. The first ends at the next
crossing before a full step. The second is an exact two-loop advance
starting below the old crossing and ending above the doubled cap. -/
def tested (k : ℕ) (u v : ℝ) : Prop :=
  (u = x k ∧ v = x (k + 1) ∧ v < target u) ∨
  (base ≤ u ∧ u < x k ∧ x k < target u ∧ v = target u ∧
    v ≤ x (k + 1) ∧ cap < A v (L (k + 1)))

def charge (k : ℕ) (u v : ℝ) := (if v < target u then (k:ℝ) + 1 else 1) * (v - u)

def budget (B : ℝ) (k : ℕ) : Prop :=
  ∀ u v : ℝ, tested N k u v → u ^ 2 * excess N k u v ≤ B * charge k u v

theorem short_of_budget {k : ℕ} {B : ℝ} (hb : budget N B k) : shortTest N B k := by
  intro e
  have h := hb (x k) (x (k + 1)) (Or.inl ⟨rfl,rfl,e⟩)
  rwa [charge,ite_eq_left e,← mul_assoc] at h

theorem inverse_square (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B)
    {k : ℕ} (hb : budget N B k) {u : ℝ} (hu : base ≤ u) (hl : u < x k)
    (hm : x k < target u) (hx : target u ≤ x (k + 1)) (hc : cap < A (target u) (L (k + 1))) :
    u ^ 2 * (A (target u) (L (k + 1)) - A u (L k)) ≤ B * U + errorBound := by
  have he := hb u (target u) (Or.inr ⟨hu,hl,hm,rfl,hx,hc⟩)
  rw [charge,ite_eq_right (lt_irrefl _),one_mul] at he
  exact upper N hs hu hl.le hx (mul_nonneg hB (increment_pos (by norm_num)).le)
    (he.trans (mul_le_mul_of_nonneg_left (step_length hu) hB))

/-- The scale-independent bound on the signed integral supplies its
own initial threshold and the one-sided estimate on all full advances. -/
theorem threshold_and_wall (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᶠ k : ℕ in atTop, budget N B k) (Y : ℝ) :
    ∃ (T : ℝ) (h : ℕ), Y ≤ T ∧ base ≤ T ∧ U ≤ T ∧ target T ≤ x h ∧
      (∀ n : ℕ, ∀ a b : ℕ → ℕ,
        (∀ k < n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) →
        (∑ k ∈ range n, corrected N a b k) ≤ h * speed + U) ∧
      TwoWallsToClayMillennium4D.Wall1ColdRoute4D
        (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  let T := max (max base U) (max Y (2 * (B * U + errorBound) / (D * speed)))
  have ht : base ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hu : U ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hy : Y ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have he : B * U + errorBound ≤ T * D * speed / 2 := by
    have hp := mul_pos (sub_pos.mpr cap_lt) coefficients.2
    have h : 2 * (B * U + errorBound) / (D * speed) ≤ T :=
      (le_max_right _ _).trans (le_max_right _ _)
    linear_combination (div_le_iff₀ hp).mp h / 2
  obtain ⟨j,hj⟩ := eventually_atTop.1 hb
  obtain ⟨h,hh,hx⟩ := reach N hs hB (hb.mono (fun _ hk ↦ short_of_budget N hk)) (target T) j
  refine ⟨T,h,hy,ht,hu,hx,uniform_and_wall N hN hs ht hu hx ?_⟩
  intro k hk u h₁ h₂ h₃ h₄ _ h₅ _
  exact (inverse_square N hs hB (hj k (hh.trans hk)) (ht.trans h₁) h₂ h₃ h₄ h₅).trans he

/-- If all first crossings stay below Y, the harmonic weight of
the indices passing the short test is finite at every fixed B.
No estimate of the signed integral occurs among the hypotheses. -/
theorem finite_weight_of_stall (hs : A base N ≤ 1 / 80) {Y : ℝ}
    (hy : ∀ k, x k ≤ Y) {B : ℝ} (hB : 0 ≤ B) :
    Summable (({k | shortTest N B k} : Set ℕ).indicator
      (fun k ↦ 1 / ((k:ℝ) + 1))) := by
  classical
  have hd := sub_pos.mpr cap_lt
  refine summable_of_sum_range_le
    (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) k)
    (c := cost B * (Y - x 0) / D) ?_
  intro n
  let S := {k | shortTest N B k}
  let I := (range n).filter (fun k ↦ k ∈ S)
  have hi := harmonic_budget N hs hB (n := n) I (filter_subset _ _)
    (fun k hk ↦ (mem_filter.mp hk).2)
  rw [le_div_iff₀' hd,Finset.sum_indicator_eq_sum_filter]
  exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub (hy n) le_rfl) (cost_pos hB).le)


end
end Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
