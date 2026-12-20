/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.HotDeconfinementAndLinkGap
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
import Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D
import Aperanton.ColdOrbitOfTheWilsonComparison4D

/-!
# A signed Wilson integral in shrinking coupling intervals

There is a cold two-loop schedule on some positive dyadic base if and only
if a signed comparison of the *unnormalized* Wilson integrals holds on some
shrinking intervals on every sufficiently late rung of some dyadic base.
The interval can move with the rung. The two independent halves have exactly
the same coupling. An arbitrary common exponential shift is permitted.

The sign on the tail is a dynamical input to the forward implication.
No differentiability estimate or monotonicity in the coupling is used.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.SignedWilsonIntervals4D
open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)

def halfZ (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  wilsonPartition4D G F.wilsonPlaq t (boxHalf4D N)

def fullZ (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  wilsonPartition4D G F.wilsonPlaq t (boxFull4D N)

def balance (N : ℕ) [NeZero N] (r t : ℝ) : ℝ :=
  Real.exp (-r*t) * (46 * fullZ F N t - 45 * (halfZ F N t)^2)

theorem continuous_balance (N : ℕ) [NeZero N] (r : ℝ) :
    Continuous (balance F N r) := by
  have hf : Continuous (fullZ F N) :=
    Ekpyrosis.continuous_wilsonPartition4D G F.continuous_wilsonPlaq (boxFull4D N)
  have hh : Continuous (halfZ F N) :=
    Ekpyrosis.continuous_wilsonPartition4D G F.continuous_wilsonPlaq (boxHalf4D N)
  unfold balance
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_const.mul hf).sub (continuous_const.mul (hh.pow 2)))

theorem log_ratio (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    swapDefect4D G F.wilsonPlaq t N = Real.log ((halfZ F N t)^2 / fullZ F N t) := by
  have hf : 0 < fullZ F N t := wilsonPartition4D_pos G F.continuous_wilsonPlaq t _
  have hh : 0 < halfZ F N t := wilsonPartition4D_pos G F.continuous_wilsonPlaq t _
  rw [swapDefect4D_eq_logs _ ht, Real.log_div (by positivity) hf.ne', Real.log_pow]
  norm_num [halfZ, fullZ]

theorem comparison_of_balance (N : ℕ) [NeZero N] {r t : ℝ} (ht : 0 ≤ t)
    (hb : 0 ≤ balance F N r t) : swapDefect4D G F.wilsonPlaq t N ≤ 1/45 := by
  have hf : 0 < fullZ F N t := wilsonPartition4D_pos G F.continuous_wilsonPlaq t _
  have hh : 0 < halfZ F N t := wilsonPartition4D_pos G F.continuous_wilsonPlaq t _
  have hs := nonneg_of_mul_nonneg_right hb (Real.exp_pos (-r*t))
  have hq : (halfZ F N t)^2 / fullZ F N t ≤ 46/45 := (div_le_iff₀ hf).mpr (by linarith)
  rw [log_ratio F N ht]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

theorem balance_of_cold (N : ℕ) [NeZero N] (r : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hc : swapDefect4D G F.wilsonPlaq t N ≤ 1 / 80) : 0 < balance F N r t := by
  have hf : 0 < fullZ F N t := wilsonPartition4D_pos G F.continuous_wilsonPlaq t _
  have hh : 0 < halfZ F N t := wilsonPartition4D_pos G F.continuous_wilsonPlaq t _
  have hp : 0 < (halfZ F N t)^2 := by positivity
  rw [log_ratio F N ht] at hc
  have he := Real.add_one_le_exp (-Real.log ((halfZ F N t)^2 / fullZ F N t))
  rw [Real.exp_neg, Real.exp_log (div_pos hp hf), inv_div] at he
  have hlt : 45/46 < fullZ F N t / (halfZ F N t)^2 := by linarith
  exact mul_pos (Real.exp_pos _) (by linarith [(lt_div_iff₀ hp).mp hlt])

/-- Select a coupling from the actual signed comparison of the unnormalized totals. -/
theorem select_interval (N : ℕ) [NeZero N] {r l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hs : 0 ≤ ∫ t in l..u, balance F N r t) :
    ∃ t ∈ Icc l u, swapDefect4D G F.wilsonPlaq t N ≤ 1/45 := by
  suffices ∃ t ∈ Icc l u, 0 ≤ balance F N r t by
    obtain ⟨t, ht, hb⟩ := this
    exact ⟨t, ht, comparison_of_balance F N (hl.trans ht.1) hb⟩
  by_contra! hn
  have hll : l ∈ Icc l u := ⟨le_rfl, hlu.le⟩
  have he := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ ↦ (0 : ℝ)) hlu (continuous_balance F N r).continuousOn continuousOn_const
    (fun x hx ↦ (hn x ⟨hx.1.le, hx.2⟩).le) ⟨l, hll, hn l hll⟩
  exact (not_lt_of_ge hs) (by simpa using he)

/-- The slack between the two bars supplies a whole interval at a cold point. -/
theorem interval_of_cold (N : ℕ) [NeZero N] (r : ℝ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hc : swapDefect4D G F.wilsonPlaq t N ≤ 1 / 80) :
    ∃ u, t < u ∧ u ≤ t+a ∧ 0 ≤ ∫ x in t..u, balance F N r x := by
  have hmem : {x | 0 < balance F N r x} ∈ 𝓝 t :=
    (isOpen_lt continuous_const (continuous_balance F N r)).mem_nhds (balance_of_cold F N r ht hc)
  obtain ⟨w, hw, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let u := t + min (w/2) a
  have hu : t < u := lt_add_of_pos_right _ (lt_min (by positivity) ha)
  refine ⟨u, hu, add_le_add_right (min_le_right _ _) _, ?_⟩
  apply intervalIntegral.integral_nonneg hu.le
  intro x hx
  have hxw : x ∈ Metric.ball t w := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have huv : u ≤ t + w/2 := add_le_add_right (min_le_left _ _) _
    linarith [hx.2]
  exact le_of_lt (show 0 < balance F N r x from hball hxw)

def center (b : ℝ) (m : ℕ) := faithfulTwoLoopBetaSchedule F b (fun _ ↦ 0) m

/-- This is the cold schedule input used in ERF27. -/
def ColdSchedule (M : ℕ) (b : ℝ) (e : ℕ → ℝ) : Prop :=
  2 * faithfulOneLoopSlope F ≤ b ∧ (∀ m, -faithfulOneLoopSlope F ≤ e m) ∧
  Tendsto e atTop (𝓝 0) ∧ ∀ m, swapDefect4D G F.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F b e m) (dyadicConfBase M m) ≤ 1/80

/-- Nearby points need only meet the wider bar. -/
def Nearby (M : ℕ) (b : ℝ) : Prop :=
  ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
    ∀ᶠ m : ℕ in atTop, ∃ t : ℝ, |t - center F b m| ≤ ρ m ∧
      swapDefect4D G F.wilsonPlaq t (dyadicConfBase M m) ≤ 1/45

/-- The unnormalized comparison, with both endpoints in a vanishing band. -/
def Windows (M : ℕ) [NeZero M] (b : ℝ) : Prop :=
  ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
    ∀ᶠ m : ℕ in atTop, ∃ l u r : ℝ, 0 ≤ l ∧ l < u ∧
      center F b m - ρ m ≤ l ∧ u ≤ center F b m + ρ m ∧
      0 ≤ ∫ t in l..u, balance F (2^m*M) r t

theorem nearby_of_windows {M : ℕ} [NeZero M] {b : ℝ} (hw : Windows F M b) :
    Nearby F M b := by
  obtain ⟨ρ, hρ, hw⟩ := hw
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨l, u, r, hl, hlu, h1, h2, hs⟩ := hm
  obtain ⟨t, ⟨ht, ht'⟩, hc⟩ := select_interval F (2^m*M) hl hlu hs
  exact ⟨t, abs_le.mpr ⟨by linarith, by linarith⟩, hc⟩

theorem schedule_of_nearby {M : ℕ} {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hn : Nearby F M b) :
    ∃ (j : ℕ) (e : ℕ → ℝ), ColdSchedule F (dyadicConfBase (16*M) j)
      (b + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) e := by
  have hc := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  obtain ⟨ρ, hρ, hn⟩ := hn
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hn.and (hρ.eventually (gt_mem_nhds hc)))
  have hp (m : ℕ) := hj (m+j) (Nat.le_add_left j m)
  choose y hy using fun m ↦ (hp m).1
  let e : ℕ → ℝ := fun m ↦ y m - center F b (m+j)
  have he (m : ℕ) : |e m| ≤ ρ (m+j) := (hy m).1
  refine ⟨j, e, hb.trans (le_add_of_nonneg_right ?_), ?_, ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg j) (mul_pos hc (Real.log_pos one_lt_two)).le
  · intro m
    exact (neg_le_neg (hp m).2.le).trans (abs_le.mp (he m)).1
  · apply squeeze_zero_norm _ (hρ.comp (tendsto_add_atTop_nat j))
    intro m
    exact (Real.norm_eq_abs _).le.trans (he m)
  · intro m
    have hs : faithfulTwoLoopBetaSchedule F
        (b + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) e m = y m := by
      have h0 := faithfulTwoLoopBetaSchedule_shift F b (fun _ ↦ 0) j m
      change faithfulTwoLoopBetaSchedule F _ (fun _ ↦ 0) m = center F b (m+j) at h0
      unfold faithfulTwoLoopBetaSchedule at h0 ⊢
      dsimp only [e] at h0 ⊢
      linarith only [h0]
    rw [hs, dyadicConfBase_shift, show dyadicConfBase (16*M) (m+j) =
      16 * dyadicConfBase M (m+j) by unfold dyadicConfBase; ring]
    exact swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F.rep _ _ (hy m).2

theorem windows_of_schedule {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (h : ColdSchedule F M b e) : Windows F M b := by
  obtain ⟨hb, hlo, hlim, hc⟩ := h
  have hs := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  refine ⟨fun m ↦ |e m| + 1/((m:ℝ)+1), ?_, Eventually.of_forall fun m ↦ ?_⟩
  · simpa using hlim.abs.add tendsto_one_div_add_atTop_nhds_zero_nat
  · let t := faithfulTwoLoopBetaSchedule F b e m
    have ht : 0 ≤ t := le_trans
      (by have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity)
      (faithfulTwoLoopBetaSchedule_linear_lower_bound F hb hlo m)
    have he : t = center F b m + e m := by
      simp [t, center, faithfulTwoLoopBetaSchedule]
    have ha : 0 < 1/((m:ℝ)+1) := by positivity
    obtain ⟨u, hu, hua, hsign⟩ := interval_of_cold F (2^m*M) 0 ht ha (hc m)
    exact ⟨t, u, 0, ht, hu, by linarith [neg_le_abs (e m)], by linarith [le_abs_self (e m)], hsign⟩

/-- Exact characterization, allowing a change of positive base and intercept. -/
theorem cold_iff_signed_intervals :
    (∃ (M : ℕ) (b : ℝ) (e : ℕ → ℝ), 0 < M ∧ ColdSchedule F M b e) ↔
    (∃ (M : ℕ) (_ : NeZero M) (b : ℝ), 2 * faithfulOneLoopSlope F ≤ b ∧ Windows F M b) := by
  constructor
  · rintro ⟨M, b, e, hM, h⟩
    let _ : NeZero M := ⟨hM.ne'⟩
    exact ⟨M, inferInstance, b, h.1, windows_of_schedule F h⟩
  · rintro ⟨M, hM, b, hb, h⟩
    obtain ⟨j, e, he⟩ := schedule_of_nearby F hb (nearby_of_windows F h)
    exact ⟨_, _, e, dyadicConfBase_pos (show 0 < 16*M by have := NeZero.pos M; positivity) j, he⟩

end
end Aperanton.SignedWilsonIntervals4D
