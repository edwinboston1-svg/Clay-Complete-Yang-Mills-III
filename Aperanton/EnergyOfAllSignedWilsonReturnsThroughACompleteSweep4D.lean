/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D

/-!
# Energy of the signed returns to every link

The full grouped norm for r sweeps equals the variance lost in one
sweep of the sum of the r incoming observables. This identity keeps
all cross terms between repeated visits. A minorization estimate on
the normalized Gibbs law bounds the squared norm uniformly in r.
The constant contains the number of links and the density ratio.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonReturnEnergy
open MeasureTheory Finset
open Aperanton.Measure
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.WilsonPropagation (hit)
open Aperanton.WilsonPairedSweeps (paired_hit)
open Aperanton.WilsonSignedReturns (collected charge)

section Energy
variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
  (W : (S → G) → ℝ)

local notation "Y" => (S → G) → ℝ
local notation "P" => (Measure.condExp μ W)
local notation "R" => (Measure.sweep μ W)
local notation "C" => (gibbsCov μ W)
local notation "E" => (Measure.gibbs μ W)
local notation "A" => (Finset.toList (univ : Finset S))
local notation "X" => (collected μ W)

/-- Sum of the inputs before the first r complete sweeps. -/
def incoming (f : Y) (r : ℕ) : Y :=
  fun ω ↦ ∑ i ∈ range r, R (fullSweeps S i) f ω

variable {W} {m M : ℝ} (hw : Measure.Weight W m M) {f g : (S → G) → ℝ} {K J : ℝ}
  (hf : Measure.Obs f K) (hg : Measure.Obs g J)

omit [Fintype S] [IsProbabilityMeasure μ] [Nonempty G] in
private lemma absent (H : List S) (a : S) (h : a ∉ H) (f : Y) (ω : S → G) :
    X H f a ω = 0 := by
  induction H generalizing f with
  | nil => rfl
  | cons e H ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [collected, ite_eq_right h.1, ih h.2, zero_add]

include hw hf in
theorem once (H : List S) (h : H.Nodup) :
    ∑ a, charge μ W H f a = C f f - C (R H f) (R H f) := by
  induction H generalizing f with
  | nil => simp [charge, collected, Measure.gibbs_zero_fun, Measure.sweep]
  | cons e H ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp h
    have hi (a : S) : charge μ W (e :: H) f a =
        (if a = e then hit μ W e f f else 0) + charge μ W H (P e f) a := by
      by_cases ha : a = e
      · subst a
        simp only [charge, collected, absent μ H e he, ite_true, add_zero, hit, sq,
          mul_zero, Measure.gibbs_zero_fun]
      · simp only [charge, collected, ite_eq_right ha, zero_add]
    rw [sum_congr rfl (fun a _ ↦ hi a), sum_add_distrib,
      ih (Measure.condExp_obs hw e hf) ht, Measure.sweep]
    simp only [sum_ite_eq', mem_univ, ite_true, paired_hit μ hw hf hf, sub_add_sub_cancel]

omit [Fintype S] in
include hw hf hg in
private lemma add [Finite S] (H : List S) (a : S) (ω : S → G) :
    X H (fun U ↦ f U + g U) a ω = X H f a ω + X H g a ω := by
  let _ := Fintype.ofFinite S
  induction H generalizing f g with
  | nil => simp [collected]
  | cons e H ih =>
    have hp : P e (fun U ↦ f U + g U) = fun U ↦ P e f U + P e g U := by
      funext U
      have hu := condExp_sub_obs (μ := μ) hw e (obs_add hf hg) hg U
      simp only [add_sub_cancel_right] at hu
      exact (eq_sub_iff_add_eq.mp hu).symm
    simp only [collected, hp]
    rw [ih (Measure.condExp_obs (μ := μ) hw e hf) (Measure.condExp_obs (μ := μ) hw e hg)]
    split <;> ring

omit [Fintype S] [IsProbabilityMeasure μ] [Nonempty G] in
private lemma append (H B : List S) (f : Y) (a : S) (ω : S → G) :
    X (H ++ B) f a ω = X H f a ω + X B (R H f) a ω := by
  induction H generalizing f with
  | nil => simp [collected, Measure.sweep]
  | cons e H ih => simp only [List.cons_append, collected, Measure.sweep, ih, add_assoc]

omit [DecidableEq S] in
private lemma rounds (n : ℕ) :
    fullSweeps S (n + 1) = fullSweeps S n ++ A := by
  induction n with
  | zero => simp [fullSweeps]
  | succ n ih =>
    change A ++ fullSweeps S (n + 1) = (A ++ fullSweeps S n) ++ A
    rw [ih, List.append_assoc]

include hw hf in
private lemma inputs (r : ℕ) : ∃ B, Measure.Obs (incoming μ W f r) B :=
  ⟨_, obs_finset_sum (range r) fun i _ ↦ Measure.sweep_obs hw (fullSweeps S i) hf⟩

include hw hf in
theorem all_returns (r : ℕ) :
    X (fullSweeps S r) f = X A (incoming μ W f r) := by
  induction r with
  | zero =>
    have hz (H : List S) (a : S) (ω : S → G) : X H (fun _ ↦ 0) a ω = 0 := by
      have h := add μ hw (obs_const 0) (obs_const 0) H a ω
      simp only [zero_add] at h
      exact (add_left_cancel ((add_zero _).trans h)).symm
    funext a ω
    have he : incoming μ W f 0 = fun _ ↦ 0 := by
      funext U
      simp [incoming]
    rw [he]
    exact (hz A a ω).symm
  | succ r ih =>
    obtain ⟨B,hB⟩ := inputs μ hw hf r
    funext a ω
    rw [rounds, append, ih]
    have ht : incoming μ W f (r + 1) =
        fun U ↦ incoming μ W f r U + R (fullSweeps S r) f U := by
      funext U
      exact sum_range_succ (fun i ↦ R (fullSweeps S i) f U) r
    rw [ht, add μ hw hB (Measure.sweep_obs (μ := μ) hw (fullSweeps S r) hf)]

include hw hf in
theorem energy (r : ℕ) :
    let Z := incoming μ W f r
    ∑ a, charge μ W (fullSweeps S r) f a = C Z Z - C (R A Z) (R A Z) := by
  obtain ⟨B,hB⟩ := inputs μ hw hf r
  unfold charge
  rw [all_returns μ hw hf r]
  exact once μ hw hB A (nodup_toList _)

include hw hf in
theorem uniform_in_rounds (r : ℕ) (B : Finset S) :
    ∑ a ∈ B, charge μ W (fullSweeps S r) f a ≤
      (2 * K / (m / M) ^ (univ : Finset S).toList.length) ^ 2 := by
  let Z := incoming μ W f r
  let q := 1 - (m / M) ^ (univ : Finset S).toList.length
  let ω : S → G := fun _ ↦ Classical.arbitrary G
  have hM : 0 < M := (hw.pos ω).trans_le (hw.hi ω)
  have h₀ : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (div_nonneg hw.mpos.le hM.le)
    ((div_le_one hM).mpr ((hw.lo ω).trans (hw.hi ω))))
  have h₁ : q < 1 := sub_lt_self _ (pow_pos (div_pos hw.mpos hM) _)
  obtain ⟨D,hZ⟩ := inputs μ hw hf r
  have hm : E Z = ∑ _i ∈ range r, E f := by
    refine (gibbs_finset_sum (μ := μ) (range r) hw
      (fun i _ ↦ Measure.sweep_obs (μ := μ) hw (fullSweeps S i) hf)).trans ?_
    exact sum_congr rfl fun _ _ ↦ Measure.gibbs_sweep hw _ hf
  have hb (U : S → G) : |Z U - E Z| ≤ 2 * K / (m / M) ^ (univ : Finset S).toList.length := by
    rw [hm]
    unfold Z incoming
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
      abs_sweep_fullSweeps_sub_gibbs_le (μ := μ) hw hf i U).trans ?_)
    change ∑ i ∈ range r, q ^ i * (2 * K) ≤ _
    rw [← sum_mul]
    have hk := mul_le_mul_of_nonneg_right
      ((summable_geometric_of_lt_one h₀ h₁).sum_le_tsum (range r) (fun i _ ↦ pow_nonneg h₀ i))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hf.nonneg_K)
    rw [tsum_geometric_of_lt_one h₀ h₁] at hk
    simpa only [q, sub_sub_cancel, div_eq_mul_inv, mul_comm] using hk
  have hsub : ∑ a ∈ B, charge μ W (fullSweeps S r) f a ≤
      ∑ a, charge μ W (fullSweeps S r) f a := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ B)
    intro a _ _
    unfold charge
    rw [all_returns μ hw hf]
    unfold Measure.gibbs
    exact div_nonneg (integral_nonneg (fun V ↦ mul_nonneg (hw.pos V).le (sq_nonneg _)))
      (Measure.integral_W_pos hw).le
  apply hsub.trans
  rw [energy μ hw hf]
  have hs := Measure.sweep_obs (μ := μ) hw A hZ
  have hn : 0 ≤ C (R A Z) (R A Z) :=
    gibbs_nonneg hw (obs_mul (obs_sub hs (obs_const _)) (obs_sub hs (obs_const _)))
      (fun _ ↦ mul_self_nonneg _)
  refine (sub_le_self _ hn).trans (Measure.gibbs_le_of_le hw
    (obs_mul (obs_sub hZ (obs_const (E Z))) (obs_sub hZ (obs_const (E Z)))) _ ?_)
  intro U
  change (Z U - E Z) * (Z U - E Z) ≤ _
  rw [← sq, ← sq_abs (Z U - E Z)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb U) 2

end Energy
end Aperanton.WilsonReturnEnergy
