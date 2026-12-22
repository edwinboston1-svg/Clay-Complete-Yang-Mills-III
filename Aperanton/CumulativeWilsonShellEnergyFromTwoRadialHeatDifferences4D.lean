/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FromDiffusiveWilsonRelaxationToTheEighthPowerWithoutLogLoss4D

/-!
# A simultaneous bound for the Wilson energy over all dyadic shells

Write L for the difference between the identity and the mean of the
two radial Wilson updates. Compare the radius-one conditional cube X
with L²F for any continuous F on the torus.

The sum of s⁸ times the exterior energy at radius 32s, over dyadic s
through D, costs at most six times the sum of the squared norm of F
and D⁸ times the squared norm of X - L²F. The estimate uses one F
for the whole sum. No number of scales enters the constant.

Smooth four times on the chain of conditional reflections of each
outer shell. The test keeps its pairing with X. For a pair of tests,
move all four differences onto the one at the larger radius. Each
difference there costs the inverse square of that radius. The matrix
of pairings has a summable geometric bound across the scales.
-/

namespace Aperanton.CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous raw_nonneg)
open Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
open Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
open Aperanton.FromDiffusiveWilsonRelaxationToTheEighthPowerWithoutLogLoss4D
  (avg smooth Equation avg_const avg_bound smooth_equation smooth_drop outer outer_cts
    outer_norm overlap)
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (integrable)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
variable {M r s i j n R : ℕ} [NeZero M] {β B : ℝ}
local notation "Ω" => (Link4D (cube4 M) → G₂)
variable {F H : (Link4D (cube4 M) → G₂) → ℝ}
variable {Y : ℕ → (Link4D (cube4 M) → G₂) → ℝ}

/-! ## Smoothing the reflected outer observation -/

def drive (β : ℝ) (r : ℕ) (F : Ω → ℝ) (U : Ω) := F U - step β r F U

def diff (β : ℝ) (r : ℕ) (F : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => F
  | n+1 => drive β r (diff β r F n)

theorem diff_cts (β : ℝ) (r n : ℕ) (hf : Continuous F) : Continuous (diff β r F n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.sub (step_cts β r ih)

theorem drive_swap (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (drive β r F) H = pair β F (drive β r H) := by
  unfold drive
  rw [pair_sub β hf (step_cts β r hf) hh,pair_comm β F (fun U ↦ H U - step β r H U),
    pair_sub β hh (step_cts β r hh) hf,step_swap β r hf hh,pair_comm β H,
    pair_comm β (step β r H)]

theorem twice_swap (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (diff β r F 2) H = pair β F (diff β r H 2) := by
  exact (drive_swap β r (diff_cts β r 1 hf) hh).trans
    (drive_swap β r hf (diff_cts β r 1 hh))

theorem sum_right (β : ℝ) (I : Finset ℕ) (hf : Continuous F) (hy : ∀ i, Continuous (Y i)) :
    pair β F (fun U ↦ ∑ i ∈ I, Y i U) = ∑ i ∈ I, pair β F (Y i) := by
  unfold pair
  simp only [Finset.mul_sum]
  exact integral_finsetSum I (fun i _ ↦ integrable β (hf.mul (hy i)))

def mean (s : ℕ) (Y : ℕ → Ω → ℝ) (i : ℕ) (U : Ω) :=
  (s : ℝ)⁻¹ * ∑ p ∈ Finset.range s, Y (i+p) U

omit [NeZero M] in
theorem mean_cts (s : ℕ) (hy : ∀ i, Continuous (Y i)) (i : ℕ) :
    Continuous (mean s Y i) :=
  continuous_const.mul (continuous_finsetSum _ fun p _ ↦ hy (i+p))

theorem pair_mean (β : ℝ) (s : ℕ) (hf : Continuous F) (hy : ∀ i, Continuous (Y i))
    (i : ℕ) :
    pair β F (mean s Y i) = avg s (fun j ↦ pair β F (Y j)) i := by
  unfold mean avg
  rw [pair_comm,pair_scale,pair_comm,sum_right β _ hf (Y := fun p ↦ Y (i+p))
    (fun p ↦ hy (i+p)),div_eq_inv_mul]

def test (M : ℕ) [NeZero M] (β : ℝ) (r R s : ℕ) : ℕ → ℕ → (Link4D (cube4 M) → G₂) → ℝ
  | 0 => outer M β r R
  | n+1 => fun i ↦ mean s (mean s (test M β r R s n)) (i+1)

theorem test_cts (M : ℕ) [NeZero M] (β : ℝ) (r R s n i : ℕ) :
    Continuous (test M β r R s n i) := by
  induction n generalizing i with
  | zero => exact outer_cts ..
  | succ n ih => exact mean_cts s (mean_cts s ih) _

theorem test_next (β : ℝ) (r R s n : ℕ) (hf : Continuous F) (i : ℕ) :
    pair β F (test M β r R s (n+1) i) =
      smooth s (fun j ↦ pair β F (test M β r R s n j)) i := by
  rw [test,pair_mean β _ hf (mean_cts s (test_cts M β r R s n))]
  simp_rw [pair_mean β _ hf (test_cts M β r R s n)]
  rfl

theorem test_at_source (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hd : r + 2 * (i + 2 * n * s) ≤ R) :
    pair β (shell M β r) (test M β r R s n i) = mass M β R := by
  induction n generalizing i with
  | zero => exact overlap M β hr (by omega)
  | succ n ih =>
    rw [test_next β _ _ _ _ (shell_continuous ..)]
    refine avg_const hs fun p hp ↦ avg_const hs fun q hq ↦ ih ?_
    rw [Nat.mul_succ,Nat.add_mul] at hd
    omega

theorem test_equation (β : ℝ) (r R s n : ℕ) (hf : Continuous F) :
    Equation (fun t i ↦ pair β (bathe β r F t) (test M β r R s n i)) := by
  induction n with
  | zero =>
    intro t i
    let X := bathe β r F t
    have hx := bathe_cts β r t hf
    let g := fun D ↦ pair β (reflect β D X) (outer M β r R (i+1))
    have h₁ : g (mask M r (i+1)) = pair β X (outer M β r R i) :=
      reflect_isometry β _ hx (outer_cts ..)
    have h₂ : g (mask M r (i+2)) = pair β X (outer M β r R (i+2)) :=
      reflect_swap β _ hx (outer_cts ..)
    have he := mask_sum M r (i+1) g
    rw [h₁,h₂] at he
    change 4 * pair β (step β r X) (outer M β r R (i+1)) = _
    rw [step_pair β _ hx (outer_cts ..),add_assoc]
    exact (congrArg (2 * pair β X (outer M β r R (i+1)) + ·) he).trans (add_assoc ..).symm
  | succ n ih =>
    have h (t i : ℕ) := test_next β r R s n (bathe_cts β r t hf) i
    simp_rw [h]
    exact smooth_equation ih s

theorem test_bound (β : ℝ) (hs : 1 ≤ s) (hf : Continuous F)
    (hb : ∀ i, |pair β F (outer M β r R i)| ≤ B) (n i : ℕ) :
    |pair β F (test M β r R s n i)| ≤ B := by
  induction n generalizing i with
  | zero => exact hb i
  | succ n ih =>
    rw [test_next β _ _ _ _ hf]
    exact avg_bound hs (avg_bound hs ih) (i+1)

theorem differences (β : ℝ) (hs : 1 ≤ s) (hf : Continuous F)
    (hb : ∀ i, |pair β F (outer M β r R i)| ≤ B) (n i : ℕ) :
    |pair β (diff β r F n) (test M β r R s n i)| ≤ B / ((s : ℝ) ^ 2) ^ n := by
  induction n generalizing i with
  | zero => rw [pow_zero,div_one]; exact hb i
  | succ n ih =>
    have hd := diff_cts β r n hf
    rw [diff]
    unfold drive
    rw [pair_sub β hd (step_cts β r hd) (test_cts ..),
      test_next β _ _ _ _ hd,test_next β _ _ _ _ (step_cts β r hd),pow_succ,←div_div]
    exact smooth_drop hs (test_equation β r R s n hd) 0 i ih

theorem young_pair (β : ℝ) (hf : Continuous F) (hh : Continuous H) (a b : ℝ) :
    a * b * |pair β F H| ≤ (a^2 * normSq β F + b^2 * normSq β H) / 2 := by
  have h₁ := norm_nn β (fun U ↦ a * F U - b * H U)
  have h₂ := norm_nn β (fun U ↦ a * F U + b * H U)
  rw [norm_sub β (scale_cts _ hf) (scale_cts _ hh)] at h₁
  rw [norm_add β (scale_cts _ hf) (scale_cts _ hh)] at h₂
  rw [norm_scale,norm_scale,pair_scale,pair_comm β F,pair_scale,pair_comm β H] at h₁ h₂
  rcases le_total 0 (pair β F H) with h|h
  · rw [abs_of_nonneg h]
    linarith only [h₁]
  rw [abs_of_nonpos h]
  linarith only [h₂]

theorem mixed_outer (β : ℝ) (hs : 1 ≤ s) {T t : ℕ} (ht : 1 ≤ t) (n i j : ℕ) :
    |pair β (test M β r R s n i) (outer M β r T j)| ≤
      ((s:ℝ)^8 * mass M β R + (t:ℝ)^8 * mass M β T) / 2 / ((s:ℝ)^4 * (t:ℝ)^4) := by
  rw [pair_comm]
  refine test_bound β hs (outer_cts ..) ?_ n i
  intro k
  rw [pair_comm,le_div_iff₀' (by positivity)]
  have h := young_pair β (outer_cts M β r R k) (outer_cts M β r T j) (s^4) (t^4)
  rw [outer_norm,outer_norm,←pow_mul,←pow_mul] at h
  exact h

/-! ## Quadratic bounds for sums of tests -/

def near (i j : ℕ) : ℝ := (1/2 : ℝ)^((j-i)+(i-j))

theorem near_comm (i j : ℕ) : near i j = near j i := by unfold near; rw [add_comm]

theorem near_sum (i n : ℕ) : (∑ j ∈ Finset.range n, near i j) ≤ 3 := by
  have h : (∑ j ∈ Finset.range n, near i j) ≤ 3 - (1/2 : ℝ)^i := by
    induction i generalizing n with
    | zero =>
      simp only [near,Nat.sub_zero,Nat.zero_sub,add_zero,pow_zero]
      have hh := geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1) n
      rw [hh,show ((1/2:ℝ)^n - 1) / (1/2 - 1) = 2 - 2*(1/2)^n by ring]
      linarith only [show 0 ≤ (1/2 : ℝ) ^ n by positivity]
    | succ i ih =>
      cases n with
      | zero =>
        rw [Finset.range_zero,Finset.sum_empty]
        linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := i+1)]
      | succ n =>
        rw [Finset.sum_range_succ']
        have he (j : ℕ) : near (i+1) (j+1) = near i j := by simp [near]
        simp_rw [he]
        rw [show near (i+1) 0 = (1/2 : ℝ)^(i+1) by simp [near],pow_succ]
        linarith only [ih n]
  exact h.trans (sub_le_self _ (by positivity))

theorem near_ratio (h : i ≤ j) :
    ((2:ℝ)^i)^4 / ((2:ℝ)^j)^4 ≤ near i j := by
  rw [near,Nat.sub_eq_zero_of_le h,add_zero]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pow_add,mul_pow,one_div,inv_pow,←one_div]
  have hq : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  field_simp
  exact one_le_pow₀ hq

def collect (n : ℕ) (Y : ℕ → Ω → ℝ) (U : Ω) := ∑ i ∈ Finset.range n, Y i U

omit [NeZero M] in
theorem collect_cts (n : ℕ) (hy : ∀ i, Continuous (Y i)) : Continuous (collect n Y) :=
  continuous_finsetSum _ fun i _ ↦ hy i

theorem gram_bound {e : ℕ → ℝ} (n : ℕ) (hy : ∀ i, Continuous (Y i))
    (he : ∀ i, 0 ≤ e i)
    (hp : ∀ i j, i ≤ j → j < n → |pair β (Y i) (Y j)| ≤ near i j * ((e i + e j) / 2)) :
    normSq β (collect n Y) ≤ 3 * (∑ i ∈ Finset.range n, e i) := by
  let I := Finset.range n
  have hh (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      pair β (Y i) (Y j) ≤ (near i j * e i + near j i * e j) / 2 := by
    refine (le_abs_self _).trans ?_
    rcases le_total i j with h|h
    · refine (hp i j h (Finset.mem_range.mp hj)).trans_eq ?_
      rw [near_comm j i]; ring
    rw [pair_comm]
    refine (hp j i h (Finset.mem_range.mp hi)).trans_eq ?_
    rw [near_comm j i]; ring
  have hs : normSq β (collect n Y) = ∑ i ∈ I, ∑ j ∈ I, pair β (Y i) (Y j) := by
    refine (sum_right β I (collect_cts n hy) hy).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦
      (pair_comm β _ (Y i)).trans (sum_right β I (hy i) hy)
  have h₁ : ∑ i ∈ I, ∑ j ∈ I, near i j * e i ≤ 3 * ∑ i ∈ I, e i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (near_sum i n) (he i)
  rw [hs]
  refine (Finset.sum_le_sum (fun i hi ↦ Finset.sum_le_sum (hh i hi))).trans ?_
  simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := I) (t := I) (f := fun i j ↦ near j i * e j)]
  linarith only [h₁]

/-! ## Pairings across different radii -/

def bill (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) :=
  ((2:ℝ)^k)^8 * mass M β (32 * 2^k)

theorem bill_nn (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) : 0 ≤ bill M β k :=
  mul_nonneg (by positivity) (raw_nonneg _ MeasurableSet.univ _)

def view (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) :=
  test M β 1 (32 * 2^k) (2^k) 4 0

theorem view_cts (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) : Continuous (view M β k) :=
  test_cts ..

theorem view_at_source (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) :
    pair β (shell M β 1) (view M β k) = mass M β (32 * 2^k) := by
  have h : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  exact test_at_source (n := 4) (i := 0) M β le_rfl h (by omega)

theorem view_outer (M : ℕ) [NeZero M] (β : ℝ) (i j l : ℕ) :
    |pair β (view M β i) (outer M β 1 (32 * 2^j) l)| ≤
      (bill M β i + bill M β j) / 2 / (((2:ℝ)^i)^4 * ((2:ℝ)^j)^4) := by
  have h := mixed_outer (M := M) (r := 1) (R := 32 * 2^i) (T := 32 * 2^j)
    β (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := i))
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j)) 4 0 l
  push_cast at h
  exact h

theorem cross_view (M : ℕ) [NeZero M] (β : ℝ) (i j : ℕ) :
    |pair β (diff β 1 (view M β i) 2) (diff β 1 (view M β j) 2)| ≤
      (bill M β i + bill M β j) / 2 / (((2:ℝ)^i)^4 * ((2:ℝ)^j)^4) / ((2:ℝ)^j)^8 := by
  rw [←twice_swap β 1 (diff_cts β 1 2 (view_cts ..)) (view_cts ..)]
  have h := differences β (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j))
    (view_cts M β i) (view_outer M β i j) 4 0
  rw [←pow_mul (↑(2 ^ j : ℕ) : ℝ) 2 4] at h
  push_cast at h
  exact h

def active (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) (U : Link4D (cube4 M) → G₂) :=
  ((2:ℝ)^k)^8 * diff β 1 (view M β k) 2 U

def passive (M : ℕ) [NeZero M] (β : ℝ) (D : ℝ) (k : ℕ) (U : Link4D (cube4 M) → G₂) :=
  (((2:ℝ)^k)^8 / D^4) * view M β k U

theorem active_cts (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) : Continuous (active M β k) :=
  scale_cts _ (diff_cts β 1 2 (view_cts ..))

theorem passive_cts (M : ℕ) [NeZero M] (β D : ℝ) (k : ℕ) :
    Continuous (passive M β D k) := scale_cts _ (view_cts ..)

theorem active_pair (M : ℕ) [NeZero M] (β : ℝ) (h : i ≤ j) :
    |pair β (active M β i) (active M β j)| ≤ near i j * ((bill M β i + bill M β j) / 2) := by
  have hn := add_nonneg (bill_nn M β i) (bill_nn M β j)
  unfold active
  rw [pair_scale,pair_comm,pair_scale,pair_comm,abs_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ (2^i)^8 by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ (2^j)^8 by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (near_ratio h) (div_nonneg hn (by norm_num)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cross_view M β i j)
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp

theorem passive_pair (M : ℕ) [NeZero M] (β : ℝ) (h : i ≤ j) {D : ℝ} (hd : (2 : ℝ) ^ j ≤ D) :
    |pair β (passive M β D i) (passive M β D j)| ≤
      near i j * ((bill M β i + bill M β j) / 2) := by
  have hp := lt_of_lt_of_le (show (0:ℝ) < 2^j by positivity) hd
  have hn := add_nonneg (bill_nn M β i) (bill_nn M β j)
  have hm := test_bound β (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j))
    (view_cts M β i) (view_outer M β i j) 4 0
  have h₁ := (div_le_div_of_nonneg_left
    (show 0 ≤ (bill M β i + bill M β j) / 2 / (((2:ℝ)^i)^4 * ((2:ℝ)^j)^4) by positivity)
    (by positivity) (pow_le_pow_left₀ (by positivity) hd 8))
  unfold passive
  rw [pair_scale,pair_comm,pair_scale,pair_comm,abs_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ (2^i)^8 / D^4 by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ (2^j)^8 / D^4 by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (near_ratio h) (div_nonneg hn (by norm_num)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (2^j)^8))
      (by positivity : (0:ℝ) ≤ (2^i)^8) |>.trans_eq ?_)
  · apply le_of_eq
    field_simp
  · field_simp

def residue (β : ℝ) (D : ℝ) (F : Ω → ℝ) (U : Ω) :=
  D^4 * (shell M β 1 U - diff β 1 F 2 U)

theorem residue_cts (β D : ℝ) (hf : Continuous F) : Continuous (residue β D F) :=
  scale_cts _ ((shell_continuous M β 1).sub (diff_cts β 1 2 hf))

theorem exact_bill (β : ℝ) {D : ℝ} (hd : 0 < D) (hf : Continuous F) (k : ℕ) :
    bill M β k = pair β F (active M β k) +
      pair β (residue β D F) (passive M β D k) := by
  unfold active passive residue
  rw [pair_comm β F,pair_scale,pair_comm β (diff β 1 (view M β k) 2),
    ←twice_swap β 1 hf (view_cts ..),
    pair_scale β (D^4),pair_comm β (fun U ↦ shell M β 1 U - diff β 1 F 2 U),pair_scale,
    pair_comm β (view M β k),pair_sub β (shell_continuous ..) (diff_cts β 1 2 hf)
      (view_cts ..),view_at_source]
  unfold bill
  field_simp
  ring

def cumulative (M : ℕ) [NeZero M] (β : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, bill M β i

theorem exact_sum (β : ℝ) {D : ℝ} (hd : 0 < D) (hf : Continuous F) (n : ℕ) :
    cumulative M β n = pair β F (collect n (active M β)) +
      pair β (residue β D F) (collect n (passive M β D)) := by
  unfold collect cumulative
  rw [sum_right β _ hf (active_cts M β),
    sum_right β _ (residue_cts β D hf) (passive_cts M β D),←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ ↦ exact_bill β hd hf k)

/-- One continuous function controls the sum over the entire row.
The squared error of solving the second difference equation is
charged at the largest radius. -/
theorem cumulative_bound (β : ℝ) (hf : Continuous F) {D : ℝ} (hd : 0 < D)
    (hn : ∀ j < n, (2 : ℝ) ^ j ≤ D) :
    cumulative M β n ≤ 6 * (normSq β F +
      D^8 * normSq β (fun U ↦ shell M β 1 U - diff β 1 F 2 U)) := by
  have h₁ : normSq β (collect n (active M β)) ≤ 3 * cumulative M β n :=
    gram_bound n (active_cts M β) (bill_nn M β) (fun _ _ h _ ↦ active_pair M β h)
  have h₂ : normSq β (collect n (passive M β D)) ≤ 3 * cumulative M β n :=
    gram_bound n (passive_cts M β D) (bill_nn M β)
      (fun _ j h hj ↦ passive_pair M β h (hn j hj))
  have h₃ := young_pair β hf (collect_cts n (active_cts M β)) 6 1
  have h₄ := young_pair β (residue_cts β D hf) (collect_cts n (passive_cts M β D)) 6 1
  have h₅ : normSq β (residue β D F) =
      D^8 * normSq β (fun U ↦ shell M β 1 U - diff β 1 F 2 U) := by
    unfold residue
    rw [norm_scale,←pow_mul]
  rw [h₅] at h₄
  have h₆ := le_abs_self (pair β F (collect n (active M β)))
  have h₇ := le_abs_self (pair β (residue β D F) (collect n (passive M β D)))
  linarith only [h₁,h₂,h₃,h₄,exact_sum β hd hf n,h₆,h₇]

theorem cumulative_dyadic (β : ℝ) (hf : Continuous F) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((2:ℝ)^k)^8 * mass M β (32 * 2^k)) ≤
      6 * (normSq β F + ((2:ℝ)^n)^8 *
        normSq β (fun U ↦ shell M β 1 U - diff β 1 F 2 U)) :=
  cumulative_bound β hf (by positivity : (0:ℝ) < 2^n)
    (fun j hj ↦ pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hj))

end
end Aperanton.CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D
