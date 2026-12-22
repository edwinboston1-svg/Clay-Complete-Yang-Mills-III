/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D

/-!
# The eighth power of the radius from Wilson heat relaxation

Pass from the time decay of the Wilson heat bath to spatial decay of
the second moment. The comparison has no logarithmic loss.

Reflect the outer shell alternately across the two conditional means.
Pair each reflection with the evolved inner shell. These pairings solve
the discrete heat equation and their initial data are constant up to
the separation of the shells. Two spatial averages telescope the
Laplacian to three endpoint terms. Four applications trade the fourth
power of the time in the energy estimate for the eighth power of
distance. All estimates use only finitely many times on the given torus.
-/

namespace Aperanton.FromDiffusiveWilsonRelaxationToTheEighthPowerWithoutLogLoss4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous shell_collar raw_nonneg raw_anti)
open Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
open Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D

set_option autoImplicit false
noncomputable section

/-! ## Averages -/

variable {s n l d i : ℕ} {u v : ℕ → ℝ}

def avg (s : ℕ) (u : ℕ → ℝ) (i : ℕ) :=
  (∑ p ∈ Finset.range s, u (i+p)) / (s:ℝ)

def smooth (s : ℕ) (u : ℕ → ℝ) (i : ℕ) := avg s (avg s u) (i+1)

def Equation (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ t j, 4 * f (t+1) (j+1) = 2 * f t (j+1) + f t j + f t (j+2)

theorem avg_difference (hs : 1 ≤ s) (u : ℕ → ℝ) (i : ℕ) :
    (s : ℝ) * (avg s u (i+1) - avg s u i) = u (i+s) - u i := by
  have hn : (s:ℝ) ≠ 0 := by positivity
  have hh := Finset.sum_range_sub (fun k ↦ u (i+k)) s
  simp only [Nat.add_zero] at hh
  unfold avg
  rw [←sub_div,mul_div_cancel₀ _ hn,←Finset.sum_sub_distrib]
  simpa only [show ∀ j, i+1+j = i+(j+1) from fun j ↦ by omega] using hh

theorem avg_const (hs : 1 ≤ s) {b : ℝ} (h : ∀ j < s, u (i + j) = b) :
    avg s u i = b := by
  have hn : (s:ℝ) ≠ 0 := by positivity
  unfold avg
  rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.range s, u (i+j) = b from
    fun j hj ↦ h j (Finset.mem_range.mp hj))]
  simp [mul_div_cancel_left₀ _ hn]

theorem avg_bound (hs : 1 ≤ s) {b : ℝ} (h : ∀ j, |u j| ≤ b) (i : ℕ) :
    |avg s u i| ≤ b := by
  unfold avg
  rw [abs_div,abs_of_nonneg (show 0 ≤ (s:ℝ) by positivity),div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (s := Finset.range s) (fun j _ ↦ h (i+j))).trans_eq
    (by simp [mul_comm])

theorem avg_equation {f : ℕ → ℕ → ℝ} (h : Equation f) (s : ℕ) :
    Equation (fun t ↦ avg s (f t)) := by
  intro t i
  unfold avg
  simp only [←mul_div_assoc,←add_div,Finset.mul_sum,←Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ ↦ z / s)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show i+1+j = i+j+1 by omega,show i+2+j = i+j+2 by omega]
  exact h t (i+j)

theorem smooth_equation {f : ℕ → ℕ → ℝ} (h : Equation f) (s : ℕ) :
    Equation (fun t ↦ smooth s (f t)) := by
  intro t i
  have he := avg_equation (avg_equation h s) s t (i+1)
  exact he

theorem smooth_step {f : ℕ → ℕ → ℝ} (hs : 1 ≤ s) (h : Equation f) (t i : ℕ) :
    4 * (s:ℝ)^2 * (smooth s (f t) i - smooth s (f (t+1)) i) =
      2 * f t (i+s) - f t i - f t (i+s+s) := by
  have he := avg_equation (avg_equation h s) s t i
  have h₁ := avg_difference hs (avg s (f t)) i
  have h₂ := avg_difference hs (avg s (f t)) (i+1)
  rw [show i+1+s = i+s+1 by omega] at h₂
  have h₃ := avg_difference hs (f t) i
  have h₄ := avg_difference hs (f t) (i+s)
  unfold smooth
  linear_combination -(s:ℝ)^2 * he + (s:ℝ) * h₁ - (s:ℝ) * h₂ + h₃ - h₄

theorem smooth_drop {f : ℕ → ℕ → ℝ} (hs : 1 ≤ s) (h : Equation f) (t i : ℕ)
    {B : ℝ} (hb : ∀ j, |f t j| ≤ B) :
    |smooth s (f t) i - smooth s (f (t+1)) i| ≤ B / (s:ℝ)^2 := by
  have he := smooth_step hs h t i
  have ha := abs_le.mp (hb (i+s))
  have hc := abs_le.mp (hb (i+s+s))
  have hd := abs_le.mp (hb i)
  rw [le_div_iff₀ (by positivity),mul_comm,←abs_of_nonneg (sq_nonneg (s:ℝ)),
    ←abs_mul, abs_le]
  constructor <;> linarith

theorem smooth_over_time {f : ℕ → ℕ → ℝ} (hs : 1 ≤ s) (h : Equation f)
    (t i : ℕ) {B : ℕ → ℝ} (hb : ∀ p ≤ s ^ 2, ∀ j, |f (t + p) j| ≤ B p) :
    |smooth s (f t) i| ≤ B (s^2) + (∑ p ∈ Finset.range (s^2), B p) / (s:ℝ)^2 := by
  have ht := Finset.sum_range_sub (fun p ↦ smooth s (f (t+p)) i) (s^2)
  simp only [Nat.add_zero,←Nat.add_assoc] at ht
  have hh : |smooth s (f (t+s^2)) i| ≤ B (s^2) :=
    avg_bound hs (avg_bound hs (hb _ le_rfl)) _
  have hd : |smooth s (f (t+s^2)) i - smooth s (f t) i| ≤
      (∑ p ∈ Finset.range (s^2), B p) / (s:ℝ)^2 := by
    rw [←ht,Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [abs_sub_comm]
    exact smooth_drop hs h _ _ (hb _ (Finset.mem_range.mp hp).le)
  linarith [abs_sub_abs_le_abs_sub (smooth s (f t) i) (smooth s (f (t+s^2)) i),
    abs_sub_comm (smooth s (f t) i) (smooth s (f (t+s^2)) i)]

def root (t : ℕ) := Real.sqrt ((t:ℝ)+1)

theorem root_pos (t : ℕ) : 0 < root t := by unfold root; positivity

theorem root_mono : Monotone root := by
  intro a b h
  unfold root
  exact Real.sqrt_le_sqrt (by gcongr)

theorem root_prev (k : ℕ) :
    1 / root k ≤ 2 * (Real.sqrt ((k:ℝ)+1) - Real.sqrt k) := by
  have hh := Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
  have he := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  rw [div_le_iff₀ (root_pos k)]
  unfold root
  nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt k)]

theorem root_sum (s : ℕ) :
    ∑ p ∈ Finset.range (s^2), 1 / root p ≤ 2*(s:ℝ) := by
  have he := Finset.sum_le_sum (s := Finset.range (s^2)) (fun k _ ↦ root_prev k)
  rw [←Finset.mul_sum] at he
  have h := Finset.sum_range_sub (fun i ↦ Real.sqrt (i:ℝ)) (s^2)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero,
    Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg s)] at h
  exact he.trans_eq (congrArg (2 * ·) h)

theorem root_horizon (s : ℕ) : (s:ℝ) ≤ root (s^2) := by
  have h := Real.sqrt_le_sqrt (show (s:ℝ)^2 ≤ ((s^2:ℕ):ℝ)+1 by push_cast; linarith)
  rwa [Real.sqrt_sq (Nat.cast_nonneg s)] at h

def Bound (s l : ℕ) (A : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ t ≤ l * s^2, ∀ i, root t ^ l * |f t i| ≤ A

theorem scale_step {f : ℕ → ℕ → ℝ} {A : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ A)
    (he : Equation f) (hb : Bound s (l + 1) A f) :
    Bound s l (3*A/s) (fun t ↦ smooth s (f t)) := by
  intro t ht i
  have hsp : 0 < (s:ℝ) := by positivity
  have htp : 0 < root t ^ l := pow_pos (root_pos t) l
  let C := A / root t ^ l
  have hc : 0 ≤ C := div_nonneg ha htp.le
  have h (p : ℕ) (hp : p ≤ s^2) (j : ℕ) : |f (t+p) j| ≤ C / root p := by
    have hh := hb (t+p) (by rw [Nat.add_mul,one_mul]; omega) j
    have hx : root t ^ l * root p ≤ root (t+p) ^ (l+1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (root_pos t).le (root_mono (by omega)) _)
        (root_mono (by omega)) (root_pos p).le (pow_pos (root_pos _) _).le
    unfold C
    rw [le_div_iff₀ (root_pos p),le_div_iff₀ htp]
    exact (show |f (t+p) j| * root p * root t ^ l = root t ^ l * root p * |f (t+p) j|
      by ring).le.trans ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans hh)
  have h₁ : C / root (s^2) ≤ C / s :=
    div_le_div_of_nonneg_left hc hsp (root_horizon s)
  have h₂ : (∑ p ∈ Finset.range (s^2), C / root p) ≤ C * (2*s) := by
    simpa only [Finset.mul_sum,mul_one_div] using mul_le_mul_of_nonneg_left (root_sum s) hc
  have hx := (smooth_over_time hs he t i (B := fun p ↦ C / root p) h).trans
    (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (sq_nonneg (s:ℝ))))
  apply (mul_le_mul_of_nonneg_left hx htp.le).trans_eq
  unfold C
  field_simp
  ring

theorem scale_bound {f : ℕ → ℕ → ℝ} {A b : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ A)
    (he : Equation f) (hb : Bound s l A f) (hi : ∀ j ≤ 2 * l * s, f 0 j = b) :
    (s : ℝ)^l * |b| ≤ 3^l * A := by
  induction l generalizing A f with
  | zero =>
    have hx := hb 0 (by omega) 0
    simpa only [pow_zero,one_mul,hi 0 (by omega)] using hx
  | succ l ih =>
    have h₀ : ∀ j ≤ 2*l*s, smooth s (f 0) j = b := by
      intro j hj
      refine avg_const hs fun p hp ↦ avg_const hs fun q hq ↦ hi _ ?_
      rw [Nat.mul_succ,Nat.add_mul]
      omega
    have hx := ih (show 0 ≤ 3*A/s by positivity) (smooth_equation he s)
      (scale_step hs ha he hb) h₀
    have hsp : 0 < (s:ℝ) := by positivity
    rw [←mul_div_assoc,le_div_iff₀ hsp] at hx
    rw [pow_succ,pow_succ]
    linarith

theorem fourth_power {f : ℕ → ℕ → ℝ} {A b : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ A)
    (he : Equation f) (hb : ∀ t ≤ 4 * s ^ 2, ∀ i, ((t : ℝ) + 1) ^ 2 * |f t i| ≤ A)
    (hi : ∀ j ≤ 8 * s, f 0 j = b) :
    (s:ℝ)^4 * |b| ≤ 81 * A := by
  have h : Bound s 4 A f := by
    intro t ht j
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    unfold root
    rw [Real.sq_sqrt (by positivity)]
    exact hb t ht j
  simpa only [show (3:ℝ)^4 = 81 by norm_num] using scale_bound hs ha he h hi

/-! ## Pairing the outer reflections with the evolving inner shell -/

local notation "G₂" => SU2Group
variable {M r R : ℕ} [NeZero M] {β : ℝ}
local notation "Ω" => (Link4D (cube4 M) → G₂)

def outer (M : ℕ) [NeZero M] (β : ℝ) (r R : ℕ) : ℕ → (Link4D (cube4 M) → G₂) → ℝ
  | 0 => shell M β R
  | i+1 => reflect β (mask M r (i+1)) (outer M β r R i)

theorem outer_cts (M : ℕ) [NeZero M] (β : ℝ) (r R i : ℕ) :
    Continuous (outer M β r R i) := by
  induction i with
  | zero => exact shell_continuous ..
  | succ i ih => exact reflect_cts β _ ih

theorem outer_norm (M : ℕ) [NeZero M] (β : ℝ) (r R i : ℕ) :
    normSq β (outer M β r R i) = mass M β R := by
  induction i with
  | zero => exact shell_norm ..
  | succ i ih => rw [outer,reflect_norm β _ (outer_cts ..),ih]

theorem reverse_odd (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) (R i j : ℕ)
    (h : (i + j) % 2 = 1) :
    pair β (wave M β r i) (outer M β r R j) =
      pair β (wave M β r (i+j)) (shell M β R) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have hm : mask M r (j+1) = mask M r (i+1) := by
      funext e
      unfold mask
      rw [show (j+1)%2 = (i+1)%2 by omega]
    rw [outer,hm,←wave_right β hr i (outer_cts ..),ih (i+1) (by omega),
      show i+1+j = i+(j+1) by omega]

theorem overlap (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) (h : r + 2 * i ≤ R) :
    pair β (shell M β r) (outer M β r R i) = mass M β R := by
  change pair β (wave M β r 0) (outer M β r R i) = _
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi
  · cases i with
    | zero => exact wave_outer M β h
    | succ i =>
      have hm : mask M r (i+1) = mask M r 0 := by
        funext e
        simp only [mask,hi,Nat.zero_mod]
      rw [outer,hm,wave_start β hr (outer_cts ..),reverse_odd M β hr _ 0 i (by omega)]
      exact wave_outer M β (by omega)
  · rw [reverse_odd M β hr _ 0 i (by omega)]
    exact wave_outer M β (by omega)

def reading (M : ℕ) [NeZero M] (β : ℝ) (r R t i : ℕ) :=
  pair β (bathe β r (shell M β r) t) (outer M β r R i)

theorem heat_equation (M : ℕ) [NeZero M] (β : ℝ) (r R : ℕ) :
    Equation (reading M β r R) := by
  intro t i
  let F := bathe β r (shell M β r) t
  have hf := bathe_cts β r t (shell_continuous M β r)
  let g := fun D ↦ pair β (reflect β D F) (outer M β r R (i+1))
  have h₁ : g (mask M r (i+1)) = pair β F (outer M β r R i) :=
    reflect_isometry β _ hf (outer_cts ..)
  have h₂ : g (mask M r (i+2)) = pair β F (outer M β r R (i+2)) :=
    reflect_swap β _ hf (outer_cts ..)
  have he := mask_sum M r (i+1) g
  rw [h₁,h₂] at he
  change 4 * pair β (step β r F) (outer M β r R (i+1)) = _
  rw [step_pair β _ hf (outer_cts ..),add_assoc]
  exact (congrArg (2 * pair β F (outer M β r R (i+1)) + ·) he).trans (add_assoc ..).symm

theorem square_pair {F H : (Link4D (cube4 M) → G₂) → ℝ}
    (hf : Continuous F) (hh : Continuous H) (hp : 0 < normSq β H) :
    pair β F H ^ 2 ≤ normSq β F * normSq β H := by
  let a := pair β F H
  let b := normSq β H
  have h := norm_nn β (fun U ↦ b * F U - a * H U)
  rw [norm_sub β (scale_cts b hf) (scale_cts a hh),norm_scale,norm_scale,
    pair_scale,pair_comm β F,pair_scale,pair_comm β H] at h
  apply le_of_mul_le_mul_left _ hp
  unfold a b at h
  linarith only [h]

theorem reading_bound {B : ℝ} (h : 0 ≤ B) (hp : 0 < mass M β R)
    (ht : ((n : ℝ) + 1) ^ 4 * heatEnergy M β r n ≤ B) (i : ℕ) :
    ((n:ℝ)+1)^2 * |reading M β r R n i| ≤ Real.sqrt (B * mass M β R) := by
  have hh := square_pair (bathe_cts β r n (shell_continuous M β r)) (outer_cts M β r R i)
    (β := β) (by rw [outer_norm]; exact hp)
  rw [outer_norm] at hh
  apply (Real.le_sqrt (by positivity) (mul_nonneg h hp.le)).2
  rw [mul_pow,sq_abs,←pow_mul]
  unfold reading
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right ht hp.le)

/-- Every separation of at least 16s. Only the first 4s² steps of a single
heat bath on the inner shell enter the bound. -/
theorem eighth_power {B : ℝ} (hb : 0 ≤ B) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : r + 16 * s ≤ R)
    (ht : ∀ t ≤ 4 * s ^ 2, ((t : ℝ) + 1) ^ 4 * heatEnergy M β r t ≤ B) :
    (s:ℝ)^8 * mass M β R ≤ 6561 * B := by
  have h₀ : 0 ≤ mass M β R := raw_nonneg β MeasurableSet.univ _
  rcases h₀.eq_or_lt with hz|hp
  · rw [←hz,mul_zero]
    positivity
  have he (j : ℕ) (hj : j ≤ 8*s) : reading M β r R 0 j = mass M β R :=
    overlap M β hr (by omega)
  have ha := fourth_power hs (Real.sqrt_nonneg _) (heat_equation M β r R)
    (fun t h ↦ reading_bound hb hp (ht t h)) he
  rw [abs_of_pos hp] at ha
  have hh := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hb hp.le),←pow_mul] at hh
  apply le_of_mul_le_mul_right _ hp
  rw [show (4:ℕ)*2 = 8 from rfl] at hh
  linarith only [hh]

def peak (M : ℕ) [NeZero M] (β : ℝ) (r s : ℕ) :=
  (Finset.range (4*s^2 + 1)).sup' (by simp) fun t ↦ ((t:ℝ)+1)^4 * heatEnergy M β r t

theorem peak_ge (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (hn : n ≤ 4 * s ^ 2) :
    ((n:ℝ)+1)^4 * heatEnergy M β r n ≤ peak M β r s :=
  Finset.le_sup' (fun t : ℕ ↦ ((t:ℝ)+1)^4 * heatEnergy M β r t)
    (Finset.mem_range.mpr (show n < 4*s^2+1 by omega))

theorem peak_nn (M : ℕ) [NeZero M] (β : ℝ) (r s : ℕ) : 0 ≤ peak M β r s :=
  le_trans (mul_nonneg (by positivity) (norm_nn β _))
    (peak_ge M β r (show 0 ≤ 4*s^2 by omega))

/-- A fixed starting radius for all later measurements. -/
theorem all_radii (M : ℕ) [NeZero M] (β : ℝ) (hR : 32 ≤ R) :
    (R:ℝ)^8 * mass M β R ≤ (32:ℝ)^8 * 6561 * peak M β 1 ((R-1)/16) := by
  let t := (R-1)/16
  have ht : 1 ≤ t := by unfold t; omega
  have h : R ≤ 32*t := by unfold t; omega
  have h' : (R:ℝ) ≤ 32*(t:ℝ) := by exact_mod_cast h
  have he := eighth_power (peak_nn M β 1 t) ht le_rfl (show 1+16*t ≤ R by unfold t; omega)
    (fun i hi ↦ peak_ge M β 1 hi)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 8)
    (show 0 ≤ mass M β R from raw_nonneg β MeasurableSet.univ R)).trans
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end Aperanton.FromDiffusiveWilsonRelaxationToTheEighthPowerWithoutLogLoss4D
