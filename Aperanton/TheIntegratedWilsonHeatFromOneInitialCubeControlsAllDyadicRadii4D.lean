/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D

/-!
# Integrated Wilson relaxation at radius one

Let H be the average of the two conditional resampling steps and X
the centred cube predicted at radius one. For T equal to the square
of the largest dyadic scale D, take the sum of H^(i+j) X over the
square 0 ≤ i,j < 2T. Applying two differences gives the initial
signal minus an explicit remainder at times 2T and 4T.

All return pairings are nonnegative and decrease with time. The
part of the sum with both indices less than T pays for that
remainder even after multiplying its squared norm by D^8.
This gives a bound for all the dyadic radii together using one
integrated signal on the original torus.
-/

namespace Aperanton.TheIntegratedWilsonHeatFromOneInitialCubeControlsAllDyadicRadii4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (shell shell_continuous)
open Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
open Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
open Aperanton.CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D
  (diff drive drive_swap diff_cts twice_swap collect collect_cts sum_right cumulative_bound
    cumulative bill young_pair)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
variable {M r n i j k t : ℕ} [NeZero M] {β : ℝ}
local notation "Ω" => (Link4D (cube4 M) → G₂)
variable {F H : (Link4D (cube4 M) → G₂) → ℝ}

theorem update_diagonal (β : ℝ) (D : Link4D (cube4 M) → Prop) (hf : Continuous F) :
    pair β (update β D F) F = normSq β (update β D F) := by
  rw [pair_comm]
  exact (projection β D hf (update_cts β D hf) (fixed_update β D F)).symm

theorem step_diagonal (β : ℝ) (r : ℕ) (hf : Continuous F) :
    pair β (step β r F) F =
      (normSq β (update β (mask M r 0) F) + normSq β (update β (mask M r 1) F))/2 := by
  unfold step
  rw [pair_scale,pair_add β (update_cts β _ hf) (update_cts β _ hf) hf,
    update_diagonal β _ hf,update_diagonal β _ hf]
  ring

theorem step_between (β : ℝ) (r : ℕ) (hf : Continuous F) :
    normSq β (step β r F) ≤ pair β (step β r F) F ∧
    pair β (step β r F) F ≤ normSq β F := by
  have hd (D : Link4D (cube4 M) → Prop) : normSq β (update β D F) ≤ normSq β F := by
    have h := norm_nn β (fun U ↦ update β D F U - F U)
    rw [norm_sub β (update_cts β _ hf) hf,update_diagonal β _ hf] at h
    linarith only [h]
  rw [step_diagonal β r hf]
  constructor
  · have h := norm_nn β (fun U ↦ update β (mask M r 0) F U - update β (mask M r 1) F U)
    rw [norm_sub β (update_cts β _ hf) (update_cts β _ hf)] at h
    unfold step
    rw [norm_scale,norm_add β (update_cts β _ hf) (update_cts β _ hf)]
    linarith only [h]
  linarith only [hd (mask M r 0),hd (mask M r 1)]

def back (β : ℝ) (r : ℕ) (F : Ω → ℝ) (k : ℕ) := pair β F (bathe β r F k)

theorem bathe_add (β : ℝ) (r : ℕ) (F : Ω → ℝ) (i j : ℕ) :
    bathe β r (bathe β r F i) j = bathe β r F (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [bathe,ih,←Nat.add_assoc,bathe]

theorem back_add (β : ℝ) (r : ℕ) (hf : Continuous F) (i j : ℕ) :
    back β r F (i + j) = pair β (bathe β r F i) (bathe β r F j) := by
  rw [back,bathe_swap β r i hf (bathe_cts β r j hf),bathe_add,Nat.add_comm]

theorem back_even (β : ℝ) (r : ℕ) (hf : Continuous F) (i : ℕ) :
    back β r F (2*i) = normSq β (bathe β r F i) := by
  rw [two_mul,back_add β r hf]
  rfl

theorem back_odd (β : ℝ) (r : ℕ) (hf : Continuous F) (i : ℕ) :
    back β r F (2*i+1) = pair β (step β r (bathe β r F i)) (bathe β r F i) := by
  rw [show 2*i+1 = (i+1)+i by omega,back_add β r hf,bathe]

theorem back_nonneg (β : ℝ) (r : ℕ) (hf : Continuous F) (k : ℕ) : 0 ≤ back β r F k := by
  rcases Nat.even_or_odd' k with ⟨i,h|h⟩
  · rw [h,back_even β r hf]
    exact norm_nn ..
  rw [h,back_odd β r hf]
  exact (norm_nn _ _).trans (step_between β r (bathe_cts β r i hf)).1

theorem back_anti (β : ℝ) (r : ℕ) (hf : Continuous F) : Antitone (back β r F) := by
  apply antitone_nat_of_succ_le
  intro k
  rcases Nat.even_or_odd' k with ⟨i,h|h⟩
  · rw [h,back_odd β r hf,back_even β r hf]
    exact (step_between β r (bathe_cts β r i hf)).2
  rw [h,show 2*i+1+1 = 2*(i+1) by omega,back_even β r hf,back_odd β r hf,bathe]
  exact (step_between β r (bathe_cts β r i hf)).1

/-! ## Integration in two time variables -/

def potential (β : ℝ) (r : ℕ) (F : Ω → ℝ) (n : ℕ) :=
  collect n fun i ↦ collect n fun j ↦ bathe β r F (i+j)

theorem potential_cts (β : ℝ) (r n : ℕ) (hf : Continuous F) :
    Continuous (potential β r F n) :=
  collect_cts n fun i ↦ collect_cts n fun j ↦ bathe_cts β r (i+j) hf

theorem potential_pair (β : ℝ) (r n : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (potential β r F n) H =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, pair β (bathe β r F (i+j)) H := by
  rw [pair_comm]
  refine (sum_right β (Finset.range n) hh
    (Y := fun i ↦ collect n fun j ↦ bathe β r F (i+j))
    (fun i ↦ collect_cts n fun j ↦ bathe_cts β r (i+j) hf)).trans ?_
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  unfold collect
  rw [sum_right β _ hh (Y := fun j ↦ bathe β r F (i+j))
    (fun j ↦ bathe_cts β r (i+j) hf)]
  exact Finset.sum_congr rfl fun j _ ↦ pair_comm β _ _

theorem corner (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ((f (i+j) - f (i+j+1)) - (f (i+j+1) - f (i+j+1+1)))) =
      f 0 - 2 * f n + f (2*n) := by
  let g (k : ℕ) := f k - f (k+1)
  have h (u : ℕ → ℝ) (i : ℕ) :
      (∑ j ∈ Finset.range n, (u (i+j) - u (i+j+1))) = u i - u (i+n) := by
    simpa only [Nat.add_zero,Nat.add_assoc] using
      Finset.sum_range_sub' (fun j ↦ u (i+j)) n
  change (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (g (i+j) - g (i+j+1))) = _
  simp_rw [h g]
  rw [Finset.sum_sub_distrib]
  have h₁ : (∑ i ∈ Finset.range n, g i) = f 0 - f n := by
    simpa only [Nat.zero_add] using h f 0
  have h₂ : (∑ i ∈ Finset.range n, g (i+n)) = f n - f (2*n) := by
    simp_rw [Nat.add_comm _ n]
    rw [two_mul]
    exact h f n
  rw [h₁,h₂]
  ring

theorem drive_pair (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) (i : ℕ) :
    pair β (bathe β r F i) (drive β r H) =
      pair β (bathe β r F i) H - pair β (bathe β r F (i+1)) H := by
  rw [←drive_swap β r (bathe_cts β r i hf) hh]
  unfold drive
  rw [pair_sub β (bathe_cts β r i hf) (step_cts β r (bathe_cts β r i hf)) hh,bathe]

theorem remaining_pair (β : ℝ) (r n : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (fun U ↦ F U - diff β r (potential β r F n) 2 U) H =
      2 * pair β (bathe β r F n) H - pair β (bathe β r F (2*n)) H := by
  have ht : Continuous (drive β r H) := diff_cts β r 1 hh
  rw [pair_sub β hf (diff_cts β r 2 (potential_cts β r n hf)) hh,
    twice_swap β r (potential_cts β r n hf) hh,
    potential_pair β r n hf (diff_cts β r 2 hh)]
  rw [show diff β r H 2 = drive β r (drive β r H) from rfl]
  simp_rw [drive_pair β r hf ht,drive_pair β r hf hh]
  have hc := corner (fun j ↦ pair β (bathe β r F j) H) n
  rw [hc,bathe]
  ring

/-! ## A positive bound paid by the same field -/

theorem remaining_energy (β : ℝ) (r n : ℕ) (hf : Continuous F) :
    normSq β (fun U ↦ F U - diff β r (potential β r F n) 2 U) ≤
      4 * normSq β (bathe β r F n) := by
  let Z := fun U ↦ F U - diff β r (potential β r F n) 2 U
  let X := fun U ↦ 2 * bathe β r F n U - bathe β r F (2*n) U
  have hz : Continuous Z := hf.sub (diff_cts β r 2 (potential_cts β r n hf))
  have hx : Continuous X :=
    (scale_cts _ (bathe_cts β r n hf)).sub (bathe_cts β r (2*n) hf)
  have he {Y : Ω → ℝ} (hy : Continuous Y) : pair β Z Y = pair β X Y := by
    unfold Z X
    rw [remaining_pair β r n hf hy,
      pair_sub β (scale_cts _ (bathe_cts β r n hf)) (bathe_cts β r (2*n) hf) hy,pair_scale]
  have he' : normSq β Z = normSq β X := by
    rw [normSq,he hz,pair_comm,he hx]
    rfl
  rw [he']
  unfold X
  rw [norm_sub β (scale_cts _ (bathe_cts β r n hf)) (bathe_cts β r (2*n) hf),
    norm_scale,pair_scale,←back_add β r hf,←back_even β r hf (2*n)]
  linarith only [back_anti β r hf (show n + 2*n ≤ 2 * (2*n) by omega),
    back_nonneg β r hf (n + 2*n)]

theorem against_return (β : ℝ) (r t : ℕ) (hf : Continuous F) :
    (t : ℝ)^2 * normSq β (bathe β r F (2*t)) ≤
      pair β (potential β r F (2*t)) (bathe β r F (2*t)) := by
  rw [potential_pair β r (2*t) hf (bathe_cts β r (2*t) hf)]
  let I := Finset.range t
  have hi : I ⊆ Finset.range (2*t) := Finset.range_mono (by omega)
  have hn (i j : ℕ) : 0 ≤ pair β (bathe β r F (i+j)) (bathe β r F (2*t)) := by
    rw [←back_add β r hf]
    exact back_nonneg β r hf _
  have h (i : ℕ) (h₁ : i ∈ I) (j : ℕ) (h₂ : j ∈ I) :
      normSq β (bathe β r F (2*t)) ≤ pair β (bathe β r F (i+j)) (bathe β r F (2*t)) := by
    rw [←back_even β r hf,←back_add β r hf]
    have hi' : i < t := Finset.mem_range.mp h₁
    have hj' : j < t := Finset.mem_range.mp h₂
    exact back_anti β r hf (by omega)
  have hs := Finset.sum_le_sum (s := I) fun i h₁ ↦
    Finset.sum_le_sum (s := I) (h i h₁)
  refine le_trans ?_ (hs.trans ?_)
  · simp only [I,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun i _ _ ↦ Finset.sum_nonneg (fun j _ ↦ hn i j)))
  exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun j _ _ ↦ hn i j))

theorem tail_paid (β : ℝ) (r t : ℕ) (hf : Continuous F) :
    (t : ℝ)^4 * normSq β (bathe β r F (2*t)) ≤ normSq β (potential β r F (2*t)) := by
  have hy := against_return β r t hf
  have hz := norm_nn β (fun U ↦ potential β r F (2*t) U -
    (t:ℝ)^2 * bathe β r F (2*t) U)
  rw [norm_sub β (potential_cts β r (2*t) hf) (scale_cts _ (bathe_cts β r (2*t) hf)),
    norm_scale,pair_comm,pair_scale,pair_comm] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left hy (sq_nonneg (t:ℝ))]

def response (M : ℕ) [NeZero M] (β : ℝ) (D : ℕ) :=
  potential β 1 (shell M β 1) (2 * D^2)

theorem accumulated (M : ℕ) [NeZero M] (β : ℝ) {D n : ℕ} (hD : 1 ≤ D)
    (hn : ∀ j < n, 2 ^ j ≤ D) :
    cumulative M β n ≤ 30 * normSq β (response M β D) := by
  have hs := shell_continuous M β 1
  have hp := potential_cts β 1 (2 * D^2) hs
  have h₁ := cumulative_bound β hp (by positivity : (0:ℝ) < D)
    (n := n) (fun j hj ↦ by exact_mod_cast hn j hj)
  have h₂ := mul_le_mul_of_nonneg_left (remaining_energy β 1 (2 * D^2) hs)
    (show 0 ≤ (D:ℝ)^8 by positivity)
  have h₃ := tail_paid β 1 (D^2) hs
  rw [Nat.cast_pow,←pow_mul,show (2:ℕ)*4 = 8 by decide] at h₃
  unfold response
  linarith only [h₁,h₂,h₃]

theorem dyadic (M : ℕ) [NeZero M] (β : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((2:ℝ)^k)^8 * mass M β (32 * 2^k)) ≤
      30 * normSq β (response M β (2^n)) :=
  accumulated M β (n := n+1) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
    (fun _ hj ↦ Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hj))

theorem response_square (M : ℕ) [NeZero M] (β : ℝ) (D : ℕ) :
    let I := Finset.range (2 * D^2)
    normSq β (response M β D) = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
      back β 1 (shell M β 1) ((i+j)+(k+l)) := by
  intro I
  have hs := shell_continuous M β 1
  unfold response normSq
  rw [potential_pair β 1 _ hs (potential_cts β 1 _ hs)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pair_comm,potential_pair β 1 _ hs (bathe_cts β 1 (i+j) hs)]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    (pair_comm β _ _).trans (back_add β 1 hs (i+j) (k+l)).symm

end
end Aperanton.TheIntegratedWilsonHeatFromOneInitialCubeControlsAllDyadicRadii4D
