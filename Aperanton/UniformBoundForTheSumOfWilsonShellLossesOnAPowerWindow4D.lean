/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
import Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D

/-!
# A uniform sum of relative losses for the Wilson shell energy

The fixed event may be chosen at a larger radius than the last
shell under comparison. Charge its omitted mass before dividing
by a shell energy. The scaled lattice kernel has a positive floor,
whereas a Wilson denominator might be small. Multiplying the error
in this denominator by the elementary upper bound 255 for the loss
avoids any smallness condition on the comparison constants.

The resulting estimates are uniform over all finite intervals
with final radius t satisfying t^300 ≤ β and 16 t^36 ≤ M.
-/

namespace Aperanton.UniformBoundForTheSumOfWilsonShellLossesOnAPowerWindow4D

open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.ContinuumO4Restoration4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (charge amount amount_anti prob_nn raw raw_excision raw_nonneg)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D (prob)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D (kernelEnergy totalPrice)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D (simultaneous_kernel)
open Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D (base)
open Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D
set_option autoImplicit false
noncomputable section

/-! ## The positive relative increment at a possibly vanishing denominator -/

theorem elementary {c x y : ℝ} (hc : c ≤ 256) (hy : 0 ≤ y) (hx : y ≤ x) :
    charge c x y ≤ 255 := by
  refine max_le (by norm_num) ?_
  rcases (hy.trans hx).eq_or_lt with h | h
  · rw [← h,div_zero]
    norm_num
  rw [div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right hc hy,hx]

theorem paid_charge {c x y w : ℝ} (hc : c ≤ 256) (hy : 0 ≤ y) (hx : y ≤ x)
    (hw : 0 ≤ w) :
    w * x * charge c x y ≤ max 0 (256 * w * y - w * x) := by
  rcases (hy.trans hx).eq_or_lt with h | h
  · rw [← h,mul_zero,zero_mul]
    exact le_max_left _ _
  unfold charge
  rw [mul_max_of_nonneg _ _ (mul_nonneg hw h.le),mul_zero,
    mul_assoc w, mul_div_cancel₀ _ h.ne']
  apply max_le_max le_rfl
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hy) hw]

theorem stability {c x y w u v e f g : ℝ} (hc : c ≤ 256) (hy : 0 ≤ y) (hx : y ≤ x)
    (hw : 0 ≤ w) (hu : floorValue ≤ u) (he : |w * x - u| ≤ e)
    (hf : |256 * w * y - v| ≤ f) (hg : v - u ≤ g) (hg₀ : 0 ≤ g) :
    floorValue * charge c x y ≤ g + 256 * e + f := by
  have hl : 0 ≤ charge c x y := le_max_left _ _
  have h₁ := mul_le_mul_of_nonneg_right hu hl
  have h₂ := mul_le_mul_of_nonneg_right
    (show u ≤ w * x + e by linarith only [(abs_le.mp he).1]) hl
  have h₃ := mul_le_mul_of_nonneg_left (elementary hc hy hx) ((abs_nonneg _).trans he)
  have h₄ : w * x * charge c x y ≤ g + e + f := by
    refine (paid_charge hc hy hx hw).trans (max_le ?_ ?_)
    · exact add_nonneg (add_nonneg hg₀ ((abs_nonneg _).trans he)) ((abs_nonneg _).trans hf)
    linarith only [hg,(abs_le.mp he).1,(abs_le.mp hf).2]
  linarith only [h₁,h₂,h₃,h₄]

/-! ## Thirty-two consecutive shells per dyadic block -/

def remaining (k : ℕ) : ℝ :=
  if k < 5 then 69 - k else (64 - (((k - 5) % 32 : ℕ) : ℝ)) / base k

theorem base_pos (k : ℕ) : 0 < base k := by unfold base; positivity

theorem remaining_nonneg (k : ℕ) : 0 ≤ remaining k := by
  unfold remaining
  split
  · rename_i hk
    have h : (k : ℝ) ≤ 5 := by exact_mod_cast hk.le
    linarith
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show (k - 5) % 32 ≤ 64 by omega)))
    (Nat.cast_nonneg _)

theorem remaining_step (k : ℕ) : remaining k = 1 / (base k : ℝ) + remaining (k + 1) := by
  by_cases hk : k < 5
  · by_cases h : k + 1 < 5
    · simp only [remaining,ite_eq_left hk,ite_eq_left h,base,Nat.sub_eq_zero_of_le hk.le,
        Nat.zero_div,pow_zero,Nat.cast_one,Nat.cast_add]
      ring
    have hh : k = 4 := by omega
    rw [hh]
    norm_num [remaining,base]
  have hh : ¬ k + 1 < 5 := by omega
  simp only [remaining,ite_eq_right hk,ite_eq_right hh,base]
  by_cases he : (k - 5) % 32 = 31
  · rw [show (k + 1 - 5) % 32 = 0 by omega,
      show (k + 1 - 5) / 32 = (k - 5) / 32 + 1 by omega,he,pow_succ]
    push_cast
    ring
  rw [show (k + 1 - 5) % 32 = (k - 5) % 32 + 1 by omega,
    show (k + 1 - 5) / 32 = (k - 5) / 32 by omega]
  push_cast
  ring

theorem sum_weights (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (base k : ℝ) ≤ 69 := by
  have h (m : ℕ) : (∑ k ∈ Finset.range m, 1 / (base k : ℝ)) + remaining m = 69 := by
    induction m with
    | zero => norm_num [remaining]
    | succ m ih => rw [Finset.sum_range_succ,add_assoc,← remaining_step,ih]
  linarith only [h n,remaining_nonneg n]

/-! ## The comparison with the lattice kernel on the fixed event -/

def price := |totalPrice 1 6 1 1| + 4
def coefficient := 255 + (growth + 257 * price) / floorValue
def uniformBound := 69 * coefficient

theorem price_pos : 0 < price := by unfold price; positivity

theorem coefficient_lower : 255 ≤ coefficient :=
  le_add_of_nonneg_right (div_nonneg
    (add_nonneg growth_nonneg (mul_nonneg (by norm_num) price_pos.le)) floorValue_pos.le)

theorem uniformBound_pos : 0 < uniformBound :=
  mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) coefficient_lower)

local notation "χ" => charPlaq SU2Group su2FundRep
variable {M m t : ℕ} [NeZero M] {β : ℝ}
variable {E : Set (Link4D (cube4 M) → SU2Group)}

theorem simultaneous {s : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hs₀ : 0 < s) (hst : s ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob χ β E)
    (hq : β ^ 3 * prob χ β Eᶜ ≤ 1) :
    (t : ℝ) ^ 10 * |β ^ 2 * amount β E s - kernelEnergy s| ≤ price := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hu : (t : ℝ) ^ 10 ≤ β := (pow_le_pow_right₀ ht' (by decide : 10 ≤ 300)).trans hb
  let a := raw β (Set.univ : Set (Link4D (cube4 M) → SU2Group)) s
  have hx : |amount β E s - a| ≤ 4 * prob χ β Eᶜ := by
    rw [abs_sub_comm]
    exact raw_excision β hE hp hs₀
  have hd := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (t : ℝ) ^ 10 * β ^ 2 by positivity)
  have ha := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg β) (prob_nn β Eᶜ))
  have hk : (t : ℝ) ^ 10 * |β ^ 2 * a - kernelEnergy s| ≤ |totalPrice 1 6 1 1| :=
    (simultaneous_kernel he hm ht hst hM hb).trans (le_abs_self _)
  have hs := abs_sub_le (β ^ 2 * amount β E s) (β ^ 2 * a) (kernelEnergy s)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg β)] at hs
  have hw := mul_le_mul_of_nonneg_left hs (show 0 ≤ (t : ℝ) ^ 10 by positivity)
  unfold price
  linarith only [hd,ha,hq,hk,hw]

theorem scaled_simultaneous {s : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hs₀ : 0 < s) (hst : s ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob χ β E)
    (hq : β ^ 3 * prob χ β Eᶜ ≤ 1) :
    (t : ℝ) ^ 2 * |(s : ℝ) ^ 8 * β ^ 2 * amount β E s - scaled s| ≤ price := by
  unfold scaled
  rw [mul_assoc ((s : ℝ) ^ 8),← mul_sub,abs_mul,abs_of_nonneg
    (pow_nonneg (Nat.cast_nonneg _) 8),← mul_assoc]
  refine le_trans ?_ (simultaneous he hm ht hs₀ hst hM hb hE hp hq)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [show (t : ℝ) ^ 10 = (t : ℝ) ^ 2 * (t : ℝ) ^ 8 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hst) _) (sq_nonneg _)

theorem comparison (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob χ β E)
    (hq : β ^ 3 * prob χ β Eᶜ ≤ 1) :
    (t : ℝ) ^ 2 * |(t : ℝ) ^ 8 * β ^ 2 * amount β E t - scaled t| ≤ price :=
  scaled_simultaneous he hm ht (by omega) le_rfl hM hb hE hp hq

theorem scaled_error (he : M = 2 * m) (hm : 2 ≤ m) {k : ℕ}
    (hk : 5 ≤ k) (ht : 2 ^ k ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob χ β E)
    (hq : β ^ 3 * prob χ β Eᶜ ≤ 1) :
    |(t : ℝ) ^ 8 * β ^ 2 * amount β E t - scaled t| ≤ price / base k := by
  have hl : 2 ≤ t := le_trans (by decide : 2 ≤ 2 ^ 5)
    ((Nat.pow_le_pow_right (by decide) hk).trans ht)
  have h := comparison he hm hl hM hb hE hp hq
  have hd : base k ≤ t ^ 2 := by
    refine le_trans ?_ (Nat.le_self_pow (by decide : 2 ≠ 0) t)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show (k - 5) / 32 ≤ k by omega)).trans ht
  rw [le_div_iff₀ (Nat.cast_pos.mpr (base_pos _)),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (abs_nonneg _)).trans h

theorem shell (he : M = 2 * m) (hm : 2 ≤ m) {k : ℕ}
    (hM : 16 * (2 ^ (k + 1)) ^ 36 ≤ M) (hb : ((2 : ℝ) ^ (k + 1)) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob χ β E)
    (hq : β ^ 3 * prob χ β Eᶜ ≤ 1)
    {c : ℝ} (hc : c ≤ 256) :
    charge c (amount β E (2 ^ k)) (amount β E (2 * 2 ^ k)) ≤
      coefficient * (1 / base k) := by
  have hy : 0 ≤ amount β E (2 * 2 ^ k) :=
    mul_nonneg hp.le (raw_nonneg β hE.measurableSet _)
  have hx : amount β E (2 * 2 ^ k) ≤ amount β E (2 ^ k) :=
    amount_anti β hE.measurableSet (by omega)
  by_cases hk : 5 ≤ k
  · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
    have hb' : ((↑(2 ^ (k + 1) : ℕ) : ℝ) ^ 300) ≤ β := by simpa using hb
    have ha := scaled_error he hm hk (le_refl (2 ^ k))
      ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hl 36)).trans hM)
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) 300).trans hb') hE hp hq
    have hd := scaled_error he hm hk hl hM hb' hE hp hq
    have h₀ : 0 < (base k : ℝ) := Nat.cast_pos.mpr (base_pos k)
    rw [show ((↑(2 ^ (k + 1) : ℕ) : ℝ) ^ 8) * β ^ 2 =
        256 * (((↑(2 ^ k : ℕ) : ℝ) ^ 8) * β ^ 2) by push_cast; ring,
      show amount β E (2 ^ (k + 1)) = amount β E (2 * 2 ^ k) by rw [pow_succ']] at hd
    have hh := stability hc hy hx (by positivity) (scaled_floor (Nat.one_le_pow k 2 (by decide)))
      ha hd (dyadic_increment k hk) (div_nonneg growth_nonneg h₀.le)
    have hf := floorValue_pos
    apply le_of_mul_le_mul_left _ hf
    refine hh.trans ?_
    have hid : growth / (base k : ℝ) + 256 * (price / base k) + price / base k =
        floorValue * ((growth + 257 * price) / floorValue * (1 / base k)) := by
      field_simp
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 255)) (by positivity)) hf.le
  have h : base k = 1 := by simp [base,show k - 5 = 0 by omega]
  rw [h,Nat.cast_one,div_one,mul_one]
  exact (elementary hc hy hx).trans coefficient_lower

theorem sum_charge (he : M = 2 * m) (hm : 2 ≤ m) {n : ℕ}
    (hM : 16 * (2 ^ n) ^ 36 ≤ M) (hb : ((2 : ℝ) ^ n) ^ 300 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob χ β E)
    (hq : β ^ 3 * prob χ β Eᶜ ≤ 1)
    {c : ℕ → ℝ} (hc : ∀ k < n, c k ≤ 256) :
    ∑ k ∈ Finset.range n, charge (c k) (amount β E (2 ^ k))
      (amount β E (2 * 2 ^ k)) ≤ uniformBound := by
  have hd (k : ℕ) (hk : k ∈ Finset.range n) :
      charge (c k) (amount β E (2 ^ k)) (amount β E (2 * 2 ^ k)) ≤
        coefficient * (1 / base k) := by
    have h := Finset.mem_range.mp hk
    have hu : k + 1 ≤ n := h
    exact shell he hm
      ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide) hu) 36)).trans hM)
      ((pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu) 300).trans hb)
      hE hp hq (hc k h)
  refine (Finset.sum_le_sum hd).trans ?_
  rw [← Finset.mul_sum,uniformBound,mul_comm (69 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_weights n)
    (le_trans (by norm_num : (0 : ℝ) ≤ 255) coefficient_lower)

end
end Aperanton.UniformBoundForTheSumOfWilsonShellLossesOnAPowerWindow4D
