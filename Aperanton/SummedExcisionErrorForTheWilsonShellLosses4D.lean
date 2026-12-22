/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RelativeExcisionOfTheSparseWilsonAnnulusAtAllInnerScales4D
import Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D

/-!
# The total error of sparse excision in the sum of Wilson losses

Both entries in each quotient change under removal of the sparse
event. Use monotonicity of the restricted conditional energy to pay
for the change of denominator once. Together with relative excision
at every inner radius, this bounds the sum of the absolute changes by
a single exponential, independent of the number of terms or the event
radius, up to one sixteenth of the torus side.
-/

namespace Aperanton.SummedExcisionErrorForTheWilsonShellLosses4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos box)
open Aperanton.SparseWilson (grows)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (targetSet target_open prob loss row signal_factor cubeSource)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (amount amount_anti halfSide cont factor factor_nonneg factor_bound charge charge_change
    loss_eq raw_anti)
open Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D (energyAt)
open Aperanton.RelativeExcisionOfTheSparseWilsonAnnulusAtAllInnerScales4D (relative_energy)
open Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D (fullRow)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

variable {ε β d A : ℝ} {j R r n : ℕ} {b : ℕ → ℝ}

theorem charge_rescale {x a b c : ℝ} (hx : 0 < x) (ha : 0 < a) :
    charge c a b = charge c x (x * (b / a)) := by
  unfold charge
  congr 1
  field_simp

theorem charge_error {x y a b c q w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (hq : 0 ≤ q)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b) (hy : y ≤ x) (hab : b ≤ a)
    (he : w * |x - a| ≤ q * x) (hf : w * |y - b| ≤ q * y) :
    |charge c a b - charge c x y| ≤ c * (2 * q / w) := by
  rw [charge_rescale hx ha,abs_sub_comm]
  apply charge_change hc hx
  have hl : b / a ≤ 1 := (div_le_one ha).mpr hab
  have h₀ : |y - x * (b / a)| ≤ |y - b| + |x - a| := by
    refine (abs_sub_le _ b _).trans (add_le_add le_rfl ?_)
    rw [show b - x * (b / a) = (a - x) * (b / a) by
      rw [sub_mul,mul_div_cancel₀ _ ha.ne'],abs_mul,abs_sub_comm a x,
      abs_of_nonneg (div_nonneg hb ha.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm _ w]
  refine (mul_le_mul_of_nonneg_left h₀ hw.le).trans ?_
  rw [mul_add]
  linarith only [he,hf,mul_le_mul_of_nonneg_left hy hq]

theorem full_loss (M : ℕ) [NeZero M] (hp : ∀ i, 0 < b i) (j k : ℕ) :
    let v := energyAt (2 * halfSide M j) (b j)
    loss (fullRow M b j) k = charge (factor b j k) (v (2 ^ k)) (v (2 * 2 ^ k)) := by
  intro v
  have h (i : ℕ) : fullRow M b j i =
      b (j - i) ^ 2 * ((↑(2 ^ i : ℕ) : ℝ) ^ 8 * v (2 ^ i)) :=
    congrArg (b (j - i) ^ 2 * ·) (signal_factor cont (b j) _
      (Set.univ : Set (Link4D (box M j) → SU2Group)) (cubeSource M j))
  rw [loss,h,h,pow_succ' 2 k,charge,factor]
  congr 1
  by_cases hz : v (2 ^ k) = 0
  · simp [hz]
  have hh := (hp (j - k)).ne'
  push_cast
  field_simp
  ring

def cost (A : ℝ) := 256 * (20 * A) ^ 2 * 2

theorem total_error (M : ℕ) [NeZero M] (he : 0 < ε) (ha : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 16 * R ≤ 2 * halfSide M j →
      ∀ n : ℕ, 2 ^ n ≤ R →
        ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - loss (fullRow M b j) k| ≤
          cost A * Real.exp (-(d * b j)) := by
  obtain ⟨d,hd,h⟩ := relative_energy M he
  have hp (i : ℕ) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with j hj
  intro R hr n hn
  have hc : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl j)
  obtain ⟨hp',hE⟩ := hj (b j) hc R ((Nat.one_le_pow n 2 (by decide)).trans hn) hr
  let q := Real.exp (-(d * b j))
  have h₁ (k : ℕ) (hk : k ∈ Finset.range n) :
      |loss (row M ε b j R) k - loss (fullRow M b j) k| ≤ cost A * q / (R + 1 : ℝ) := by
    have h₂ : 2 * 2 ^ k ≤ R := by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hk)).trans hn
    have h₃ : 2 ^ k ≤ 2 * 2 ^ k := by omega
    obtain ⟨hx,hx',h₄⟩ := hE (2 ^ k) (Nat.one_le_pow k 2 (by decide)) (h₃.trans h₂)
    obtain ⟨_,hy',h₅⟩ := hE (2 * 2 ^ k) ((Nat.one_le_pow k 2 (by decide)).trans h₃) h₂
    rw [loss_eq M ε hp j R k hp',full_loss M hp]
    refine (charge_error (factor_nonneg b j k) (by positivity)
      (Real.exp_pos _).le hx hx' hy'.le (raw_anti _ MeasurableSet.univ h₃)
      (amount_anti _ (target_open M ε j R).measurableSet h₃) h₄ h₅).trans ?_
    refine (mul_le_mul_of_nonneg_right (factor_bound ha hl hu j k) (by positivity)).trans_eq ?_
    unfold q cost
    ring
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hw : (n : ℝ) ≤ (R + 1 : ℝ) := by
    exact_mod_cast ((Nat.lt_two_pow_self (n := n)).le.trans (hn.trans (Nat.le_succ R)))
  have hq : 0 ≤ cost A * q / (R + 1 : ℝ) := by unfold cost q; positivity
  refine (mul_le_mul_of_nonneg_right hw hq).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

/-- No loss of uniformity as the chain length grows. -/
theorem summed_excision (M : ℕ) [NeZero M] (he : 0 < ε) (ha : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 16 * R ≤ 2 * halfSide M j →
      ∀ n : ℕ, 2 ^ n ≤ R →
        ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - loss (fullRow M b j) k| ≤
          Real.exp (-(e * b j)) := by
  obtain ⟨d,hd,h⟩ := total_error M he ha hl hu
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun i ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)) (grows (slope_pos F₂))
  refine ⟨d / 2,by positivity,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop (cost A / (d / 2)))] with j hj hb
  intro R hr n hn
  refine (hj R hr n hn).trans ?_
  have h' : cost A ≤ Real.exp (d / 2 * b j) := by
    linarith only [(div_le_iff₀ (by positivity : 0 < d / 2)).mp hb,
      Real.add_one_le_exp (d / 2 * b j)]
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end
end Aperanton.SummedExcisionErrorForTheWilsonShellLosses4D
