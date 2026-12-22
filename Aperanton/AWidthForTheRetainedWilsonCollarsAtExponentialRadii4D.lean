/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstRetainedContributionToTheWilsonShellGains4D

/-!
# Fitting the Wilson collars with a growing allowance of rough sites

Use a square root number of contractions at radius r. Allow one
additional skip per H beta lattice spacings. The logarithmic width
is small compared with the square root of the radius beyond a
constant times the squared logarithm of the coupling. Throughout
the exponential range it is also at most a constant times beta.
These two estimates put all collars inside any fixed fraction of r
after choosing H. The extra term in the skip count pays for an
exponential in r in the probability of the exception.
-/

namespace Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D

open Filter Topology
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (width reach)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (log_small)

set_option autoImplicit false
noncomputable section

variable {β H L d c : ℝ} {q D r I : ℕ}

def rounds (r : ℕ) := ⌈Real.sqrt r⌉₊

def allowance (H β : ℝ) (r : ℕ) := rounds r + ⌈(r : ℝ) / (H * β)⌉₊

def length (D : ℕ) (L H β : ℝ) (r : ℕ) :=
  reach D (allowance H β r) (width L β r) (2 * rounds r + 4)

theorem rounds_le (hr : 1 ≤ r) : (rounds r : ℝ) ≤ 2 * Real.sqrt r := by
  have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (r : ℝ))
  have h' : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  unfold rounds
  linarith only [h,h']

theorem total_groups (hh : 0 < H) (hb : 0 < β) (hr : 1 ≤ r) :
    ((↑(allowance H β r + (3 * (2 * rounds r + 4) + 1) + 1 : ℕ)) : ℝ) ≤
      32 * Real.sqrt r + r / (H * β) := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (r : ℝ) / (H * β))
  have h' : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  unfold allowance
  push_cast
  linarith only [rounds_le hr,h',h]

theorem width_bound (hL : 0 < L) (hb : 1 ≤ β) (r : ℕ) :
    (width L β r : ℝ) + 9 ≤ L * (Real.log β + Real.log ((r : ℝ) + 1)) + 10 := by
  have hz : 1 ≤ (r : ℝ) + 1 := by simp
  have ha := Nat.ceil_lt_add_one (mul_nonneg hL.le
    (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hb hz)))
  rw [← Real.log_mul (by positivity) (by positivity)]
  unfold width
  linarith only [ha]

theorem width_linear (hL : 0 < L) (hb : 1 ≤ β) (hr : 1 ≤ r)
    (hc : (r : ℝ) ≤ Real.exp β) :
    (width L β r : ℝ) + 9 ≤ (3 * L + 10) * β := by
  have hx : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht := Real.log_le_log (by positivity : 0 < (r : ℝ) + 1)
    (by linarith only [hx] : (r : ℝ) + 1 ≤ 2 * (r : ℝ))
  rw [Real.log_mul (by norm_num) (by positivity)] at ht
  have h : Real.log β + Real.log ((r : ℝ) + 1) ≤ 3 * β := by
    linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb),hb,
      (Real.log_le_iff_le_exp (by positivity : 0 < (r : ℝ))).mpr hc]
  exact (width_bound hL hb r).trans (by linarith only [mul_le_mul_of_nonneg_left h hL.le,hb])

theorem width_sqrt (hL : 0 < L) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ β ≥ (1 : ℝ), ∀ r : ℕ,
      x = Real.sqrt r → Real.log β ≤ d * x →
      (width L β r : ℝ) + 9 ≤ c * x := by
  let d := c / (4 * L)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [log_small hd,eventually_ge_atTop 1,eventually_ge_atTop ((4 * (L + 10)) / c)]
    with x hx hx' hu
  intro β hb r he hβ
  have he' : x ^ 2 = (r : ℝ) := by rw [he,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hl := Real.log_le_log (by positivity : 0 < (r : ℝ) + 1)
    (show (r : ℝ) + 1 ≤ 2 * x ^ 2 by nlinarith only [he',hx'])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  push_cast at hl
  have he₁ : L * d = c / 4 := by unfold d; field_simp
  have hg' : Real.log β + Real.log ((r : ℝ) + 1) ≤ 3 * (d * x) + 1 := by
    linarith only [hβ,hl,hx,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (width_bound hL hb r).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hg' hL.le,congrArg (· * x) he₁,
    (div_le_iff₀ hc).mp hu]

theorem past_log {d : ℝ} (hd : 0 < d) (T : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r → T ≤ Real.sqrt r := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (d * T))]
    with β hβ
  intro r h
  exact le_of_mul_le_mul_left (hβ.trans h) hd

theorem rounds_bound {d : ℝ} (hd : 0 < d) :
    ∀ᶠ β : ℝ in atTop, ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r →
      (1 / 2 : ℝ) ^ rounds r ≤ 1 / (r : ℝ) ^ 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (log_small (by positivity : 0 < Real.log 2 / 4))
  filter_upwards [past_log hd T,past_log hd 1] with β hb hp
  intro r hr
  have hx := hp r hr
  have hr₁ : 0 < (r : ℝ) := zero_lt_one.trans_le (Real.one_le_sqrt.mp hx)
  have hi := hT _ (hb r hr)
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.sqrt r)) hl.le
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_div
    (by norm_num) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_one,Real.log_pow]
  rw [Real.log_sqrt hr₁.le] at hi
  push_cast
  unfold rounds
  linarith only [hi,hc]

theorem product_cost {C x u w z : ℝ} (hc : 0 < C) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hz : 0 < z)
    (hg : w ≤ 32 * x + x ^ 2 / (2 * C * z))
    (h₁ : u ≤ 1 / (64 * C) * x) (h₂ : u ≤ z) :
    C * (w * u) ≤ x ^ 2 := by
  have ha : C * (32 * x * u) ≤ x ^ 2 / 2 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 32 * x)) hc.le).trans_eq ?_
    field_simp
    ring
  have hb : C * (x ^ 2 / (2 * C * z) * u) ≤ x ^ 2 / 2 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ x ^ 2 / (2 * C * z))) hc.le).trans_eq ?_
    field_simp
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hu) hc.le
  linarith only [ha,hb,h]

theorem fit (D : ℕ) (hL : 0 < L) (hq : 1 ≤ q) :
    ∃ H d : ℝ, 0 < H ∧ 0 < d ∧ ∀ᶠ β : ℝ in atTop, ∀ r : ℕ,
      Real.log β ≤ d * Real.sqrt r → (r : ℝ) ≤ Real.exp β →
      q * length D L H β r ≤ r := by
  let C := (q : ℝ) * (D + 6 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  let H := 2 * C * (3 * L + 10)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨d,hd,h⟩ := width_sqrt hL (by positivity : 0 < 1 / (64 * C))
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨H,d,hH,hd,?_⟩
  filter_upwards [past_log hd 1,past_log hd T,eventually_ge_atTop 1] with β h₁ h₂ hb
  intro r hr hcap
  have hr₁ : 1 ≤ r := by exact_mod_cast (Real.one_le_sqrt.mp (h₁ r hr))
  have ht := hT _ (h₂ r hr) β hb r rfl hr
  have hw := width_linear hL hb hr₁ hcap
  have hh := total_groups hH (zero_lt_one.trans_le hb) hr₁
  rw [show H * β = 2 * C * ((3 * L + 10) * β) by unfold H; ring] at hh
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have hh' : ((↑(allowance H β r + (3 * (2 * rounds r + 4) + 1) + 1 : ℕ)) : ℝ) ≤
      32 * Real.sqrt r + (Real.sqrt r) ^ 2 / (2 * C * ((3 * L + 10) * β)) := by
    rw [he]
    exact hh
  have hs := product_cost hC (Real.sqrt_nonneg _) (by positivity)
    (by positivity) hh' ht hw
  rw [he] at hs
  unfold C at hs
  unfold length reach
  push_cast at hs
  have hc : (q : ℝ) * ((D + 6 : ℝ) * (↑(allowance H β r) +
      (3 * (2 * ↑(rounds r) + 4) + 1) + 1) * (↑(width L β r) + 9)) ≤ r := by
    linarith only [hs]
  exact_mod_cast hc

end
end Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D
