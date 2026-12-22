/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AUniformStrideForTheWilsonCovarianceAtTheFortiethRoot4D
import Aperanton.OneLocalPredictionOnTheRetainedWilsonLawAtEveryRadius4D

/-!
# A uniform relative error above an exponentially small level

Use the radius-one source at every exterior. In the uncapped part
of the comparison, the energy propagated by reflection decays more
slowly than the error of the posterior product. In the capped part,
the error itself is exponentially small in the coupling.

The bound on the difference holds without a condition on the size of
the energy. The right hand side uses the larger of that energy and
exp(-512 β). Above this level the result is a relative estimate for
the unaltered energy.

-/

namespace Aperanton.OnePosteriorComparisonAcrossTheWholeWilsonRow4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D
  (initial initial_pos ratio ratio_ge)
open Aperanton.AUniformStrideForTheWilsonCovarianceAtTheFortiethRoot4D
  (enlargement enlargement_ge power_stride_floor)
open Aperanton.OneLocalPredictionOnTheRetainedWilsonLawAtEveryRadius4D

set_option autoImplicit false
noncomputable section

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
variable {M : ℕ} [NeZero M] {r s : ℕ} {a β u x : ℝ}

theorem steps_cost (hu : u ^ 2 = s) (hu' : 1 ≤ u)
    (hc : Real.log ratio ≤ u) (r : ℕ) :
    ratio ^ (r / s) ≤ Real.exp ((r : ℝ) / u) := by
  have hp : 0 < u := zero_lt_one.trans_le hu'
  have hr : 0 < ratio := zero_lt_one.trans_le ratio_ge
  rw [←Real.exp_log hr,←Real.exp_nat_mul,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (r / s))).trans ?_
  rw [le_div_iff₀ hp,mul_assoc,←sq,hu]
  exact_mod_cast Nat.div_mul_le_self r s

theorem floor_cost (hs : 1 ≤ s) (hu : u ^ 2 = s) (hu' : 1 ≤ u)
    (hi : 1 / initial ≤ u) (hc : Real.log ratio ≤ u)
    (hb : (s : ℝ) ≤ β) (hl : Real.log β ≤ u) (hr : s ≤ r) :
    1 / initial * (s : ℝ) ^ 8 * β ^ 2 * ratio ^ (r / s) ≤
      Real.exp (512 * ((r : ℝ) / u)) := by
  let x := (r : ℝ) / u
  have hp := zero_lt_one.trans_le hu'
  have h₁ : u ≤ x := by
    rw [show x = (r : ℝ) / u by rfl,le_div_iff₀ hp,←sq,hu]
    exact_mod_cast hr
  have h₂ : β ≤ Real.exp x :=
    (Real.log_le_iff_le_exp (lt_of_lt_of_le (by positivity) hb)).mp (hl.trans h₁)
  have h₃ : 1 / initial ≤ Real.exp x := (hi.trans h₁).trans
    (by linarith only [Real.add_one_le_exp x])
  have hp' := hp.trans_le h₁
  have hh := mul_le_mul (mul_le_mul (mul_le_mul h₃
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb.trans h₂) 8)
      (by positivity) (Real.exp_pos _).le)
    (pow_le_pow_left₀ ((Nat.cast_nonneg s).trans hb) h₂ 2) (by positivity) (by positivity))
    (steps_cost hu hu' hc r) (pow_nonneg (zero_le_one.trans ratio_ge) _) (by positivity)
  refine hh.trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,
    Real.exp_le_exp]
  change x + (↑(8 : ℕ) : ℝ) * x + ↑(2 : ℕ) * x + x ≤ 512 * x
  push_cast
  linarith only [hp']

theorem near_lower (hs : enlargement ≤ s) (hu : u ^ 2 = s) (hu' : 1 ≤ u)
    (hi : 1 / initial ≤ u) (hc : Real.log ratio ≤ u)
    (hb : (s : ℝ) ^ 80 ≤ β) (hl : Real.log β ≤ u)
    (hM : β ≤ ↑(2 * M : ℕ)) (hr : s ≤ r) (hr' : 16 * r ≤ 2 * M) :
    Real.exp (-(512 * ((r : ℝ) / u))) ≤ exactEnergy M β r := by
  have hg := enlargement_ge.trans hs
  have hs₁ : 1 ≤ s := by omega
  have hx : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
  have hβ := (le_self_pow₀ hx (by decide : 80 ≠ 0)).trans hb
  have hM' : s ^ 80 ≤ 2 * M := by exact_mod_cast hb.trans hM
  have hm : 2 ≤ M := by
    have h := (Nat.le_self_pow (by decide : 80 ≠ 0) s).trans hM'
    omega
  have hside : 16 * (s ^ 2) ^ 4 ≤ 2 * M := by
    rw [←pow_mul]
    calc
      _ ≤ s * s ^ (2 * 4) := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ (2 * 4 + 1) := (pow_succ' ..).symm
      _ ≤ s ^ 80 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2 * M := hM'
  have h := power_stride_floor (M := 2 * M) rfl hm hs₁
    (show enlargement * s ≤ s ^ 2 by rw [sq]; exact Nat.mul_le_mul_right s hs)
    hside (β := β) (by rw [Nat.cast_pow,←pow_mul]; exact hb) (hs₁.trans hr) hr'
  have h' := floor_cost hs₁ hu hu' hi hc hβ hl hr
  have hj : 0 ≤ exactEnergy M β r :=
    FirstRetainedContributionToTheWilsonShellGains4D.raw_nonneg _ MeasurableSet.univ _
  have hp : 0 < initial := initial_pos
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' hj)
  refine le_trans (b := 1 / initial * initial) (le_of_eq (one_div_mul_cancel hp.ne').symm) ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / initial)).trans_eq ?_
  change 1 / initial * ((s : ℝ) ^ 8 * (β ^ 2 * (ratio ^ (r / s) * exactEnergy M β r))) = _
  ring

def precision (u : ℝ) := 16 * Real.exp (-(2 * u))
def level (β : ℝ) := Real.exp (-(512 * β))

theorem precision_pos (u : ℝ) : 0 < precision u := by unfold precision; positivity

theorem uniform_first_prediction (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) (ρ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ u : ℝ in atTop, ∀ s : ℕ, u ^ 2 = s →
      ∀ β : ℝ, (s : ℝ) ^ 80 ≤ β → Real.log β ≤ d * u →
      ∀ (M : ℕ) [NeZero M], (∃ m : ℕ, M = 2 * m) → β ≤ ↑(2 * M : ℕ) →
        (Fintype.card (Site4D (cube4 M)) : ℝ) ≤ Real.exp (ρ * β) →
        ∀ r : ℕ, s ≤ r → 16 * r ≤ 2 * M →
          |exactEnergy M β r - firstPosterior M a β r| ≤
            precision u * max (exactEnergy M β r) (level β) := by
  obtain ⟨d,hd,h⟩ := unit_cross_estimate ha ha' ρ
  refine ⟨min 1 d,lt_min zero_lt_one hd,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,eventually_ge_atTop (enlargement : ℝ),
    eventually_ge_atTop (1 / initial),eventually_ge_atTop (Real.log ratio)]
      with u hf hu he hi hc
  intro s hs β hb hl M _ hm hM hv r hr hr'
  have hx : u ≤ (s : ℝ) := (le_self_pow₀ hu (by decide : 2 ≠ 0)).trans_eq hs
  have hs' : enlargement ≤ s := by exact_mod_cast he.trans hx
  have hu' := hx.trans ((le_self_pow₀ (hu.trans hx) (by decide : 80 ≠ 0)).trans hb)
  have hl' := hl.trans (mul_le_mul_of_nonneg_right (min_le_right 1 d) (zero_le_one.trans hu))
  have hl₁ := hl.trans (mul_le_of_le_one_left (zero_le_one.trans hu) (min_le_left 1 d))
  have hr₀ : u ^ 2 ≤ (r : ℝ) := hs.trans_le (Nat.cast_le.mpr hr)
  have hy := depth_ge hu hu' hr₀
  have hh := hf β hu' hl' M hm hM hv r hr₀
  have hx' : Real.exp (-(512 * depth β u r)) ≤ max (exactEnergy M β r) (level β) := by
    unfold depth
    rcases le_total ((r : ℝ) / u) β with h₁|h₂
    · rw [min_eq_left h₁]
      exact (near_lower hs' hs hu hi hc hb hl₁ hM hr hr').trans (le_max_left _ _)
    rw [min_eq_right h₂]
    exact le_max_right _ _
  refine hh.trans ?_
  unfold precision
  rw [show -(514 * depth β u r) = -(2 * depth β u r) + -(512 * depth β u r) by ring,
    Real.exp_add,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hy])) (by norm_num)) hx' (by positivity)
      (by positivity)

end
end Aperanton.OnePosteriorComparisonAcrossTheWholeWilsonRow4D
