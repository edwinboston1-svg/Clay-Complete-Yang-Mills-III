/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondGreenSumAndSpreadOfTheCenteredWilsonCurrent4D

/-!
# Retaining the radial part of the Wilson current

Use a transverse observation time proportional to the coupling.
At that time the integrated centered current has squared mass per
site at most a constant divided by the coupling. The spectral
bound on the exterior links transfers this estimate to every
longer time used in the reconstruction. Pay for exceptional
exteriors under the Wilson law itself.

The radial source alone then recovers the field of unit spins
in mean square per site in the two-loop window.
-/

namespace Aperanton.ReconstructingTheWilsonSpinFromItsRadialSourceAtTwoLoopCouplings4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (side charge)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (outsideCost outside_nn outside_cont outside_expect u_cont)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (cutoff time bound compose)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
  (EvenPeriods even_lower length_cost error_cost)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (enough_space current_norm drift_bound)
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (spread spread_cont)
open Aperanton.SecondGreenSumAndSpreadOfTheCenteredWilsonCurrent4D
  (diffusive_spread green_mass)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

theorem period_scale {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    15 ≤ t ∧ t ≤ 2^j := by
  have hh : (120 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : (j : ℝ) + 1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  constructor
  · linarith only [hh,lower_speed ht]
  · linarith only [hl,hh,(band_bound hj ht).2]

theorem observation {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    ∃ k ≤ j, 16384 * Real.sqrt t ≤ 2^k ∧ 2^k ≤ 32768 * Real.sqrt t := by
  obtain ⟨hl,hu⟩ := period_scale hj ht
  have hs : (16384 : ℝ)^2 ≤ 2 ^ j :=
    (by norm_num : (16384 : ℝ)^2 ≤ 2 ^ 28).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : 28 ≤ j))
  have ha : 16384 * Real.sqrt t ≤ 2^j := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith),sq (2 ^ j : ℝ)]
    exact mul_le_mul hs hu (by linarith) (by positivity)
  let hs' : ∃ k : ℕ, 16384 * Real.sqrt t ≤ 2^k := ⟨j,ha⟩
  refine ⟨Nat.find hs',Nat.find_min' hs' ha,Nat.find_spec hs',?_⟩
  generalize he : Nat.find hs' = k
  cases k with
  | zero =>
    have h : 1 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    rw [pow_zero]
    linarith
  | succ k =>
    have h : (2 : ℝ)^k < 16384 * Real.sqrt t :=
      lt_of_not_ge (Nat.find_min hs' (by omega : k < Nat.find hs'))
    rw [pow_succ]
    linarith

theorem observation_decay {j k : ℕ} {t : ℝ} (ht : t ∈ band j) (hl : 15 ≤ t)
    (hk : 16384 * Real.sqrt t ≤ 2 ^ k) :
    Real.exp (-rate j t * cutoff k) ≤ 1 / 4 := by
  have hp : 0 < t := by linarith
  have hf := pow_le_pow_left₀ (by positivity) hk 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hf
  have hg : 3 ≤ 1 / (192000000000 * (t+1)) * cutoff k := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    unfold cutoff time
    push_cast
    linarith only [hf,hl]
  have he : -rate j t * cutoff k ≤ -3 := by
    linarith only [hg,mul_le_mul_of_nonneg_right (band_rate ht) (Nat.cast_nonneg (cutoff k))]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 3])

variable [∀ i, NeZero (N i)]

theorem mass_sub (X Z : Y) : mass (X - Z) ≤ 2 * mass X + 2 * mass Z := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Pi.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖X x‖ - ‖Z x‖)]

omit [∀ i, NeZero (N i)] in
theorem heat_green (U : Ω) (r : Fin 4) (X : Y) (m n : ℕ) :
    flow U r m (green U r n X) = green U r n (flow U r m X) := by
  rw [green_val,green_val,map_smul,map_sum]
  exact congrArg ((1/12 : ℝ) • ·) (sum_congr rfl fun k _ ↦ by
    rw [← compose,← compose,Nat.add_comm])

omit [∀ i, NeZero (N i)] in
theorem exchange (U : Ω) (r : Fin 4) (X : Y) (m n : ℕ) :
    green U r n X - flow U r m (green U r n X) =
      green U r m X - flow U r n (green U r m X) := by
  rw [heat_green,← map_sub,← lap_green,green_lap]

theorem long_from_short (U : Ω) (r : Fin 4) (X : Y) (m n : ℕ)
    (h : ∀ Z, mass (flow U r m Z) ≤ 1 / 4 * mass Z) :
    mass (green U r n X) ≤ 16 * mass (green U r m X) := by
  let Z := green U r n X
  have he : mass Z ≤ 2 * mass (flow U r m Z) + 2 * mass (Z - flow U r m Z) := by
    have h₀ := mass_sub (flow U r m Z) (flow U r m Z - Z)
    rw [sub_sub_cancel] at h₀
    have h₁ : mass (flow U r m Z - Z) = mass (Z - flow U r m Z) := by
      unfold mass
      exact sum_congr rfl fun x _ ↦ by rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
    exact h₀.trans_eq (by rw [h₁])
  unfold Z at he
  rw [exchange] at he
  linarith only [he,h (green U r n X),
    mass_sub (green U r m X) (flow U r n (green U r m X)),
    flow_monotone U r n (green U r m X)]

theorem in_good_exterior (hN : ∀ i, 2 ≤ N i) {j k : ℕ} {t : ℝ}
    (ht : t ∈ band j) (hl : 15 ≤ t) (hk : 16384 * Real.sqrt t ≤ 2 ^ k)
    {r : Fin 4} {U : Ω} (hu : outsideCost r j t U < 1) (n : ℕ) :
    spread r n t U ≤ 16 * spread r (cutoff k) t U := by
  refine long_from_short U r _ _ _ ?_
  intro Z
  exact (decay hN (by linarith) hu Z _).trans
    (mul_le_mul_of_nonneg_right (observation_decay ht hl hk) (mass_nn _))

theorem crude {t : ℝ} (ht : 15 ≤ t) (r : Fin 4) (U : Ω) (n : ℕ) :
    spread r n t U ≤ 11 * (n : ℝ)^2 * V := by
  have h (x : Λ) : ‖noise t U r x‖^2 ≤ 1521 := by
    rw [noise,Pi.sub_apply]
    have hd := drift_bound (by linarith : 1/10 ≤ t) U r x
    have hl : ‖current U r x - drift t U r x‖ ≤ 39 :=
      (norm_sub_le _ _).trans (by linarith only [current_norm U r x,hd])
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (by norm_num)
  have hh : mass (noise t U r) ≤ V * 1521 := by
    refine (sum_le_sum (s := univ) (fun x _ ↦ h x)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  refine ((green_mass U r _ _).trans
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))).trans ?_
  linarith only [mul_nonneg (sq_nonneg (n : ℝ)) (Nat.cast_nonneg (α := ℝ) (Fintype.card Λ))]

theorem all_exteriors (hN : ∀ i, 2 ≤ N i) {j k : ℕ} {t : ℝ}
    (ht : t ∈ band j) (hl : 15 ≤ t) (hk : 16384 * Real.sqrt t ≤ 2 ^ k)
    (r : Fin 4) (n : ℕ) (U : Ω) :
    spread r n t U ≤ 16 * spread r (cutoff k) t U +
      11 * (n : ℝ)^2 * V * outsideCost r j t U := by
  rcases lt_or_ge (outsideCost r j t U) 1 with h|h
  · exact (in_good_exterior hN ht hl hk h n).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (outside_nn _ _ _ _)))
  refine (crude hl r U n).trans ((le_mul_of_one_le_right (by positivity) h).trans
    (le_add_of_nonneg_left ?_))
  exact mul_nonneg (by norm_num) (mass_nn _)

theorem mean_exterior (hN : ∀ i, 2 ≤ N i) {j k B : ℕ} {t : ℝ}
    (hs : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    (ht : t ∈ band j) (hl : 15 ≤ t) (hk : 16384 * Real.sqrt t ≤ 2 ^ k)
    (r : Fin 4) (n : ℕ) :
    E t N (spread r n t) ≤ 16 * E t N (spread r (cutoff k) t) +
      11 * (n : ℝ)^2 * V * charge B j := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun U : Ω ↦ 16 * spread r (cutoff k) t U) :=
    continuous_const.mul (spread_cont r (cutoff k) t)
  have hb : Continuous (fun U : Ω ↦ 11 * (n : ℝ)^2 * V * outsideCost r j t U) :=
    continuous_const.mul (outside_cont r j t)
  have h := ymExpect4D_mono G hc t N (spread_cont r n t)
    (F' := fun U ↦ 16 * spread r (cutoff k) t U +
      11 * (n : ℝ)^2 * V * outsideCost r j t U)
    (ha.add hb) (all_exteriors hN ht hl hk r n)
  rw [ymExpect4D_add G hc t N ha hb,ymExpect4D_const_mul,ymExpect4D_const_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (outside_expect r hN hs hv (by linarith : 0 ≤ t)) (by positivity)))

theorem cost_of_bad_exteriors {j n : ℕ} {t : ℝ} (hu : t ≤ 2 ^ j)
    (hn : (n : ℝ) ≤ 6 * (2 ^ j : ℝ) ^ 3) :
    t * (11 * (n : ℝ)^2 * charge (2^j) j) ≤ 396 := by
  have hx : (2 : ℝ)^j ≤ Real.exp j := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa only [mul_one] using
      ((pow_le_pow_left₀ (by norm_num) h j).trans_eq (Real.exp_nat_mul 1 j).symm)
  have hl := hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hx 3) (by norm_num))
  have he : Real.exp (j : ℝ)^15 * Real.exp (j * (-20 : ℝ)) ≤ 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  unfold charge
  push_cast
  refine (mul_le_mul (hu.trans hx)
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
      (by norm_num : (0 : ℝ) ≤ 11))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 8) (Real.exp_pos _).le)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  linarith only [he]

theorem uniform_spread (he : EvenPeriods N) {j : ℕ} (hj : 120 ≤ j)
    (hk : ∀ i, 2 ^ j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * 2 ^ j)
    {t : ℝ} (ht : t ∈ band j) (r : Fin 4) {n : ℕ}
    (hn : (n : ℝ) ≤ 6 * (2 ^ j : ℝ) ^ 3) :
    t * E t N (spread r n t) ≤ 1867022283705996 * V := by
  obtain ⟨hl,hu⟩ := period_scale hj ht
  have hp : 0 ≤ t := by linarith
  obtain ⟨k,ha,hb,hc⟩ := observation hj ht
  have hs (i : Fin 4) : side j ≤ N i := (enough_space (by omega : 16 ≤ j)).trans (hk i)
  have hd (i : Fin 4) : 2 ^ k ≤ N i :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans (hk i)
  have hm := mean_exterior (even_lower he) hs hv ht hl hb r n
  have ha' := diffusive_spread he (by linarith : 1/10 ≤ t) hd hc r
  linarith only [ha',mul_le_mul_of_nonneg_left hm hp,mul_le_mul_of_nonneg_right
    (cost_of_bad_exteriors hu hn) (Nat.cast_nonneg (α := ℝ) (Fintype.card Λ))]

def radial (r : Fin 4) (j : ℕ) (t : ℝ) (U : Ω) :=
  green U r (length j t) (drift t U r)

def discrepancy (r : Fin 4) (j : ℕ) (t : ℝ) (U : Ω) :=
  mass (u U r - radial r j t U)

theorem discrepancy_cont (r : Fin 4) (j : ℕ) (t : ℝ) :
    Continuous (discrepancy (N := N) r j t) := by
  have h := green_cont (N := N) r (X := fun U ↦ drift t U r) (drift_cont t r) (length j t)
  exact mass_cont (X := fun U ↦ u U r - radial r j t U) (fun x ↦ (u_cont r x).sub (h x))

theorem discrepancy_point (r : Fin 4) (j : ℕ) (t : ℝ) (U : Ω) :
    discrepancy r j t U ≤
      2 * spread r (length j t) t U + 2 * mass (u U r - restore U r j t) := by
  have he : u U r - radial r j t U =
      green U r (length j t) (noise t U r) - (restore U r j t - u U r) := by
    rw [noise,map_sub,radial,restore]
    abel
  have hz : mass (u U r - restore U r j t) = mass (restore U r j t - u U r) := by
    unfold mass
    exact sum_congr rfl fun x _ ↦ by rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
  rw [discrepancy,he,spread,hz]
  exact mass_sub _ _

theorem discrepancy_estimate (he : EvenPeriods N) {j : ℕ} (hs : ∀ i, side j ≤ N i)
    (hv : ∀ i, N i ≤ 2 ^ j * 2 ^ j) {t : ℝ} (ht : 0 ≤ t) (r : Fin 4) :
    E t N (discrepancy r j t) ≤
      2 * E t N (spread r (length j t) t) + 2 * errorBill (2^j) j := by
  have hc := continuous_charPlaq G su2FundRep
  let f (U : Ω) := mass (u U r - restore U r j t)
  have hf : Continuous f := residual_cont r (X := fun U ↦ u U r) (u_cont r) (length j t)
  have ha : Continuous (fun U : Ω ↦ 2 * spread r (length j t) t U) :=
    continuous_const.mul (spread_cont r (length j t) t)
  have hb : Continuous (fun U : Ω ↦ 2 * f U) := continuous_const.mul hf
  refine (ymExpect4D_mono G hc t N (discrepancy_cont r j t)
    (F' := fun U ↦ 2 * spread r (length j t) t U + 2 * f U)
    (ha.add hb) (discrepancy_point r j t)).trans ?_
  rw [ymExpect4D_add G hc t N ha hb,ymExpect4D_const_mul,ymExpect4D_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (wilson_reconstruction (even_lower he) hs hv ht r) (by norm_num))

theorem radial_reconstruction (he : EvenPeriods N) {j : ℕ} (hj : 120 ≤ j)
    (hk : ∀ i, 2 ^ j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * 2 ^ j)
    {t : ℝ} (ht : t ∈ band j) (r : Fin 4) :
    t * E t N (discrepancy r j t) ≤ 3734044567411996 * V := by
  obtain ⟨hl,hu⟩ := period_scale hj ht
  have hp : 0 ≤ t := by linarith
  have hz : 1 ≤ V := by exact_mod_cast (show 1 ≤ Fintype.card Λ from Fintype.card_pos)
  have hs (i : Fin 4) : side j ≤ N i := (enough_space (by omega : 16 ≤ j)).trans (hk i)
  have hf := length_cost (by omega : 48 ≤ j) hp hu
  unfold bound at hf
  have hn : (length j t : ℝ) ≤ 6 * (2 ^ j : ℝ)^3 :=
    (div_le_one (by positivity : 0 < 6 * (2 ^ j : ℝ)^3)).mp (by linarith only [hf])
  have hb : t * errorBill (2^j) j ≤ 2 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : t ≤ t^2)
      (by unfold errorBill; positivity)).trans (error_cost j hp hu)
  linarith only [uniform_spread he hj hk hv ht r hn,hb,hz,
    mul_le_mul_of_nonneg_left (discrepancy_estimate he hs hv hp r) hp]

theorem radial_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      EvenPeriods N → (∀ i, 2 ^ j ≤ N i) → (∀ i, N i ≤ 2 ^ j * 2 ^ j) →
        ∀ r : Fin 4, E t N (discrepancy r j t) / (Fintype.card (Site4D N) : ℝ) < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (8 * (3734044567411996 / ε))
  refine ⟨max 120 M,?_⟩
  intro j hj t ht N _ he hk hv r
  obtain ⟨ha,hb⟩ := max_le_iff.mp hj
  have hp := (band_bound ha ht).1
  have hs : 3734044567411996 / ε < t := by
    linarith only [hM,(Nat.cast_le.mpr hb : (M : ℝ) ≤ j),lower_speed ht]
  have hv' : 0 < (Fintype.card (Site4D N) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_lt_iff₀ hv']
  apply lt_of_mul_lt_mul_left _ hp.le
  exact (radial_reconstruction he ha hk hv ht r).trans_lt
    ((mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hs) hv').trans_eq (mul_assoc _ _ _))

end
end Aperanton.ReconstructingTheWilsonSpinFromItsRadialSourceAtTwoLoopCouplings4D
