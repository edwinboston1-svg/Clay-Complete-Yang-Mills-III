/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ElectricLatticeChainFormEverySliceRates4D
import Aperanton.SU2HigherSpinHaarEnclosures4D

/-!
# Turán margins for the Wilson character integrals of SU(2)

Identify all normalized character integrals with the exponentials of
the electric energies. The proof uses the Weyl three-term recurrence
and the integration-by-parts identities of the one-link heat bath.
For three consecutive dimensions centered at n, the normalized
Turán ratio is at least 1 + 1 / √(β² + n²). Restoring the dimension
multiplies it by n² / (n² - 1), equal to 4/3 when n = 2.

The estimate is uniform in the spin. For products of normalized modes
the residual factors multiply. The dimension factor occurs once on
return to a character coefficient.
-/

namespace Aperanton.QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
open Aperanton.ElectricLatticeChainFormEverySliceRates4D
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.SU2HigherSpinHaarEnclosures4D

set_option autoImplicit false
noncomputable section

variable {β : ℝ}

/-- Successive character modes in the heat-bath integral normalization. -/
def step (k : ℕ) (x : ℝ) : ℝ := hbK k x / hbJ k x

theorem step_pos (k : ℕ) (h : 0 < β) : 0 < step k β :=
  div_pos (hbK_pos k h) (J_pos k β)

theorem step_relation (k : ℕ) (h : 0 < β) :
    step k β * step (k + 2) β = 1 - ((k : ℝ) + 2) / β * step k β := by
  have hj := J_pos k β
  have hj' := J_pos (k+2) β
  unfold step
  field_simp
  linear_combination hbJ k β * ibp_a k β - hbK k β * ibp_b k β

theorem level_step (n : ℕ) (h : 0 < β) :
    linkLevel (n + 1) β = linkLevel n β * step (2 * (n + 1)) β := by
  have hj := J_pos (2 * (n + 1)) β
  have hk := hbK_pos (2 * (n + 1)) h
  unfold linkLevel linkEnergy
  rw [Finset.sum_range_succ, neg_add, Real.exp_add]
  unfold lnRatio step
  rw [neg_sub, Real.exp_sub, Real.exp_log hk, Real.exp_log hj]

theorem level_recurrence (n : ℕ) (h : 0 < β) :
    linkLevel (n + 2) β =
      linkLevel n β - (2 * ((n + 2 : ℕ) : ℝ) / β) * linkLevel (n + 1) β := by
  rw [level_step (n+1) h, level_step n h,
    show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by omega,
    mul_assoc, step_relation _ h]
  push_cast
  ring

theorem weyl_zero (x : ℝ) : su2WeylI0 x = hbJ 2 x := by
  unfold su2WeylI0 hbJ
  congr 1
  funext θ
  ring

theorem weyl_one (x : ℝ) : su2WeylI1 x = hbK 2 x := by
  unfold su2WeylI1 hbK
  congr 1
  funext θ
  ring

/-- All spins, using the actual interval integrals on both sides. -/
theorem spinCharRatio_eq_linkLevel (n : ℕ) (h : 0 < β) :
    su2SpinCharRatio n β = linkLevel n β := by
  have hz : linkLevel 0 β = 1 := by rw [linkLevel, linkEnergy_zero, neg_zero, Real.exp_zero]
  have h0 := (su2SpinChar_low_spins_alignment β).2.1.trans hz.symm
  have h1 : su2SpinCharRatio 1 β = linkLevel 1 β := by
    rw [(su2SpinChar_low_spins_alignment β).2.2.2.1, su2CharRatio1,
      weyl_one, weyl_zero, level_step 0 h, hz, one_mul]
    rfl
  suffices ∀ m : ℕ, su2SpinCharRatio m β = linkLevel m β ∧
      su2SpinCharRatio (m+1) β = linkLevel (m+1) β from (this n).1
  intro m
  induction m with
  | zero => exact ⟨h0,h1⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [(su2SpinCharRatio_three_term_recurrence m h.ne').2,
      ih.1, ih.2, level_recurrence m h]

theorem character_level (n : ℕ) (h : 0 < β) :
    su2SpinCharWeylNum n β = ((n : ℝ) + 1) * hbJ 2 β * linkLevel n β := by
  have hh := spinCharRatio_eq_linkLevel n h
  unfold su2SpinCharRatio at hh
  rw [weyl_zero, Nat.cast_add, Nat.cast_one] at hh
  have hj := J_pos 2 β
  rw [div_eq_iff (by positivity)] at hh
  exact hh.trans (mul_comm _ _)

/-- The positive scale in the normalized margin, with index k = 2(n-1). -/
def scale (k : ℕ) (B : ℝ) : ℝ := Real.sqrt (B ^ 2 + (((k : ℝ) + 2) / 2) ^ 2)

theorem scale_pos (k : ℕ) (B : ℝ) : 0 < scale k B := by
  unfold scale
  positivity

/-- Control the derivative of K using the upper Amos estimate one order later. -/
theorem next_scale (k : ℕ) {x B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) :
    x * (hbJ k x - hbJ (k + 2) x) ≤
      (1 + scale k B - ((k : ℝ) + 2) / 2) * hbK k x := by
  have up := amos_upper (k + 2) hx
  push_cast at up
  have hs : Real.sqrt (x ^ 2 + (((k : ℝ) + 2) / 2) ^ 2) ≤ scale k B := by
    exact Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ hx hxB 2) _)
  have hi := up.trans (mul_le_mul_of_nonneg_right (sub_le_sub hs le_rfl) (J_pos _ _).le)
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
  linear_combination x * hi + x * ibp_b k x -
    (1 + scale k B - ((k : ℝ) + 2) / 2) * ibp_a k x

/-- Use a fixed upper endpoint in the multiplier before differentiating. -/
def reserve (k : ℕ) (B x : ℝ) : ℝ :=
  (1 + scale k B) * amosFn k ((k : ℝ) + 2) x - x ^ (k + 2) * hbK k x ^ 2

theorem reserve_deriv (k : ℕ) (B x : ℝ) :
    HasDerivAt (reserve k B)
      (2 * x ^ (k + 1) * hbK k x *
       ((1 + scale k B - ((k : ℝ) + 2) / 2) * hbK k x -
        x * (hbJ k x - hbJ (k + 2) x))) x := by
  have h := ((hasDerivAt_amosFn k ((k : ℝ) + 2) x).const_mul (1 + scale k B)).sub
    ((hasDerivAt_pow (k + 2) x).mul ((hasDerivAt_hbK k x).pow 2))
  refine h.congr_deriv ?_
  rw [show k + 2 - 1 = k + 1 by omega, show x ^ (k+2) = x ^ (k+1) * x by ring]
  rw [Pi.pow_apply]
  push_cast
  ring

theorem reserve_nonneg (k : ℕ) (h : 0 ≤ β) : 0 ≤ reserve k β β := by
  have hm : MonotoneOn (reserve k β) (Icc 0 β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 β) ?_ ?_ ?_
    · exact fun x _ ↦ (reserve_deriv k β x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (reserve_deriv k β x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(reserve_deriv k β x).deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx.1.le _))
        (hbK_nonneg k hx.1.le)) (sub_nonneg.mpr (next_scale k hx.1.le hx.2.le))
  have hz : reserve k β 0 = 0 := by simp [reserve, amosFn_zero]
  exact hz.symm.le.trans (hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h)

theorem normalized_step_margin (k : ℕ) (h : 0 < β) :
    (1 + scale k β) * (step k β * step (k + 2) β) ≤ scale k β * step k β ^ 2 := by
  have ht := reserve_nonneg k h.le
  unfold reserve amosFn at ht
  rw [show β ^ (k+2) = β ^ (k+1) * β by ring] at ht
  have hc : β * hbK k β ^ 2 ≤ (1 + scale k β) *
      (β * (hbK k β * hbK k β) + ((k : ℝ) + 2) * hbK k β * hbJ k β -
        β * (hbJ k β * hbJ k β)) := by
    apply le_of_mul_le_mul_left _ (pow_pos h (k+1))
    linarith only [ht]
  rw [step_relation _ h]
  have hj := J_pos k β
  unfold step
  field_simp
  linarith only [hc]

/-- The gain left after the representation dimension has been removed. -/
def gain (n : ℕ) (x : ℝ) : ℝ := 1 + 1 / Real.sqrt (x ^ 2 + ((n : ℝ) + 2) ^ 2)

theorem gain_gt_one (n : ℕ) (x : ℝ) : 1 < gain n x := by
  unfold gain
  exact lt_add_of_pos_right _ (by positivity)

theorem normalized_turan_margin (n : ℕ) (h : 0 < β) :
    gain n β * (linkLevel n β * linkLevel (n + 2) β) ≤ linkLevel (n + 1) β ^ 2 := by
  let k := 2 * (n + 1)
  have eq : gain n β = (1 + scale k β) / scale k β := by
    have hz := scale_pos k β
    have hh : Real.sqrt (β ^ 2 + ((n : ℝ) + 2) ^ 2) = scale k β := by
      unfold scale k
      push_cast
      ring_nf
    rw [gain, hh, add_div, div_self hz.ne', add_comm]
  rw [level_step (n+1) h, level_step n h,
    show 2 * (n + 1 + 1) = k + 2 by unfold k; omega, eq, div_mul_eq_mul_div]
  apply (div_le_iff₀ (scale_pos k β)).mpr
  have hm := mul_le_mul_of_nonneg_left (normalized_step_margin k h)
    (sq_nonneg (linkLevel n β))
  change (1 + scale k β) *
    (linkLevel n β * (linkLevel n β * step k β * step (k+2) β)) ≤
    (linkLevel n β * step k β) ^ 2 * scale k β
  linarith only [hm]

theorem spin_integral_margin (n : ℕ) (h : 0 < β) :
    gain n β * (su2SpinCharRatio n β * su2SpinCharRatio (n + 2) β) ≤
      su2SpinCharRatio (n + 1) β ^ 2 := by
  simp_rw [spinCharRatio_eq_linkLevel _ h]
  exact normalized_turan_margin n h

theorem spin_character_margin (n : ℕ) (h : 0 < β) :
    ((n : ℝ) + 2) ^ 2 * gain n β *
      (su2SpinCharWeylNum n β * su2SpinCharWeylNum (n + 2) β) ≤
    ((n : ℝ) + 1) * ((n : ℝ) + 3) * su2SpinCharWeylNum (n + 1) β ^ 2 := by
  simp_rw [character_level _ h]
  push_cast
  have hh := mul_le_mul_of_nonneg_left (normalized_turan_margin n h)
    (show 0 ≤ ((n : ℝ)+1) * ((n : ℝ)+3) * ((n : ℝ)+2)^2 * hbJ 2 β ^ 2 by positivity)
  linarith only [hh]

theorem four_thirds (h : 0 < β) :
    (4 / 3 : ℝ) * (su2SpinCharWeylNum 0 β * su2SpinCharWeylNum 2 β) <
      su2SpinCharWeylNum 1 β ^ 2 := by
  have hh := spin_character_margin 0 h
  norm_num at hh
  have ha : 0 < su2SpinCharWeylNum 0 β * su2SpinCharWeylNum 2 β := by
    rw [character_level _ h, character_level _ h]
    have hj := J_pos 2 β
    have hl := linkLevel_pos 0 β
    have hm := linkLevel_pos 2 β
    positivity
  linarith only [hh, mul_lt_mul_of_pos_right (gain_gt_one 0 β) ha]

theorem gain_mono (n : ℕ) {B : ℝ} (hx : 0 ≤ β) (hb : β ≤ B) :
    gain n B ≤ gain n β := by
  unfold gain
  gcongr

/-- Positive moments at every order for every positive coupling. -/
theorem spin_pos (n : ℕ) (h : 0 < β) : 0 < su2SpinCharRatio n β := by
  rw [spinCharRatio_eq_linkLevel n h]
  exact linkLevel_pos n β

theorem spin_zero (n : ℕ) : su2SpinCharRatio (n+1) 0 = 0 := by
  have hh := su2SpinCharWeylNum_two_mul_eq_bessel_diff (n+1) 0
  have hh' : ∀ m : ℕ, su2BesselCos (m+1) 0 = 0 := by
    intro m
    have ha := su2BesselCos_succ_eq_beta_weyl m 0
    rw [zero_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by positivity)
  rw [hh' n, hh' (n+2)] at hh
  have hw : su2SpinCharWeylNum (n+1) 0 = 0 := by linarith
  rw [su2SpinCharRatio, hw, zero_div]

theorem spin_nonneg (n : ℕ) (h : 0 ≤ β) : 0 ≤ su2SpinCharRatio n β := by
  rcases h.eq_or_lt with rfl | h
  · cases n with
    | zero => rw [(su2SpinChar_low_spins_alignment 0).2.1]; norm_num
    | succ n => exact (spin_zero n).ge
  exact (spin_pos _ h).le

theorem bounded_spin_margin (n : ℕ) {B : ℝ} (hx : 0 ≤ β) (hb : β ≤ B) :
    gain n B * (su2SpinCharRatio n β * su2SpinCharRatio (n+2) β) ≤
      su2SpinCharRatio (n+1) β ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [spin_zero (n+1), spin_zero n]
    simp
  exact (mul_le_mul_of_nonneg_right (gain_mono n hx.le hb)
    (mul_nonneg (spin_nonneg _ hx.le) (spin_nonneg _ hx.le))).trans (spin_integral_margin n hx)

variable {ι : Type*}

/-- Repeated multiplication of normalized modes. The strengths need not be equal. -/
theorem product_margin (n : ℕ) (s : Finset ι) (x : ι → ℝ) {B : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ B) :
    gain n B ^ s.card * ((∏ i ∈ s, su2SpinCharRatio n (x i)) *
      (∏ i ∈ s, su2SpinCharRatio (n+2) (x i))) ≤
      (∏ i ∈ s, su2SpinCharRatio (n+1) (x i)) ^ 2 := by
  have hh : 0 ≤ gain n B := zero_le_one.trans (gain_gt_one n B).le
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ bounded_spin_margin n (hx i hi) (hb i hi))
  exact mul_nonneg hh (mul_nonneg (spin_nonneg _ (hx i hi)) (spin_nonneg _ (hx i hi)))

/-- Recover the factor 4/3 on the normalized product itself as soon as
    the number of factors pays one third of the inverse single-step margin. -/
theorem product_four_thirds (s : Finset ι) (x : ι → ℝ) {B : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hb : ∀ i ∈ s, x i ≤ B)
    (hlen : Real.sqrt (B ^ 2 + 4) ≤ 3 * s.card) :
    (4 / 3 : ℝ) * (∏ i ∈ s, su2SpinCharRatio 2 (x i)) ≤
      (∏ i ∈ s, su2SpinCharRatio 1 (x i)) ^ 2 := by
  have hp := product_margin 0 s x hx hb
  have hv (i : ι) : su2SpinCharRatio 0 (x i) = 1 :=
    (su2SpinChar_low_spins_alignment _).2.1
  simp only [hv, Finset.prod_const_one, one_mul] at hp
  refine (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg
    (fun i hi ↦ spin_nonneg 2 (hx i hi)))).trans hp
  have hw : 0 < Real.sqrt (B ^ 2 + 4) := by positivity
  have hh : 1 / 3 ≤ (s.card : ℝ) * (1 / Real.sqrt (B ^ 2 + 4)) := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by norm_num) hw).mpr (by linarith)
  have hk := one_add_mul_le_pow (show -2 ≤ 1 / Real.sqrt (B ^ 2 + 4) by
    exact le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) s.card
  have he : gain 0 B = 1 + 1 / Real.sqrt (B ^ 2 + 4) := by norm_num [gain]
  rw [he]
  exact le_trans (by linarith only [hh]) hk

/-- On one normalized link the dimension factor cannot be counted a second time. -/
theorem single_normalized_below_four_thirds (h : 12 < β) :
    su2SpinCharRatio 1 β ^ 2 < (4 / 3 : ℝ) * su2SpinCharRatio 2 β := by
  have hb : 0 < β := by linarith
  have h1 : step 2 β ≤ 1 := by
    have hu := linkLevel_le_one 1 hb
    rw [level_step 0 hb, linkLevel, linkEnergy_zero, neg_zero, Real.exp_zero, one_mul] at hu
    exact hu
  have h2 : 3 / 4 < step 4 β := by
    have hs : β ≤ Real.sqrt (β ^ 2 + 9) := by
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hl := amos_lower 4 hb.le
    norm_num at hl
    have hj := J_pos 4 β
    rw [step, lt_div_iff₀ hj]
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [hl, mul_lt_mul_of_pos_right
      (show 3 / 4 * β < Real.sqrt (β ^ 2 + 9) - 3 by linarith) hj]
  rw [spinCharRatio_eq_linkLevel _ hb, spinCharRatio_eq_linkLevel _ hb, level_step 1 hb,
    sq, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (linkLevel_pos _ _)
  rw [level_step 0 hb, linkLevel, linkEnergy_zero, neg_zero, Real.exp_zero, one_mul]
  change step 2 β < 4 / 3 * step 4 β
  linarith only [h1,h2]

end
end Aperanton.QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D
