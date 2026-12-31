/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
import Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D

/-!
# Arbitrary masks of the original two-loop Wilson rows in the power window

The variation is bounded after the drift is multiplied into the ratio.
The sum controls gaps in the mask and the individual comparison survives.
There is no claim on steps outside the window.
-/

namespace Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

open Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D (schedule_step)
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D

set_option autoImplicit false
noncomputable section

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D SU2Group L₂
local notation "coupling" => twoLoopBetaSchedule SU2Group L₂

def radius (w i : ℕ) := 128 * (2^i*w)

theorem radius_pos {w : ℕ} (hw : 0 < w) (i : ℕ) : 0 < radius w i := by
  unfold radius
  positivity

theorem radius_step (w i : ℕ) : radius w (i+1) = 2 * radius w i := by
  unfold radius
  ring

theorem schedule_span {β : ℕ → ℝ} {C : ℝ} {J : ℕ}
    (h : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    {n m : ℕ} (hn : J ≤ n) (hm : n ≤ m) :
    β n ≤ β m ∧ β m ≤ β n + ((m-n : ℕ) : ℝ)*C := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨l,u⟩ := h k (by omega)
    rw [show k + 1 - n = k - n + 1 by omega, Nat.cast_add, Nat.cast_one]
    exact ⟨ih.1.trans l, by linarith only [u,ih.2]⟩

/-- Price one backward beta ratio on the scale of the two rows it compares.
Only the coupling of the actual torus has to clear the power threshold. -/
theorem drift_price {β : ℕ → ℝ} {C : ℝ} {J : ℕ}
    (hp : ∀ k, 0 < β k) (hc : 0 ≤ C)
    (h : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    {m n t : ℕ} (hn : J ≤ n) (hm : n < m) (hd : m - n ≤ t)
    (ht : 1 ≤ t) (hC : 2 * C ≤ t) (hb : (t : ℝ) ^ 300 ≤ β m) :
    1 - decay t ≤ (β n / β (n+1))^2 ∧ (β n / β (n+1))^2 ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := schedule_span h hn hm.le
  have h₂ := (schedule_span h (n := n+1) (by omega) hm).1
  have h₃ := mul_le_mul_of_nonneg_right
    (show ((m-n:ℕ):ℝ) ≤ t by exact_mod_cast hd) hc
  have h₄ : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [ht']⟩
  have h₅ : 2*(t:ℝ)*C * Real.sqrt t ≤ β m := by
    calc
      _ ≤ 2*(t:ℝ)*C * t := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ ≤ (t:ℝ)^3 := by linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg (t:ℝ))]
      _ ≤ _ := (pow_le_pow_right₀ ht' (by norm_num : 3 ≤ 300)).trans hb
  have ht₀ : (0:ℝ) < t := by linarith only [ht']
  have h₆ : 2*(t:ℝ)*C ≤ decay t * β m := by
    rw [decay, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h₅
  have h₇ : 1-decay t/2 ≤ β n / β m := by
    rw [le_div_iff₀ (hp m)]
    linarith only [h₁.2,h₃,h₆]
  have h₈ := h₇.trans (div_le_div_of_nonneg_left (hp n).le (hp _) h₂)
  exact ⟨by linarith only [h₈, sq_nonneg (β n / β (n+1) - 1)],
    pow_le_one₀ (div_nonneg (hp _).le (hp _).le) ((div_le_one (hp _)).mpr (h n hn).1)⟩

theorem geometric_step {n : ℕ} (hn : 0 < n) :
    decay (2*n) ≤ 3/4 * decay n := by
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  have h : (4:ℝ) ≤ 3 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  unfold decay
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
  field_simp
  linarith

/-- Clipping before telescoping allows any subset, including a late start. -/
theorem mask_cost {w H k : ℕ} (hw : 0 < w) (hH : 0 < H) {A : Finset ℕ}
    (hA : A ⊆ Finset.range k) (hr : ∀ i ∈ A, H ≤ radius w i) :
    ∑ i ∈ A, decay (radius w i) ≤ 4 * decay H := by
  let f (i : ℕ) := min (decay H) (decay (radius w i))
  have h (i : ℕ) : f (i+1) ≤ f i := by
    apply min_le_min le_rfl
    rw [radius_step]
    exact decay_anti (radius_pos hw _) (by omega)
  have g (i : ℕ) (hi : i ∈ A) : decay (radius w i) ≤ 4 * (f i - f (i+1)) := by
    have h₁ : f i = decay (radius w i) := min_eq_right (decay_anti hH (hr i hi))
    have h₂ : f (i+1) ≤ decay (2*radius w i) := by
      rw [← radius_step]
      exact min_le_right _ _
    linarith only [h₁,h₂,geometric_step (radius_pos hw i)]
  refine (Finset.sum_le_sum g).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hA
    (fun i _ _ ↦ sub_nonneg.mpr (h i))).trans ?_
  rw [Finset.sum_range_sub' f]
  exact (sub_le_self _ (le_min (decay_pos hH).le (decay_pos (radius_pos hw k)).le)).trans
    (min_le_left _ _)

theorem sub_sum_le_product (A : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ i ∈ A, 0 ≤ d i)
    (hu : ∀ i ∈ A, d i ≤ 1) : 1 - ∑ i ∈ A, d i ≤ ∏ i ∈ A, (1-d i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h₀ := hd i (Finset.mem_insert_self _ _)
    have h₁ := hu i (Finset.mem_insert_self _ _)
    have h₂ := fun j (hj : j ∈ s) ↦ hd j (Finset.mem_insert_of_mem hj)
    have h₃ := ih h₂ (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact le_trans (by linarith only [mul_nonneg h₀ (Finset.sum_nonneg h₂)])
      (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₁))

def Paid (u g : ℕ → ℝ) (A : Finset ℕ) (H : ℕ) : Prop :=
  (∀ i ∈ A, 0 < u i ∧ 1/2 ≤ ratio u g i) ∧
  (∑ i ∈ A, max (1 - ratio u g i) 0) ≤ 12 * decay H ∧
  (1 - 12 * decay H) * (∏ i ∈ A, u i) ≤ ∏ i ∈ A, (256*g i*u (i+1))

theorem pay {u g : ℕ → ℝ} {w k H : ℕ} {A : Finset ℕ}
    (hw : 0 < w) (hH : 2304 ≤ H) (hA : A ⊆ Finset.range k)
    (hr : ∀ i ∈ A, H ≤ radius w i)
    (hg : ∀ i ∈ A, 1 - decay (radius w i) ≤ g i)
    (hu : ∀ i ∈ A, 0 < u i ∧
      (1 - decay (radius w i)) * u i ≤ 256 * (1 + decay (radius w i)) * u (i + 1)) :
    Paid u g A H := by
  let d (i : ℕ) := 3 * decay (radius w i)
  have hd (i : ℕ) : 0 ≤ d i := mul_nonneg (by norm_num) (decay_pos (radius_pos hw i)).le
  have he (i : ℕ) (hi : i ∈ A) : decay (radius w i) ≤ 1/48 := decay_small (hH.trans (hr i hi))
  have h₁ (i : ℕ) (hi : i ∈ A) : d i ≤ 1/2 := by unfold d; linarith only [he i hi]
  have h₂ (i : ℕ) (hi : i ∈ A) : 1 - d i ≤ ratio u g i := by
    have hn := (decay_pos (radius_pos hw i)).le
    refine le_trans ?_ (ratio_lower hn (hu i hi).1 (by linarith [he i hi,hg i hi]) (hu i hi).2)
    rw [le_div_iff₀ (by positivity)]
    unfold d
    linarith only [sq_nonneg (decay (radius w i)),
      mul_le_mul_of_nonneg_right (hg i hi) (by linarith only [he i hi] : 0 ≤ 1-decay (radius w i))]
  have h₃ : ∑ i ∈ A, d i ≤ 12 * decay H := by
    unfold d
    rw [← Finset.mul_sum]
    linarith only [mask_cost hw (by omega : 0 < H) hA hr]
  refine ⟨fun i hi ↦ ⟨(hu i hi).1, by linarith only [h₁ i hi,h₂ i hi]⟩,
    le_trans (Finset.sum_le_sum fun i hi ↦ max_le (by linarith only [h₂ i hi]) (hd i)) h₃, ?_⟩
  have h₄ (i : ℕ) (hi : i ∈ A) : 0 ≤ 1-d i := by linarith only [h₁ i hi]
  have h₅ := (sub_le_sub_left h₃ 1).trans (sub_sum_le_product A d (fun i _ ↦ hd i)
    (fun i hi ↦ by linarith only [h₁ i hi]))
  refine (mul_le_mul_of_nonneg_right h₅ (Finset.prod_nonneg fun i hi ↦ (hu i hi).1.le)).trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i hi ↦ mul_nonneg (h₄ i hi) (hu i hi).1.le)
    (fun i hi ↦ (le_div_iff₀ (hu i hi).1).mp (h₂ i hi))

set_option maxHeartbeats 1200000 in
-- The two rows live on the same dependent torus at m. Their beta drift looks backwards.
/-- No cardinality or interval hypothesis on the mask, and the thresholds precede the mask.
The uncut comparison has no degree hypothesis. The second assertion uses the actual raw Q. -/
theorem all_masks (o : Channel) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    ∃ J T : ℕ, 2304 ≤ T ∧ ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ) (j m w H : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M K m))) (A : Finset ℕ),
      let βs := coupling b e
      let N := twoLoopTorusSide M K m
      let g := drift o βs m
      J ≤ j → 0 < w → T ≤ H → A ⊆ Finset.range (m-j) →
      (∀ i ∈ A, H ≤ radius w i ∧ 16*(radius w i)^36 ≤ N ∧
        (radius w i : ℝ)^300 ≤ βs m) →
      Paid (rows o βs m w z) g A H ∧
      ∀ D : ℕ, 8 * Real.exp 1 * βs m ≤ D →
        (∀ i ∈ A, allowance N D (2^i*w) (βs m) ≤ decay (radius w i)*(coeff o / 2)) →
        Paid (contracts D o βs m w z) g A H := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (schedule_step hb hl he)
  obtain ⟨T,hT₀,hT⟩ := weighted_rows o
  obtain ⟨B,hB⟩ := exists_nat_gt (2*(4*c₁))
  have hc := (oneLoopSlope_and_dyadicStep_pos SU2Group L₂).1
  obtain ⟨_,hpos,_⟩ := twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl
  refine ⟨J,max T B,hT₀.trans (le_max_left _ _),?_⟩
  intro M _ K j m w H z A βs N g hj hw hH hA hp
  have ht := (le_max_left _ _).trans hH
  have hr := fun i (hi : i ∈ A) ↦ (hp i hi).1
  have hg (i : ℕ) (hi : i ∈ A) : 1 - decay (radius w i) ≤ g i := by
    have hi' := Finset.mem_range.mp (hA hi)
    have hd : m-(m-i-1) ≤ radius w i := by
      have hs : i < 2^i*w := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hw)
      unfold radius
      omega
    have hC : 2*(4*c₁) ≤ (radius w i : ℝ) :=
      hB.le.trans (by exact_mod_cast ((le_max_right _ _).trans hH).trans (hr i hi))
    have hg' := (drift_price hpos (show 0 ≤ 4*c₁ by positivity) hJ (by omega : J ≤ m-i-1)
      (by omega : m-i-1 < m) hd (radius_pos hw i) hC (hp i hi).2.2).1
    rw [show m-i-1+1 = m-i by omega] at hg'
    unfold g drift
    cases o with
    | stress => exact sub_le_self _ (decay_pos (radius_pos hw i)).le
    | pseudo => exact hg'
  obtain ⟨l,hl'⟩ := twoLoopTorusSide_even M K m
  have hN : twoLoopTorusSide M K m = 2*l := hl'.trans (two_mul l).symm
  have hs (i : ℕ) (hi : i ∈ A) : 2 ≤ l := by
    have hx := (hp i hi).2.1
    have hN' : N = 2*l := hN
    have hrp := pow_pos (radius_pos hw i) 36
    omega
  constructor
  · apply pay hw (hT₀.trans ht) hA hr hg
    intro i hi
    unfold rows
    rw [pow_succ', mul_assoc 2]
    exact (hT hN (hs i hi) (by positivity : 0 < 2^i*w)
      (ht.trans (hr i hi)) (hp i hi).2.1 (hp i hi).2.2 z).1
  intro D hd hcost
  apply pay hw (hT₀.trans ht) hA hr hg
  intro i hi
  unfold contracts
  rw [pow_succ', mul_assoc 2]
  exact (hT hN (hs i hi) (by positivity : 0 < 2^i*w)
    (ht.trans (hr i hi)) (hp i hi).2.1 (hp i hi).2.2 z).2 D hd (hcost i hi)

/-- The source q^9 degree test pays for every old width simultaneously.
Here c is the lower calibration, and η is the allocated fraction. -/
theorem degree_price {N D w : ℕ} [NeZero N] {q η c β : ℝ} (o : Channel)
    (hw : 0 < w) (hq : ((128 * w : ℕ) : ℝ) ≤ q)
    (hc : 163840000 * (η * c) ≤ coeff o)
    (hd : 2048 * ((faces N : ℝ) * β ^ 2 * q ^ 9) ≤ η * c * (2 : ℝ) ^ D) :
    allowance N D w β ≤ decay (128*w)*(coeff o/20000) := by
  have hn : (1:ℝ) ≤ ((128*w:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 128*w)
  have hq₀ : 0 < q := by linarith
  have hz : 0 < ((128*w:ℕ):ℝ) := by linarith
  have ht : Real.sqrt ((128*w:ℕ):ℝ) ≤ q :=
    (Real.sqrt_le_iff.mpr ⟨hz.le, by nlinarith only [hn]⟩).trans hq
  have hu : 1024*(w:ℝ) ≤ 8*q := by
    push_cast at hq
    linarith
  have h₁ := mul_le_mul (pow_le_pow_left₀ (by positivity) hu 8) ht
    (Real.sqrt_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (faces N:ℝ)*β^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℝ)^D by positivity)
  unfold allowance decay
  rw [one_div (Real.sqrt _), inv_mul_eq_div, le_div_iff₀ (by positivity), div_pow, one_pow]
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_one]
  linarith only [h₂,h₃,hd]

end
end Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
