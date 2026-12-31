/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
import Aperanton.TwoSidedStressBoxAndTheSignedWilsonLogResponse4D

/-!
# The physical finite Haar degree for both Wilson tests

Charge all rows and the stress box at one common degree with the exact
calibration, allowing any nonnegative increase of that degree.
-/

namespace Aperanton.HaarDegreeAtThePhysicalWilsonMaskAndBox4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open Aperanton.TwoSidedStressBoxAndTheSignedWilsonLogResponse4D
open Aperanton.WilsonStressBoxAndRetention4D
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D

set_option autoImplicit false
noncomputable section

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D SU2Group L₂
local notation "coupling" => twoLoopBetaSchedule SU2Group L₂

def floorCoeff := min (coeff .pseudo) (coeff .stress) / 2 * (64/133)^8

def eta (m : ℕ) : ℝ := 1 / (2^30 * ((m:ℝ)+1)^2)

def degree (N : ℕ) [NeZero N] (m q : ℕ) (β : ℝ) : ℕ :=
  ⌈max (8*Real.exp 1*β)
    (Real.log (2048*((faces N:ℝ)*β^2*(q:ℝ)^9)/(eta m*floorCoeff)) / Real.log 2)⌉₊

theorem calibration (o : Channel) (m : ℕ) :
    0 < eta m * floorCoeff ∧ 163840000 * (eta m * floorCoeff) ≤ coeff o := by
  have hp := lt_min (coeff_pos .pseudo) (coeff_pos .stress)
  have hm : min (coeff .pseudo) (coeff .stress) ≤ coeff o := by
    cases o
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hc : 0 < floorCoeff := by unfold floorCoeff; positivity
  have hl : floorCoeff ≤ coeff o := by
    unfold floorCoeff
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans (by linarith)
  have he : 163840000 * eta m ≤ 1 := by
    unfold eta
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ)]
  exact ⟨by unfold eta; positivity,
    by rw [← mul_assoc]; exact (mul_le_of_le_one_left hc.le he).trans hl⟩

theorem degree_spec (N : ℕ) [NeZero N] (m q p : ℕ) (β : ℝ) :
    let D := degree N m q β + p
    8 * Real.exp 1 * β ≤ D ∧
    2048 * ((faces N:ℝ)*β^2*(q:ℝ)^9) ≤ eta m*floorCoeff*(2:ℝ)^D := by
  intro D
  let x := 2048 * ((faces N:ℝ)*β^2*(q:ℝ)^9)/(eta m*floorCoeff)
  have h₀ : max (8*Real.exp 1*β) (Real.log x / Real.log 2) ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ p))
  have h₁ := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp ((le_max_right _ _).trans h₀)
  refine ⟨(le_max_left _ _).trans h₀,?_⟩
  rw [mul_comm (eta m * floorCoeff), ← div_le_iff₀ (calibration .stress m).1]
  change x ≤ (2:ℝ)^D
  by_cases h : 0 < x
  · rw [← Real.exp_log h]
    simpa only [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] using
      Real.exp_le_exp.mpr h₁
  · exact le_trans (le_of_not_gt h) (by positivity)

theorem covers_width {N : ℕ} [NeZero N] {m q p v : ℕ} (β : ℝ) (o : Channel)
    (hv : 0 < v) (hq : 128 * v ≤ q) :
    let D := degree N m q β + p
    allowance N D v β ≤ decay (128*v) * (coeff o / 2) ∧
      allowance N D v β ≤ coeff o / 20000 := by
  intro D
  have h := degree_price o hv (Nat.cast_le.mpr hq) (calibration o m).2 (degree_spec N m q p β).2
  have hd : decay (128*v) ≤ 1 := by
    have h₁ := decay_anti (show 0 < 1 by decide) (by omega : 1 ≤ 128*v)
    simpa only [decay,Nat.cast_one,Real.sqrt_one,div_one] using h₁
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (by linarith only [coeff_pos o])
    (decay_pos (by positivity : 0 < 128*v)).le),
    h.trans (mul_le_of_le_one_left (div_nonneg (coeff_pos _).le (by norm_num)) hd)⟩

set_option maxHeartbeats 950000 in
-- Specialize both comparisons at the same degree, even when the mask omits its last step.
/-- No degree hypotheses. A single degree at q pays simultaneously for arbitrary
row subsets in the window. When the endpoint itself is in the window the same
degree pays for the stress box, relative to the uncut reference. -/
theorem joint (o : Channel) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    ∃ J T : ℕ, 2304 ≤ T ∧ ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ) (j m w H p : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M K m))) (A : Finset ℕ),
      let βs := coupling b e
      let N := twoLoopTorusSide M K m
      let g := drift o βs m
      let v := 2^(m-j)*w
      let q := 128*v
      let D := degree N m q (βs m) + p
      J ≤ j → 0 < w → T ≤ H → A ⊆ Finset.range (m-j) →
      (∀ i ∈ A, H ≤ radius w i ∧ 16*(radius w i)^36 ≤ N ∧
        (radius w i : ℝ)^300 ≤ βs m) →
      Paid (rows o βs m w z) g A H ∧ Paid (contracts D o βs m w z) g A H ∧
      (H ≤ q → 16*q^36 ≤ N → (q:ℝ)^300 ≤ βs m →
        let B := loss (signal .stress (reference v (βs m)) z) v
        let F := priced D .stress (βs m) z
        0 < B ∧ Real.log (loss (signal .stress (βs m) z) v / B) + 1/2^29 < 28483/100000 ∧
        2 * (early (βs m) z v - displaced (βs m) z v) < early (βs m) z v / 48 ∧
        0 < loss F v ∧ Real.log (loss F v / B) + 1/2^29 < 28483/100000 ∧
        2 * (earlyOf F v - displacedOf F v) < earlyOf F v / 48) := by
  obtain ⟨J,T,h₀,hT⟩ := all_masks o hb hl he
  obtain ⟨R,hR⟩ := signed_response
  refine ⟨J,max T R,h₀.trans (le_max_left _ _),?_⟩
  intro M _ K j m w H p z A βs N g v q D hj hw hH hA h
  have hd := (degree_spec N m q p (βs m)).1
  obtain ⟨h₁,h₂⟩ := hT K j m w H z A hj hw ((le_max_left _ _).trans hH) hA h
  refine ⟨h₁,h₂ D hd ?_,?_⟩
  · intro i hi
    have hi' := (Finset.mem_range.mp (hA hi)).le
    have hq : 128*(2^i*w) ≤ q :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi'))
    exact (covers_width (N := N) (m := m) (p := p) (βs m) o (by positivity) hq).1
  intro hq hs hβ
  have hv : 8 ≤ v := by unfold q at hq; omega
  obtain ⟨l,hl'⟩ := twoLoopTorusSide_even M K m
  have hN : twoLoopTorusSide M K m = 2*l := hl'.trans (two_mul l).symm
  have hL : 2 ≤ l := by
    have ha : 0 < q^36 := by unfold q; positivity
    have hb' : N = 2*l := hN
    omega
  obtain ⟨hB,_,_,ht,hu,hf⟩ := hR hN hL hv (by omega : R ≤ q) hs hβ z
  have hcost := (covers_width (N := N) (m := m) (p := p) (βs m) .stress
    (by omega : 0 < v) (le_refl (128*v))).2
  obtain ⟨hF,_,hx,hy⟩ := hf D hd hcost
  exact ⟨hB,ht,hu,hF,hx,hy⟩

end
end Aperanton.HaarDegreeAtThePhysicalWilsonMaskAndBox4D
