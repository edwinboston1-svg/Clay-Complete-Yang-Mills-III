/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
import Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D

/-!
# The centered Wilson current after one Green sum

Control the second Green kernel on a dyadic scale b up to the
diffusive time 2560 b². The cost of the kernel grows linearly
with b, for every link configuration.

Use the exact Wilson response for the squared mass of the
integrated centered current. Only seven possible neighbors
contribute to the remaining mixed term, even after two Green
sums. The second moment of the load pays for the growth of the
kernel on scales of order the square root of the coupling.
-/

namespace Aperanton.SecondGreenSumAndSpreadOfTheCenteredWilsonCurrent4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (cutoff cutoff_succ time size size_nn mass_le spike_size heat later compose cauchy
   mixed mixed_bound)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
  (EvenPeriods even_lower budget budget_cont mean_budget far_cont far_fixed)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (Exterior twice twice_exterior interaction interaction_cont spread spread_cont spread_response)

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

variable [∀ i, NeZero (N i)]

theorem mass_plus (X Z : Y) : mass (X + Z) ≤ 3 / 2 * mass X + 3 * mass Z := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Pi.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖X x‖ - 2 * ‖Z x‖)]

theorem mass_sums (n : ℕ) (X : ℕ → Y) :
    mass (∑ k ∈ range n, X k) ≤ n * ∑ k ∈ range n, mass (X k) := by
  unfold mass
  rw [sum_comm (s := range n),mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Finset.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [card_range] using
    (sq_sum_le_card_mul_sum_sq (s := range n) (f := fun k ↦ ‖X k x‖))

theorem scaled_mass (X : Y) (a : ℝ) : mass (a • X) = a^2 * mass X := by
  simp only [mass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

theorem green_mass (U : Ω) (r : Fin 4) (X : Y) (n : ℕ) :
    mass (green U r n X) ≤ ((n : ℝ) / 12)^2 * mass X := by
  have h := sum_le_sum (s := range n) (fun k _ ↦ flow_monotone U r k X)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  rw [green_val,scaled_mass]
  refine (mul_le_mul_of_nonneg_left ((mass_sums n (fun k ↦ flow U r k X)).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))) (sq_nonneg _)).trans_eq ?_
  ring

omit [∀ i, NeZero (N i)] in
theorem green_add (U : Ω) (r : Fin 4) (X : Y) (m n : ℕ) :
    green U r (m+n) X = green U r m X + green U r n (flow U r m X) := by
  rw [green_val,green_val,green_val,sum_range_add,smul_add]
  congr 2
  exact sum_congr rfl fun k _ ↦ by rw [Nat.add_comm,compose]

theorem next_piece (U : Ω) (r : Fin 4) (X : Y) {j : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) :
    mass (green U r (7680 * (2^j)^2) (flow U r (cutoff j) X)) ≤
      819200 * 2^j * size X^2 := by
  have h := (later U r (Nat.le_add_right (time (2^j)) (time (2^j))) X).trans
    (heat U r X j hk)
  refine ((green_mass U r _ _).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))).trans_eq ?_
  push_cast
  field_simp
  ring

theorem on_scale (U : Ω) (r : Fin 4) (X : Y) {j : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) :
    mass (green U r (cutoff j) X) ≤ 4915200 * 2^j * size X^2 := by
  induction j with
  | zero =>
    rw [show cutoff 0 = 2560 by rfl,pow_zero]
    refine ((green_mass U r _ _).trans
      (mul_le_mul_of_nonneg_left (mass_le X) (sq_nonneg _))).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  | succ j ih =>
    have hy (i : Fin 4) : 2 ^ j ≤ N i :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) j.le_succ).trans (hk i)
    rw [cutoff_succ,green_add,pow_succ (2 : ℝ)]
    refine (mass_plus _ _).trans ?_
    linarith only [ih hy,next_piece U r X hy]

theorem twice_kernel (U : Ω) (r : Fin 4) (X : Y) (x : Λ) {j : ℕ}
    (hk : ∀ i, 2 ^ j ≤ N i) :
    ‖twice r (cutoff j) U X x‖ ≤ (4915200 * 2^j) * size X := by
  let q := twice r (cutoff j) U X x
  have he : ‖q‖^2 =
      pairing (green U r (cutoff j) (spike x q)) (green U r (cutoff j) X) := by
    rw [← green_symm,spike_pair]
    exact (real_inner_self_eq_norm_sq q).symm
  have hl : (‖q‖^2)^2 ≤
      (4915200 * 2^j * ‖q‖^2) * (4915200 * 2^j * size X^2) := by
    conv_lhs => rw [he]
    have h := on_scale U r (spike x q) hk
    rw [spike_size] at h
    exact (cauchy _ _).trans (mul_le_mul h (on_scale U r X hk) (mass_nn _) (by positivity))
  have hs := size_nn X
  change ‖q‖ ≤ _
  by_cases hq : q = 0
  · rw [hq,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hq
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖q‖^2)
  rw [← sq]
  exact hl.trans_eq (by ring)

def short (r : Fin 4) (K : Ω → Module.End ℝ Y) (t : ℝ) (U : Ω) :=
  mixed r (K U) (noise t U r) (drift t U r)

/-- The radial source can be restricted to the center and its six neighbors.
The operator itself may have arbitrary range in the transverse field. -/
theorem radial_contact (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {K : Ω → Module.End ℝ Y}
    (h : Exterior r K) {t : ℝ} (ht : 0 < t) :
    Continuous (short r K t) ∧
      E t N (fun U ↦ pairing (noise t U r) (K U (drift t U r))) = E t N (short r K t) := by
  let F (x : Λ) (U : Ω) := K U (remote r x (drift t U r)) x
  let Z (x : Λ) (U : Ω) := D (noise t U r x) (F x U)
  have hf (x : Λ) : Continuous (F x) :=
    h.cont (fun U ↦ remote r x (drift t U r)) (far_cont t r x) x
  have hz (x : Λ) (_ : x ∈ univ) : Continuous (Z x) := (noise_cont t r x).inner (hf x)
  have h₀ (x : Λ) : E t N (Z x) = 0 := by
    refine zero_against_fixed hN (hf x) ?_ ht
    intro a s U
    unfold F
    rw [← h.off _ _ (off_move r x a s U),far_fixed]
  have he : short r K t = fun U ↦ pairing (noise t U r) (K U (drift t U r)) -
      ∑ x, Z x U := by
    funext U
    simp only [short,mixed,near,map_sub,Pi.sub_apply,inner_sub_right,sum_sub_distrib,
      pairing,Z,F]
  have ha := pairing_cont (X := fun U ↦ noise t U r) (Z := fun U ↦ K U (drift t U r))
    (noise_cont t r) (h.cont (fun U ↦ drift t U r) (drift_cont t r))
  have hb : Continuous (fun U ↦ ∑ x, Z x U) := continuous_finsetSum _ hz
  rw [he]
  refine ⟨ha.sub hb,?_⟩
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N ha hb,
    Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ Z hz]
  simp only [h₀,sum_const_zero,sub_zero]

theorem radial_bound (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t)
    {r : Fin 4} {K : Ω → Module.End ℝ Y} (h : Exterior r K) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ (U : Ω) (X : Y) (x : Λ), ‖K U X x‖ ≤ C * size X) :
    t * Real.sqrt t * |E t N (fun U ↦ pairing (noise t U r) (K U (drift t U r)))| ≤
      1449 / 2 * C * V := by
  have hp : 0 < t := by linarith
  obtain ⟨hs,h₀⟩ := radial_contact (even_lower he) h hp
  have hu (U : Ω) :
      |(2 * t * Real.sqrt t) * short r K t U| ≤ (7 * C) * budget r t U := by
    have ha := mixed_bound r (K U) hC (hk U) (noise t U r) (drift t U r)
      (Real.sqrt_nonneg t)
    rw [Real.sq_sqrt hp.le] at ha
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t),budget,short]
    linarith only [mul_le_mul_of_nonneg_left ha hp.le]
  have hm := dominate t
    (f := fun U : Ω ↦ (2 * t * Real.sqrt t) * short r K t U)
    (g := fun U : Ω ↦ (7 * C) * budget r t U)
    (continuous_const.mul hs) (continuous_const.mul (budget_cont r t)) hu
  rw [ymExpect4D_const_mul,ymExpect4D_const_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t)] at hm
  rw [h₀]
  linarith only [hm,mul_le_mul_of_nonneg_left (mean_budget he ht r) hC]

theorem mixed_response (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t)
    {j : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (r : Fin 4) :
    t * Real.sqrt t * |E t N (interaction r (cutoff j) t)| ≤ 3561062400 * 2^j * V := by
  have h := radial_bound he ht (twice_exterior r (cutoff j))
    (by positivity : (0 : ℝ) ≤ 4915200 * 2 ^ j)
    (fun U X x ↦ twice_kernel U r X x hk)
  exact h.trans_eq (by ring)

theorem scale_spread (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t)
    {j : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (r : Fin 4) :
    t * Real.sqrt t * E t N (spread r (cutoff j) t) ≤
      (8400 * Real.sqrt t + 3561062400 * 2^j) * V := by
  have hp : 0 < t := by linarith
  have h := spread_response (even_lower he) r hk (le_refl (cutoff j)) hp
  have ha := le_abs_self (E t N (spread r (cutoff j) t) + E t N (interaction r (cutoff j) t))
  have hb := neg_le_abs (E t N (interaction r (cutoff j) t))
  have hc : 0 ≤ t * Real.sqrt t := by positivity
  linarith only [mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_left hb hc,
    mixed_response he ht hk r,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)]

theorem diffusive_spread (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t)
    {j : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (hl : 2 ^ j ≤ 32768 * Real.sqrt t) (r : Fin 4) :
    t * E t N (spread r (cutoff j) t) ≤ 116688892731600 * V := by
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  linarith only [scale_spread he ht hk r,mul_le_mul_of_nonneg_right hl
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Λ))]

end
end Aperanton.SecondGreenSumAndSpreadOfTheCenteredWilsonCurrent4D
