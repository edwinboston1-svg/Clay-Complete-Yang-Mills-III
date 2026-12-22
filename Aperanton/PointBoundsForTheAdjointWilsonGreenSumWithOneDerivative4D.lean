/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D

/-!
# The adjoint Green sum from a point and from a difference

Compare the mean of the length of a field on a dyadic cube with the
mean over all translates indexed by a cube of twice the side.
The price is summable because the translations cost the side in
Dirichlet norm and the inner average gains its three-halves power.

Use this on a Green sum with a single point source and on a Green
sum with a covariant difference of a point source. The latter is
the kernel that measures a change of transport in the Wilson response.
-/

namespace Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq incSq)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (Axes axes_of grid grid_card atCell nat_eq)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
  (spike spike_pair near near_at near_zero contacts)

open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (size block block_card shift shift_cost block_injective Index3 cauchy)
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (identity primitive primitive_pair primitive_energy heat_nonneg heat_decreases even_overlap)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (mass_green after_green fall_cost fall_green green_pos decreasing)
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D (basis_length)

open Aperanton.ClayYangMillsDefs Aperanton.WilsonTimeSymmetries4D
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "D" => inner ℝ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)

local notation "V" => (Fintype.card (Site4D N) : ℝ)
def reading (A : Axes) (X : Y) (k : ℕ) (x : Λ) :=
  ∑ i ∈ block k, ‖X (x + shift A i)‖

theorem first (A : Axes) (X : Y) (x : Λ) : reading A X 1 x = ‖X x‖ := by
  simp [reading,block,grid,shift]

variable [∀ i, NeZero (N i)]

theorem restrict_square (A : Axes) {k : ℕ} (hk : ∀ i, k ≤ N i)
    (x : Λ) (f : Λ → ℝ) :
    (∑ i ∈ block k, f (x + shift A i)) ^ 2 ≤ (k : ℝ) ^ 3 * ∑ y, f y ^ 2 := by
  refine (sq_sum_le_card_mul_sum_sq (s := block k) (f := fun i ↦ f (x + shift A i))).trans ?_
  rw [block_card,Nat.cast_pow]
  have h := sum_image (f := fun y ↦ f y ^ 2) (block_injective hk A x)
  rw [← h]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)) (by positivity)

theorem stage (A : Axes) {X : Y} {k : ℕ} (hk : ∀ i, k ≤ N i)
    {B : ℝ} (hb : 0 ≤ B) (hm : mass X ≤ (k : ℝ) ^ 3 * B ^ 2) (x : Λ) :
    reading A X k x ≤ (k : ℝ) ^ 3 * B := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (restrict_square A hk x (fun y ↦ ‖X y‖)).trans ?_
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  ring

omit [∀ i, NeZero (N i)] in
theorem price (r : ℕ) (B : ℝ) :
    ((2 : ℝ) ^ r) ^ 3 * (10 * (2 * 2 ^ r) ^ 2 * B ^ 2) ≤
      (((2 : ℝ) ^ r) ^ 3 * (7 * (3/4) ^ r * B)) ^ 2 := by
  have hp : 1 ≤ (2 : ℝ) ^ r * ((3/4) ^ r) ^ 2 := by
    rw [← pow_mul,mul_comm r,pow_mul,← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have h := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 49 * ((2 : ℝ) ^ r) ^ 5 * B ^ 2 by positivity)
  have hn : 0 ≤ ((2 : ℝ) ^ r) ^ 5 * B ^ 2 := by positivity
  linarith only [h,hn]

theorem shifted_reading (U : Ω) (A : Axes) (d : Λ) (X : Y) {r : ℕ}
    (hk : ∀ i, 2 ^ r ≤ N i) {B : ℝ} (hb : 0 ≤ B) (he : energy U d X ≤ B ^ 2)
    {j : Index3} (hj : j ∈ block (2 * 2 ^ r)) (x : Λ) :
    reading A X (2 ^ r) x ≤ reading A X (2 ^ r) (x + shift A j) +
      ((2 : ℝ) ^ r) ^ 3 * (7 * (3/4) ^ r * B) := by
  have hc : transverse U d A.r X ≤ energy U d X :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ mass_nn _)
  let f (y : Λ) := ‖X (y + shift A j)‖ - ‖X y‖
  have hs : (∑ y, f y ^ 2) ≤ 10 * (↑(2*2 ^ r : ℕ) : ℝ) ^ 2 * B ^ 2 :=
    (shift_cost U A d X hj).trans (mul_le_mul_of_nonneg_left (hc.trans he) (by positivity))
  have hh := (restrict_square A hk x f).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  push_cast at hh
  have h := (hh.trans (price r B))
  have ht : (∑ i ∈ block (2 ^ r), f (x + shift A i)) =
      reading A X (2 ^ r) (x + shift A j) - reading A X (2 ^ r) x := by
    unfold f reading
    rw [sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ ↦ by rw [add_right_comm]
  rw [ht,sub_sq_comm] at h
  exact sub_le_iff_le_add'.mp (le_of_sq_le_sq h (by positivity))

theorem one_scale (U : Ω) (A : Axes) (d : Λ) (X : Y) {r : ℕ}
    (hk : ∀ i, 2 ^ r ≤ N i) {B L : ℝ} (hb : 0 ≤ B) (he : energy U d X ≤ B ^ 2)
    (hl : ∀ y, reading A X (2 * 2 ^ r) y ≤ (2 * (2 : ℝ) ^ r) ^ 3 * L) (x : Λ) :
    reading A X (2 ^ r) x ≤ ((2 : ℝ) ^ r) ^ 3 * (L + 7 * (3/4) ^ r * B) := by
  have h := sum_le_sum fun j hj ↦ shifted_reading U A d X hk hb he (j := j) hj x
  rw [sum_add_distrib,sum_const,block_card,nsmul_eq_mul,sum_const,block_card,nsmul_eq_mul] at h
  have hh : (∑ j ∈ block (2 * 2 ^ r), reading A X (2 ^ r) (x + shift A j)) ≤
      (↑(2 ^ r : ℕ) : ℝ) ^ 3 * ((2 * (2 : ℝ) ^ r) ^ 3 * L) := by
    unfold reading
    rw [sum_comm]
    refine (sum_le_sum (fun i (_ : i ∈ block (2 ^ r)) ↦
      show (∑ j ∈ block (2 * 2 ^ r), ‖X (x + shift A j + shift A i)‖) ≤
        (2 * (2 : ℝ) ^ r) ^ 3 * L from ?_)).trans_eq ?_
    · simp_rw [add_right_comm x (shift A _) (shift A i)]
      exact hl (x + shift A i)
    rw [sum_const,nsmul_eq_mul,block_card,Nat.cast_pow]
  push_cast at h hh
  apply le_of_mul_le_mul_left _ (show 0 < (2 * (2 : ℝ) ^ r) ^ 3 by positivity)
  exact h.trans ((add_le_add_left hh _).trans_eq (by ring))

theorem all_scales (U : Ω) (A : Axes) (d : Λ) (X : Y) {k : ℕ}
    (hk : ∀ i, 2 ^ k ≤ N i) {B : ℝ} (hb : 0 ≤ B) (he : energy U d X ≤ B ^ 2)
    (hm : mass X ≤ ((2 : ℝ) ^ k) ^ 3 * B ^ 2) {r : ℕ} (hr : r ≤ k) (x : Λ) :
    reading A X (2 ^ r) x ≤ ((2 : ℝ) ^ r) ^ 3 * (B + 28 * (3/4) ^ r * B) := by
  induction hr using Nat.decreasingInduction generalizing x with
  | self =>
    have ht := stage A hk (X := X) hb (by push_cast; exact hm) x
    push_cast at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity))
  | of_succ r hr ih =>
    have hg (i : Fin 4) : 2 ^ r ≤ N i :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ k)).trans (hk i)
    rw [show B + 28 * (3/4) ^ r * B =
      (B + 28 * (3/4) ^ (r+1) * B) + 7 * (3/4) ^ r * B by ring]
    apply one_scale U A d X hg hb he
    intro y
    simpa only [pow_succ,mul_comm (2 ^ r) 2,mul_comm ((2 : ℝ) ^ r) 2] using ih y

theorem site_estimate (U : Ω) (d : Λ) (X : Y) {k : ℕ}
    (hk : ∀ i, 2 ^ k ≤ N i) {B : ℝ} (hb : 0 ≤ B) (he : energy U d X ≤ B ^ 2)
    (hm : mass X ≤ ((2 : ℝ) ^ k) ^ 3 * B ^ 2) (x : Λ) :
    ‖X x‖ ≤ 29 * B := by
  obtain ⟨A,_⟩ := axes_of 0
  have h := all_scales U A d X hk hb he hm (Nat.zero_le k) x
  rw [pow_zero,first,pow_zero,one_pow,pow_zero] at h
  linarith only [h]

theorem site_green (U : Ω) (X : Y) {k n : ℕ}
    (hk : ∀ i, 2 ^ k ≤ N i) (hn : n ≤ 16 * 4 ^ k) (x : Λ) :
    ‖resolver U n X x‖ ≤ 29 * Real.sqrt (pairing X (resolver U n X)) := by
  have hp := green_pos U X n
  have hf : (n/16 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 3 := by
    rw [div_le_iff₀ (by norm_num),mul_comm,← pow_mul,mul_comm k,pow_mul]
    norm_num
    exact_mod_cast hn.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by decide : 4 ≤ 8) k))
  refine site_estimate U 0 (resolver U n X) hk (Real.sqrt_nonneg _) ?_ ?_ x
  · rw [Real.sq_sqrt hp,resolver_val]
    exact primitive_energy _ _ _ _
  rw [Real.sq_sqrt hp]
  exact (mass_green _ _ _).trans (mul_le_mul_of_nonneg_right hf hp)

theorem gradient (U : Ω) (X : Y) (i : Fin 4) (n : ℕ) :
    pairing (rise U i X) (resolver U n (rise U i X)) ≤ mass X := by
  have h := cauchy X (fall U i (resolver U n (rise U i X)))
  rw [← rise_dual] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (fall_green U (rise U i X) n i) (mass_nn X))
  by_contra! hf
  rw [sq] at hh
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hf ((mass_nn X).trans_lt hf))

theorem differentiated (U : Ω) (i : Fin 4) (X : Y) (hx : mass X ≤ 1)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (x : Λ) :
    ‖resolver U n (rise U i X) x‖ ≤ 29 := by
  refine (site_green U _ hk hn x).trans ?_
  have hh := Real.sqrt_le_sqrt ((gradient U X i n).trans hx)
  rw [Real.sqrt_one] at hh
  linarith only [hh]

theorem spike_bound (U : Ω) (y : Λ) (v : ℍ) (hv : ‖v‖ = 1)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    pairing (spike y v) (resolver U n (spike y v)) ≤ 841 := by
  let X := spike y v
  let a := pairing X (resolver U n X)
  have hl : a ≤ ‖resolver U n X y‖ := by
    change pairing (spike y v) _ ≤ _
    rw [spike_pair]
    exact (real_inner_le_norm _ _).trans_eq (by rw [hv,one_mul])
  have hh : a ≤ 29 * Real.sqrt a := hl.trans (site_green U X hk hn y)
  have hg : Real.sqrt a ^ 2 = a := Real.sq_sqrt (green_pos U X n)
  have h : Real.sqrt a ≤ 29 := by nlinarith only [hg,hh]
  change a ≤ _
  nlinarith only [hg,h,Real.sqrt_nonneg a]

theorem kernel_bound (U : Ω) (y : Λ) (v : ℍ) (hv : ‖v‖ = 1)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (x : Λ) :
    ‖resolver U n (spike y v) x‖ ≤ 841 := by
  refine (site_green U _ hk hn x).trans ?_
  have hh := Real.sqrt_le_sqrt (spike_bound U y v hv hk hn)
  have hs : Real.sqrt 841 = 29 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [hs] at hh
  linarith only [hh]

theorem trace_bound (U : Ω) {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j)
    (hn : 8 * 4 ^ k ≤ n) :
    4 ^ k * |heatTrace U (n+n)| ≤ 2523 * V := by
  have hs (z : Index N) : 4 ^ k * mass (evolve U 0 n (pauli z)) ≤ 841 := by
    have hh := after_green U (pauli z) (n := 16 * 4 ^ k) (k := n) (by omega)
    have hf : ((↑(16*4 ^ k : ℕ) : ℝ) / 16) = 4 ^ k := by push_cast; ring
    rw [hf] at hh
    refine hh.trans (spike_bound U z.1 _ ?_ hk le_rfl)
    rw [rotate_unit (quat_unit _),basis_length]
  unfold heatTrace
  simp_rw [even_overlap]
  rw [abs_of_nonneg (sum_nonneg fun _ _ ↦ mass_nn _),mul_sum]
  refine (sum_le_sum fun z _ ↦ hs z).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Index,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

theorem principal_bound (U : Ω) {k : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) :
    4 ^ k * |principal U (resolver U (16*4 ^ k)) - 9 * V| ≤ 7569 * V := by
  have h := trace_bound U hk (n := 8 * 4 ^ k) le_rfl
  rw [show 8 * 4 ^ k + 8 * 4 ^ k = 16 * 4 ^ k by omega] at h
  rw [principal_exact,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos
    (by norm_num : (0 : ℝ) < 3)]
  linarith only [h]

theorem symmetric (U : Ω) (n : ℕ) (X Z : Y) :
    pairing X (resolver U n Z) = pairing Z (resolver U n X) := by
  rw [resolver_val,resolver_val,primitive_pair,primitive_pair]
  refine congrArg (fun a : ℝ ↦ 1/16*a) (sum_congr rfl (fun m _ ↦ ?_))
  rw [evolve_symm,pairing_symm]

theorem localized (U : Ω) (i : Fin 4) (X : Y) (hx : mass X ≤ 1)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (Z : Y) :
    |pairing (rise U i X) (resolver U n Z)| ≤ 29 * size Z := by
  rw [symmetric,pairing,size,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ ↦ ?_))
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm (29:ℝ)]
  exact mul_le_mul_of_nonneg_left (differentiated U i X hx hk hn x) (norm_nonneg _)

theorem mean_principal (t : ℝ) {k : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) :
    4^k * |ymExpect4D G (charPlaq G su2FundRep) t N
      (fun U ↦ principal U (resolver U (16*4^k))) - 9 * V| ≤ 7569 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (fun U : Ω ↦ 4^k * (principal U (resolver U (16*4^k)) - 9 * V)) :=
    continuous_const.mul ((principal_cont _).sub continuous_const)
  have hg : Continuous (fun _ : Ω ↦ 7569 * V) := continuous_const
  have hh := dominate t hf hg (fun U ↦ by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^k)]
    exact principal_bound U hk)
  rw [ymExpect4D_const_mul,ymExpect4D_sub G hc t N (principal_cont _) continuous_const,
    ymExpect4D_const G hc,ymExpect4D_const G hc,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^k)] at hh
  exact hh

end
end Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D
