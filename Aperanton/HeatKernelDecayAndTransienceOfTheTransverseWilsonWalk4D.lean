/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D

/-!
# Transience of the transverse Wilson walk in every background

Estimate the squared norm of the lazy covariant walk by averaging
the norm of a quaternion field on a three-dimensional cube. The
cost of the translations grows like the square of the side and
the number of distinct translations grows like its cube.

Dissipation and contraction of the sum of norms give a heat kernel
bound of order the inverse cube of the side at diffusive time.
Summing the bounds over successive scales controls the Green sum
between individual sites in every background, with an inverse
distance-scale error up to the scale of the periods.
-/

namespace Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D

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

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "D" => inner ℝ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)

abbrev Index3 := ℕ × ℕ × ℕ

def block (k : ℕ) := range k ×ˢ grid k

theorem block_card (k : ℕ) : (block k).card = k ^ 3 := by
  rw [block,card_product,card_range,grid_card]
  ring

def shift (A : Axes) (i : Index3) : Λ :=
  i.2.1 • unitStep A.a + i.2.2 • unitStep A.c + i.1 • unitStep A.b

theorem shift_a (A : Axes) (i : Index3) :
    shift (N := N) A i A.a = (i.2.1 : ZMod (N A.a)) := by
  simp [shift,unit_val,A.ac,A.ab.ne,nsmul_eq_mul]

theorem shift_c (A : Axes) (i : Index3) :
    shift (N := N) A i A.c = (i.2.2 : ZMod (N A.c)) := by
  simp [shift,unit_val,A.ac.symm,A.cb,nsmul_eq_mul]

theorem shift_b (A : Axes) (i : Index3) :
    shift (N := N) A i A.b = (i.1 : ZMod (N A.b)) := by
  simp [shift,unit_val,A.ab.ne',A.cb.symm,nsmul_eq_mul]

variable [∀ i, NeZero (N i)]

def size (X : Y) : ℝ := ∑ x, ‖X x‖

theorem block_injective {k : ℕ} (hk : ∀ i, k ≤ N i) (A : Axes) (x : Λ) :
    Set.InjOn (fun i ↦ x + shift A i) (↑(block k)) := by
  intro i hi j hj he
  have hs : shift (N := N) A i = shift A j := add_left_cancel he
  have ha := congrFun hs A.a
  have hb := congrFun hs A.b
  have hc := congrFun hs A.c
  rw [shift_a,shift_a] at ha
  rw [shift_b,shift_b] at hb
  rw [shift_c,shift_c] at hc
  simp only [mem_coe,block,grid,mem_product,mem_range] at hi hj
  exact Prod.ext (nat_eq (hk _) hi.1 hj.1 hb)
    (Prod.ext (nat_eq (hk _) hi.2.1 hj.2.1 ha) (nat_eq (hk _) hi.2.2 hj.2.2 hc))

theorem block_size {k : ℕ} (hk : ∀ i, k ≤ N i) (A : Axes) (X : Y) (x : Λ) :
    (∑ i ∈ block k, ‖X (x + shift A i)‖) ≤ size X := by
  have h := sum_image (f := fun y ↦ ‖X y‖) (block_injective hk A x)
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ norm_nonneg _)

theorem shift_cost (U : Ω) (A : Axes) (d : Λ) (X : Y)
    {k : ℕ} {i : Index3} (hi : i ∈ block k) :
    incSq (fun x ↦ ‖X x‖) (shift A i) ≤ 10 * (k : ℝ)^2 * transverse U d A.r X := by
  obtain ⟨hb,hac⟩ := mem_product.mp hi
  let b : Λ := i.1 • unitStep A.b
  let g (x : Λ) := ‖X x‖
  have h (x : Λ) : (g (x + shift A i) - g x)^2 ≤
      2 * (g (atCell A (x+b) i.2) - g (x+b))^2 + 2 * (g (x+b) - g x)^2 := by
    rw [show x + shift A i = atCell A (x+b) i.2 by unfold atCell shift b; abel]
    linarith only [sq_nonneg (g (atCell A (x+b) i.2) - 2 * g (x+b) + g x)]
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,
    sum_add_right_eq (fun y ↦ (g (atCell A y i.2) - g y)^2) b]
  have h₁ := two_moves U A d X hac
  have h₂ : incSq g b ≤ (k : ℝ)^2 * transverse U d A.r X :=
    inc_le U d A.rb X (mem_range.mp hb).le
  unfold incSq at h₂
  unfold g at h₂ ⊢
  linarith only [h₁,h₂]

theorem overlap (X : Y) (d : Λ) :
    2 * mass X = incSq (fun x ↦ ‖X x‖) d + 2 * ∑ x, ‖X x‖ * ‖X (x+d)‖ := by
  have h (x : Λ) : (‖X (x+d)‖ - ‖X x‖)^2 =
      ‖X (x+d)‖^2 + ‖X x‖^2 - 2 * (‖X x‖ * ‖X (x+d)‖) := by ring
  simp only [mass,incSq,h,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [sum_add_right_eq (fun y ↦ ‖X y‖^2) d]
  ring

theorem total_overlap {k : ℕ} (hk : ∀ i, k ≤ N i) (A : Axes) (X : Y) :
    (∑ i ∈ block k, ∑ x, ‖X x‖ * ‖X (x + shift A i)‖) ≤ size X ^ 2 := by
  rw [sum_comm,sq]
  conv_rhs => lhs; unfold size
  rw [sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (block_size hk A X x) (norm_nonneg _)

theorem nash (U : Ω) (r : Fin 4) (d : Λ) (X : Y) {k : ℕ}
    (hp : 0 < k) (hk : ∀ i, k ≤ N i) :
    mass X ≤ size X ^ 2 / (k : ℝ)^3 + 5 * (k : ℝ)^2 * transverse U d r X := by
  obtain ⟨A,rfl⟩ := axes_of r
  have h (i : Index3) (hi : i ∈ block k) :
      mass X - 5 * (k : ℝ)^2 * transverse U d A.r X ≤ ∑ x, ‖X x‖ * ‖X (x+shift A i)‖ := by
    linarith only [overlap X (shift A i),shift_cost U A d X hi]
  have he := (sum_le_sum h).trans (total_overlap hk A X)
  rw [sum_const,nsmul_eq_mul,block_card,Nat.cast_pow,mul_comm] at he
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity)).mpr he)

omit [∀ i, NeZero (N i)] in
theorem step_value (U : Ω) (r : Fin 4) (X : Y) (x : Λ) :
    walk U r X x = (1/2 : ℝ) • X x +
      (1/12 : ℝ) • ∑ i ∈ univ.erase r, (fw U r i X x + bw U r i X x) := by
  have hs : (univ.erase r).card = 3 := by simp
  simp only [walk_val,lap_val,part,sum_add_distrib,sum_sub_distrib,sum_const,hs]
  module

theorem step_size (U : Ω) (r : Fin 4) (X : Y) : size (walk U r X) ≤ size X := by
  have h (x : Λ) : ‖walk U r X x‖ ≤ (1/2 : ℝ) * ‖X x‖ +
      (1/12 : ℝ) * ∑ i ∈ univ.erase r, (‖X (x + unitStep i)‖ + ‖X (x - unitStep i)‖) := by
    rw [step_value]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/2),abs_of_pos (by norm_num : (0 : ℝ) < 1/12)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
      (by norm_num))
    refine sum_le_sum fun i _ ↦ ?_
    exact (norm_add_le _ _).trans_eq (by rw [fw_norm,bw_norm])
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm]
  have hs (i : Fin 4) : ∑ x, (‖X (x + unitStep i)‖ + ‖X (x - unitStep i)‖) =
      size X + size X := by
    rw [sum_add_distrib,sum_add_right_eq (fun y ↦ ‖X y‖) (unitStep i),
      shift_left (fun y ↦ ‖X y‖) (unitStep i)]
    rfl
  have hc : (univ.erase r).card = 3 := by simp
  simp only [hs,sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]
  unfold size
  exact le_of_eq (by ring)

theorem size_nn (X : Y) : 0 ≤ size X := sum_nonneg fun _ _ ↦ norm_nonneg _

theorem flow_size (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) : size (flow U r n X) ≤ size X := by
  induction n with
  | zero => rw [flow_zero]
  | succ n ih =>
    rw [flow_succ]
    exact (step_size _ _ _).trans ih

omit [∀ i, NeZero (N i)] in
theorem compose (U : Ω) (r : Fin 4) (n m : ℕ) (X : Y) :
    flow U r (n+m) X = flow U r n (flow U r m X) := by
  rw [flow,pow_add]
  rfl

theorem later (U : Ω) (r : Fin 4) {n m : ℕ} (hn : n ≤ m) (X : Y) :
    mass (flow U r m X) ≤ mass (flow U r n X) := by
  rw [← Nat.sub_add_cancel hn,compose]
  exact flow_monotone _ _ _ _

theorem smoothed (U : Ω) (r : Fin 4) (X : Y) {k : ℕ}
    (hp : 0 < k) (hk : ∀ i, k ≤ N i) (n : ℕ) :
    (n : ℝ) * (mass (flow U r n X) - size X ^ 2 / (k : ℝ) ^ 3) ≤
      60 * (k : ℝ)^2 * (mass X - mass (flow U r n X)) := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih =>
    let Z := flow U r n X
    have hn := nash U r (unitStep r) Z hp hk
    have hd := dissipation U r Z
    have hs : size Z ^ 2 / (k : ℝ) ^ 3 ≤ size X ^ 2 / (k : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (size_nn Z) (flow_size U r n X) 2)
        (by positivity)
    have hl : mass (walk U r Z) ≤ mass Z := by
      linarith only [hd,transverse_nn U (unitStep r) r Z]
    rw [Nat.cast_succ,flow_succ]
    change (n + 1 : ℝ) * (mass (walk U r Z) - size X ^ 2 / (k : ℝ) ^ 3) ≤
      60 * (k : ℝ)^2 * (mass X - mass (walk U r Z))
    change (n : ℝ) * (mass Z - _) ≤ 60 * (k : ℝ)^2 * (mass X - mass Z) at ih
    linarith only [ih,hn,hs,hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hd (sq_nonneg (k : ℝ))]

def time (k : ℕ) := 1280 * k^2

theorem double_time (k : ℕ) : time (2 * k) = 3840 * k^2 + time k := by
  unfold time
  ring

theorem improve (U : Ω) (r : Fin 4) (X : Y) {k : ℕ}
    (hp : 0 < k) (hk : ∀ i, 2 * k ≤ N i)
    (h : mass (flow U r (time k) X) ≤ 2 * size X ^ 2 / (k : ℝ) ^ 3) :
    mass (flow U r (time (2 * k)) X) ≤ 2 * size X ^ 2 / (↑(2 * k) : ℝ) ^ 3 := by
  let Z := flow U r (time k) X
  rw [double_time,compose]
  let W := flow U r (3840*k^2) Z
  have ht := smoothed U r Z (by omega) hk (3840*k^2)
  push_cast at ht ⊢
  have hu : size Z^2 ≤ size X ^ 2 := pow_le_pow_left₀ (size_nn Z) (flow_size U r _ X) _
  change mass Z ≤ _ at h
  change mass W ≤ _
  have hz : 0 < (k : ℝ) := by positivity
  field_simp at ht h ⊢
  unfold W
  linarith only [h,ht,hu,mul_nonneg (mass_nn W) (pow_nonneg hz.le 3),sq_nonneg (size X)]

theorem mass_le (X : Y) : mass X ≤ size X ^ 2 := by
  rw [sq]
  conv_rhs => lhs; unfold size
  rw [sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun y ↦ ‖X y‖) (fun _ _ ↦ norm_nonneg _) (mem_univ x))
    (norm_nonneg _)

theorem heat (U : Ω) (r : Fin 4) (X : Y) (j : ℕ) (hk : ∀ i, 2 ^ j ≤ N i) :
    mass (flow U r (time (2 ^ j)) X) ≤ 2 * size X^2 / (2 ^ j : ℝ)^3 := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,one_pow,div_one]
    linarith only [flow_monotone U r (time 1) X,mass_le X,sq_nonneg (size X)]
  | succ j ih =>
    simp only [pow_succ' (2 : ℕ) j,pow_succ' (2 : ℝ) j] at hk ⊢
    have hy : ∀ i, 2 ^ j ≤ N i := fun i ↦ by have := hk i; omega
    have h : mass (flow U r (time (2 ^ j)) X) ≤
        2 * size X^2 / (↑(2 ^ j : ℕ) : ℝ)^3 := by simpa using ih hy
    simpa using improve U r X (by positivity) hk h

theorem spike_size (x : Λ) (q : ℍ) : size (spike x q) = ‖q‖ := by
  rw [size,sum_eq_single x]
  · simp [spike]
  · intro y _ hy
    simp [spike,hy]
  · simp

theorem cauchy (X Z : Y) : pairing X Z ^ 2 ≤ mass X * mass Z := by
  have h : |pairing X Z| ≤ ∑ x, ‖X x‖ * ‖Z x‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_real_inner_le_norm _ _)
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  exact he.trans (sum_mul_sq_le_sq_mul_sq _ _ _)

def cutoff (j : ℕ) := time (2^j) + time (2^j)

theorem kernel (U : Ω) (r : Fin 4) (X : Y) (x : Λ)
    {j n : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (hn : cutoff j ≤ n) :
    ‖flow U r n X x‖ ≤ 2 * size X / (2 ^ j : ℝ)^3 := by
  let m := time (2^j)
  let q := flow U r n X x
  have he : ‖q‖^2 = pairing (flow U r m (spike x q)) (flow U r (n-m) X) := by
    rw [← flow_symm,← compose,Nat.add_sub_of_le (by unfold cutoff at hn; unfold m; omega),
      spike_pair,real_inner_self_eq_norm_sq]
  have hl : m ≤ n-m := by unfold cutoff at hn; unfold m; omega
  have ha := heat U r (spike x q) j hk
  rw [spike_size] at ha
  have hb := (later U r hl X).trans (heat U r X j hk)
  have hu : (‖q‖^2)^2 ≤ (2 * ‖q‖^2 / (2 ^ j : ℝ)^3) * (2 * size X^2 / (2 ^ j : ℝ)^3) := by
    conv_lhs => rw [he]
    refine (cauchy _ _).trans ?_
    exact mul_le_mul ha hb (mass_nn _) (by positivity)
  have hs := size_nn X
  change ‖q‖ ≤ _
  by_cases hq : q = 0
  · rw [hq,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hq
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖q‖^2)
  rw [← sq]
  exact hu.trans_eq (by ring)

def travel (U : Ω) (r : Fin 4) (X : Y) (x : Λ) (n : ℕ) :=
  ∑ m ∈ range n, ‖flow U r m X x‖

omit [∀ i, NeZero (N i)] in
theorem travel_le (U : Ω) (r : Fin 4) (X : Y) (x : Λ) {a b : ℕ} (h : a ≤ b) :
    travel U r X x a ≤ travel U r X x b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ ↦ norm_nonneg _

theorem travel_start (U : Ω) (r : Fin 4) (X : Y) (x : Λ) :
    travel U r X x (cutoff 0) ≤ 2560 * size X := by
  have h (m : ℕ) : ‖flow U r m X x‖ ≤ size X :=
    (single_le_sum (f := fun y ↦ ‖flow U r m X y‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ x)).trans (flow_size U r m X)
  refine (sum_le_sum (s := range (cutoff 0)) fun m _ ↦ h m).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,show cutoff 0 = 2560 by rfl,Nat.cast_ofNat]

theorem cutoff_succ (j : ℕ) : cutoff (j+1) = cutoff j + 7680 * (2 ^ j)^2 := by
  rw [cutoff,pow_succ' 2 j,double_time,cutoff]
  ring

theorem travel_step (U : Ω) (r : Fin 4) (X : Y) (x : Λ)
    {j : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) :
    travel U r X x (cutoff (j+1)) + 30720 * size X / 2^(j+1) ≤
      travel U r X x (cutoff j) + 30720 * size X / 2^j := by
  rw [travel,cutoff_succ,sum_range_add,← travel]
  have h := sum_le_sum (s := range (7680 * (2 ^ j)^2))
    (fun m _ ↦ kernel U r X x hk (Nat.le_add_right (cutoff j) m))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add h le_rfl).trans_eq ?_)
  rw [pow_succ 2 j]
  field_simp
  ring

theorem travel_scales (U : Ω) (r : Fin 4) (X : Y) (x : Λ)
    {j k : ℕ} (h : j ≤ k) (hk : ∀ i, 2 ^ k ≤ N i) :
    travel U r X x (cutoff k) + 30720 * size X / 2^k ≤
      travel U r X x (cutoff j) + 30720 * size X / 2^j := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have he (i : Fin 4) : 2 ^ k ≤ N i :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) k.le_succ).trans (hk i)
    exact (travel_step U r X x he).trans (ih he)

omit [∀ i, NeZero (N i)] in
theorem green_increment (U : Ω) (r : Fin 4) (X : Y) (x : Λ) {m n : ℕ} (h : m ≤ n) :
    ‖green U r n X x - green U r m X x‖ ≤
      (1/12 : ℝ) * (travel U r X x n - travel U r X x m) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [green_val,green_val,sum_range_add,smul_add,Pi.add_apply,add_sub_cancel_left,
    travel,travel,sum_range_add,add_sub_cancel_left,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/12),Finset.sum_apply]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)

omit [∀ i, NeZero (N i)] in
theorem green_first (U : Ω) (r : Fin 4) (X : Y) (x : Λ) (n : ℕ) :
    ‖green U r n X x‖ ≤ (1/12 : ℝ) * travel U r X x n := by
  simpa [green_val,travel] using green_increment U r X x (Nat.zero_le n)

theorem green_tail (U : Ω) (r : Fin 4) (X : Y) (x : Λ)
    {j k m n : ℕ} (h : j ≤ k) (hk : ∀ i, 2 ^ k ≤ N i)
    (hm : cutoff j ≤ m) (hmn : m ≤ n) (hn : n ≤ cutoff k) :
    ‖green U r n X x - green U r m X x‖ ≤ 2560 * size X / 2^j := by
  have he := travel_scales U r X x h hk
  have hs : 0 ≤ 30720 * size X / 2^k := by have := size_nn X; positivity
  refine (green_increment U r X x hmn).trans ?_
  rw [div_eq_mul_inv (30720 * size X) (2^j : ℝ)] at he
  rw [div_eq_mul_inv (2560 * size X)]
  linarith only [he,hs,travel_le U r X x hm,travel_le U r X x hn]

theorem transient (U : Ω) (r : Fin 4) (X : Y) (x : Λ)
    {k n : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hn : n ≤ cutoff k) :
    ‖green U r n X x‖ ≤ 2800 * size X := by
  have he := travel_scales U r X x (Nat.zero_le k) hk
  rw [pow_zero,div_one] at he
  have hs : 0 ≤ 30720 * size X / 2^k := by have := size_nn X; positivity
  refine (green_first U r X x n).trans ?_
  linarith only [he,hs,travel_le U r X x hn,travel_start U r X x,size_nn X]

def bound (k n : ℕ) : ℝ := 2800 + (n : ℝ) / (6 * (2 ^ k : ℝ)^3)

theorem bound_pos (k n : ℕ) : 0 < bound k n := by unfold bound; positivity

theorem every_time (U : Ω) (r : Fin 4) (X : Y) (x : Λ)
    {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (n : ℕ) :
    ‖green U r n X x‖ ≤ bound k n * size X := by
  have he := travel_scales U r X x (Nat.zero_le k) hk
  rw [pow_zero,div_one] at he
  have hs : 0 ≤ 30720 * size X / 2^k := by have := size_nn X; positivity
  have h₁ : (1/12 : ℝ) * travel U r X x (cutoff k) ≤ 2800 * size X := by
    linarith only [he,hs,travel_start U r X x,size_nn X]
  have h₂ := sum_le_sum (s := range n)
    (fun m _ ↦ kernel U r X x hk (Nat.le_add_right (cutoff k) m))
  rw [sum_const,card_range,nsmul_eq_mul] at h₂
  refine (green_first U r X x n).trans ((mul_le_mul_of_nonneg_left
    (travel_le U r X x (Nat.le_add_left n (cutoff k))) (by norm_num : (0 : ℝ) ≤ 1/12)).trans ?_)
  rw [travel,sum_range_add,← travel,mul_add,bound,add_mul]
  refine add_le_add h₁ ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 1/12)).trans_eq ?_)
  ring

omit [∀ i, NeZero (N i)] in
def neighbors (r : Fin 4) (x : Λ) :=
  insert x (((univ.erase r).image (fun i ↦ x + unitStep i)) ∪
    ((univ.erase r).image (fun i ↦ x - unitStep i)))

omit [∀ i, NeZero (N i)] in
theorem neighbors_card (r : Fin 4) (x : Λ) : (neighbors r x).card ≤ 7 := by
  have hc : (univ.erase r).card = 3 := by simp
  unfold neighbors
  refine (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) 1 |>.trans ?_)
  rw [hc]

omit [∀ i, NeZero (N i)] in
theorem neighbors_iff (r : Fin 4) (x y : Λ) :
    y ∈ neighbors r x ↔ Reach r 1 x y := by
  simp only [neighbors,mem_insert,mem_union,mem_image,mem_erase,mem_univ,and_true,
    Reach]
  constructor
  · rintro (h|⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i,hi,Or.inl h⟩
    · exact Or.inr ⟨i,hi,Or.inr h⟩
  · rintro (h|⟨i,hi,h|h⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨i,hi,h⟩)
    · exact Or.inr (Or.inr ⟨i,hi,h⟩)

omit [∀ i, NeZero (N i)] in
theorem reach_rev (r : Fin 4) (x y : Λ) : Reach r 1 y x ↔ Reach r 1 x y := by
  have h (a b : Λ) : Reach r 1 a b → Reach r 1 b a := by
    simp only [Reach]
    rintro (he|⟨i,hi,he|he⟩)
    · exact Or.inl he.symm
    · exact Or.inr ⟨i,hi,Or.inr (by rw [← he,add_sub_cancel_right])⟩
    · exact Or.inr ⟨i,hi,Or.inl (by rw [← he,sub_add_cancel])⟩
  exact ⟨h y x,h x y⟩

theorem near_size (r : Fin 4) (x : Λ) (X : Y) :
    size (near r x X) = ∑ y ∈ neighbors r x, ‖X y‖ := by
  have h (y : Λ) : ‖near r x X y‖ = if y ∈ neighbors r x then ‖X y‖ else 0 := by
    by_cases hy : y ∈ neighbors r x
    · rw [ite_eq_left hy,near_at ((reach_rev r x y).mpr ((neighbors_iff r x y).mp hy))]
    · have he := fun h ↦ hy ((neighbors_iff r x y).mpr ((reach_rev r x y).mp h))
      rw [ite_eq_right hy,near_zero he,norm_zero]
  simp only [size,h,← sum_filter]
  rw [show univ.filter (fun y ↦ y ∈ neighbors r x) = neighbors r x by ext; simp]

theorem neighbor_exchange (r : Fin 4) (f : Λ → Λ → ℝ) :
    ∑ x, ∑ y ∈ neighbors r x, f x y = ∑ y, ∑ x ∈ neighbors r y, f x y := by
  have he (g : Λ → ℝ) (x : Λ) :
      ∑ y ∈ neighbors r x, g y = ∑ y, if y ∈ neighbors r x then g y else 0 := by
    rw [← sum_filter,show univ.filter (fun y ↦ y ∈ neighbors r x) = neighbors r x by ext; simp]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  have hh : x ∈ neighbors r y ↔ y ∈ neighbors r x :=
    (neighbors_iff r y x).trans ((reach_rev r x y).trans (neighbors_iff r x y).symm)
  simp only [hh]

theorem neighbor_mass (r : Fin 4) (X : Y) :
    (∑ x, ∑ _ ∈ neighbors r x, ‖X x‖^2) ≤ 7 * mass X := by
  rw [mass,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast neighbors_card r x) (sq_nonneg _)

theorem weighted_contacts (r : Fin 4) (X Z : Y) (a : ℝ) :
    2 * a * (∑ x, ‖X x‖ * size (near r x Z)) ≤ 7 * (mass X + a^2 * mass Z) := by
  have h (x y : Λ) : 2 * a * (‖X x‖ * ‖Z y‖) ≤ ‖X x‖^2 + a^2 * ‖Z y‖^2 := by
    linarith only [sq_nonneg (‖X x‖ - a * ‖Z y‖)]
  simp only [near_size,mul_sum]
  refine (sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := neighbors r x)
    fun y _ ↦ h x y).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  rw [neighbor_exchange r (fun _ y ↦ ‖Z y‖ ^ 2)]
  linarith only [neighbor_mass r X,mul_le_mul_of_nonneg_left (neighbor_mass r Z) (sq_nonneg a)]

def mixed (r : Fin 4) (K : Module.End ℝ Y) (X Z : Y) :=
  ∑ x, D (X x) (K (near r x Z) x)

theorem mixed_bound (r : Fin 4) (K : Module.End ℝ Y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (Z : Y) (x : Λ), ‖K Z x‖ ≤ C * size Z) (X Z : Y) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * |mixed r K X Z| ≤ 7 * C * (mass X + a^2 * mass Z) := by
  have he (x : Λ) :
      |D (X x) (K (near r x Z) x)| ≤ C * (‖X x‖ * size (near r x Z)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)
  have hu : |mixed r K X Z| ≤ C * ∑ x, ‖X x‖ * size (near r x Z) := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ he x)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * a)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (weighted_contacts r X Z a) hC]

theorem mixed_green (U : Ω) (r : Fin 4) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i)
    (n : ℕ) (X Z : Y) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * |mixed r (green U r n) X Z| ≤ 7 * bound k n * (mass X + a^2 * mass Z) :=
  mixed_bound r _ (bound_pos k n).le (fun W x ↦ every_time U r W x hk n) X Z ha

theorem contact_tail (U : Ω) (r : Fin 4) (X : Y)
    {j k m n : ℕ} (h : j ≤ k) (hk : ∀ i, 2 ^ k ≤ N i)
    (hm : cutoff j ≤ m) (hmn : m ≤ n) (hn : n ≤ cutoff k) :
    |contacts r (green U r n) X - contacts r (green U r m) X| ≤
      17920 / 2^j * mass X := by
  have hb (Z : Y) (x : Λ) :
      ‖(green U r n - green U r m) Z x‖ ≤ 2560 / 2^j * size Z :=
    (green_tail U r Z x h hk hm hmn hn).trans_eq (by ring)
  have he := mixed_bound r _ (by positivity) hb X X (by norm_num : (0 : ℝ) ≤ 1)
  simp only [mixed,LinearMap.sub_apply,Pi.sub_apply,inner_sub_right,sum_sub_distrib] at he
  unfold contacts
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end
end Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
