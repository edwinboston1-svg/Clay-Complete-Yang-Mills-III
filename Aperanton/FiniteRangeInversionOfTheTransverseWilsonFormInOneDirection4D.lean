/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D

/-!
# Finite range inversion of the quadratic form for a layer of Wilson links

Apply a lazy covariant walk with the links from the other directions
as coefficients. Each step is a linear map on unrestricted real
quaternion fields. The same map works for every choice of the links
being integrated. At a good exterior the squared norm falls by a
factor exp(-1/(192000000000 (t+1))) per step on the two-loop bands.

A finite polynomial thus inverts the form up to an exponentially
small error. Every coefficient of the polynomial has finite range,
and the truncation still satisfies bounds on all configurations.
-/

namespace Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (outsideCost conditional_gap_all u_cont outside_nn outside_cont outside_expect)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (side side_upper charge volume_le)
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)

def fw (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :=
  u U i x * X (x + unitStep i) * (u U i (x + unitStep r))⁻¹

def bw (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :=
  (u U i (x - unitStep i))⁻¹ * X (x - unitStep i) * u U i (x - unitStep i + unitStep r)

def part (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :=
  (X x - fw U r i X x) + (X x - bw U r i X x)

def lap (U : Ω) (r : Fin 4) : Module.End ℝ Y where
  toFun X x := ∑ i ∈ univ.erase r, part U r i X x
  map_add' X Z := by
    ext x : 1
    simp only [part,fw,bw,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_add,add_mul,mul_add,add_mul]
    abel
  map_smul' c X := by
    ext x : 1
    simp only [part,fw,bw,Pi.smul_apply,RingHom.id_apply,mul_smul_comm,smul_mul_assoc,
      smul_sum,smul_sub,smul_add]

theorem lap_val (U : Ω) (r : Fin 4) (X : Y) (x : Λ) :
    lap U r X x = ∑ i ∈ univ.erase r, part U r i X x := rfl

theorem lap_off {r : Fin 4} {U V : Ω} (h : Off r U V) : lap U r = lap V r := by
  ext X x : 2
  rw [lap_val,lap_val]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [part,fw,bw,u,h _ i (mem_erase.mp hi).1]

theorem fw_norm (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    ‖fw U r i X x‖ = ‖X (x + unitStep i)‖ := by
  rw [fw,norm_mul,norm_mul,norm_inv,length_u,length_u,one_mul,inv_one,mul_one]

theorem bw_norm (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    ‖bw U r i X x‖ = ‖X (x - unitStep i)‖ := by
  rw [bw,norm_mul,norm_mul,norm_inv,length_u,length_u,inv_one,one_mul,mul_one]
theorem u_ne (U : Ω) (i : Fin 4) (x : Λ) : u U i x ≠ 0 := quat_ne _

theorem fw_diff (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    ‖X x - fw U r i X x‖ = ‖grad U (unitStep r) i X x‖ := by
  rw [norm_sub_rev]
  have he : fw U r i X x - X x = grad U (unitStep r) i X x * (u U i (x+unitStep r))⁻¹ := by
    rw [fw,grad,sub_mul,mul_assoc (X x),mul_inv_cancel₀ (u_ne _ _ _),mul_one]
  rw [he,norm_mul,norm_inv,length_u,inv_one,mul_one]

theorem bw_diff (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    ‖X x - bw U r i X x‖ = ‖grad U (unitStep r) i X (x - unitStep i)‖ := by
  have he : X x - bw U r i X x =
      (u U i (x - unitStep i))⁻¹ * grad U (unitStep r) i X (x - unitStep i) := by
    rw [bw,grad,sub_add_cancel,mul_sub,← mul_assoc,inv_mul_cancel₀ (u_ne _ _ _),
      one_mul,mul_assoc]
  rw [he,norm_mul,norm_inv,length_u,inv_one,one_mul]

theorem dot_eq (x y : ℍ) :
    2 * D x (x - y) = ‖x - y‖^2 + ‖x‖^2 - ‖y‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  ring

theorem part_dot (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    2 * D (X x) (part U r i X x) =
      ‖grad U (unitStep r) i X x‖^2 + ‖X x‖^2 - ‖X (x + unitStep i)‖^2 +
      (‖grad U (unitStep r) i X (x - unitStep i)‖^2 + ‖X x‖^2 - ‖X (x - unitStep i)‖^2) := by
  rw [part,inner_add_right,mul_add,dot_eq,dot_eq,fw_norm,bw_norm,fw_diff,bw_diff]

theorem part_bound (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    ‖part U r i X x‖^2 ≤
      2 * (‖grad U (unitStep r) i X x‖^2 + ‖grad U (unitStep r) i X (x-unitStep i)‖^2) := by
  unfold part
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [fw_diff,bw_diff]
  linarith only [sq_nonneg (‖grad U (unitStep r) i X x‖ -
    ‖grad U (unitStep r) i X (x-unitStep i)‖)]
variable [∀ i, NeZero (N i)]

def pairing (X Z : Y) : ℝ := ∑ x, D (X x) (Z x)

theorem shift_left (f : Λ → ℝ) (d : Λ) : ∑ x, f (x-d) = ∑ x, f x := by
  simpa only [sub_eq_add_neg] using sum_add_right_eq f (-d)

theorem part_sum (U : Ω) (r i : Fin 4) (X : Y) :
    (∑ x, D (X x) (part U r i X x)) = along U (unitStep r) i X := by
  have he := sum_congr (s₁ := univ) rfl (fun x _ ↦ part_dot U r i X x)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at he
  rw [sum_add_right_eq (fun y ↦ ‖X y‖^2) (unitStep i),
    shift_left (fun y ↦ ‖grad U (unitStep r) i X y‖^2) (unitStep i),
    shift_left (fun y ↦ ‖X y‖^2) (unitStep i)] at he
  unfold along mass
  linarith only [he]

theorem lap_pairing (U : Ω) (r : Fin 4) (X : Y) :
    pairing X (lap U r X) = transverse U (unitStep r) r X := by
  simp only [pairing,lap_val,inner_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ part_sum U r i X

theorem part_mass (U : Ω) (r i : Fin 4) (X : Y) :
    (∑ x, ‖part U r i X x‖^2) ≤ 4 * along U (unitStep r) i X := by
  refine (sum_le_sum (s := univ) fun x _ ↦ part_bound U r i X x).trans ?_
  rw [← mul_sum,sum_add_distrib,shift_left
    (fun y ↦ ‖grad U (unitStep r) i X y‖^2) (unitStep i)]
  unfold along mass
  exact le_of_eq (by ring)

theorem lap_mass (U : Ω) (r : Fin 4) (X : Y) :
    mass (lap U r X) ≤ 12 * transverse U (unitStep r) r X := by
  have h (x : Λ) : ‖lap U r X x‖^2 ≤ 3 * ∑ i ∈ univ.erase r, ‖part U r i X x‖^2 := by
    rw [lap_val]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have hs : (univ.erase r).card = 3 := by simp
    simpa only [hs,Nat.cast_ofNat] using sq_sum_le_card_mul_sum_sq
      (s := univ.erase r) (f := fun i ↦ ‖part U r i X x‖)
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [← mul_sum,sum_comm]
  have he := sum_le_sum (s := univ.erase r) fun i _ ↦ part_mass U r i X
  rw [← mul_sum] at he
  unfold transverse
  linarith only [he]
def walk (U : Ω) (r : Fin 4) : Module.End ℝ Y :=
  LinearMap.id - (1/12 : ℝ) • lap U r

def flow (U : Ω) (r : Fin 4) (n : ℕ) : Module.End ℝ Y := walk U r ^ n

def green (U : Ω) (r : Fin 4) (n : ℕ) : Module.End ℝ Y :=
  (1/12 : ℝ) • ∑ k ∈ range n, flow U r k

omit [∀ i, NeZero (N i)] in
theorem walk_val (U : Ω) (r : Fin 4) (X : Y) (x : Λ) :
    walk U r X x = X x - (1/12 : ℝ) • (lap U r X x) := rfl

omit [∀ i, NeZero (N i)] in
theorem flow_zero (U : Ω) (r : Fin 4) (X : Y) : flow U r 0 X = X := by
  rw [flow,pow_zero]
  rfl

omit [∀ i, NeZero (N i)] in
theorem flow_succ (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) :
    flow U r (n+1) X = walk U r (flow U r n X) := by
  rw [flow,pow_succ']
  rfl

omit [∀ i, NeZero (N i)] in
theorem green_val (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) :
    green U r n X = (1/12 : ℝ) • ∑ k ∈ range n, flow U r k X := by
  simp only [green,LinearMap.smul_apply,LinearMap.sum_apply]

omit [∀ i, NeZero (N i)] in
theorem green_off {r : Fin 4} {U V : Ω} (h : Off r U V) (n : ℕ) :
    green U r n = green V r n := by
  unfold green flow walk
  rw [lap_off h]

theorem dissipation (U : Ω) (r : Fin 4) (X : Y) :
    mass (walk U r X) + (1/12 : ℝ) * transverse U (unitStep r) r X ≤ mass X := by
  have he : mass (walk U r X) = mass X - 2 * ((1/12 : ℝ) * pairing X (lap U r X)) +
      (1/12 : ℝ)^2 * mass (lap U r X) := by
    simp only [mass,walk_val,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/12),mul_pow,real_inner_smul_right,
      sum_add_distrib,sum_sub_distrib,← mul_sum,pairing]
  rw [lap_pairing] at he
  linarith only [he,lap_mass U r X]

theorem flow_monotone (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) :
    mass (flow U r n X) ≤ mass X := by
  induction n with
  | zero => rw [flow_zero]
  | succ n ih =>
    rw [flow_succ]
    linarith only [ih,dissipation U r (flow U r n X),
      transverse_nn U (unitStep r) r (flow U r n X)]
omit [∀ i, NeZero (N i)] in
theorem flow_lap (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) :
    flow U r n (lap U r X) = lap U r (flow U r n X) := by
  induction n with
  | zero => rw [flow_zero,flow_zero]
  | succ n ih =>
    rw [flow_succ,flow_succ,ih]
    simp only [walk,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,map_sub,map_smul]

omit [∀ i, NeZero (N i)] in
theorem green_lap (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) :
    green U r n (lap U r X) = X - flow U r n X := by
  induction n with
  | zero => simp [green_val,flow_zero]
  | succ n ih =>
    rw [green_val,sum_range_succ,smul_add,← green_val,ih,flow_lap,flow_succ]
    simp only [walk,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply]
    abel

omit [∀ i, NeZero (N i)] in
theorem lap_green (U : Ω) (r : Fin 4) (n : ℕ) (X : Y) :
    lap U r (green U r n X) = X - flow U r n X := by
  rw [← green_lap,green_val,map_smul,map_sum,green_val]
  simp_rw [flow_lap]

def rate (j : ℕ) (t : ℝ) := 1 / (12 * cost (side j) t)

theorem rate_pos (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < rate j t :=
  one_div_pos.mpr (mul_pos (by norm_num) (cost_pos _ ht))

theorem step (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) {U : Ω} (hu : outsideCost r j t U < 1) (X : Y) :
    mass (walk U r X) ≤ Real.exp (-rate j t) * mass X := by
  have hc := cost_pos (side j) ht
  have he : rate j t * mass X ≤ transverse U (unitStep r) r X / 12 := by
    rw [rate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [conditional_gap_all hN ht hu X]
  linarith only [dissipation U r X,he,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-rate j t)) (mass_nn X)]

theorem decay (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) {U : Ω} (hu : outsideCost r j t U < 1) (X : Y) (n : ℕ) :
    mass (flow U r n X) ≤ Real.exp (-rate j t * n) * mass X := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih =>
    rw [flow_succ]
    refine (step hN ht hu _).trans ?_
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
theorem band_rate {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    1 / (192000000000 * (t+1)) ≤ rate j t := by
  have hn : 0 ≤ t := by linarith only [lower_speed ht,Nat.cast_nonneg (α := ℝ) j]
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) (cost_pos _ hn))
    (by linarith only [cost_band ht])

def length (j : ℕ) (t : ℝ) := ⌈480 * cost (side j) t * j⌉₊

theorem length_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (length j t : ℝ) ≤ 7680000000000 * (t+j+1) * j + 1 := by
  have hc : cost (side j) t ≤ 16000000000 * (t+j+1) := by
    unfold cost
    linarith only [side_upper j,Nat.cast_nonneg (α := ℝ) j,ht]
  have hp := cost_pos (side j) ht
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 480 * cost (side j) t * (j : ℝ))
  unfold length
  linarith only [he,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j)]

theorem length_lower (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    40 * (j : ℝ) ≤ rate j t * length j t := by
  have hc := cost_pos (side j) ht
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold length
  linarith only [Nat.le_ceil (480 * cost (side j) t * j)]

theorem short_error (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) {U : Ω} (hu : outsideCost r j t U < 1) (X : Y) :
    mass (X - green U r (length j t) (lap U r X)) ≤ Real.exp (-40 * j) * mass X := by
  rw [green_lap,sub_sub_cancel]
  refine (decay hN ht hu X _).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [length_lower j ht])) (mass_nn _)
def Reach (r : Fin 4) : ℕ → Λ → Λ → Prop
  | 0, x, y => x = y
  | n+1, x, y => Reach r n x y ∨ ∃ i, i ≠ r ∧
    (Reach r n (x + unitStep i) y ∨ Reach r n (x - unitStep i) y)

omit [∀ i, NeZero (N i)] in
theorem stays (r : Fin 4) (n : ℕ) (x : Λ) : Reach r n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

omit [∀ i, NeZero (N i)] in
theorem reach_le {r : Fin 4} {n m : ℕ} (hn : n ≤ m) {x y : Λ} (h : Reach r n x y) :
    Reach r m x y := by
  induction hn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

omit [∀ i, NeZero (N i)] in
theorem same_layer {r : Fin 4} {n : ℕ} {x y : Λ} (h : Reach r n x y) : y r = x r := by
  induction n generalizing x with
  | zero => rw [Reach] at h; rw [h]
  | succ n ih =>
    rw [Reach] at h
    rcases h with h|⟨i,hi,h|h⟩
    · exact ih h
    · rw [ih h,Pi.add_apply,TheWilsonActionAroundALinkWithSmallStapleRadius4D.unit_val,
        ite_eq_right hi.symm,add_zero]
    · rw [ih h,Pi.sub_apply,TheWilsonActionAroundALinkWithSmallStapleRadius4D.unit_val,
        ite_eq_right hi.symm,sub_zero]

def Agree (U V : Ω) (X Z : Y) (r : Fin 4) (y : Λ) :=
  X y = Z y ∧ ∀ i, i ≠ r →
    u U i y = u V i y ∧ u U i (y + unitStep r) = u V i (y + unitStep r)

omit [∀ i, NeZero (N i)] in
theorem flow_local {r : Fin 4} {U V : Ω} {X Z : Y} {n : ℕ} {x : Λ}
    (h : ∀ y, Reach r n x y → Agree U V X Z r y) :
    flow U r n X x = flow V r n Z x := by
  induction n generalizing x with
  | zero => rw [flow_zero,flow_zero]; exact (h x (stays _ _ _)).1
  | succ n ih =>
    have h₀ := ih (x := x) fun y hy ↦ h y (Or.inl hy)
    rw [flow_succ,flow_succ,walk_val,walk_val,h₀,lap_val,lap_val]
    congr 2
    refine sum_congr rfl fun i hi ↦ ?_
    have hn := (mem_erase.mp hi).1
    have hp := ih (x := x + unitStep i) fun y hy ↦ h y (Or.inr ⟨i,hn,Or.inl hy⟩)
    have hm := ih (x := x - unitStep i) fun y hy ↦ h y (Or.inr ⟨i,hn,Or.inr hy⟩)
    obtain ⟨ha,hb⟩ := (h x (stays _ _ _)).2 i hn
    obtain ⟨hc,hd⟩ := (h _ (Or.inr ⟨i,hn,Or.inr (stays _ _ _)⟩)).2 i hn
    rw [part,part,fw,fw,bw,bw,h₀,hp,hm,ha,hb,hc,hd]

omit [∀ i, NeZero (N i)] in
theorem green_local {r : Fin 4} {U V : Ω} {X Z : Y} {n : ℕ} {x : Λ}
    (h : ∀ y, Reach r n x y → Agree U V X Z r y) :
    green U r n X x = green V r n Z x := by
  rw [green_val,green_val,Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,Finset.sum_apply]
  exact congrArg ((1/12 : ℝ) • ·) (sum_congr rfl fun i hi ↦
    flow_local fun y hy ↦ h y (reach_le (mem_range.mp hi).le hy))
omit [∀ i, NeZero (N i)] in
theorem inv_cont_u (i : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ (u U i x)⁻¹) :=
  (u_cont i x).inv₀ fun _ ↦ quat_ne _

omit [∀ i, NeZero (N i)] in
theorem lap_cont (r : Fin 4) {X : Ω → Y} (hX : ∀ x, Continuous (fun U ↦ X U x)) (x : Λ) :
    Continuous (fun U ↦ lap U r (X U) x) := by
  simp only [lap_val]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hp : Continuous (fun U ↦ fw U r i (X U) x) :=
    ((u_cont i x).mul (hX _)).mul (inv_cont_u i _)
  have hm : Continuous (fun U ↦ bw U r i (X U) x) :=
    ((inv_cont_u i _).mul (hX _)).mul (u_cont i _)
  exact ((hX x).sub hp).add ((hX x).sub hm)

omit [∀ i, NeZero (N i)] in
theorem flow_cont (r : Fin 4) {X : Ω → Y} (hX : ∀ x, Continuous (fun U ↦ X U x))
    (n : ℕ) (x : Λ) : Continuous (fun U ↦ flow U r n (X U) x) := by
  induction n generalizing x with
  | zero => simpa only [flow_zero] using hX x
  | succ n ih =>
    simp only [flow_succ,walk_val]
    have he := lap_cont r (X := fun U ↦ flow U r n (X U)) ih x
    exact (ih x).sub (he.const_smul (1/12 : ℝ))

omit [∀ i, NeZero (N i)] in
theorem green_cont (r : Fin 4) {X : Ω → Y} (hX : ∀ x, Continuous (fun U ↦ X U x))
    (n : ℕ) (x : Λ) : Continuous (fun U ↦ green U r n (X U) x) := by
  simp only [green_val,Pi.smul_apply,Finset.sum_apply]
  exact (continuous_finsetSum (range n) fun k _ ↦ flow_cont r hX k x).const_smul (1/12 : ℝ)

theorem mass_cont {X : Ω → Y} (hX : ∀ x, Continuous (fun U ↦ X U x)) :
    Continuous (fun U ↦ mass (X U)) :=
  continuous_finsetSum _ fun x _ ↦ (hX x).norm.pow 2

theorem residual_cont (r : Fin 4) {X : Ω → Y} (hX : ∀ x, Continuous (fun U ↦ X U x))
    (n : ℕ) : Continuous (fun U ↦ mass (X U - green U r n (lap U r (X U)))) := by
  simp only [green_lap,sub_sub_cancel]
  exact mass_cont (X := fun U ↦ flow U r n (X U)) (flow_cont r hX n)
theorem global_error (hN : ∀ i, 2 ≤ N i) (r : Fin 4) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (U : Ω) (X : Y) :
    mass (X - green U r (length j t) (lap U r X)) ≤
      (Real.exp (-40 * j) + outsideCost r j t U) * mass X := by
  rcases lt_or_ge (outsideCost r j t U) 1 with he|he
  · exact (short_error hN ht he X).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (outside_nn _ _ _ _)) (mass_nn _))
  rw [green_lap,sub_sub_cancel]
  exact (flow_monotone U r _ X).trans (le_mul_of_one_le_left (mass_nn _)
    (he.trans (le_add_of_nonneg_left (Real.exp_pos _).le)))

theorem wilson_error (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) (r : Fin 4) {X : Ω → Y}
    (hX : ∀ x, Continuous (fun U ↦ X U x)) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ U, mass (X U) ≤ M) :
    ymExpect4D G χ t N (fun U ↦ mass (X U - green U r (length j t) (lap U r (X U)))) ≤
      M * (Real.exp (-40 * j) + charge B j) := by
  have hc := continuous_charPlaq G su2FundRep
  have hp : Continuous (fun U : Ω ↦ M * (Real.exp (-40 * j) + outsideCost r j t U)) :=
    continuous_const.mul (continuous_const.add (outside_cont r j t))
  have h (U : Ω) : mass (X U - green U r (length j t) (lap U r (X U))) ≤
      M * (Real.exp (-40 * j) + outsideCost r j t U) := by
    rw [mul_comm M]
    exact (global_error hN r j ht U (X U)).trans (mul_le_mul_of_nonneg_left
      (hm U) (add_nonneg (Real.exp_pos _).le (outside_nn _ _ _ _)))
  refine (ymExpect4D_mono G hc t N (residual_cont r hX _) hp h).trans ?_
  have ha : Continuous (fun _ : Ω ↦ Real.exp (-40 * j)) := continuous_const
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N ha (outside_cont r j t),
    ymExpect4D_const G hc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (outside_expect r hN hk hv ht)) hM
theorem unit_mass (U : Ω) (r : Fin 4) : mass (u U r) = Fintype.card Λ := by
  simp [mass,length_u]

def current (U : Ω) (r : Fin 4) := lap U r (u U r)

def restore (U : Ω) (r : Fin 4) (j : ℕ) (t : ℝ) := green U r (length j t) (current U r)

def errorBill (B j : ℕ) := (B : ℝ)^4 * (1 + (B : ℝ)^8) * Real.exp (j * (-17 : ℝ))

theorem error_summable (B : ℕ) : Summable (errorBill B) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-17 : ℝ) < 0)).mul_left _

theorem wilson_reconstruction (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) (r : Fin 4) :
    ymExpect4D G χ t N (fun U ↦ mass (u U r - restore U r j t)) ≤ errorBill B j := by
  refine (wilson_error hN hk hv ht r (X := fun U ↦ u U r) (u_cont r)
    (Nat.cast_nonneg _) (fun U ↦ (unit_mass U r).le)).trans ?_
  have he : Real.exp (-40 * (j : ℝ)) + charge B j ≤
      (1 + (B : ℝ)^8) * Real.exp (j * (-20 : ℝ)) := by
    rw [charge,add_mul,one_mul]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) j])) le_rfl
  refine (mul_le_mul (volume_le hv) he (by unfold charge; positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,errorBill]
  exact le_of_eq (by ring_nf)

theorem pairing_symm (X Z : Y) : pairing X Z = pairing Z X :=
  sum_congr rfl fun _ _ ↦ real_inner_comm _ _

theorem pairing_sub_right (X Z W : Y) :
    pairing X (Z - W) = pairing X Z - pairing X W := by
  simp only [pairing,Pi.sub_apply,inner_sub_right,sum_sub_distrib]

theorem pairing_add_right (X Z W : Y) :
    pairing X (Z + W) = pairing X Z + pairing X W := by
  simp only [pairing,Pi.add_apply,inner_add_right,sum_add_distrib]

theorem pairing_smul (c : ℝ) (X Z : Y) : pairing X (c • Z) = c * pairing X Z := by
  simp only [pairing,Pi.smul_apply,real_inner_smul_right,mul_sum]

theorem pairing_sum {ι : Type*} (s : Finset ι) (f : ι → Y) (X : Y) :
    pairing X (∑ i ∈ s, f i) = ∑ i ∈ s, pairing X (f i) := by
  simp only [pairing,Finset.sum_apply,inner_sum]
  rw [sum_comm]

omit [∀ i, NeZero (N i)] in
theorem backward_forward (U : Ω) (r i : Fin 4) (X : Y) (x : Λ) :
    fw U r i (bw U r i X) x = X x := by
  simp only [fw,bw,add_sub_cancel_right]
  have hn (y : Λ) : u U i y ≠ 0 := quat_ne _
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (hn _),one_mul,
    mul_assoc,mul_inv_cancel₀ (hn _),mul_one]

omit [∀ i, NeZero (N i)] in
theorem forward_inner (U : Ω) (r i : Fin 4) (X Z : Y) (x : Λ) :
    D (fw U r i X x) (fw U r i Z x) = D (X (x + unitStep i)) (Z (x + unitStep i)) := by
  have he := fw_norm U r i (X - Z) x
  have hd : fw U r i (X - Z) x = fw U r i X x - fw U r i Z x := by
    rw [fw,Pi.sub_apply,mul_sub,sub_mul]
    rfl
  rw [hd,Pi.sub_apply] at he
  have hs : ‖fw U r i X x - fw U r i Z x‖^2 =
      ‖X (x + unitStep i) - Z (x + unitStep i)‖^2 := congrArg (fun z : ℝ ↦ z^2) he
  rw [norm_sub_sq_real,norm_sub_sq_real,fw_norm,fw_norm] at hs
  linarith only [hs]

theorem fw_dual (U : Ω) (r i : Fin 4) (X Z : Y) :
    pairing X (fw U r i Z) = pairing (bw U r i X) Z := by
  have he (x : Λ) : D (X x) (fw U r i Z x) =
      D (bw U r i X (x + unitStep i)) (Z (x + unitStep i)) := by
    rw [← forward_inner U r i (bw U r i X) Z x,backward_forward]
  simp only [pairing,he]
  exact sum_add_right_eq (fun y ↦ D (bw U r i X y) (Z y)) (unitStep i)

theorem lap_symm (U : Ω) (r : Fin 4) (X Z : Y) :
    pairing X (lap U r Z) = pairing (lap U r X) Z := by
  have he (V : Y) : lap U r V =
      ∑ i ∈ univ.erase r, ((V - fw U r i V) + (V - bw U r i V)) := by
    funext x
    rw [lap_val,Finset.sum_apply]
    rfl
  rw [he,he,pairing_symm _ Z,pairing_sum,pairing_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pairing_add_right,pairing_add_right,pairing_sub_right,pairing_sub_right,
    pairing_sub_right,pairing_sub_right,fw_dual,fw_dual,pairing_symm (bw U r i X),
    pairing_symm (bw U r i Z),pairing_symm Z X]
  exact add_comm _ _
theorem walk_symm (U : Ω) (r : Fin 4) (X Z : Y) :
    pairing X (walk U r Z) = pairing (walk U r X) Z := by
  change pairing X (Z - (1/12 : ℝ) • lap U r Z) =
    pairing (X - (1/12 : ℝ) • lap U r X) Z
  rw [pairing_symm _ Z,pairing_sub_right,pairing_sub_right,pairing_smul,pairing_smul,
    lap_symm,pairing_symm (lap U r X),pairing_symm X Z]

theorem flow_symm (U : Ω) (r : Fin 4) (n : ℕ) (X Z : Y) :
    pairing X (flow U r n Z) = pairing (flow U r n X) Z := by
  induction n generalizing X with
  | zero => rw [flow_zero,flow_zero]
  | succ n ih =>
    have he : flow U r (n+1) X = flow U r n (walk U r X) := by rw [flow,pow_succ]; rfl
    rw [he,flow_succ,walk_symm,ih]

theorem green_symm (U : Ω) (r : Fin 4) (n : ℕ) (X Z : Y) :
    pairing X (green U r n Z) = pairing (green U r n X) Z := by
  rw [green_val,green_val,pairing_symm _ Z,pairing_smul,pairing_smul,
    pairing_sum,pairing_sum]
  exact congrArg ((1/12 : ℝ) * ·) (sum_congr rfl fun i _ ↦
    (flow_symm U r i X Z).trans (pairing_symm _ _))

end
end Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
