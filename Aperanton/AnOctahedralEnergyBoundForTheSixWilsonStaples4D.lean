/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D

/-!
# Energy around the six staples of a four-dimensional Wilson link

Write the six transports as unit vectors on the vertices of an
octahedron. There are two intermediate transports X(i,j), X(j,i)
for each edge, one from each endpoint. Use also the detours with
both ends displaced in the direction of the central link. The
displacements act by the same isometry on all four transports at a
vertex. Keeping that constraint lets the terms linear in the four
neighbours cancel up to their vector sum.

A second comparison uses all triples of mutually perpendicular
directions and the detours extending outwards in the first direction.
They give a bound for the variation among the four intermediate
transports at each vertex. The estimates are simultaneous.
-/

namespace Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D

open Finset
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (V spin spin_unit pair_value act Frame)
open Aperanton.LatticeGaugeModel4D

set_option autoImplicit false
noncomputable section

local notation "D" => inner ℝ

section Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def err (u v x : E) := x - ((437 / 465 : ℝ) • u + (152 / 465 : ℝ) • v)

def gain (u v x x' : E) :=
  19 / 12 * ‖x - u‖ ^ 2 - 5 / 4 * ‖err u v x‖ ^ 2 -
    38 / 279 * D (u - v) (x' - x)

def bridge (x y x' y' : E) := 5 / 9 * ‖x - y‖ ^ 2 + 1 / 9 * ‖x' - y'‖ ^ 2

def edgeFloor (u v : E) :=
  (2 * (19 / 12) - 5 / 4 - 19 / 12 * (437 / 465)) - 19 / 12 * (152 / 465) * D u v

/-- Complete both squares at the same intermediate vectors. -/
theorem edge_identity {u v x y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (x' y' : E) :
    gain u v x x' + gain v u y y' + bridge x y x' y' =
      edgeFloor u v + edgeFloor v u + 5 / 9 * ‖err u v x - err v u y‖ ^ 2 +
        1 / 9 * ‖x' - y' - (19 / 31 : ℝ) • (u - v)‖ ^ 2 := by
  unfold gain bridge edgeFloor err
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_comm]
  simp only [real_inner_self_eq_norm_sq, hu, hv, hx, hy]
  ring

theorem edge_floor {u v x y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (x' y' : E) :
    edgeFloor u v + edgeFloor v u ≤
      gain u v x x' + gain v u y y' + bridge x y x' y' := by
  rw [edge_identity hu hv hx hy]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem motion_inner (A : E →ₗ[ℝ] E) (ha : ∀ y, ‖A y‖ = ‖y‖) (u : E) :
    D u (A u - u) = -(‖A u - u‖ ^ 2 / 2) := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, ha, real_inner_comm]
  ring

def motion (A : E →ₗ[ℝ] E) (u : E) := A u - u

def mixed (A : E →ₗ[ℝ] E) (u v : E) :=
  152 / 465 * D u (motion A v) - 437 / 465 * D v (motion A u)

theorem motion_expand (A : E →ₗ[ℝ] E) (u v x : E) :
    D (u - v) (A x - x) = 437 / 465 * D u (motion A u) -
      152 / 465 * D v (motion A v) + mixed A u v +
      D (u - v) (motion A (err u v x)) := by
  unfold err mixed
  simp only [motion, map_add, map_sub, map_smul, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right]
  ring

variable {A : E →ₗ[ℝ] E} {z : ℝ}

theorem motion_price (ha : ∀ y, ‖A y‖ = ‖y‖) (hz : ∀ y, ‖motion A y‖ ≤ z * ‖y‖)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : E) :
    38 / 279 * mixed A u v - 41 / 400 * z ^ 2 - 1 / 2 * ‖err u v x‖ ^ 2 ≤
      38 / 279 * D (u - v) (A x - x) := by
  have h₀ : ‖A u - u‖ ≤ z := by simpa only [motion, hu, mul_one] using hz u
  have h₁ : ‖u - v‖ ≤ 2 := by
    simpa only [hu,hv,one_add_one_eq_two] using norm_sub_le u v
  have h₂ : -(2 * (z * ‖err u v x‖)) ≤ D (u - v) (motion A (err u v x)) := by
    refine (abs_le.mp ((abs_real_inner_le_norm _ _).trans ?_)).1
    exact mul_le_mul h₁ (hz _) (norm_nonneg _) (by norm_num)
  rw [motion_expand, motion, motion_inner A ha u, motion, motion_inner A ha v]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₀ 2, sq_nonneg ‖A v - v‖, h₂,
    sq_nonneg (‖err u v x‖ - 2 * (38 / 279) * z), sq_nonneg z]

theorem mixed_bound (hz : ∀ y, ‖motion A y‖ ≤ z * ‖y‖)
    {u : E} (hu : ‖u‖ = 1) (w : E) :
    -(9 / 100 * z ^ 2) - 9 / 100 * ‖w‖ ^ 2 ≤ 38 / 279 * mixed A u w := by
  have h₁ := neg_le_abs (D u (motion A w))
  have h₂ := le_abs_self (D w (motion A u))
  have ha := (abs_real_inner_le_norm u (motion A w)).trans
    (mul_le_mul_of_nonneg_left (hz w) (norm_nonneg _))
  have hb := (abs_real_inner_le_norm w (motion A u)).trans
    (mul_le_mul_of_nonneg_left (hz u) (norm_nonneg _))
  rw [hu] at ha hb
  unfold mixed
  linarith only [ha,hb,h₁,h₂,sq_nonneg (z - ‖w‖),sq_nonneg z,sq_nonneg ‖w‖]

variable {ι : Type*} {s : Finset ι}

theorem mixed_sum (A : E →ₗ[ℝ] E) (u : E) (v : ι → E) (s : Finset ι) :
    ∑ j ∈ s, mixed A u (v j) = mixed A u (∑ j ∈ s, v j) := by
  unfold mixed motion
  rw [map_sum, ← Finset.sum_sub_distrib, inner_sum, sum_inner]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

theorem row_motion (hs : s.card = 4) (ha : ∀ y, ‖A y‖ = ‖y‖)
    (hz : ∀ y, ‖motion A y‖ ≤ z * ‖y‖) {u : E} (hu : ‖u‖ = 1)
    {v : ι → E} (hv : ∀ j ∈ s, ‖v j‖ = 1) (x : ι → E) :
    -(1 / 2 * z ^ 2) - 9 / 100 * ‖∑ j ∈ s, v j‖ ^ 2 -
      1 / 2 * ∑ j ∈ s, ‖err u (v j) (x j)‖ ^ 2 ≤
    38 / 279 * ∑ j ∈ s, D (u - v j) (A (x j) - x j) := by
  have h := Finset.sum_le_sum (fun j hj ↦ motion_price ha hz hu (hv j hj) (x j))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mixed_sum, Finset.sum_const, hs,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h,mixed_bound hz hu (∑ j ∈ s, v j)]

theorem square_cost {a b c : ℝ} :
    11 / 96 * (a + (b + c)) ^ 2 ≤ 3 / 16 * a ^ 2 + 3 / 5 * (b ^ 2 + c ^ 2) := by
  linarith only [sq_nonneg (5 * a - 8 * (b + c)), sq_nonneg (a + (b + c)), sq_nonneg (b - c)]

theorem mean_price (hs : s.card = 4) {u : E} (hu : ‖u‖ = 1) (v x : ι → E) :
    11 / 96 * ‖∑ j ∈ s, (x j - u)‖ ^ 2 ≤
      3 / 4 * (∑ j ∈ s, ‖err u (v j) (x j)‖ ^ 2) + 1 / 25 +
        1 / 15 * ‖∑ j ∈ s, v j‖ ^ 2 := by
  let f (j : ι) := err u (v j) (x j)
  have h₁ : ‖∑ j ∈ s, f j‖ ^ 2 ≤ 4 * ∑ j ∈ s, ‖f j‖ ^ 2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2)
    simpa only [hs,Nat.cast_ofNat] using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖f i‖)
  have h₂ : ∑ j ∈ s, (x j - u) = ∑ j ∈ s, f j +
      ((-(112 / 465) : ℝ) • u + (152 / 465 : ℝ) • ∑ j ∈ s, v j) := by
    simp only [f,err,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,hs,
      ← Finset.smul_sum]
    module
  let w := ∑ j ∈ s, v j
  have h₃ : ‖∑ j ∈ s, (x j - u)‖ ≤ ‖∑ j ∈ s, f j‖ + (112 / 465 + 152 / 465 * ‖w‖) := by
    rw [h₂]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
    rw [norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num [w]
  have h₄ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₃ 2)
    (by norm_num : (0 : ℝ) ≤ 11 / 96)).trans square_cost
  change _ ≤ 3 / 4 * (∑ j ∈ s, ‖f j‖ ^ 2) + 1 / 25 + 1 / 15 * ‖w‖ ^ 2
  linarith only [h₁,h₄,sq_nonneg ‖w‖]

theorem row_floor (hs : s.card = 4) (ha : ∀ y, ‖A y‖ = ‖y‖)
    (hz : ∀ y, ‖motion A y‖ ≤ z * ‖y‖) {u : E} (hu : ‖u‖ = 1)
    {v : ι → E} (hv : ∀ j ∈ s, ‖v j‖ = 1) (x : ι → E) :
    ∑ j ∈ s, gain u (v j) (x j) (A (x j)) ≤
    19 / 12 * (∑ j ∈ s, ‖x j - u‖ ^ 2) - 11 / 96 * ‖∑ j ∈ s, (x j - u)‖ ^ 2 +
      1 / 2 * z ^ 2 + 1 / 25 + 1 / 6 * ‖∑ j ∈ s, v j‖ ^ 2 := by
  conv_lhs => simp only [gain,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [row_motion hs ha hz hu hv x, mean_price hs hu v x, sq_nonneg ‖∑ j ∈ s, v j‖]

end Row

abbrev Arm := Fin 3 × Bool

def opposite (i : Arm) : Arm := (i.1, !i.2)

def near (i : Arm) := univ.filter (fun j : Arm ↦ j.1 ≠ i.1)

theorem near_mem (i j : Arm) : j ∈ near i ↔ j.1 ≠ i.1 := by simp [near]

theorem near_count (i : Arm) : (near i).card = 4 := by
  have h : ∀ i : Arm, (near i).card = 4 := by decide
  exact h i

theorem arm_count : Fintype.card Arm = 6 := by decide

theorem opposite_sum {M : Type*} [AddCommMonoid M] (f : Arm → M) :
    ∑ i, f (opposite i) = ∑ i, f i := by
  let e : Arm ≃ Arm := ⟨opposite, opposite, by intro i; simp [opposite],
    by intro i; simp [opposite]⟩
  exact Equiv.sum_comp e f

theorem reverse_sum {M : Type*} [AddCommMonoid M] (f : Arm → Arm → M) :
    ∑ i, ∑ j ∈ near i, f j i = ∑ i, ∑ j ∈ near i, f i j := by
  simp only [near, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [ne_comm]

section Shell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rim (u : Arm → E) (i : Arm) := ∑ j ∈ near i, u j

omit [InnerProductSpace ℝ E] in
theorem rim_decomp (u : Arm → E) (i : Arm) :
    rim u i + u i + u (opposite i) = ∑ j, u j := by
  have he : ∀ i : Arm, insert (opposite i) (insert i (near i)) = univ := by decide
  have h₁ : i ∉ near i := by simp [near]
  have h₂ : opposite i ∉ insert i (near i) := by
    have h : ∀ j, opposite j ∉ insert j (near j) := by decide
    exact h i
  rw [← he i, Finset.sum_insert h₂, Finset.sum_insert h₁]
  unfold rim
  abel

theorem rim_sum (u : Arm → E) :
    ∑ i, rim u i = (4:ℝ) • ∑ i, u i := by
  have h := reverse_sum (fun (i _ : Arm) ↦ u i)
  simp only [Finset.sum_const, near_count, ← Finset.smul_sum] at h
  exact h.trans (by module)

theorem rim_pair (u : Arm → E) :
    ∑ i, ‖rim u i‖ ^ 2 + 2 * ∑ i, D (u i) (rim u i) = 4 * ‖∑ i, u i‖ ^ 2 := by
  let r := ∑ i, u i
  have h (i : Arm) :
      ‖rim u i‖ ^ 2 + D (u i) (rim u i) + D (u (opposite i)) (rim u (opposite i)) =
        D r (rim u i) := by
    have hr : r = rim u i + u i + u (opposite i) := (rim_decomp u i).symm
    have hh : rim u (opposite i) = rim u i := rfl
    rw [hh, hr, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq]
  have ha := Finset.sum_congr (rfl : (univ : Finset Arm) = univ) (fun i _ ↦ h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, opposite_sum (fun i ↦ D (u i) (rim u i)),
    ← inner_sum, rim_sum, real_inner_smul_right] at ha
  unfold r at ha
  rw [real_inner_self_eq_norm_sq] at ha
  linarith only [ha]

def rowCost (u : E) (x : Arm → E) (z : ℝ) (i : Arm) :=
  19 / 12 * (∑ j ∈ near i, ‖x j - u‖ ^ 2) - 11 / 96 * ‖∑ j ∈ near i, (x j - u)‖ ^ 2 +
    1 / 2 * z ^ 2

def edgeCost (x y : Arm → Arm → E) (i j : Arm) :=
  bridge (x i j) (x j i) (y i j) (y j i) - 1 / 45

def shell (u : Arm → E) (x y : Arm → Arm → E) (z : Arm → ℝ) :=
  (∑ i, rowCost (u i) (x i) (z i) i) + 1 / 2 * ∑ i, ∑ j ∈ near i, edgeCost x y i j

theorem floor_sum (u : Arm → E) :
    (∑ i, ∑ j ∈ near i, edgeFloor (u i) (u j)) =
    24 * (2 * (19 / 12) - 5 / 4 - 19 / 12 * (437 / 465)) -
      19 / 12 * (152 / 465) * ∑ i, D (u i) (rim u i) := by
  simp only [edgeFloor, Finset.sum_sub_distrib, Finset.sum_const, near_count, nsmul_eq_mul,
    Finset.card_univ, arm_count, Nat.cast_ofNat, ← Finset.mul_sum, ← inner_sum]
  unfold rim
  ring

theorem edges (u : Arm → E) (hu : ∀ i, ‖u i‖ = 1)
    (x : Arm → Arm → E) (hx : ∀ i j, ‖x i j‖ = 1) (y : Arm → Arm → E) :
    (∑ i, ∑ j ∈ near i, edgeFloor (u i) (u j)) ≤
      (∑ i, ∑ j ∈ near i, gain (u i) (u j) (x i j) (y i j)) +
        1 / 2 * ∑ i, ∑ j ∈ near i, edgeCost x y i j + 12 / 45 := by
  let g := fun i j ↦ gain (u i) (u j) (x i j) (y i j)
  let f := fun i j ↦ edgeFloor (u i) (u j)
  have h (i j : Arm) : f i j + f j i ≤ g i j + g j i + (edgeCost x y i j + 1 / 45) := by
    rw [edgeCost, sub_add_cancel]
    exact edge_floor (hu i) (hu j) (hx i j) (hx j i) _ _
  have hh := Finset.sum_le_sum (s := univ) fun i _ ↦
    Finset.sum_le_sum (s := near i) fun j _ ↦ h i j
  simp only [Finset.sum_add_distrib, reverse_sum f, reverse_sum g,
    Finset.sum_const, near_count, nsmul_eq_mul, Finset.card_univ, arm_count,
    Nat.cast_ofNat] at hh
  unfold f g at hh
  linarith only [hh]

theorem rows (u : Arm → E) (hu : ∀ i, ‖u i‖ = 1)
    (x y : Arm → Arm → E) (z : Arm → ℝ)
    (hy : ∀ i, ∃ A : E →ₗ[ℝ] E, (∀ v, ‖A v‖ = ‖v‖) ∧
      (∀ v, ‖motion A v‖ ≤ z i * ‖v‖) ∧ ∀ j, y i j = A (x i j)) :
    (∑ i, ∑ j ∈ near i, gain (u i) (u j) (x i j) (y i j)) ≤
      (∑ i, rowCost (u i) (x i) (z i) i) + 6 / 25 + 1 / 6 * ∑ i, ‖rim u i‖ ^ 2 := by
  have h (i : Arm) :
      ∑ j ∈ near i, gain (u i) (u j) (x i j) (y i j) ≤
        rowCost (u i) (x i) (z i) i + 1 / 25 + 1 / 6 * ‖rim u i‖ ^ 2 := by
    obtain ⟨A,ha,hz,he⟩ := hy i
    simp_rw [he]
    exact row_floor (near_count i) ha hz (hu i) (fun j _ ↦ hu j) (x i)
  have hh := Finset.sum_le_sum (s := univ) (fun i _ ↦ h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, arm_count, Nat.cast_ofNat, ← Finset.mul_sum] at hh
  linarith only [hh]

/-- The excess at the first ring and the cost in its three extensions. -/
theorem shell_floor (u : Arm → E) (hu : ∀ i, ‖u i‖ = 1)
    (x : Arm → Arm → E) (hx : ∀ i j, ‖x i j‖ = 1) (y : Arm → Arm → E) (z : Arm → ℝ)
    (hy : ∀ i, ∃ A : E →ₗ[ℝ] E, (∀ v, ‖A v‖ = ‖v‖) ∧
      (∀ v, ‖motion A v‖ ≤ z i * ‖v‖) ∧ ∀ j, y i j = A (x i j)) :
    39 / 4 - 2 * ‖∑ i, u i‖ ^ 2 ≤ shell u x y z := by
  have h := edges u hu x hx y
  rw [floor_sum] at h
  have hnn : 0 ≤ ∑ i, ‖rim u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold shell
  linarith only [h, rows u hu x y z hy, rim_pair u, hnn, sq_nonneg ‖∑ i, u i‖]

theorem collapse (u : Arm → E) (hu : ∀ i, ‖u i‖ = 1)
    (x : Arm → Arm → E) (hx : ∀ i j, ‖x i j‖ = 1) (y : Arm → Arm → E) (z : Arm → ℝ)
    (hy : ∀ i, ∃ A : E →ₗ[ℝ] E, (∀ v, ‖A v‖ = ‖v‖) ∧
      (∀ v, ‖motion A v‖ ≤ z i * ‖v‖) ∧ ∀ j, y i j = A (x i j))
    {v : E} (hv : ‖v‖ = 1) (h : ‖∑ i, u i‖ ≤ 1 / 16) :
    108 / 5 ≤ ∑ i, ‖u i - v‖ ^ 2 + shell u x y z := by
  have he : ∑ i, ‖u i - v‖ ^ 2 = 12 - 2 * D (∑ i, u i) v := by
    simp only [norm_sub_sq_real, hu, hv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const,
      Finset.card_univ, arm_count, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, sum_inner]
    ring
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (∑ i, u i) v)
  rw [hv, mul_one] at hh
  rw [he]
  linarith only [shell_floor u hu x hx y z hy, hh, h,
    pow_le_pow_left₀ (norm_nonneg _) h 2]

end Shell

open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (spin_onto act_value act_mul)
open Aperanton.SU2StapledNormalizer4D (chi)
local notation "G" => SU2Group

theorem polar (v : V) : ∃ g : G, v = ‖v‖ • spin g := by
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  have hp := norm_pos_iff.mpr hv
  obtain ⟨g,hg⟩ := spin_onto (‖v‖⁻¹ • v) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  exact ⟨g, by rw [hg, smul_inv_smul₀ hp.ne']⟩

theorem spin_ext {u v : V} (h : ∀ g, D u (spin g) = D v (spin g)) : u = v := by
  obtain ⟨g,hg⟩ := polar (u - v)
  have he : D (u - v) (u - v) = 0 := by
    calc
      _ = D (u - v) (‖u - v‖ • spin g) := congrArg (D (u - v)) hg
      _ = 0 := by rw [real_inner_smul_right, inner_sub_left, h, sub_self, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

theorem move_inner (a : Frame) (g h : G) :
    D (spin (act a g)) (spin h) = D (spin g) (spin (act a⁻¹ h)) := by
  have h₁ := act_value a g (act a⁻¹ h)
  rw [← act_mul, mul_inv_cancel, show act 1 h = h by simp [act]] at h₁
  linarith only [h₁,pair_value g (act a⁻¹ h)]

/-- Extend the left and right rotations of the sphere to its real span. -/
theorem frame_linear (a : Frame) : ∃ A : V →ₗ[ℝ] V, (∀ v, ‖A v‖ = ‖v‖) ∧
    ∀ g, A (spin g) = spin (act a g) := by
  let f (v : V) := ‖v‖ • spin (act a (polar v).choose)
  have he (v : V) (h : G) : D (f v) (spin h) = D v (spin (act a⁻¹ h)) := by
    unfold f
    rw [real_inner_smul_left, move_inner, ← real_inner_smul_left,
      ← (polar v).choose_spec]
  let A : V →ₗ[ℝ] V :=
    { toFun := f
      map_add' := by
        intro u v
        apply spin_ext
        intro h
        rw [inner_add_left,he,he,he,inner_add_left]
      map_smul' := by
        intro c v
        apply spin_ext
        intro h
        change D (f (c • v)) (spin h) = D (c • f v) (spin h)
        rw [he,real_inner_smul_left,real_inner_smul_left,he] }
  refine ⟨A,fun v ↦ ?_,fun g ↦ ?_⟩
  · change ‖f v‖ = ‖v‖
    simp [f,norm_smul,spin_unit]
  · exact spin_ext fun h ↦ (he _ h).trans (move_inner a g h).symm

def distU (g h : G) := ‖spin g - spin h‖

theorem deficit (g h : G) : distU g h ^ 2 = 2 - chi (g * h⁻¹) := by
  rw [distU, norm_sub_sq_real, spin_unit, spin_unit, pair_value]
  ring

theorem dist_left (g x y : G) : distU (g * x) (g * y) = distU x y := by
  apply (sq_eq_sq₀ (by exact norm_nonneg _) (by exact norm_nonneg _)).mp
  rw [deficit,deficit,mul_inv_rev,← mul_assoc, mul_assoc g x,
    show chi (g * (x * y⁻¹) * g⁻¹) = chi (x * y⁻¹) from charPlaq_conj G su2FundRep g _]

theorem dist_right (g x y : G) : distU (x * g) (y * g) = distU x y := by
  apply (sq_eq_sq₀ (by exact norm_nonneg _) (by exact norm_nonneg _)).mp
  rw [deficit,deficit,mul_inv_rev,mul_assoc, mul_inv_cancel_left]

theorem dist_tri (g h k : G) : distU g k ≤ distU g h + distU h k :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

def displacement (a : Frame) := distU a.1 1 + distU a.2 1

theorem frame_shift (a : Frame) (x : Arm → G) :
    ∃ A : V →ₗ[ℝ] V, (∀ v, ‖A v‖ = ‖v‖) ∧
    (∀ v, ‖motion A v‖ ≤ displacement a * ‖v‖) ∧
    ∀ j, spin (act a (x j)) = A (spin (x j)) := by
  obtain ⟨A,hA,ha⟩ := frame_linear a
  refine ⟨A,hA,fun v ↦ ?_,fun j ↦ (ha _).symm⟩
  obtain ⟨g,hg⟩ := polar v
  have hx : distU (act a g) g ≤ displacement a := by
    have hh := dist_tri (a.1 * g * a.2⁻¹) (g * a.2⁻¹) g
    rw [dist_right, show distU (a.1 * g) g = distU a.1 1 by
      simpa only [one_mul] using dist_right g a.1 1,
      show distU (g * a.2⁻¹) g = distU a.2 1 by
        rw [← dist_right a.2,inv_mul_cancel_right]
        simpa only [distU,one_mul,mul_one,norm_sub_rev] using (dist_left g 1 a.2)] at hh
    exact hh
  have he : motion A v = ‖v‖ • (spin (act a g) - spin g) := by
    rw [motion, smul_sub, ← ha, ← map_smul, ← hg]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def across (i j : Arm) := near i ∩ near j

theorem across_count (i j : Arm) (hj : j ∈ near i) : (across i j).card = 2 := by
  have h : ∀ i j : Arm, j ∈ near i → (across i j).card = 2 := by decide
  exact h i j hj

theorem around_reverse {M : Type*} [AddCommMonoid M] (f : Arm → Arm → M) (i : Arm) :
    ∑ j ∈ near i, ∑ k ∈ across i j, f k j = ∑ j ∈ near i, ∑ k ∈ across i j, f j k := by
  have he (j) : across i j = (near i).filter (fun k ↦ k.1 ≠ j.1) := by
    ext k
    simp [across,near_mem]
  simp only [he,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp only [ne_comm]

theorem around_flip {M : Type*} [AddCommMonoid M] (f : Arm → M) (i : Arm) :
    ∑ j ∈ near i, f (opposite j) = ∑ j ∈ near i, f j := by
  have h := opposite_sum (fun j ↦ if j.1 ≠ i.1 then f j else 0)
  simp only [near,Finset.sum_filter]
  exact h

section Across

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem split_near (w : Arm → E) (i j : Arm) (hj : j ∈ near i) :
    ∑ k ∈ across i j, w k + (w j + w (opposite j)) = ∑ k ∈ near i, w k := by
  have he : ∀ i j : Arm, j ∈ near i → insert (opposite j) (insert j (across i j)) = near i :=
    by decide
  have h₁ : ∀ i j : Arm, j ∉ across i j := by decide
  have h₂ : ∀ i j : Arm, opposite j ∉ insert j (across i j) := by decide
  rw [← he i j hj, Finset.sum_insert (h₂ i j), Finset.sum_insert (h₁ i j)]
  abel

theorem square_graph (w : Arm → E) (i : Arm) :
    4 * (∑ j ∈ near i, ‖w j‖ ^ 2) - ‖∑ j ∈ near i, w j‖ ^ 2 ≤
    ∑ j ∈ near i, ∑ k ∈ across i j, ‖w j - w k‖ ^ 2 := by
  let m := ∑ j ∈ near i, w j
  let b := fun j ↦ w j + w (opposite j)
  have hs (j : Arm) (hj : j ∈ near i) :
      ∑ k ∈ across i j, ‖w j - w k‖ ^ 2 =
        2 * ‖w j‖ ^ 2 + (∑ k ∈ across i j, ‖w k‖ ^ 2) - 2 * D (w j) m + 2 * D (w j) (b j) := by
    have hh : m = ∑ k ∈ across i j, w k + b j := (split_near w i j hj).symm
    rw [hh,inner_add_right]
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const,across_count i j hj,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,
      ← inner_sum]
    ring
  have he : ∑ j ∈ near i, ∑ k ∈ across i j, ‖w k‖ ^ 2 =
      2 * ∑ j ∈ near i, ‖w j‖ ^ 2 := by
    rw [around_reverse (fun j _ ↦ ‖w j‖ ^ 2) i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.sum_const,across_count i j hj,nsmul_eq_mul,Nat.cast_ofNat]
  have hp : 2 * (∑ j ∈ near i, D (w j) (b j)) = ∑ j ∈ near i, ‖b j‖ ^ 2 := by
    have hh := around_flip (fun j ↦ D (w j) (b j)) i
    calc
      _ = (∑ j ∈ near i, D (w j) (b j)) + ∑ j ∈ near i, D (w (opposite j)) (b (opposite j)) := by
        rw [hh, two_mul]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hb : b (opposite j) = b j := by simp [b,opposite,add_comm]
        rw [hb, ← inner_add_left, show w j + w (opposite j) = b j from rfl,
          real_inner_self_eq_norm_sq]
  have hm : ‖m‖ ^ 2 ≤ ∑ j ∈ near i, ‖b j‖ ^ 2 := by
    have he' : ∑ j ∈ near i, b j = m + m := by
      simp only [b,Finset.sum_add_distrib,around_flip,m]
    have h₁ := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (near i) b) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := near i) (f := fun j ↦ ‖b j‖))
    rw [he',← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      near_count,Nat.cast_ofNat] at h₁
    linarith only [h₁]
  rw [Finset.sum_congr rfl hs]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,he,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_inner,hp]
  change _ ≤ 2 * _ + _ - 2 * D m m + _
  rw [real_inner_self_eq_norm_sq]
  change 4 * _ - ‖m‖ ^ 2 ≤ _
  linarith only [hm]

theorem square_outward (w : Arm → E) (i : Arm) (d : E) :
    1 / 4 * (∑ j ∈ near i, ‖w j‖ ^ 2) - 1 / 32 * ‖∑ j ∈ near i, w j‖ ^ 2 ≤
      ‖d‖ ^ 2 + 1 / 4 * ∑ j ∈ near i, ‖w j - d‖ ^ 2 := by
  have h := sq_nonneg ‖(∑ j ∈ near i, w j) - (8:ℝ) • d‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 8)] at h
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, Finset.sum_const, near_count, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [h]

theorem row_comparison (u d : E) (x : Arm → E) (i : Arm) (z : ℝ) :
    rowCost u x z i ≤ (∑ j ∈ near i, ‖x j - u‖ ^ 2) + ‖d - u‖ ^ 2 +
      1 / 4 * (∑ j ∈ near i, ‖x j - d‖ ^ 2) +
      1 / 12 * (∑ j ∈ near i, ∑ k ∈ across i j, ‖x j - x k‖ ^ 2) + 1 / 2 * z ^ 2 := by
  have h₁ := square_graph (fun j ↦ x j - u) i
  have h₂ := square_outward (fun j ↦ x j - u) i (d - u)
  simp only [sub_sub_sub_cancel_right] at h₁ h₂
  unfold rowCost
  linarith only [h₁,h₂]

theorem chord {x y m : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : ‖m‖ = 1) :
    5 / 9 * ‖x - y‖ ^ 2 - 1 / 45 ≤ ‖x - m‖ ^ 2 + ‖y - m‖ ^ 2 := by
  have h := sq_nonneg ‖x + y - (9/5:ℝ) • m‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 9/5), real_inner_smul_right, inner_add_left,
    hx,hy,hm] at h
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hx, hy, hm]
  linarith only [h]

end Across

/-- A row of four intermediate paths, with one additional path d going
    outwards and one common change of frame a. -/
def rowBill (u d : G) (x : Arm → G) (a : Frame) (i : Arm) :=
  (∑ j ∈ near i, distU (x j) u ^ 2) + distU d u ^ 2 +
    1 / 4 * (∑ j ∈ near i, distU (x j) d ^ 2) +
    1 / 12 * (∑ j ∈ near i, ∑ k ∈ across i j, distU (x j) (x k) ^ 2) +
    (distU a.1 1 ^ 2 + distU a.2 1 ^ 2)

theorem row_le (u d : G) (x : Arm → G) (a : Frame) (i : Arm) :
    rowCost (spin u) (fun j ↦ spin (x j)) (displacement a) i ≤ rowBill u d x a i := by
  refine (row_comparison (spin u) (spin d) (fun j ↦ spin (x j)) i (displacement a)).trans ?_
  unfold rowBill
  apply add_le_add le_rfl
  unfold displacement
  linarith only [sq_nonneg (distU a.1 1 - distU a.2 1)]

def bendBill (x : Arm → Arm → G) (a : Arm → Frame) (i j : Arm) :=
  5 / 9 * distU (x i j) (x j i) ^ 2 +
  1 / 9 * distU (act (a i) (x i j)) (act (a j) (x j i)) ^ 2 - 1 / 45

def energy (v : G) (u d : Arm → G) (x : Arm → Arm → G) (a : Arm → Frame) :=
  (∑ i, distU (u i) v ^ 2) + ((∑ i, rowBill (u i) (d i) (x i) (a i) i) +
    1 / 2 * ∑ i, ∑ j ∈ near i, bendBill x a i j)

/-- The coefficient 108/5 exceeds the four-dimensional SU(2) volume
    exponent 24π²/11. This estimate is pointwise in all the transports. -/
theorem su2_star (v : G) (u d : Arm → G) (x : Arm → Arm → G) (a : Arm → Frame)
    (h : ‖∑ i, spin (u i)‖ ≤ 1 / 16) :
    108 / 5 ≤ energy v u d x a := by
  let y := fun i j ↦ spin (act (a i) (x i j))
  have he := collapse (fun i ↦ spin (u i)) (fun _ ↦ spin_unit _)
    (fun i j ↦ spin (x i j)) (fun _ _ ↦ spin_unit _) y
    (fun i ↦ displacement (a i)) (fun i ↦ frame_shift (a i) (x i)) (spin_unit v) h
  refine he.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact Finset.sum_le_sum fun i _ ↦ row_le (u i) (d i) (x i) (a i) i

end
end Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D
