/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
/-!
# A local point of minimum of a midpoint convex function on a box: growth and the force bound

Namespace
`Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D`.

## What it binds

`MidConvexOn` of root 868.

## What it proves

For a function `W` of `D` real coordinates, midpoint convex with a modulus `κ ≥ 0` on a box
`[a, b] ^ D` that holds zero:

1. `dyadic_mem_box`, `midConvexOn_dyadic_le`: `W (z / 2 ^ j) ≤ W 0 + (W z - W 0) / 2 ^ j`.
2. `isMinOn_box_of_isLocalMin`: a local point of minimum at zero is the point of minimum on
   the box. `growth_of_isLocalMin`: from it `W` grows like `κ / 4` times the square of the
   distance, on the whole box.
3. `re_fderiv_eq_zero_of_isLocalMin`: for a term `g` of a complex chart, differentiable at
   zero, whose real part along the real ray of a vector `y` has a local point of minimum at
   zero: the real part of `fderiv ℂ g 0 y` is zero.
4. `sqrt_sum_sq_le_of_growth_and_force`, `abs_le_of_growth_and_force`: THE DISTANCE OF A POINT
   OF MINIMUM FROM ZERO, FROM THE FORCE AT ZERO. If `W` grows from a point `xs` of the box
   like `κ / 4` times the square of the distance, `κ > 0`, and
   `W 0 - W z ≤ G |z| + C |z| ^ 2` on the box, then `κ / 4 |xs| ≤ G`, and every coordinate of
   `xs` is at most `4 G / κ` in size. The constant `C` of the second order does not enter.

## The fields it works towards

The hypothesis `hxs` of `isLocalMin_movedChart` (the tag 1222yz: the point of minimum lies
inside the box) through (4); the growth hypothesis `hminy` of `layer_displacement_weighted`
(root 2091) and `hgx`, `hgy` of `layerDist_le_of_dial_approx` (root 2107) at the zero of a
moved chart through (2); the term of the first degree of `famDefect_regPotentialFam` (the tag
1222yy) through (3).

## Domain of the theorems

Every `D`; every box that holds zero; `κ ≥ 0` in (1), (2); `κ > 0`, `G ≥ 0`, `C ≥ 0` in (4);
(3): every complex normed space.
-/

set_option autoImplicit false

namespace Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D

noncomputable section

open Filter Topology

variable {D : ℕ}

/-! ## Section 1. A midpoint convex function along the dyadic points of a ray -/

/-- The dyadic points of the ray from zero to a point of a box that holds zero are points of
    the box. -/
theorem dyadic_mem_box {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {z : Fin D → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc a b) (j : ℕ) : ∀ i, z i / 2 ^ j ∈ Set.Icc a b := by
  intro i
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  constructor
  · rw [le_div_iff₀ hp]
    have h : a * 2 ^ j ≤ a := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr ha)]
    linarith [(hz i).1]
  · rw [div_le_iff₀ hp]
    have h : b ≤ b * 2 ^ j := by
      nlinarith [mul_nonneg hb (sub_nonneg.mpr h1)]
    linarith [(hz i).2]

/-- **A MIDPOINT CONVEX FUNCTION ALONG THE DYADIC POINTS OF A RAY.** On a box that holds zero:
    `W (z / 2 ^ j) ≤ W 0 + (W z - W 0) / 2 ^ j`. -/
theorem midConvexOn_dyadic_le {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hW : MidConvexOn D a b W κ) (hκ : 0 ≤ κ) (ha : a ≤ 0) (hb : 0 ≤ b) {z : Fin D → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc a b) (j : ℕ) :
    W (fun i ↦ z i / 2 ^ j) ≤ W 0 + (W z - W 0) / 2 ^ j := by
  induction j with
  | zero =>
    have e : (fun i ↦ z i / 2 ^ 0) = z := by
      funext i
      rw [pow_zero, div_one]
    rw [e, pow_zero, div_one]
    linarith
  | succ j ih =>
    have h0 : ∀ i, (0 : Fin D → ℝ) i ∈ Set.Icc a b := fun _ ↦ ⟨ha, hb⟩
    have hm := hW 0 (fun i ↦ z i / 2 ^ j) h0 (dyadic_mem_box ha hb hz j)
    have e : (fun i ↦ ((0 : Fin D → ℝ) i + z i / 2 ^ j) / 2) =
        fun i ↦ z i / 2 ^ (j + 1) := by
      funext i
      rw [Pi.zero_apply, zero_add, pow_succ, div_div]
    rw [e] at hm
    have hs : 0 ≤ κ / 8 * ∑ i : Fin D, ((0 : Fin D → ℝ) i - z i / 2 ^ j) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have e2 : (W z - W 0) / 2 ^ (j + 1) = (W z - W 0) / 2 ^ j / 2 := by
      rw [pow_succ, div_div]
    rw [e2]
    linarith

/-! ## Section 2. A local point of minimum is the point of minimum on the box, with growth -/

/-- **A LOCAL POINT OF MINIMUM AT ZERO OF A MIDPOINT CONVEX FUNCTION IS ITS POINT OF MINIMUM ON
    THE BOX.** -/
theorem isMinOn_box_of_isLocalMin {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hW : MidConvexOn D a b W κ) (hκ : 0 ≤ κ) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hloc : IsLocalMin W 0) {z : Fin D → ℝ} (hz : ∀ i, z i ∈ Set.Icc a b) : W 0 ≤ W z := by
  by_contra hlt0
  have hlt : W z < W 0 := not_le.mp hlt0
  have ht : Tendsto (fun j : ℕ ↦ (fun i ↦ z i / 2 ^ j : Fin D → ℝ)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have h2 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_const_nhds.div_atTop h2
  have hloc' : ∀ᶠ y in 𝓝 (0 : Fin D → ℝ), W 0 ≤ W y := hloc
  obtain ⟨j, hj⟩ := (ht.eventually hloc').exists
  have hd := midConvexOn_dyadic_le hW hκ ha hb hz j
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hneg : (W z - W 0) / 2 ^ j < 0 := div_neg_of_neg_of_pos (by linarith) hp
  linarith

/-- **THE GROWTH FROM A LOCAL POINT OF MINIMUM AT ZERO.** A function midpoint convex on a box
    that holds zero, with the modulus `κ ≥ 0` and a local point of minimum at zero, grows from
    zero like `κ / 4` times the square of the distance, on the whole box. -/
theorem growth_of_isLocalMin {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hW : MidConvexOn D a b W κ) (hκ : 0 ≤ κ) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hloc : IsLocalMin W 0) {z : Fin D → ℝ} (hz : ∀ i, z i ∈ Set.Icc a b) :
    W 0 + κ / 4 * ∑ i, (z i - (0 : Fin D → ℝ) i) ^ 2 ≤ W z := by
  have h0 : ∀ i, (0 : Fin D → ℝ) i ∈ Set.Icc a b := fun _ ↦ ⟨ha, hb⟩
  have hm := hW 0 z h0 hz
  have hmid : ∀ i, ((0 : Fin D → ℝ) i + z i) / 2 ∈ Set.Icc a b := fun i ↦ by
    rw [Pi.zero_apply, zero_add]
    exact ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
  have hmin := isMinOn_box_of_isLocalMin hW hκ ha hb hloc hmid
  have e : ∑ i : Fin D, ((0 : Fin D → ℝ) i - z i) ^ 2 =
      ∑ i : Fin D, (z i - (0 : Fin D → ℝ) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _
  rw [e] at hm
  linarith

/-! ## Section 3. The first variation at a local point of minimum along a ray -/

/-- **THE FIRST VARIATION AT A LOCAL POINT OF MINIMUM.** For a term `g` of a complex chart that
    is differentiable at zero: if the real part of `g` along the real ray of a vector `y` has a
    local point of minimum at zero, the real part of the derivative of `g` at zero along `y`
    is zero. -/
theorem re_fderiv_eq_zero_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} (hg : DifferentiableAt ℂ g 0) (y : E)
    (hloc : IsLocalMin (fun t : ℝ ↦ (g ((t : ℂ) • y)).re) 0) :
    (fderiv ℂ g 0 y).re = 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  have h2 : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • y) := by
    rw [zero_smul]
    exact hg.hasFDerivAt
  have h3 : HasDerivAt (fun z : ℂ ↦ g (z • y)) (fderiv ℂ g 0 y) (0 : ℂ) :=
    HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ z • y) (x := (0 : ℂ)) h2 h1
  have h3' : HasDerivAt (fun z : ℂ ↦ g (z • y)) (fderiv ℂ g 0 y) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact h3
  exact hloc.hasDerivAt_eq_zero h3'.real_of_complex

/-! ## Section 4. The distance of a point of minimum from zero, from the force at zero -/

/-- **THE DISTANCE OF A POINT OF MINIMUM FROM ZERO IS AT MOST FOUR TIMES THE FORCE AT ZERO OVER
    THE MODULUS.** A function midpoint convex on a box that holds zero; `xs` a point of the box
    from which it grows like `κ / 4` times the square of the distance; a bound of the first
    order at zero, `W 0 - W z ≤ G |z| + C |z| ^ 2` on the box. Then
    `κ / 4 * |xs| ≤ G`, with `|·|` the root of the sum of the squares. -/
theorem sqrt_sum_sq_le_of_growth_and_force {a b κ G C : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hW : MidConvexOn D a b W κ) (hκ : 0 < κ) (ha : a ≤ 0) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hC : 0 ≤ C) {xs : Fin D → ℝ} (hxs : ∀ i, xs i ∈ Set.Icc a b)
    (hgrow : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      W xs + κ / 4 * ∑ i, (z i - xs i) ^ 2 ≤ W z)
    (hforce : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      W 0 - W z ≤ G * Real.sqrt (∑ i, (z i) ^ 2) + C * ∑ i, (z i) ^ 2) :
    κ / 4 * Real.sqrt (∑ i, (xs i) ^ 2) ≤ G := by
  have hN0 : 0 ≤ Real.sqrt (∑ i, (xs i) ^ 2) := Real.sqrt_nonneg _
  have hS : ∑ i, (xs i) ^ 2 = Real.sqrt (∑ i, (xs i) ^ 2) ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
  generalize Real.sqrt (∑ i, (xs i) ^ 2) = N at hN0 hS ⊢
  have h0 : ∀ i, (0 : Fin D → ℝ) i ∈ Set.Icc a b := fun _ ↦ ⟨ha, hb⟩
  have hg0 := hgrow 0 h0
  have e0 : ∑ i : Fin D, ((0 : Fin D → ℝ) i - xs i) ^ 2 = N ^ 2 := by
    rw [← hS]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.zero_apply, zero_sub, neg_sq]
  rw [e0] at hg0
  have hkey : ∀ j : ℕ, W 0 - W xs ≤ G * N + C * N ^ 2 / 2 ^ j := by
    intro j
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have hd := midConvexOn_dyadic_le hW hκ.le ha hb hxs j
    have hf := hforce _ (dyadic_mem_box ha hb hxs j)
    have es : ∑ i : Fin D, (xs i / 2 ^ j) ^ 2 = N ^ 2 / (2 ^ j) ^ 2 := by
      rw [← hS, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ _
    rw [es, Real.sqrt_div (sq_nonneg N), Real.sqrt_sq hN0, Real.sqrt_sq hp.le] at hf
    have e3 : (W xs - W 0) / 2 ^ j = -((W 0 - W xs) / 2 ^ j) := by
      ring
    rw [e3] at hd
    have h1 : (W 0 - W xs) / 2 ^ j ≤ G * (N / 2 ^ j) + C * (N ^ 2 / (2 ^ j) ^ 2) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hp.le
    have e1 : (W 0 - W xs) / 2 ^ j * 2 ^ j = W 0 - W xs := by
      field_simp
    have e2 : (G * (N / 2 ^ j) + C * (N ^ 2 / (2 ^ j) ^ 2)) * 2 ^ j =
        G * N + C * N ^ 2 / 2 ^ j := by
      field_simp
    rw [e1, e2] at h2
    exact h2
  have hlim : W 0 - W xs ≤ G * N := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcn : 0 ≤ C * N ^ 2 := mul_nonneg hC (sq_nonneg N)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
      (div_pos hε (by linarith : (0 : ℝ) < C * N ^ 2 + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
    have h := hkey j
    have e : C * N ^ 2 / 2 ^ j = C * N ^ 2 * (1 / 2) ^ j := by
      rw [one_div, inv_pow]
      rfl
    have hb' : C * N ^ 2 * (1 / 2) ^ j ≤ ε := by
      calc C * N ^ 2 * (1 / 2) ^ j ≤ (C * N ^ 2 + 1) * (1 / 2) ^ j :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (C * N ^ 2 + 1) * (ε / (C * N ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hj.le (by linarith)
        _ = ε := by
            field_simp
    rw [e] at h
    linarith
  by_contra hcon0
  have hcon : G < κ / 4 * N := not_le.mp hcon0
  have hNpos : 0 < N := by
    by_contra h0
    have h : N ≤ 0 := not_lt.mp h0
    have hN : N = 0 := le_antisymm h hN0
    rw [hN] at hcon
    linarith
  nlinarith [mul_lt_mul_of_pos_right hcon hNpos]

/-- **EVERY COORDINATE OF THE POINT OF MINIMUM IS AT MOST `4 G / κ`.** -/
theorem abs_le_of_growth_and_force {a b κ G C : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hW : MidConvexOn D a b W κ) (hκ : 0 < κ) (ha : a ≤ 0) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hC : 0 ≤ C) {xs : Fin D → ℝ} (hxs : ∀ i, xs i ∈ Set.Icc a b)
    (hgrow : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      W xs + κ / 4 * ∑ i, (z i - xs i) ^ 2 ≤ W z)
    (hforce : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      W 0 - W z ≤ G * Real.sqrt (∑ i, (z i) ^ 2) + C * ∑ i, (z i) ^ 2) (i : Fin D) :
    |xs i| ≤ 4 * G / κ := by
  have h := sqrt_sum_sq_le_of_growth_and_force hW hκ ha hb hG hC hxs hgrow hforce
  have h1 : |xs i| ≤ Real.sqrt (∑ i, (xs i) ^ 2) :=
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun i ↦ (xs i) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have h2 := mul_le_mul_of_nonneg_right h1 hκ.le
  rw [le_div_iff₀ hκ]
  linarith

end

end Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
