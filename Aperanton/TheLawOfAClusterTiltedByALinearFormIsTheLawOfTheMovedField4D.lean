/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D

/-!
# The law of a cluster tilted by a linear form is the law of the moved field

Namespace `Aperanton.TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D`.

## What it binds

`nearLaw`, `nearNum`, `ClusterFrame`, `jointLaw`, `clusterDensity`, `clusterNum` (the module
LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D): the law of a cluster on its near set, and its
density when all other variables are integrated; `selfPot` (the module
PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D): the quadratic potential of the
coordinates of a cluster.

## What it holds

1. THE BILINEAR FORM OF A MATRIX at systems of coordinates and its change when the coordinates move
   (`quadOf`, `massOf`, `massOf_nonneg`, `abs_quadOf_le`, `quadOf_add_left`, `quadOf_add_right`,
   `quadOf_neg_neg`, `quadOf_symm`, `quadOf_sub_self`, `abs_quadOf_move_le`).
2. A WEIGHT TILTED BY A LINEAR FORM IS THE WEIGHT MOVED (`abs_setIntegral_move_sub_le`,
   `integral_nearLaw`, `abs_nearLaw_tilt_sub_move_le`), up to the boundary of the near set, whose
   weight is read from the values of the potential there (`boundary_le`).
3. A LAW THAT A REFLECTION OF ALL COORDINATES KEEPS (`EvenFrame`): the integral of an odd function
   vanishes (`EvenFrame.integral_odd`, `EvenFrame.integral_form`).
4. MEANS UNDER A DENSITY NEAR THE EXPONENTIAL OF A SMALL LINEAR FORM: the mean, the linear and the
   quadratic response (`abs_exp_sub_two_le`, `integrable_of_abs_le`, `abs_integral_le_of_abs_le`,
   `second_order_numbers`, `abs_density_mean_sub_second_le`); the numbers of a density between two
   multiples of another (`tilted_numbers`).
5. THE LAW OF A CLUSTER IN A BACKGROUND OF ANY SIZE, ALL OTHER VARIABLES INTEGRATED, IS THE LAW OF
   THE CLUSTER ALONE MOVED BY THE BACKGROUND (`selfPot_eq`, `quadOf_eq_form`, `measurable_quadOf`,
   `measurable_quadOf_self`, `measurable_selfPot`, `MoveFrame`, `tiltErr`, `MoveFrame.tilt`,
   `abs_mean_sub_tilted_le`, `abs_mean_sub_moved_le`, `MoveFrame.compl_le`).
6. THE MEAN OF A NEARLY QUADRATIC FUNCTION of the cluster in a background (`quadErr`,
   `MoveFrame.quad`, `restOf`, `linPart`, `quadPart`, `integral_linPart`, `integral_quadPart`,
   `abs_moved_mean_nearQuadratic_le`, `abs_mean_nearQuadratic_le`): for a function that is a
   quadratic function `q` of the coordinates plus a rest, and that takes at the field moved by the
   background the value at a field moved by `z` (a gauge change of the first, for a gauge invariant
   function):

       a number free of the background + q (z, z) + a form of `H z` that reads the rest alone,

   with the errors named by the size of the coordinates, of the moves and of the boundary.

## The names that this module holds

`quadOf`; `massOf`; `massOf_nonneg`; `abs_quadOf_le`; `quadOf_add_left`; `quadOf_add_right`;
`quadOf_neg_neg`; `quadOf_symm`; `quadOf_sub_self`; `abs_quadOf_move_le`;
`abs_setIntegral_move_sub_le`; `integral_nearLaw`; `abs_nearLaw_tilt_sub_move_le`; `boundary_le`;
`EvenFrame`; `EvenFrame.integral_odd`; `EvenFrame.integral_form`; `abs_exp_sub_two_le`;
`integrable_of_abs_le`; `abs_integral_le_of_abs_le`; `second_order_numbers`;
`abs_density_mean_sub_second_le`; `tilted_numbers`; `selfPot_eq`; `quadOf_eq_form`;
`measurable_quadOf`; `measurable_quadOf_self`; `measurable_selfPot`; `MoveFrame`; `tiltErr`;
`MoveFrame.tilt`; `quadErr`; `MoveFrame.quad`; `restOf`; `linPart`; `quadPart`;
`integral_linPart`; `integral_quadPart`; `abs_mean_sub_tilted_le`; `abs_mean_sub_moved_le`;
`abs_moved_mean_nearQuadratic_le`; `MoveFrame.compl_le`; `abs_mean_nearQuadratic_le`.

## The domain of the statement

Every pair of probability spaces, every potential of two variables, every finite system of
coordinates of the first variable, every move and every reflection that keep its law.

## The constants at the values the hypotheses force

With `H` of the order of the sharpness `κ` on `K` coordinates, the coordinates at most
`F = 3 ϑ` and the error of a move `a = 144 ϑ²` (the values at the links of a group), `hd` asks
`massOf H (864 ϑ³ + 20736 ϑ⁴) ≤ 2`: at `ϑ = Λ κ^(-1/2)` and `massOf H ≤ K κ` it holds from
`κ ≥ (864 K Λ³)²` on. AGAINST THE QUANTITY THEY STAND BESIDE: the mean of `q` is of the order
`b / Λ²`, `b` the bound of the function, so the numbers `σ`, `η`, `τ` and `tiltErr` are asked below
a power of `1 / log κ`; `tiltErr` and `η` are of the order `κ^(-1/2)` times a power of `log κ`.

## The row

The module LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D has the first order of the law of a
cluster in a small background. Here the background has any size, the linear form is carried as a
move, and the quadratic part of the function is carried exactly.

## The controls

With `T` and `T'` the identity the statement is the mean of the function under the law of the
cluster alone. With `q = 0` the response of the whole function is left. With `σ = 1` the bound is no
smaller than the trivial one. The forged claim reads the quadratic function at the first move, which
is not small, in the place of the second.

## The field it works towards

The mean of a cell field given the field of a level (the module
TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D): one step of the
chain from the finest level to a coarser one, for the four-point member of the second premise of the
end theorem of SU(2) (root 2769).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D

open MeasureTheory
open Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
open Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D (selfPot)
open Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D
  (integrableOn_exp_neg setIntegral_abs_le)

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

/-! ## Section 1. The bilinear form of a matrix at systems of coordinates -/

section Quad

variable {K : Type*} [Fintype K]

/-- **(1) `quadOf`.** The bilinear form of a matrix `q` at two systems of coordinates. -/
def quadOf (q : K → K → ℝ) (x y : K → ℝ) : ℝ := ∑ k, ∑ l, x k * y l * q k l

/-- **(1) `massOf`.** The sum of the moduli of the entries of a matrix. -/
def massOf (q : K → K → ℝ) : ℝ := ∑ k, ∑ l, |q k l|

theorem massOf_nonneg (q : K → K → ℝ) : 0 ≤ massOf q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_quadOf_le (q : K → K → ℝ) {x y : K → ℝ} {a b : ℝ} (hx : ∀ k, |x k| ≤ a)
    (hy : ∀ k, |y k| ≤ b) (ha : 0 ≤ a) : |quadOf q x y| ≤ massOf q * (a * b) := by
  unfold quadOf massOf
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hx k) (hy l) (abs_nonneg _) ha) (abs_nonneg _)

theorem quadOf_add_left (q : K → K → ℝ) (x x' y : K → ℝ) :
    quadOf q (fun k ↦ x k + x' k) y = quadOf q x y + quadOf q x' y := by
  unfold quadOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem quadOf_add_right (q : K → K → ℝ) (x y y' : K → ℝ) :
    quadOf q x (fun k ↦ y k + y' k) = quadOf q x y + quadOf q x y' := by
  unfold quadOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem quadOf_neg_neg (q : K → K → ℝ) (x : K → ℝ) :
    quadOf q (fun k ↦ -x k) (fun k ↦ -x k) = quadOf q x x := by
  unfold quadOf
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem quadOf_symm {q : K → K → ℝ} (hq : ∀ k l, q k l = q l k) (x y : K → ℝ) :
    quadOf q x y = quadOf q y x := by
  unfold quadOf
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [hq l k]
    ring

/-- The form at coordinates less a fixed system `z`. -/
theorem quadOf_sub_self {q : K → K → ℝ} (hq : ∀ k l, q k l = q l k) (x z : K → ℝ) :
    quadOf q (fun k ↦ x k - z k) (fun k ↦ x k - z k) =
      quadOf q x x - 2 * quadOf q x z + quadOf q z z := by
  have e : x = fun k ↦ (x k - z k) + z k := funext fun k ↦ (sub_add_cancel _ _).symm
  obtain ⟨y, hy⟩ : ∃ y : K → ℝ, y = fun k ↦ x k - z k := ⟨_, rfl⟩
  have e' : x = fun k ↦ y k + z k := by
    rw [hy]
    exact e
  rw [← hy, e', quadOf_add_left, quadOf_add_right, quadOf_add_right, quadOf_add_left,
    quadOf_symm hq z y]
  ring

/-- **(1) `abs_quadOf_move_le`.** The change of the form of a matrix when the coordinates move. -/
theorem abs_quadOf_move_le (q : K → K → ℝ) {x y : K → ℝ} {X a : ℝ} (hx : ∀ k, |x k| ≤ X)
    (hy : ∀ k, |y k - x k| ≤ a) (hX : 0 ≤ X) (ha : 0 ≤ a) :
    |quadOf q y y - quadOf q x x| ≤ massOf q * (2 * X * a + a ^ 2) := by
  obtain ⟨d, hd⟩ : ∃ d : K → ℝ, d = fun k ↦ y k - x k := ⟨_, rfl⟩
  have e : y = fun k ↦ x k + d k := by
    rw [hd]
    exact funext fun k ↦ (add_sub_cancel _ _).symm
  have hd' : ∀ k, |d k| ≤ a := fun k ↦ by
    rw [hd]
    exact hy k
  have h1 := abs_quadOf_le q hx hd' hX
  have h2 := abs_quadOf_le q hd' hx ha
  have h3 := abs_quadOf_le q hd' hd' ha
  have e1 : quadOf q y y - quadOf q x x = quadOf q x d + quadOf q d x + quadOf q d d := by
    rw [e, quadOf_add_left, quadOf_add_right, quadOf_add_right]
    ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_))
  ring

end Quad

/-! ## Section 2. A weight tilted by a linear form is the weight moved -/

section Tilt

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {N N₁ N₂ : Set Y} {T : Y → Y}

/-- **(2) `abs_setIntegral_move_sub_le`.** AN INTEGRAL OVER A SET AND A MOVE THAT KEEPS THE LAW: a
    weight `w'` whose value at the moved point is near the weight `w` at the point has the integrals
    of `w` against the moved functions, up to the boundary of the set. -/
theorem abs_setIntegral_move_sub_le (hT : MeasurePreserving T μ μ) (hN : MeasurableSet N)
    (hN₁ : MeasurableSet N₁) (hN₂ : MeasurableSet N₂) (h1 : N₁ ⊆ N) (h2 : N ⊆ N₂)
    (hin : ∀ u ∈ N₁, T u ∈ N) (hout : ∀ u, T u ∈ N → u ∈ N₂) {w w' g : Y → ℝ}
    (hw : Measurable w) (hw' : Measurable w') (hg : Measurable g) (hw0 : ∀ u, 0 ≤ w u)
    {W b d : ℝ} (hW : ∀ u ∈ N₂, w u ≤ W) (hb : ∀ u, |g u| ≤ b) (hd : 0 ≤ d)
    (hm : ∀ u ∈ N₂, |w' (T u) - w u| ≤ d * w u) :
    |∫ u in N, g u * w' u ∂μ - ∫ u in N, g (T u) * w u ∂μ| ≤
      b * (d * ∫ u in N, w u ∂μ + (2 + d) * ∫ u in N₂ \ N₁, w u ∂μ) := by
  classical
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb u₀)
  obtain ⟨p, hp⟩ : ∃ p : Y → ℝ, p = fun u ↦ N.indicator (fun v ↦ g v * w' v) (T u) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Y → ℝ, q = N.indicator fun u ↦ g (T u) * w u := ⟨_, rfl⟩
  have hw'' : ∀ u ∈ N₂, |w' (T u)| ≤ (1 + d) * w u := fun u hu ↦ by
    have k := hm u hu
    have k2 := abs_le.mp k
    exact abs_le.mpr ⟨by nlinarith [hw0 u], by linarith⟩
  have p1 : ∀ u, |p u| ≤ (if T u ∈ N then b * ((1 + d) * w u) else 0) := fun u ↦ by
    rw [hp]
    by_cases h : T u ∈ N
    · rw [ite_eq_left h]
      have e : N.indicator (fun v ↦ g v * w' v) (T u) = g (T u) * w' (T u) :=
        Set.indicator_of_mem h _
      beta_reduce
      rw [e, abs_mul]
      exact mul_le_mul (hb _) (hw'' u (hout u h)) (abs_nonneg _) hb0
    · rw [ite_eq_right h]
      have e : N.indicator (fun v ↦ g v * w' v) (T u) = 0 := Set.indicator_of_notMem h _
      beta_reduce
      rw [e, abs_zero]
  have q1 : ∀ u, |q u| ≤ (if u ∈ N then b * w u else 0) := fun u ↦ by
    rw [hq]
    by_cases h : u ∈ N
    · rw [ite_eq_left h, Set.indicator_of_mem h, abs_mul, abs_of_nonneg (hw0 u)]
      exact mul_le_mul_of_nonneg_right (hb _) (hw0 u)
    · rw [ite_eq_right h, Set.indicator_of_notMem h, abs_zero]
  have pw : ∀ u, |p u - q u| ≤
      b * (d * N.indicator w u + (2 + d) * (N₂ \ N₁).indicator w u) := fun u ↦ by
    by_cases h₁ : u ∈ N₁
    · have hu := h1 h₁
      have e1 : p u = g (T u) * w' (T u) := by
        rw [hp]
        exact Set.indicator_of_mem (hin u h₁) _
      have e2 : q u = g (T u) * w u := by
        rw [hq]
        exact Set.indicator_of_mem hu _
      have e3 : (N₂ \ N₁).indicator w u = 0 := Set.indicator_of_notMem (fun h ↦ h.2 h₁) _
      rw [e1, e2, e3, Set.indicator_of_mem hu, mul_zero, add_zero, ← mul_sub, abs_mul]
      exact mul_le_mul (hb _) (hm u (h2 hu)) (abs_nonneg _) hb0
    · by_cases h₂ : u ∈ N₂
      · have hd' : u ∈ N₂ \ N₁ := ⟨h₂, h₁⟩
        have e3 : (N₂ \ N₁).indicator w u = w u := Set.indicator_of_mem hd' _
        have e4 : 0 ≤ N.indicator w u := Set.indicator_nonneg (fun v _ ↦ hw0 v) u
        have k1 : |p u| ≤ b * ((1 + d) * w u) := by
          refine (p1 u).trans ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hb0 (mul_nonneg (by linarith) (hw0 u))
        have k2 : |q u| ≤ b * w u := by
          refine (q1 u).trans ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hb0 (hw0 u)
        rw [e3]
        have k3 := mul_nonneg hb0 (mul_nonneg hd e4)
        refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
        linarith
      · have e1 : p u = 0 := by
          rw [hp]
          exact Set.indicator_of_notMem (fun h ↦ h₂ (hout u h)) _
        have e2 : q u = 0 := by
          rw [hq]
          exact Set.indicator_of_notMem (fun h ↦ h₂ (h2 h)) _
        have e3 : (N₂ \ N₁).indicator w u = 0 := Set.indicator_of_notMem (fun h ↦ h₂ h.1) _
        have e4 : N.indicator w u = 0 := Set.indicator_of_notMem (fun h ↦ h₂ (h2 h)) _
        rw [e1, e2, e3, e4, sub_zero, abs_zero, mul_zero, mul_zero, add_zero, mul_zero]
  have mp : Measurable p := by
    rw [hp]
    exact ((hg.mul hw').indicator hN).comp hT.measurable
  have mq : Measurable q := by
    rw [hq]
    exact ((hg.comp hT.measurable).mul hw).indicator hN
  have ip : Integrable p μ := by
    refine Integrable.of_bound (C := b * ((1 + d) * |W|)) mp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (p1 u).trans ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hW u (hout u h)).trans (le_abs_self W)) (by linarith)) hb0
    · positivity
  have iq : Integrable q μ := by
    refine Integrable.of_bound (C := b * |W|) mq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (q1 u).trans ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left ((hW u (h2 h)).trans (le_abs_self W)) hb0
    · positivity
  have iw : IntegrableOn w N₂ μ := by
    refine Integrable.of_bound (C := |W|) hw.aestronglyMeasurable
      ((ae_restrict_iff' hN₂).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 u)]
    exact (hW u hu).trans (le_abs_self W)
  have i1 := (iw.mono_set h2).integrable_indicator hN
  have i2 := (iw.mono_set (Set.sdiff_subset : N₂ \ N₁ ⊆ N₂)).integrable_indicator (hN₂.diff hN₁)
  have e1 : ∫ u in N, g u * w' u ∂μ = ∫ u, p u ∂μ := by
    have k := integral_map (μ := μ) hT.measurable.aemeasurable
      (f := N.indicator fun v ↦ g v * w' v) ((hg.mul hw').indicator hN).aestronglyMeasurable
    rw [hT.map_eq, integral_indicator hN] at k
    rw [k, hp]
  have e2 : ∫ u in N, g (T u) * w u ∂μ = ∫ u, q u ∂μ := by
    rw [hq, integral_indicator hN]
  rw [e1, e2, ← integral_sub ip iq]
  refine abs_integral_le_integral_abs.trans ((integral_mono (ip.sub iq).abs
    (((i1.const_mul d).add (i2.const_mul (2 + d))).const_mul b) pw).trans (le_of_eq ?_))
  have e3 : ∫ u, b * (d * N.indicator w u + (2 + d) * (N₂ \ N₁).indicator w u) ∂μ =
      b * (d * ∫ u in N, w u ∂μ + (2 + d) * ∫ u in N₂ \ N₁, w u ∂μ) := by
    rw [integral_const_mul, integral_add (i1.const_mul d) (i2.const_mul (2 + d)),
      integral_const_mul, integral_const_mul, integral_indicator hN,
      integral_indicator (hN₂.diff hN₁)]
  exact e3

/-- **(2) `integral_nearLaw`.** An integral under the law of a cluster. -/
theorem integral_nearLaw {q : Measure Y} {s : Y → ℝ} (g : Y → ℝ) :
    ∫ y, g y ∂nearLaw q N s = (∫ y in N, g y * Real.exp (-s y) ∂q) / nearNum q N s := by
  unfold nearLaw
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change Real.exp (-s y) / nearNum q N s * g y = g y * Real.exp (-s y) / nearNum q N s
  ring

/-- **(2) `abs_nearLaw_tilt_sub_move_le`.** THE LAW OF A CLUSTER TILTED BY A FUNCTION `C` OF ITS
    FIELD IS THE LAW OF THE MOVED FIELD: where the potential at the moved field less `C` and plus a
    number `κ₀` is the potential at the field, within `d ≤ 1`, and the weight of the boundary of the
    near set is at most `τ` times the whole. -/
theorem abs_nearLaw_tilt_sub_move_le (hT : MeasurePreserving T μ μ) (hN : MeasurableSet N)
    (hN₁ : MeasurableSet N₁) (hN₂ : MeasurableSet N₂) (h1 : N₁ ⊆ N) (h2 : N ⊆ N₂)
    (hin : ∀ u ∈ N₁, T u ∈ N) (hout : ∀ u, T u ∈ N → u ∈ N₂) {s C g : Y → ℝ} (hs : Measurable s)
    (hC : Measurable C) (hg : Measurable g) (h0 : 0 < nearNum μ N s) {W b d κ₀ τ : ℝ}
    (hW : ∀ u ∈ N₂, -s u ≤ W) (hb : ∀ u, |g u| ≤ b) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hm : ∀ u ∈ N₂, |s (T u) - C (T u) + κ₀ - s u| ≤ d)
    (hτ : ∫ u in N₂ \ N₁, Real.exp (-s u) ∂μ ≤ τ * nearNum μ N s) :
    |∫ u, g u * Real.exp (C u - κ₀) ∂nearLaw μ N s - ∫ u, g (T u) ∂nearLaw μ N s| ≤
      b * (2 * d + 4 * τ) := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb u₀)
  have k := abs_setIntegral_move_sub_le hT hN hN₁ hN₂ h1 h2 hin hout
    (w := fun u ↦ Real.exp (-s u)) (w' := fun u ↦ Real.exp (C u - κ₀ - s u)) (g := g)
    (Real.measurable_exp.comp hs.neg)
    (Real.measurable_exp.comp ((hC.sub_const κ₀).sub hs)) hg (fun u ↦ (Real.exp_pos _).le)
    (W := Real.exp W) (b := b) (d := 2 * d) (fun u hu ↦ Real.exp_le_exp.mpr (hW u hu)) hb
    (by linarith) fun u hu ↦ by
      have k1 := hm u hu
      obtain ⟨x, hx⟩ : ∃ x, x = C (T u) - κ₀ - s (T u) + s u := ⟨_, rfl⟩
      have k2 : |x| ≤ d := by
        rw [hx, ← abs_neg]
        refine le_trans (le_of_eq (congrArg abs ?_)) k1
        ring
      have e : Real.exp (C (T u) - κ₀ - s (T u)) = Real.exp x * Real.exp (-s u) := by
        rw [← Real.exp_add, hx]
        congr 1
        ring
      have k3 := Real.abs_exp_sub_one_le (k2.trans hd1)
      change |Real.exp (C (T u) - κ₀ - s (T u)) - Real.exp (-s u)| ≤ 2 * d * Real.exp (-s u)
      rw [e, ← sub_one_mul, abs_mul, abs_of_pos (Real.exp_pos (-s u))]
      exact mul_le_mul_of_nonneg_right (k3.trans (mul_le_mul_of_nonneg_left k2 zero_le_two))
        (Real.exp_pos _).le
  rw [integral_nearLaw, integral_nearLaw, ← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have e1 : ∫ u in N, g u * Real.exp (C u - κ₀) * Real.exp (-s u) ∂μ =
      ∫ u in N, g u * Real.exp (C u - κ₀ - s u) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      change g u * Real.exp (C u - κ₀) * Real.exp (-s u) = g u * Real.exp (C u - κ₀ - s u)
      rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg])
  rw [e1]
  refine k.trans ?_
  change b * (2 * d * nearNum μ N s + (2 + 2 * d) * ∫ u in N₂ \ N₁, Real.exp (-s u) ∂μ) ≤ _
  rw [mul_assoc b]
  refine mul_le_mul_of_nonneg_left ?_ hb0
  have k4 : 0 ≤ ∫ u in N₂ \ N₁, Real.exp (-s u) ∂μ :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have k5 : (2 + 2 * d) * ∫ u in N₂ \ N₁, Real.exp (-s u) ∂μ ≤
      4 * ∫ u in N₂ \ N₁, Real.exp (-s u) ∂μ := mul_le_mul_of_nonneg_right (by linarith) k4
  linarith

/-- **(2) `boundary_le`.** The weight of the boundary of the near set against the whole: from the
    potential at least `A` on the boundary and at most `B` on a part `N₃` of the near set. -/
theorem boundary_le {N₃ D : Set Y} (hN₃ : MeasurableSet N₃) (h3 : N₃ ⊆ N) {s : Y → ℝ}
    (hs : IntegrableOn (fun u ↦ Real.exp (-s u)) N μ)
    {A B v : ℝ} (hA : ∀ u ∈ D, A ≤ s u) (hB : ∀ u ∈ N₃, s u ≤ B) (hv : 0 < v)
    (hv' : v ≤ μ.real N₃) :
    ∫ u in D, Real.exp (-s u) ∂μ ≤ Real.exp (B - A) / v * nearNum μ N s := by
  have k1 : ∫ u in D, Real.exp (-s u) ∂μ ≤ Real.exp (-A) := by
    have k := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := D)
      (f := fun u ↦ Real.exp (-s u)) (C := Real.exp (-A)) (measure_lt_top μ D) fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (neg_le_neg (hA u hu))
    rw [Real.norm_eq_abs] at k
    exact (le_abs_self _).trans (k.trans
      (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one))
  have k2 : Real.exp (-B) * v ≤ nearNum μ N s := by
    have a1 : Real.exp (-B) * μ.real N₃ ≤ ∫ u in N₃, Real.exp (-s u) ∂μ := by
      have e : ∫ _ in N₃, Real.exp (-B) ∂μ = Real.exp (-B) * μ.real N₃ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← e]
      exact setIntegral_mono_on (integrable_const _).integrableOn (hs.mono_set h3) hN₃
        fun u hu ↦ Real.exp_le_exp.mpr (neg_le_neg (hB u hu))
    have a2 : ∫ u in N₃, Real.exp (-s u) ∂μ ≤ nearNum μ N s :=
      setIntegral_mono_set hs (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall h3)
    exact (mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le).trans (a1.trans a2)
  have e : Real.exp (-A) = Real.exp (B - A) / v * (Real.exp (-B) * v) := by
    have e1 : Real.exp (-A) = Real.exp (B - A) * Real.exp (-B) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1]
    field_simp
  refine k1.trans (e.le.trans (mul_le_mul_of_nonneg_left k2 ?_))
  exact div_nonneg (Real.exp_pos _).le hv.le

end Tilt



/-! ## Section 3. A law that a reflection of all coordinates keeps -/

section Even

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {N : Set Y}
  {s : Y → ℝ} {K : Type*} {f : K → Y → ℝ} {J : Y → Y}

/-- **(3) `EvenFrame`.** A map `J` that keeps the law, the near set and the potential, and changes
    the sign of all coordinates. -/
structure EvenFrame (μ : Measure Y) (N : Set Y) (s : Y → ℝ) (f : K → Y → ℝ) (J : Y → Y) :
    Prop where
  /-- it keeps the law -/
  pres : MeasurePreserving J μ μ
  /-- it keeps the near set -/
  near : ∀ u, J u ∈ N ↔ u ∈ N
  /-- it keeps the potential -/
  pot : ∀ u ∈ N, s (J u) = s u
  /-- it changes the sign of the coordinates -/
  odd : ∀ k, ∀ u ∈ N, f k (J u) = -f k u

/-- **(3) `EvenFrame.integral_odd`.** The integral of an odd function under the law of the cluster
    is zero. -/
theorem EvenFrame.integral_odd (H : EvenFrame μ N s f J) (hN : MeasurableSet N)
    (hs : Measurable s) {g : Y → ℝ} (hg : Measurable g) (ho : ∀ u ∈ N, g (J u) = -g u) :
    ∫ u, g u ∂nearLaw μ N s = 0 := by
  have mm : Measurable (N.indicator fun u ↦ g u * Real.exp (-s u)) :=
    (hg.mul (Real.measurable_exp.comp hs.neg)).indicator hN
  have k := integral_map (μ := μ) H.pres.measurable.aemeasurable
    (f := N.indicator fun u ↦ g u * Real.exp (-s u)) mm.aestronglyMeasurable
  have e : ∀ u, N.indicator (fun u ↦ g u * Real.exp (-s u)) (J u) =
      -N.indicator (fun u ↦ g u * Real.exp (-s u)) u := fun u ↦ by
    by_cases hu : u ∈ N
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((H.near u).mpr hu), H.pot u hu, ho u hu,
        neg_mul]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h ↦ hu ((H.near u).mp h)),
        neg_zero]
  rw [H.pres.map_eq] at k
  simp only [e] at k
  rw [integral_neg, integral_indicator hN] at k
  have h0 : ∫ u in N, g u * Real.exp (-s u) ∂μ = 0 := by linarith
  rw [integral_nearLaw, h0, zero_div]

/-- **(3) `EvenFrame.integral_form`.** A linear form of the coordinates has the mean zero. -/
theorem EvenFrame.integral_form [Fintype K] (H : EvenFrame μ N s f J) (hN : MeasurableSet N)
    (hs : Measurable s) (hf : ∀ k, Measurable (f k)) (h : K → ℝ) :
    ∫ u, ∑ k, h k * f k u ∂nearLaw μ N s = 0 :=
  H.integral_odd hN hs (Finset.measurable_fun_sum _ fun k _ ↦ (hf k).const_mul _) fun u hu ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [H.odd k u hu, mul_neg]

end Even

/-! ## Section 4. Means under a density near the exponential of a small linear form -/

section Second

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

theorem abs_exp_sub_two_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 := by
  have k := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at k
  norm_num at k
  have e : Real.exp x - 1 - x - x ^ 2 / 2 = Real.exp x - (1 + x + x ^ 2 / 2) := by ring
  rw [e]
  refine k.trans ?_
  have h0 := pow_nonneg (abs_nonneg x) 3
  linarith

theorem integrable_of_abs_le {g : X → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ᵐ x ∂ν, |g x| ≤ b) : Integrable g ν :=
  Integrable.of_bound (C := b) hg.aestronglyMeasurable (hb.mono fun x hx ↦ by
    rwa [Real.norm_eq_abs])

theorem abs_integral_le_of_abs_le {g : X → ℝ} {b : ℝ} (hb : ∀ᵐ x ∂ν, |g x| ≤ b) :
    |∫ x, g x ∂ν| ≤ b := by
  have k := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := b)
    (hb.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at k

/-- The numbers of the second order: `S = m + L + q / 2` and the factor `c₀` whose product with
    `1 + v / 2` is near one. -/
theorem second_order_numbers {m L q v ρ c₀ b ε ϖ : ℝ} (hb : 0 ≤ b) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 8) (hm : |m| ≤ b) (hL : |L| ≤ ε * b) (hq : |q| ≤ ε ^ 2 * b) (hv0 : 0 ≤ v)
    (hv : v ≤ ε ^ 2) (hρ : |ρ| ≤ ε ^ 3) (hc0 : 0 ≤ c₀) (hc : c₀ ≤ 4 / 3) (hϖ0 : 0 ≤ ϖ)
    (hϖ : |1 - c₀ * (1 + v / 2 + ρ)| ≤ ϖ) :
    |c₀ * (m + L + q / 2) - (m + L + (q - m * v) / 2)| ≤ b * (5 / 2 * ε ^ 3 + 5 / 4 * ϖ) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - c₀ * (1 + v / 2 + ρ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = m + L + q / 2 := ⟨_, rfl⟩
  rw [← ht] at hϖ
  have ε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have ε3 : 0 ≤ ε ^ 3 := pow_nonneg hε0 3
  have ε2' : ε ^ 2 ≤ 1 / 64 := by nlinarith
  have ε3' : ε ^ 3 ≤ ε ^ 2 / 8 := by nlinarith
  have hSm : |S - m| ≤ 17 / 16 * (ε * b) := by
    have e : S - m = L + q / 2 := by
      rw [hS]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have k : ε ^ 2 * b ≤ 1 / 8 * (ε * b) := by nlinarith [mul_nonneg hε0 hb]
    linarith
  have hS1 : |S| ≤ 6 / 5 * b := by
    have e : S = m + (S - m) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have k : ε * b ≤ 1 / 8 * b := mul_le_mul_of_nonneg_right hε hb
    linarith
  have hc1 : |c₀ - 1| ≤ ϖ + ε ^ 2 := by
    have e : c₀ - 1 = -t - c₀ * (v / 2 + ρ) := by
      rw [ht]
      ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_mul, abs_of_nonneg hc0]
    have k1 : |v / 2 + ρ| ≤ 5 / 8 * ε ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ v / 2)]
      linarith
    exact (mul_le_mul hc k1 (abs_nonneg _) (by norm_num)).trans (by linarith)
  have e : c₀ * S - (m + L + (q - m * v) / 2) =
      -(t * S) - v / 2 * ((c₀ - 1) * S + (S - m)) - c₀ * ρ * S := by
    rw [ht, hS]
    ring
  have b1 : |t * S| ≤ ϖ * (6 / 5 * b) := by
    rw [abs_mul]
    exact mul_le_mul hϖ hS1 (abs_nonneg _) hϖ0
  have b2 : |v / 2 * ((c₀ - 1) * S + (S - m))| ≤
      ε ^ 2 / 2 * ((ϖ + ε ^ 2) * (6 / 5 * b) + 17 / 16 * (ε * b)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ v / 2)]
    refine mul_le_mul (by linarith) ((abs_add_le _ _).trans (add_le_add ?_ hSm)) (abs_nonneg _)
      (by linarith)
    rw [abs_mul]
    exact mul_le_mul hc1 hS1 (abs_nonneg _) (by linarith)
  have b3 : |c₀ * ρ * S| ≤ 4 / 3 * ε ^ 3 * (6 / 5 * b) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul (mul_le_mul hc hρ (abs_nonneg _) (by norm_num)) hS1 (abs_nonneg _)
      (by positivity)
  rw [← hS, e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    (by rw [abs_neg]) b2)) b3).trans ?_)
  have c1 : ε ^ 2 / 2 * ((ϖ + ε ^ 2) * (6 / 5 * b) + 17 / 16 * (ε * b)) ≤
      1 / 100 * (ϖ * b) + 5 / 8 * (ε ^ 3 * b) := by
    have a1 : ε ^ 2 * (ϖ * b) ≤ 1 / 64 * (ϖ * b) :=
      mul_le_mul_of_nonneg_right ε2' (mul_nonneg hϖ0 hb)
    have a2 : ε ^ 2 * ε ^ 2 * b ≤ 1 / 8 * (ε ^ 3 * b) := by
      have a3 : ε ^ 2 * ε ^ 2 ≤ 1 / 8 * ε ^ 3 := by nlinarith
      nlinarith
    nlinarith
  nlinarith [mul_nonneg hϖ0 hb, mul_nonneg ε3 hb]

/-- **(4) `abs_density_mean_sub_second_le`.** THE MEAN OF A BOUNDED FUNCTION UNDER A DENSITY NEAR
    `c₀ exp C`, `C` small and with the mean zero: the mean, the linear and the quadratic response,
    the number `c₀` read from the mass of the density. -/
theorem abs_density_mean_sub_second_le {Z C D : X → ℝ} (hZ : Measurable Z) (hC : Measurable C)
    (hD : Measurable D) {b ε η σ c₀ : ℝ} (hb : ∀ᵐ x ∂ν, |Z x| ≤ b) (hb0 : 0 ≤ b)
    (hCε : ∀ᵐ x ∂ν, |C x| ≤ ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hη0 : 0 ≤ η)
    (hDc : ∀ᵐ x ∂ν, |D x - c₀ * Real.exp (C x)| ≤ 3 * η * Real.exp (C x)) (hc0 : 0 ≤ c₀)
    (hc : c₀ ≤ 4 / 3) (hzero : ∫ x, C x ∂ν = 0) (hmass : |1 - ∫ x, D x ∂ν| ≤ σ) :
    |∫ x, Z x * D x ∂ν - (∫ x, Z x ∂ν + ∫ x, Z x * C x ∂ν +
        (∫ x, Z x * C x ^ 2 ∂ν - (∫ x, Z x ∂ν) * ∫ x, C x ^ 2 ∂ν) / 2)| ≤
      b * (4 * ε ^ 3 + 10 * η + 2 * σ) := by
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hmass
  have hE : ∀ x, |C x| ≤ ε → Real.exp (C x) ≤ 5 / 4 := fun x hx ↦ by
    have k := Real.abs_exp_sub_one_le (hx.trans (by linarith))
    have k1 := (abs_le.mp k).2
    linarith
  have mE : Measurable fun x ↦ Real.exp (C x) := Real.measurable_exp.comp hC
  have iE : Integrable (fun x ↦ Real.exp (C x)) ν := integrable_of_abs_le (b := 5 / 4) mE
    (hCε.mono fun x hx ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact hE x hx)
  have iZ : Integrable Z ν := integrable_of_abs_le hZ hb
  have iC : Integrable C ν := integrable_of_abs_le hC hCε
  have bC2 : ∀ᵐ x ∂ν, |C x ^ 2| ≤ ε ^ 2 := hCε.mono fun x hx ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have iC2 : Integrable (fun x ↦ C x ^ 2) ν := integrable_of_abs_le (hC.pow_const 2) bC2
  have bZC : ∀ᵐ x ∂ν, |Z x * C x| ≤ ε * b := by
    filter_upwards [hb, hCε] with x h1 h2
    rw [abs_mul, mul_comm]
    exact mul_le_mul h2 h1 (abs_nonneg _) hε0
  have iZC : Integrable (fun x ↦ Z x * C x) ν := integrable_of_abs_le (hZ.mul hC) bZC
  have bZC2 : ∀ᵐ x ∂ν, |Z x * C x ^ 2| ≤ ε ^ 2 * b := by
    filter_upwards [hb, bC2] with x h1 h2
    rw [abs_mul, mul_comm]
    exact mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg ε)
  have iZC2 : Integrable (fun x ↦ Z x * C x ^ 2) ν :=
    integrable_of_abs_le (hZ.mul (hC.pow_const 2)) bZC2
  have bZE : ∀ᵐ x ∂ν, |Z x * Real.exp (C x)| ≤ b * (5 / 4) := by
    filter_upwards [hb, hCε] with x h1 h2
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h1 (hE x h2) (Real.exp_pos _).le hb0
  have iZE : Integrable (fun x ↦ Z x * Real.exp (C x)) ν := integrable_of_abs_le (hZ.mul mE) bZE
  have hη' : ∀ x, |C x| ≤ ε → |D x - c₀ * Real.exp (C x)| ≤ 3 * η * Real.exp (C x) →
      |D x - c₀ * Real.exp (C x)| ≤ 4 * η := fun x h1 h2 ↦ h2.trans (by
    have k := mul_le_mul_of_nonneg_left (hE x h1) (by linarith : 0 ≤ 3 * η)
    linarith)
  have bD : ∀ᵐ x ∂ν, |D x| ≤ 4 * η + 4 / 3 * (5 / 4) := by
    filter_upwards [hCε, hDc] with x h1 h2
    have k1 := hη' x h1 h2
    have e : D x = (D x - c₀ * Real.exp (C x)) + c₀ * Real.exp (C x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add k1 ?_)
    rw [abs_mul, abs_of_nonneg hc0, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hc (hE x h1) (Real.exp_pos _).le (by norm_num)
  have iD : Integrable D ν := integrable_of_abs_le hD bD
  have bZD : ∀ᵐ x ∂ν, |Z x * D x| ≤ b * (4 * η + 4 / 3 * (5 / 4)) := by
    filter_upwards [hb, bD] with x h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hb0
  have iZD : Integrable (fun x ↦ Z x * D x) ν := integrable_of_abs_le (hZ.mul hD) bZD
  -- the five numbers
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, Z x ∂ν := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∫ x, Z x * C x ∂ν := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ x, Z x * C x ^ 2 ∂ν := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ∫ x, C x ^ 2 ∂ν := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, Z x * Real.exp (C x) ∂ν := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = ∫ x, Real.exp (C x) ∂ν := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x, Z x * D x ∂ν := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ x, D x ∂ν := ⟨_, rfl⟩
  have nm : |m| ≤ b := by
    rw [hm]
    exact abs_integral_le_of_abs_le hb
  have nL : |L| ≤ ε * b := by
    rw [hL]
    exact abs_integral_le_of_abs_le bZC
  have nq : |q| ≤ ε ^ 2 * b := by
    rw [hq]
    exact abs_integral_le_of_abs_le bZC2
  have nv : v ≤ ε ^ 2 := by
    rw [hv]
    exact (le_abs_self _).trans (abs_integral_le_of_abs_le bC2)
  have nv0 : 0 ≤ v := by
    rw [hv]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : ∀ x, |C x| ≤ ε → |Real.exp (C x) - 1 - C x - C x ^ 2 / 2| ≤ ε ^ 3 := fun x hx ↦
    (abs_exp_sub_two_le (hx.trans (by linarith))).trans (pow_le_pow_left₀ (abs_nonneg _) hx 3)
  have F1 : |A₀ - 1 - v / 2| ≤ ε ^ 3 := by
    have e : ∫ x, (Real.exp (C x) - 1 - C x - C x ^ 2 / 2) ∂ν = A₀ - 1 - v / 2 := by
      have j1 : Integrable (fun x ↦ Real.exp (C x) - 1) ν := iE.sub (integrable_const 1)
      have j2 : Integrable (fun x ↦ Real.exp (C x) - 1 - C x) ν := j1.sub iC
      rw [integral_sub j2 (iC2.div_const 2), integral_sub j1 iC,
        integral_sub iE (integrable_const 1),
        hzero, integral_const, probReal_univ, one_smul, integral_div, sub_zero, hA₀, hv]
    rw [← e]
    exact abs_integral_le_of_abs_le (hCε.mono h3)
  have F2 : |A - m - L - q / 2| ≤ b * ε ^ 3 := by
    have e : ∫ x, Z x * (Real.exp (C x) - 1 - C x - C x ^ 2 / 2) ∂ν = A - m - L - q / 2 := by
      have e1 : ∀ x, Z x * (Real.exp (C x) - 1 - C x - C x ^ 2 / 2) =
          Z x * Real.exp (C x) - Z x - Z x * C x - Z x * C x ^ 2 / 2 := fun x ↦ by ring
      simp only [e1]
      have j1 : Integrable (fun x ↦ Z x * Real.exp (C x) - Z x) ν := iZE.sub iZ
      have j2 : Integrable (fun x ↦ Z x * Real.exp (C x) - Z x - Z x * C x) ν := j1.sub iZC
      rw [integral_sub j2 (iZC2.div_const 2), integral_sub j1 iZC, integral_sub iZE iZ,
        integral_div, hA, hm, hL, hq]
    rw [← e]
    refine abs_integral_le_of_abs_le ?_
    filter_upwards [hb, hCε] with x h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 (h3 x h2) (abs_nonneg _) hb0
  have F3 : |I - c₀ * A| ≤ b * (4 * η) := by
    have e : ∫ x, Z x * (D x - c₀ * Real.exp (C x)) ∂ν = I - c₀ * A := by
      have e1 : ∀ x, Z x * (D x - c₀ * Real.exp (C x)) =
          Z x * D x - c₀ * (Z x * Real.exp (C x)) := fun x ↦ by ring
      simp only [e1]
      rw [integral_sub iZD (iZE.const_mul c₀), integral_const_mul, hI, hA]
    rw [← e]
    refine abs_integral_le_of_abs_le ?_
    filter_upwards [hb, hCε, hDc] with x h1 h2 h4
    rw [abs_mul]
    exact mul_le_mul h1 (hη' x h2 h4) (abs_nonneg _) hb0
  have F4 : |Q - c₀ * A₀| ≤ 4 * η := by
    have e : ∫ x, (D x - c₀ * Real.exp (C x)) ∂ν = Q - c₀ * A₀ := by
      rw [integral_sub iD (iE.const_mul c₀), integral_const_mul, hQ, hA₀]
    rw [← e]
    refine abs_integral_le_of_abs_le ?_
    filter_upwards [hCε, hDc] with x h2 h4
    exact hη' x h2 h4
  have F5 : |1 - c₀ * (1 + v / 2 + (A₀ - 1 - v / 2))| ≤ σ + 4 * η := by
    have e : 1 - c₀ * (1 + v / 2 + (A₀ - 1 - v / 2)) = (1 - Q) + (Q - c₀ * A₀) := by ring
    rw [e]
    rw [← hQ] at hmass
    exact (abs_add_le _ _).trans (add_le_add hmass F4)
  have G := second_order_numbers hb0 hε0 hε nm nL nq nv0 nv F1 hc0 hc (by linarith) F5
  rw [← hm, ← hL, ← hq, ← hv, ← hI]
  have e : I - (m + L + (q - m * v) / 2) = (I - c₀ * A) + c₀ * (A - m - L - q / 2) +
      (c₀ * (m + L + q / 2) - (m + L + (q - m * v) / 2)) := by ring
  have F6 : |c₀ * (A - m - L - q / 2)| ≤ 4 / 3 * (b * ε ^ 3) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hc F2 (abs_nonneg _) (by norm_num)
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add F3 F6) G).trans ?_)
  have p1 := mul_nonneg hb0 (pow_nonneg hε0 3)
  have p2 := mul_nonneg hb0 hη0
  have p3 := mul_nonneg hb0 hσ0
  linarith

/-- **(4) `tilted_numbers`.** The numbers of a density that lies between two multiples of a density
    whose mass is near one, when its own mass is near one. -/
theorem tilted_numbers {y a Q η σ δ : ℝ} (hy : 0 ≤ y) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hσ : 0 ≤ σ) (hδ : δ ≤ 1 / 4) (ha : |a - 1| ≤ δ) (hQ1 : Q ≤ 1) (hQ2 : 1 - σ ≤ Q)
    (h1 : y * Real.exp (-η) * a ≤ Q) (h2 : Q ≤ y * Real.exp η * a) :
    1 - (σ + 4 * η + 2 * δ) ≤ y * Real.exp (-η) ∧
      y * Real.exp η ≤ 1 + (σ + 4 * η + 2 * δ) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans ha
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  have hm : Real.exp (-η) * Real.exp η = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp2 : Real.exp η ≤ 1 + 9 / 8 * η := by
    have k := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := η) (by
      rw [abs_of_nonneg hη0]
      linarith))).2
    nlinarith
  have hm1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hp0 := (Real.exp_pos η).le
  have hm0 := (Real.exp_pos (-η)).le
  obtain ⟨p, hp⟩ : ∃ p, p = Real.exp η := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m, m = Real.exp (-η) := ⟨_, rfl⟩
  rw [← hp, ← hm'] at hm
  rw [← hp] at hp0 hp2 h2 ⊢
  rw [← hm'] at hm0 hm1 h1 ⊢
  constructor
  · have b0 : 0 ≤ y * m := mul_nonneg hy hm0
    by_cases hc : 1 - σ - δ ≤ 0
    · linarith
    · push Not at hc
      have b1 : 1 - σ ≤ y * p * (1 + δ) := hQ2.trans (h2.trans
        (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hy hp0)))
      have b2 : 1 - σ - δ ≤ y * p := by
        by_contra h
        push Not at h
        have k : y * p * (1 + δ) < (1 - σ - δ) * (1 + δ) :=
          mul_lt_mul_of_pos_right h (by linarith)
        nlinarith [mul_nonneg hσ hδ0, mul_nonneg hδ0 hδ0]
      have b3 : y * m = y * p * (m * m) := by
        calc y * m = y * m * (m * p) := by rw [hm, mul_one]
          _ = y * p * (m * m) := by ring
      have b4 : 1 - 2 * η ≤ m * m := by nlinarith
      have b5 : (1 - σ - δ) * (1 - 2 * η) ≤ y * p * (m * m) :=
        mul_le_mul b2 b4 (by linarith) (mul_nonneg hy hp0)
      rw [b3]
      nlinarith [mul_nonneg (add_nonneg hσ hδ0) hη0]
  · have b1 : y * a ≤ p := by
      have k := mul_le_mul_of_nonneg_right (h1.trans hQ1) hp0
      have e : y * m * a * p = y * a := by
        calc y * m * a * p = y * a * (m * p) := by ring
          _ = y * a := by rw [hm, mul_one]
      linarith
    have b2 : y * p * (1 - δ) ≤ p * p := by
      have k1 : y * (1 - δ) ≤ y * a := mul_le_mul_of_nonneg_left (by linarith) hy
      have k2 := mul_le_mul_of_nonneg_right (k1.trans b1) hp0
      linarith
    by_contra h
    push Not at h
    have k : (1 + (σ + 4 * η + 2 * δ)) * (1 - δ) < y * p * (1 - δ) :=
      mul_lt_mul_of_pos_right h (by linarith)
    have k2 : p * p ≤ (1 + 9 / 8 * η) * (1 + 9 / 8 * η) := mul_le_mul hp2 hp2 hp0 (by linarith)
    have c1 : 0 ≤ δ * (1 / 4 - δ) := mul_nonneg hδ0 (by linarith)
    have c2 : 0 ≤ η * (1 / 4 - δ) := mul_nonneg hη0 (by linarith)
    have c3 : 0 ≤ η * (1 / 8 - η) := mul_nonneg hη0 (by linarith)
    have c4 : 0 ≤ σ * (1 - δ) := mul_nonneg hσ (by linarith)
    nlinarith

end Second



/-! ## Section 5. The mean of a nearly quadratic function of a cluster in a background -/

section Frame

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {N N₁ N₂ : Set Y} {K : Type*} [Fintype K] {H q : K → K → ℝ} {f : K → Y → ℝ} {T J : Y → Y}
  {z : K → ℝ} {F a τ : ℝ}

theorem selfPot_eq (H : K → K → ℝ) (f : K → Y → ℝ) (u : Y) :
    selfPot H f u = quadOf H (fun k ↦ f k u) (fun k ↦ f k u) / 2 := rfl

/-- **(5) `quadOf_eq_form`.** The form of a matrix with one place held is a linear form. -/
theorem quadOf_eq_form (H : K → K → ℝ) (x z : K → ℝ) :
    quadOf H x z = ∑ k, (∑ l, z l * H k l) * x k := by
  unfold quadOf
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem measurable_quadOf (hf : ∀ k, Measurable (f k)) (q : K → K → ℝ) (z : K → ℝ) :
    Measurable fun u ↦ quadOf q (fun k ↦ f k u) z := by
  unfold quadOf
  exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
    ((hf k).mul_const _).mul_const _

theorem measurable_quadOf_self (hf : ∀ k, Measurable (f k)) (q : K → K → ℝ) :
    Measurable fun u ↦ quadOf q (fun k ↦ f k u) fun k ↦ f k u := by
  unfold quadOf
  exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
    ((hf k).mul (hf l)).mul_const _

theorem measurable_selfPot (hf : ∀ k, Measurable (f k)) (H : K → K → ℝ) :
    Measurable (selfPot H f) := (measurable_quadOf_self hf H).div_const 2

/-- **(5) `MoveFrame`.** A MOVE `T` OF THE FIELD OF A CLUSTER BY THE COORDINATES `z`: it keeps the
    law, takes an inner set into the near set and the near set back into an outer one, and adds `z`
    to the coordinates `f`, within `a`. -/
structure MoveFrame (μ : Measure Y) (N N₁ N₂ : Set Y) (f : K → Y → ℝ) (T : Y → Y) (z : K → ℝ)
    (F a : ℝ) : Prop where
  /-- it keeps the law -/
  pres : MeasurePreserving T μ μ
  /-- the near set is measurable -/
  near_meas : MeasurableSet N
  /-- the inner set is measurable -/
  inner_meas : MeasurableSet N₁
  /-- the outer set is measurable -/
  outer_meas : MeasurableSet N₂
  /-- the inner set -/
  inner : N₁ ⊆ N
  /-- the outer set -/
  outer : N ⊆ N₂
  /-- the inner set goes into the near set -/
  into : ∀ u ∈ N₁, T u ∈ N
  /-- what goes into the near set comes from the outer set -/
  back : ∀ u, T u ∈ N → u ∈ N₂
  /-- the size of the coordinates -/
  size : ∀ k, ∀ u ∈ N₂, |f k u| ≤ F
  /-- the size of the move -/
  size_move : ∀ k, |z k| ≤ F
  /-- the moved coordinates -/
  move : ∀ k, ∀ u ∈ N₂, |f k (T u) - (z k + f k u)| ≤ a
  /-- the size is not negative -/
  size_nonneg : 0 ≤ F
  /-- the error is not negative -/
  err_nonneg : 0 ≤ a

/-- **(5) `tiltErr`.** The error of the move of the law of a cluster: `massOf H (2 F a + a²)` from
    the coordinates, `4 τ` from the boundary of the near set. -/
def tiltErr (H : K → K → ℝ) (F a τ : ℝ) : ℝ := massOf H * (2 * F * a + a ^ 2) + 4 * τ

/-- **(5) `MoveFrame.tilt`.** The law of a cluster with the quadratic potential of the matrix `H`,
    tilted by the linear form `H z`, is the law of the field moved by `z`. -/
theorem MoveFrame.tilt (M : MoveFrame μ N N₁ N₂ f T z F a) (hH : ∀ k l, H k l = H l k)
    (hf : ∀ k, Measurable (f k)) (h0 : 0 < nearNum μ N (selfPot H f))
    (hd : massOf H * (2 * F * a + a ^ 2) ≤ 2)
    (hτ : ∫ u in N₂ \ N₁, Real.exp (-selfPot H f u) ∂μ ≤ τ * nearNum μ N (selfPot H f))
    {g : Y → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ u, |g u| ≤ b) :
    |∫ u, g u * Real.exp (quadOf H (fun k ↦ f k u) z - quadOf H z z / 2)
          ∂nearLaw μ N (selfPot H f) - ∫ u, g (T u) ∂nearLaw μ N (selfPot H f)| ≤
      b * tiltErr H F a τ := by
  have hm0 := massOf_nonneg H
  have hd0 : 0 ≤ 2 * F * a + a ^ 2 := by
    have h1 := M.size_nonneg
    have h2 := M.err_nonneg
    positivity
  have k := abs_nearLaw_tilt_sub_move_le M.pres M.near_meas M.inner_meas M.outer_meas M.inner
    M.outer M.into M.back (measurable_selfPot hf H)
    (measurable_quadOf hf H z) hg h0 (W := massOf H * (F * F) / 2) (b := b)
    (d := massOf H * (2 * F * a + a ^ 2) / 2) (κ₀ := quadOf H z z / 2) (τ := τ) (fun u hu ↦ by
      have k1 := abs_quadOf_le H (fun k ↦ M.size k u hu) (fun k ↦ M.size k u hu) M.size_nonneg
      rw [selfPot_eq]
      linarith [(abs_le.mp k1).1]) hb (by positivity) (by linarith) (fun u hu ↦ by
      have k1 := abs_quadOf_move_le H (x := fun k ↦ f k u) (y := fun k ↦ f k (T u) - z k)
        (fun k ↦ M.size k u hu) (fun k ↦ by
          refine le_trans (le_of_eq (congrArg abs ?_)) (M.move k u hu)
          ring) M.size_nonneg M.err_nonneg
      rw [quadOf_sub_self hH (fun k ↦ f k (T u)) z] at k1
      have e : selfPot H f (T u) - quadOf H (fun k ↦ f k (T u)) z + quadOf H z z / 2 -
          selfPot H f u = (quadOf H (fun k ↦ f k (T u)) (fun k ↦ f k (T u)) -
            2 * quadOf H (fun k ↦ f k (T u)) z + quadOf H z z -
              quadOf H (fun k ↦ f k u) fun k ↦ f k u) / 2 := by
        rw [selfPot_eq, selfPot_eq]
        ring
      rw [e, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith) hτ
  refine k.trans (le_of_eq ?_)
  unfold tiltErr
  ring

/-- **(5) `quadErr`.** The error of the moved quadratic function. -/
def quadErr (H q : K → K → ℝ) (F a τ : ℝ) : ℝ :=
  massOf q * (2 * F + a) ^ 2 * tiltErr H F a τ + massOf q * (4 * F * a + a ^ 2)

/-- **(5) `MoveFrame.quad`.** THE MEAN OF A QUADRATIC FUNCTION UNDER THE TILTED LAW is its value at
    the move plus its mean under the law without the tilt. -/
theorem MoveFrame.quad (M : MoveFrame μ N N₁ N₂ f T z F a)
    (E : EvenFrame μ N (selfPot H f) f J) (hH : ∀ k l, H k l = H l k)
    (hf : ∀ k, Measurable (f k)) (hN0 : μ N ≠ 0) (hd : massOf H * (2 * F * a + a ^ 2) ≤ 2)
    (hτ : ∫ u in N₂ \ N₁, Real.exp (-selfPot H f u) ∂μ ≤ τ * nearNum μ N (selfPot H f))
    (q : K → K → ℝ) :
    |∫ u, quadOf q (fun k ↦ f k u) (fun k ↦ f k u) *
          Real.exp (quadOf H (fun k ↦ f k u) z - quadOf H z z / 2) ∂nearLaw μ N (selfPot H f) -
        (quadOf q z z + ∫ u, quadOf q (fun k ↦ f k u) (fun k ↦ f k u)
          ∂nearLaw μ N (selfPot H f))| ≤ quadErr H q F a τ := by
  classical
  have hF := M.size_nonneg
  have ha := M.err_nonneg
  have hmq := massOf_nonneg q
  have hs := measurable_selfPot hf H
  have hsb : ∀ u ∈ N, |selfPot H f u| ≤ massOf H * (F * F) / 2 := fun u hu ↦ by
    rw [selfPot_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_quadOf_le H (fun k ↦ M.size k u (M.outer hu))
      (fun k ↦ M.size k u (M.outer hu)) hF]
  have hint : IntegrableOn (fun u ↦ Real.exp (-selfPot H f u)) N μ :=
    integrableOn_exp_neg M.near_meas hs hsb
  have h0 := nearNum_pos hN0 hint
  have := isProbabilityMeasure_nearLaw hN0 hint
  have hae : ∀ᵐ u ∂nearLaw μ N (selfPot H f), u ∈ N := nearLaw_ae M.near_meas
  obtain ⟨Q, hQ⟩ : ∃ Q : Y → ℝ, Q = fun u ↦ quadOf q (fun k ↦ f k u) fun k ↦ f k u := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = massOf q * (2 * F + a) ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    positivity
  have mQ : Measurable Q := by
    rw [hQ]
    exact measurable_quadOf_self hf q
  obtain ⟨g, hg⟩ : ∃ g : Y → ℝ, g = fun u ↦ if |Q u| ≤ b then Q u else 0 := ⟨_, rfl⟩
  have mg : Measurable g := by
    rw [hg]
    exact Measurable.ite (measurableSet_le mQ.abs measurable_const) mQ measurable_const
  have hgb : ∀ u, |g u| ≤ b := fun u ↦ by
    rw [hg]
    beta_reduce
    split_ifs with h
    · exact h
    · rw [abs_zero]
      exact hb0
  have hQb : ∀ u ∈ N, |Q u| ≤ b := fun u hu ↦ by
    rw [hQ, hbdef]
    refine (abs_quadOf_le q (fun k ↦ M.size k u (M.outer hu))
      (fun k ↦ M.size k u (M.outer hu)) hF).trans (mul_le_mul_of_nonneg_left ?_ hmq)
    nlinarith
  have hTb : ∀ u ∈ N₂, ∀ k, |f k (T u)| ≤ 2 * F + a := fun u hu k ↦ by
    have e : f k (T u) = (f k (T u) - (z k + f k u)) + (z k + f k u) := by ring
    rw [e]
    have k1 := M.move k u hu
    have k2 := (abs_add_le (z k) (f k u)).trans (add_le_add (M.size_move k) (M.size k u hu))
    exact (abs_add_le _ _).trans (by linarith)
  have hQT : ∀ u ∈ N, |Q (T u)| ≤ b := fun u hu ↦ by
    rw [hQ, hbdef]
    refine (abs_quadOf_le q (hTb u (M.outer hu)) (hTb u (M.outer hu)) (by linarith)).trans
      (le_of_eq ?_)
    ring
  have gQ : ∀ u, |Q u| ≤ b → g u = Q u := fun u hu ↦ by
    rw [hg]
    exact ite_eq_left hu
  have k1 := M.tilt hH hf h0 hd hτ mg hgb
  have e1 : ∫ u, g u * Real.exp (quadOf H (fun k ↦ f k u) z - quadOf H z z / 2)
      ∂nearLaw μ N (selfPot H f) = ∫ u, Q u *
        Real.exp (quadOf H (fun k ↦ f k u) z - quadOf H z z / 2) ∂nearLaw μ N (selfPot H f) :=
    integral_congr_ae (hae.mono fun u hu ↦ by
      beta_reduce
      rw [gQ u (hQb u hu)])
  have e2 : ∫ u, g (T u) ∂nearLaw μ N (selfPot H f) =
      ∫ u, Q (T u) ∂nearLaw μ N (selfPot H f) :=
    integral_congr_ae (hae.mono fun u hu ↦ gQ (T u) (hQT u hu))
  rw [e1, e2] at k1
  -- the moved quadratic function
  have iQ : Integrable Q (nearLaw μ N (selfPot H f)) :=
    integrable_of_abs_le mQ (hae.mono fun u hu ↦ hQb u hu)
  have iQT : Integrable (fun u ↦ Q (T u)) (nearLaw μ N (selfPot H f)) :=
    integrable_of_abs_le (mQ.comp M.pres.measurable) (hae.mono fun u hu ↦ hQT u hu)
  obtain ⟨R, hR⟩ : ∃ R : Y → ℝ, R = fun u ↦
    quadOf q z (fun k ↦ f k u) + quadOf q (fun k ↦ f k u) z := ⟨_, rfl⟩
  have mR : Measurable R := by
    rw [hR]
    refine Measurable.add ?_ (measurable_quadOf hf q z)
    unfold quadOf
    exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
      ((hf l).const_mul _).mul_const _
  have hRb : ∀ u ∈ N, |R u| ≤ massOf q * (F * F) + massOf q * (F * F) := fun u hu ↦ by
    rw [hR]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_quadOf_le q M.size_move (fun k ↦ M.size k u (M.outer hu)) hF)
      (abs_quadOf_le q (fun k ↦ M.size k u (M.outer hu)) M.size_move hF))
  have iR : Integrable R (nearLaw μ N (selfPot H f)) :=
    integrable_of_abs_le mR (hae.mono fun u hu ↦ hRb u hu)
  have zR : ∫ u, R u ∂nearLaw μ N (selfPot H f) = 0 := E.integral_odd M.near_meas hs mR
    fun u hu ↦ by
      rw [hR]
      have e : (fun k ↦ f k (J u)) = fun k ↦ -f k u := funext fun k ↦ E.odd k u hu
      beta_reduce
      rw [e]
      unfold quadOf
      rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
  have k2 : |∫ u, Q (T u) ∂nearLaw μ N (selfPot H f) -
      (quadOf q z z + ∫ u, Q u ∂nearLaw μ N (selfPot H f))| ≤
        massOf q * (4 * F * a + a ^ 2) := by
    have e3 : ∫ u, (Q (T u) - (quadOf q z z + R u + Q u)) ∂nearLaw μ N (selfPot H f) =
        ∫ u, Q (T u) ∂nearLaw μ N (selfPot H f) -
          (quadOf q z z + ∫ u, Q u ∂nearLaw μ N (selfPot H f)) := by
      have j1 : Integrable (fun u ↦ quadOf q z z + R u) (nearLaw μ N (selfPot H f)) :=
        (integrable_const _).add iR
      have j2 : Integrable (fun u ↦ quadOf q z z + R u + Q u) (nearLaw μ N (selfPot H f)) :=
        j1.add iQ
      rw [integral_sub iQT j2, integral_add j1 iQ, integral_add (integrable_const _) iR, zR,
        integral_const, probReal_univ, one_smul, add_zero]
    rw [← e3]
    refine abs_integral_le_of_abs_le (hae.mono fun u hu ↦ ?_)
    have k3 := abs_quadOf_move_le q (x := fun k ↦ z k + f k u) (y := fun k ↦ f k (T u))
      (X := 2 * F) (fun k ↦ (abs_add_le _ _).trans (by
        linarith [M.size_move k, M.size k u (M.outer hu)]))
      (fun k ↦ M.move k u (M.outer hu)) (by linarith) ha
    have e4 : quadOf q (fun k ↦ z k + f k u) (fun k ↦ z k + f k u) =
        quadOf q z z + R u + Q u := by
      rw [hR, hQ, quadOf_add_left, quadOf_add_right, quadOf_add_right]
      ring
    rw [e4] at k3
    rw [hQ] at k3 ⊢
    refine k3.trans (le_of_eq ?_)
    ring
  have e5 : (fun u ↦ quadOf q (fun k ↦ f k u) fun k ↦ f k u) = Q := hQ.symm
  have e6 : ∀ u, quadOf q (fun k ↦ f k u) (fun k ↦ f k u) = Q u := fun u ↦ by rw [hQ]
  simp only [e6]
  have e7 : ∀ x y w : ℝ, x - w = (x - y) + (y - w) := fun x y w ↦ by ring
  rw [e7 _ (∫ u, Q (T u) ∂nearLaw μ N (selfPot H f)) _]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  rw [hbdef]
  rfl

end Frame

section Cluster

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {l : Measure Y}
  [IsProbabilityMeasure m] [IsProbabilityMeasure l] {Φ : X × Y → ℝ} {N N₁ N₂ : Set X} {M : Set Y}
  {K : Type*} [Fintype K] {H q : K → K → ℝ} {f : K → X → ℝ} {T J : X → X} {z : K → ℝ}
  {F a τ : ℝ}

/-- **(5) `restOf`.** What a function of a cluster is besides a quadratic function, on the near
    set. -/
def restOf (N : Set X) (f : K → X → ℝ) (q : K → K → ℝ) (Ψ : X → ℝ) : X → ℝ :=
  N.indicator fun x ↦ Ψ x - quadOf q (fun k ↦ f k x) fun k ↦ f k x

/-- **(5) `linPart`.** The linear response of a function to a field of the legs. -/
def linPart (ν : Measure X) (f : K → X → ℝ) (e : X → ℝ) (k : K) : ℝ := ∫ x, e x * f k x ∂ν

/-- **(5) `quadPart`.** The quadratic response of a function to a field of the legs. -/
def quadPart (ν : Measure X) (f : K → X → ℝ) (e : X → ℝ) (k l : K) : ℝ :=
  (∫ x, e x * (f k x * f l x) ∂ν - (∫ x, e x ∂ν) * ∫ x, f k x * f l x ∂ν) / 2

/-- **(5) `integral_linPart`.** The linear response as one integral. -/
theorem integral_linPart {ν : Measure X} [IsProbabilityMeasure ν] (hf : ∀ k, Measurable (f k))
    (hF : ∀ k, ∀ᵐ x ∂ν, |f k x| ≤ F) {e : X → ℝ} (he : Measurable e) {b : ℝ}
    (hb : ∀ᵐ x ∂ν, |e x| ≤ b) (h : K → ℝ) :
    ∫ x, e x * ∑ k, h k * f k x ∂ν = ∑ k, h k * linPart ν f e k := by
  have i1 : ∀ k, Integrable (fun x ↦ e x * f k x) ν := fun k ↦
    integrable_of_abs_le (b := b * F) (he.mul (hf k)) (by
      filter_upwards [hb, hF k] with x h1 h2
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
  have e1 : ∀ x, e x * ∑ k, h k * f k x = ∑ k, h k * (e x * f k x) := fun x ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [e1]
  rw [integral_finsetSum _ fun k _ ↦ (i1 k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- **(5) `integral_quadPart`.** The quadratic response as integrals. -/
theorem integral_quadPart {ν : Measure X} [IsProbabilityMeasure ν] (hf : ∀ k, Measurable (f k))
    (hF : ∀ k, ∀ᵐ x ∂ν, |f k x| ≤ F) {e : X → ℝ} (he : Measurable e) {b : ℝ}
    (hb : ∀ᵐ x ∂ν, |e x| ≤ b) (h : K → ℝ) :
    (∫ x, e x * (∑ k, h k * f k x) ^ 2 ∂ν -
        (∫ x, e x ∂ν) * ∫ x, (∑ k, h k * f k x) ^ 2 ∂ν) / 2 = quadOf (quadPart ν f e) h h := by
  have i1 : ∀ k l, Integrable (fun x ↦ f k x * f l x) ν := fun k l ↦
    integrable_of_abs_le (b := F * F) ((hf k).mul (hf l)) (by
      filter_upwards [hF k, hF l] with x h1 h2
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
  have i2 : ∀ k l, Integrable (fun x ↦ e x * (f k x * f l x)) ν := fun k l ↦
    integrable_of_abs_le (b := b * (F * F)) (he.mul ((hf k).mul (hf l))) (by
      filter_upwards [hb, hF k, hF l] with x h0 h1 h2
      rw [abs_mul, abs_mul]
      exact mul_le_mul h0 (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans h0))
  have e0 : ∀ x, (∑ k, h k * f k x) ^ 2 =
      ∑ k, ∑ l, h k * h l * (f k x * f l x) := fun x ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have e1 : ∀ x, e x * (∑ k, h k * f k x) ^ 2 =
      ∑ k, ∑ l, h k * h l * (e x * (f k x * f l x)) := fun x ↦ by
    rw [e0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have e2 : ∫ x, e x * (∑ k, h k * f k x) ^ 2 ∂ν =
      ∫ x, ∑ k, ∑ l, h k * h l * (e x * (f k x * f l x)) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall e1)
  have e3 : ∫ x, (∑ k, h k * f k x) ^ 2 ∂ν =
      ∫ x, ∑ k, ∑ l, h k * h l * (f k x * f l x) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall e0)
  rw [e2, e3]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (i2 k l).const_mul _,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (i1 k l).const_mul _,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  unfold quadOf
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (i2 k l).const_mul _,
    integral_finsetSum _ fun l _ ↦ (i1 k l).const_mul _, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  unfold quadPart
  ring

/-- **(5) `abs_mean_sub_tilted_le`.** THE LAW OF A CLUSTER IN A BACKGROUND IS THE TILTED LAW, for a
    background of any size. Where on the near sets the potential is a potential of the other
    variables plus the potential `s` of the cluster less a function `c`, within `η`; and where
    `exp (c - κ₀)` has nearly the mean one under the law of the cluster alone: the mean of a
    function of the cluster is its mean with the density `exp (c - κ₀)`. -/
theorem abs_mean_sub_tilted_le {s c : X → ℝ} (C : ClusterFrame m l Φ N M s) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) (hc : Measurable c) {κ₀ b η σ δ : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hn : ∀ x ∈ N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - s x + c x| ≤ η) (hδ : δ ≤ 1 / 4)
    (hint : Integrable (fun x ↦ Real.exp (c x - κ₀)) (nearLaw m N s))
    (hone : |∫ x, Real.exp (c x - κ₀) ∂nearLaw m N s - 1| ≤ δ)
    (hσ : (jointLaw m l Φ).real (N ×ˢ M)ᶜ ≤ σ) {Ψ : X → ℝ} (hΨ : Measurable Ψ) (hb0 : 0 ≤ b)
    (hb : ∀ x, |Ψ x| ≤ b) :
    |∫ p, Ψ p.1 ∂jointLaw m l Φ - ∫ x, Ψ x * Real.exp (c x - κ₀) ∂nearLaw m N s| ≤
      b * (3 * σ + 5 * η + 3 * δ) := by
  have p1 := isProbabilityMeasure_nearLaw C.near_pos C.self_int
  have := isProbabilityMeasure_jointLaw C
  obtain ⟨ν, hν⟩ : ∃ ν, ν = nearLaw m N s := ⟨_, rfl⟩
  have pν : IsProbabilityMeasure ν := by rwa [hν]
  have hae : ∀ᵐ x ∂ν, x ∈ N := by
    rw [hν]
    exact nearLaw_ae C.near_meas
  have hσ0 : 0 ≤ σ := measureReal_nonneg.trans hσ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hone
  obtain ⟨t, ht⟩ : ∃ t : X → ℝ, ∀ x, t x = Real.exp (c x - κ₀) := ⟨_, fun _ ↦ rfl⟩
  have ht' : (fun x ↦ Real.exp (c x - κ₀)) = t := funext fun x ↦ (ht x).symm
  have mt : Measurable t := by
    rw [← ht']
    exact Real.measurable_exp.comp (hc.sub measurable_const)
  have t0 : ∀ x, 0 ≤ t x := fun x ↦ by
    rw [ht]
    exact (Real.exp_pos _).le
  have it : Integrable t ν := by
    rw [← ht', hν]
    exact hint
  obtain ⟨D, hD⟩ : ∃ D, D = clusterDensity m l Φ N M s := ⟨_, rfl⟩
  have mD : Measurable D := by
    rw [hD]
    exact measurable_clusterDensity C
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = clusterNum m l Φ Φ₀ N M s := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by
    rw [hc₀]
    exact clusterNum_nonneg
  obtain ⟨y, hy⟩ : ∃ y, y = c₀ * Real.exp κ₀ := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg hc₀0 (Real.exp_pos _).le
  have ey : ∀ (x : X) (g : ℝ), c₀ * Real.exp (c x + g) = y * Real.exp g * t x := fun x g ↦ by
    have e : Real.exp (c x + g) = Real.exp κ₀ * Real.exp g * Real.exp (c x - κ₀) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e, hy, ht]
    ring
  have hDt : ∀ᵐ x ∂ν, y * Real.exp (-η) * t x ≤ D x ∧ D x ≤ y * Real.exp η * t x :=
    hae.mono fun x hx ↦ by
      have k := clusterDensity_between C h0 hn hx
      rw [← hc₀, ← hD, sub_eq_add_neg, ey, ey] at k
      exact k
  have iD : Integrable D ν := (it.const_mul (y * Real.exp η)).mono' mD.aestronglyMeasurable
    (hDt.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        ((mul_nonneg (mul_nonneg hy0 (Real.exp_pos _).le) (t0 x)).trans hx.1)]
      exact hx.2)
  have hmass : ∫ x, D x ∂ν = (jointLaw m l Φ).real (N ×ˢ M) := by
    rw [hD, hν]
    exact integral_clusterDensity C
  have hcompl : (jointLaw m l Φ).real (N ×ˢ M)ᶜ = 1 - (jointLaw m l Φ).real (N ×ˢ M) :=
    probReal_compl_eq_one_sub (C.near_meas.prod C.rest_meas)
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, t x ∂ν := ⟨_, rfl⟩
  have ha1 : |a - 1| ≤ δ := by
    rw [ha, ← ht', hν]
    exact hone
  obtain ⟨n1, n2⟩ := tilted_numbers hy0 hη0 hη hσ0 hδ ha1 (Q := ∫ x, D x ∂ν)
    (by
      rw [hmass]
      exact measureReal_le_one)
    (by
      rw [hmass]
      linarith)
    (by
      rw [ha, ← integral_const_mul]
      exact integral_mono_ae (it.const_mul _) iD (hDt.mono fun x hx ↦ hx.1))
    (by
      rw [ha, ← integral_const_mul]
      exact integral_mono_ae iD (it.const_mul _) (hDt.mono fun x hx ↦ hx.2))
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = σ + 4 * η + 2 * δ := ⟨_, rfl⟩
  rw [← hθ] at n1 n2
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    linarith
  have hsub : ∀ᵐ x ∂ν, |D x - t x| ≤ θ * t x := hDt.mono fun x hx ↦ by
    have k1 := mul_le_mul_of_nonneg_right n1 (t0 x)
    have k2 := mul_le_mul_of_nonneg_right n2 (t0 x)
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have iΨD : Integrable (fun x ↦ Ψ x * D x) ν := (iD.norm.const_mul b).mono'
    (hΨ.mul mD).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hb x)) (norm_nonneg _))
  have iΨt : Integrable (fun x ↦ Ψ x * t x) ν := (it.norm.const_mul b).mono'
    (hΨ.mul mt).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hb x)) (norm_nonneg _))
  have R1 : |∫ x, Ψ x * D x ∂ν - ∫ x, Ψ x * t x ∂ν| ≤ b * (θ * (5 / 4)) := by
    rw [← integral_sub iΨD iΨt]
    have k := norm_integral_le_of_norm_le (f := fun x ↦ Ψ x * D x - Ψ x * t x)
      ((it.const_mul θ).const_mul b) (hsub.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul (hb x) hx (abs_nonneg _) hb0)
    rw [Real.norm_eq_abs, integral_const_mul, integral_const_mul, ← ha] at k
    refine k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hθ0) hb0)
    linarith [(abs_le.mp ha1).2]
  have iΨ : Integrable (fun p : X × Y ↦ Ψ p.1) (jointLaw m l Φ) :=
    integrable_of_abs_le (hΨ.comp measurable_fst) (Filter.Eventually.of_forall fun p ↦ hb p.1)
  have R0 : |∫ p, Ψ p.1 ∂jointLaw m l Φ - ∫ x, Ψ x * D x ∂ν| ≤ b * σ := by
    rw [hD, hν]
    exact abs_mean_sub_density_le C iΨ
      (setIntegral_abs_le (f := fun p : X × Y ↦ Ψ p.1) (fun p ↦ hb p.1) hb0 hσ)
  have e0 : ∫ x, Ψ x * Real.exp (c x - κ₀) ∂nearLaw m N s = ∫ x, Ψ x * t x ∂ν := by
    rw [hν]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      beta_reduce
      rw [ht])
  rw [e0]
  have e1 : ∀ u v w : ℝ, u - w = (u - v) + (v - w) := fun u v w ↦ by ring
  rw [e1 _ (∫ x, Ψ x * D x ∂ν) _]
  refine (abs_add_le _ _).trans ((add_le_add R0 R1).trans ?_)
  rw [hθ]
  have q1 := mul_nonneg hb0 hσ0
  have q2 := mul_nonneg hb0 hδ0
  linarith

/-- **(5) `abs_mean_sub_moved_le`.** THE LAW OF A CLUSTER IN A BACKGROUND IS THE LAW MOVED BY THE
    BACKGROUND: where the linear form that the background puts on the cluster is `H z`, the mean of
    a bounded function is its mean at the field moved by `z`, for a linear form of any size. -/
theorem abs_mean_sub_moved_le (C : ClusterFrame m l Φ N M (selfPot H f)) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) (Mv : MoveFrame m N N₁ N₂ f T z F a)
    (hH : ∀ k l, H k l = H l k) (hf : ∀ k, Measurable (f k))
    (hd : massOf H * (2 * F * a + a ^ 2) ≤ 2)
    (hτ : ∫ x in N₂ \ N₁, Real.exp (-selfPot H f x) ∂m ≤ τ * nearNum m N (selfPot H f))
    (hδ : tiltErr H F a τ ≤ 1 / 4) {η σ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hn : ∀ x ∈ N, ∀ y ∈ M,
      |Φ (x, y) - Φ₀ y - selfPot H f x + quadOf H (fun k ↦ f k x) z| ≤ η)
    (hσ : (jointLaw m l Φ).real (N ×ˢ M)ᶜ ≤ σ) {Ψ : X → ℝ} (hΨ : Measurable Ψ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ x, |Ψ x| ≤ b) :
    |∫ p, Ψ p.1 ∂jointLaw m l Φ - ∫ x, Ψ (T x) ∂nearLaw m N (selfPot H f)| ≤
      b * (3 * σ + 5 * η + 4 * tiltErr H F a τ) := by
  have p1 := isProbabilityMeasure_nearLaw C.near_pos C.self_int
  have hN0 := nearNum_pos C.near_pos C.self_int
  have hae : ∀ᵐ x ∂nearLaw m N (selfPot H f), x ∈ N := nearLaw_ae C.near_meas
  have k1 := Mv.tilt hH hf hN0 hd hτ hΨ hb
  have k2 := Mv.tilt hH hf hN0 hd hτ (g := fun _ ↦ 1) measurable_const (b := 1)
    fun _ ↦ by rw [abs_one]
  simp only [one_mul] at k2
  rw [integral_const, probReal_univ, one_smul] at k2
  have hint : Integrable (fun x ↦ Real.exp (quadOf H (fun k ↦ f k x) z - quadOf H z z / 2))
      (nearLaw m N (selfPot H f)) := integrable_of_abs_le
    (b := Real.exp (massOf H * (F * F) - quadOf H z z / 2))
    (Real.measurable_exp.comp ((measurable_quadOf hf H z).sub measurable_const))
    (hae.mono fun x hx ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      have k := abs_quadOf_le H (fun k ↦ Mv.size k x (Mv.outer hx)) Mv.size_move Mv.size_nonneg
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp k).2]))
  have k3 := abs_mean_sub_tilted_le C h0 (measurable_quadOf hf H z) hη0 hη hn hδ hint k2 hσ hΨ
    hb0 hb
  have e1 : ∀ u v w : ℝ, u - w = (u - v) + (v - w) := fun u v w ↦ by ring
  rw [e1 _ (∫ x, Ψ x * Real.exp (quadOf H (fun k ↦ f k x) z - quadOf H z z / 2)
    ∂nearLaw m N (selfPot H f)) _]
  refine (abs_add_le _ _).trans ((add_le_add k3 k1).trans (le_of_eq ?_))
  ring

/-- **(5) `abs_moved_mean_nearQuadratic_le`.** THE MEAN OF A NEARLY QUADRATIC FUNCTION AT THE MOVED
    FIELD, for a move whose linear form `H z` is small on the near set: a number free of the move,
    plus the VALUE OF `q` AT `z`, plus a linear and a quadratic form of `H z` that read the rest of
    `Ψ` alone. -/
theorem abs_moved_mean_nearQuadratic_le (hN0 : m N ≠ 0) (Mv : MoveFrame m N N₁ N₂ f T z F a)
    (Ev : EvenFrame m N (selfPot H f) f J) (hH : ∀ k l, H k l = H l k)
    (hf : ∀ k, Measurable (f k)) (hd : massOf H * (2 * F * a + a ^ 2) ≤ 2)
    (hτ : ∫ x in N₂ \ N₁, Real.exp (-selfPot H f x) ∂m ≤ τ * nearNum m N (selfPot H f))
    (hδ : tiltErr H F a τ ≤ 1 / 8) {ε : ℝ} (hε : ε ≤ 1 / 8)
    (hE : ∀ x ∈ N, |quadOf H (fun k ↦ f k x) z| ≤ ε) {Ψ : X → ℝ} (hΨ : Measurable Ψ) {b E : ℝ}
    (hΨb : ∀ x, |Ψ x| ≤ b)
    (hΨq : ∀ x ∈ N, |Ψ x - quadOf q (fun k ↦ f k x) fun k ↦ f k x| ≤ E) :
    |∫ x, Ψ (T x) ∂nearLaw m N (selfPot H f) -
        ((∫ x, quadOf q (fun k ↦ f k x) (fun k ↦ f k x) ∂nearLaw m N (selfPot H f) +
            ∫ x, restOf N f q Ψ x ∂nearLaw m N (selfPot H f)) + quadOf q z z +
          (∑ k, (∑ l, z l * H k l) * linPart (nearLaw m N (selfPot H f)) f (restOf N f q Ψ) k +
            quadOf (quadPart (nearLaw m N (selfPot H f)) f (restOf N f q Ψ))
              (fun k ↦ ∑ l, z l * H k l) fun k ↦ ∑ l, z l * H k l))| ≤
      b * tiltErr H F a τ + E * (4 * ε ^ 3 + 2 * tiltErr H F a τ) + quadErr H q F a τ := by
  have hF0 := Mv.size_nonneg
  have hsm := measurable_selfPot hf H
  have hsint : IntegrableOn (fun x ↦ Real.exp (-selfPot H f x)) N m :=
    integrableOn_exp_neg Mv.near_meas hsm (b := massOf H * (F * F) / 2) fun x hx ↦ by
      rw [selfPot_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have k := abs_quadOf_le H (fun k ↦ Mv.size k x (Mv.outer hx))
        (fun k ↦ Mv.size k x (Mv.outer hx)) hF0
      linarith
  have p1 := isProbabilityMeasure_nearLaw hN0 hsint
  have hN1 := nearNum_pos hN0 hsint
  obtain ⟨ν, hν⟩ : ∃ ν, ν = nearLaw m N (selfPot H f) := ⟨_, rfl⟩
  have pν : IsProbabilityMeasure ν := by rwa [hν]
  have hae : ∀ᵐ x ∂ν, x ∈ N := by
    rw [hν]
    exact nearLaw_ae Mv.near_meas
  obtain ⟨x₀, hx₀⟩ : N.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hN0 (by
    rw [h, measure_empty])
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hΨq x₀ hx₀)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hE x₀ hx₀)
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = tiltErr H F a τ := ⟨_, rfl⟩
  rw [← hδe] at hδ
  obtain ⟨c, hc⟩ : ∃ c : X → ℝ, c = fun x ↦ quadOf H (fun k ↦ f k x) z := ⟨_, rfl⟩
  have mc : Measurable c := by
    rw [hc]
    exact measurable_quadOf hf H z
  have cε : ∀ᵐ x ∂ν, |c x| ≤ ε := hae.mono fun x hx ↦ by
    rw [hc]
    exact hE x hx
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = quadOf H z z / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : X → ℝ, ∀ x, t x = Real.exp (c x - κ₀) := ⟨_, fun _ ↦ rfl⟩
  have mt : Measurable t := by
    rw [show t = fun x ↦ Real.exp (c x - κ₀) from funext ht]
    exact Real.measurable_exp.comp (mc.sub measurable_const)
  have et : ∀ x, t x = Real.exp (-κ₀) * Real.exp (c x) := fun x ↦ by
    rw [ht, ← Real.exp_add]
    congr 1
    ring
  have T0 : |∫ x, Ψ x * t x ∂ν - ∫ x, Ψ (T x) ∂ν| ≤ b * δ := by
    have k := Mv.tilt hH hf hN1 hd hτ hΨ hΨb
    rw [hν, hδe]
    simp only [ht, hc, hκ₀]
    exact k
  have T1 : |∫ x, t x ∂ν - 1| ≤ δ := by
    have k := Mv.tilt hH hf hN1 hd hτ (g := fun _ ↦ 1) measurable_const (b := 1)
      fun _ ↦ by rw [abs_one]
    simp only [one_mul] at k
    rw [integral_const, probReal_univ, one_smul] at k
    rw [hν, hδe]
    simp only [ht, hc, hκ₀]
    exact k
  have bt : ∀ᵐ x ∂ν, |t x| ≤ Real.exp (ε - κ₀) := cε.mono fun x hx ↦ by
    rw [ht, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).2])
  have it : Integrable t ν := integrable_of_abs_le mt bt
  -- the number of the tilt
  have hnum : Real.exp (-κ₀) ≤ 4 / 3 := by
    have k1 : Real.exp (-κ₀) * (7 / 8) ≤ ∫ x, t x ∂ν := by
      have e : ∫ _, Real.exp (-κ₀) * (7 / 8) ∂ν = Real.exp (-κ₀) * (7 / 8) := by
        rw [integral_const, probReal_univ, one_smul]
      rw [← e]
      refine integral_mono_ae (integrable_const _) it (cε.mono fun x hx ↦ ?_)
      change Real.exp (-κ₀) * (7 / 8) ≤ t x
      rw [et]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (c x), (abs_le.mp hx).1]
    have k2 := (abs_le.mp T1).2
    linarith
  -- the two parts of the function
  obtain ⟨Q, hQ⟩ : ∃ Q : X → ℝ, Q = fun x ↦ quadOf q (fun k ↦ f k x) fun k ↦ f k x := ⟨_, rfl⟩
  have mQ : Measurable Q := by
    rw [hQ]
    exact measurable_quadOf_self hf q
  have bQ : ∀ x ∈ N, |Q x| ≤ massOf q * (F * F) := fun x hx ↦ by
    rw [hQ]
    exact abs_quadOf_le q (fun k ↦ Mv.size k x (Mv.outer hx))
      (fun k ↦ Mv.size k x (Mv.outer hx)) hF0
  obtain ⟨e, he⟩ : ∃ e : X → ℝ, e = restOf N f q Ψ := ⟨_, rfl⟩
  have me : Measurable e := by
    rw [he]
    refine Measurable.indicator ?_ Mv.near_meas
    rw [hQ] at mQ
    exact hΨ.sub mQ
  have eN : ∀ x ∈ N, e x = Ψ x - Q x := fun x hx ↦ by
    rw [he, hQ]
    exact Set.indicator_of_mem hx _
  have be : ∀ x, |e x| ≤ E := fun x ↦ by
    by_cases hx : x ∈ N
    · rw [eN x hx, hQ]
      exact hΨq x hx
    · have k : e x = 0 := by
        rw [he]
        exact Set.indicator_of_notMem hx _
      rw [k, abs_zero]
      exact hE0
  -- the mean of the rest
  have zc : ∫ x, c x ∂ν = 0 := by
    have k := Ev.integral_form Mv.near_meas hsm hf fun k ↦ ∑ l, z l * H k l
    rw [hc, hν]
    simp only [quadOf_eq_form]
    exact k
  have R1 := abs_density_mean_sub_second_le (ν := ν) me mc mt (b := E) (ε := ε) (η := 0) (σ := δ)
    (c₀ := Real.exp (-κ₀)) (Filter.Eventually.of_forall be) hE0 cε hε0 hε le_rfl
    (Filter.Eventually.of_forall fun x ↦ by
      rw [et, sub_self, abs_zero, mul_zero, zero_mul]) (Real.exp_pos _).le hnum zc
    (by
      rw [abs_sub_comm]
      exact T1)
  -- the mean of the quadratic function
  have R3 : |∫ x, Q x * t x ∂ν - (quadOf q z z + ∫ x, Q x ∂ν)| ≤ quadErr H q F a τ := by
    have k := Mv.quad Ev hH hf hN0 hd hτ q
    rw [hν, hQ]
    simp only [ht, hc, hκ₀]
    exact k
  have iA : ∀ (g : X → ℝ) (b : ℝ), Measurable g → (∀ x ∈ N, |g x| ≤ b) →
      Integrable (fun x ↦ g x * t x) ν := fun g b hg hb ↦
    integrable_of_abs_le (b := b * Real.exp (ε - κ₀)) (hg.mul mt) (by
      filter_upwards [hae, bt] with x h1 h2
      rw [abs_mul]
      exact mul_le_mul (hb x h1) h2 (abs_nonneg _) ((abs_nonneg _).trans (hb x h1)))
  have S1 : ∫ x, Ψ x * t x ∂ν = ∫ x, Q x * t x ∂ν + ∫ x, e x * t x ∂ν := by
    rw [← integral_add (iA Q _ mQ bQ) (iA e _ me fun x _ ↦ be x)]
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    change Ψ x * t x = Q x * t x + e x * t x
    rw [eN x hx]
    ring
  -- the responses as forms
  have bf : ∀ k, ∀ᵐ x ∂ν, |f k x| ≤ F := fun k ↦ hae.mono fun x hx ↦ Mv.size k x (Mv.outer hx)
  have L1 := integral_linPart (ν := ν) hf bf me (Filter.Eventually.of_forall be)
    fun k ↦ ∑ l, z l * H k l
  have L2 := integral_quadPart (ν := ν) hf bf me (Filter.Eventually.of_forall be)
    fun k ↦ ∑ l, z l * H k l
  have ce : ∀ x, ∑ k, (∑ l, z l * H k l) * f k x = c x := fun x ↦ by
    rw [hc]
    exact (quadOf_eq_form H (fun k ↦ f k x) z).symm
  simp only [ce] at L1 L2
  rw [L1, L2] at R1
  have e9 : ∀ x, quadOf q (fun k ↦ f k x) (fun k ↦ f k x) = Q x := fun x ↦ by rw [hQ]
  simp only [e9]
  rw [← hν, ← he, ← hδe]
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = ∑ k, (∑ l, z l * H k l) * linPart ν f e k := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = quadOf (quadPart ν f e) (fun k ↦ ∑ l, z l * H k l)
    fun k ↦ ∑ l, z l * H k l := ⟨_, rfl⟩
  rw [← hg1, ← hg2] at R1 ⊢
  rw [S1] at T0
  obtain ⟨I0, hI0⟩ : ∃ I0, I0 = ∫ x, Ψ (T x) ∂ν := ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ I1, I1 = ∫ x, Q x * t x ∂ν := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I2, I2 = ∫ x, e x * t x ∂ν := ⟨_, rfl⟩
  obtain ⟨I4, hI4⟩ : ∃ I4, I4 = ∫ x, Q x ∂ν := ⟨_, rfl⟩
  obtain ⟨I5, hI5⟩ : ∃ I5, I5 = ∫ x, e x ∂ν := ⟨_, rfl⟩
  rw [← hI0, ← hI1, ← hI2] at T0
  rw [← hI2, ← hI5] at R1
  rw [← hI1, ← hI4] at R3
  rw [← hI0, ← hI4, ← hI5]
  have e8 : I0 - (I4 + I5 + quadOf q z z + (g1 + g2)) =
      -((I1 + I2) - I0) + (I2 - (I5 + g1 + g2)) + (I1 - (quadOf q z z + I4)) := by ring
  rw [e8]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (by rwa [abs_neg]) ?_) R3)
  refine R1.trans (le_of_eq ?_)
  ring

/-- **(5) `MoveFrame.compl_le`.** The law of the cluster gives the complement of the inner set at
    most the weight of the boundary. -/
theorem MoveFrame.compl_le (Mv : MoveFrame m N N₁ N₂ f T z F a) (hf : ∀ k, Measurable (f k))
    (h0 : 0 < nearNum m N (selfPot H f))
    (hτ : ∫ x in N₂ \ N₁, Real.exp (-selfPot H f x) ∂m ≤ τ * nearNum m N (selfPot H f)) :
    (nearLaw m N (selfPot H f)).real N₁ᶜ ≤ τ := by
  have i2 : IntegrableOn (fun x ↦ Real.exp (-selfPot H f x)) N₂ m :=
    integrableOn_exp_neg Mv.outer_meas (measurable_selfPot hf H) (b := massOf H * (F * F) / 2)
      fun x hx ↦ by
        rw [selfPot_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have k := abs_quadOf_le H (fun k ↦ Mv.size k x hx) (fun k ↦ Mv.size k x hx)
          Mv.size_nonneg
        linarith
  have e1 : ∫ x, N₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂nearLaw m N (selfPot H f) =
      (nearLaw m N (selfPot H f)).real N₁ᶜ := by
    rw [integral_indicator_const _ Mv.inner_meas.compl, smul_eq_mul, mul_one]
  rw [← e1, integral_nearLaw, div_le_iff₀ h0]
  refine le_trans ?_ hτ
  have e2 : ∀ x, N₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) x * Real.exp (-selfPot H f x) =
      N₁ᶜ.indicator (fun x ↦ Real.exp (-selfPot H f x)) x := fun x ↦ by
    by_cases hx : x ∈ N₁ᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  simp only [e2]
  rw [setIntegral_indicator Mv.inner_meas.compl]
  refine setIntegral_mono_set (i2.mono_set Set.sdiff_subset)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun x hx ↦ ⟨Mv.outer hx.1, hx.2⟩)

/-- **(5) `abs_mean_nearQuadratic_le`.** THE MEAN OF A NEARLY QUADRATIC FUNCTION OF A CLUSTER IN A
    BACKGROUND, ALL OTHER VARIABLES INTEGRATED. The background moves the cluster by `T` with the
    coordinates `z`, of any size; the function takes the same value at a second move `T'` with
    coordinates `z'`, small against the potential: for a gauge invariant function the move followed
    by a gauge change. The mean is a number free of the background, plus the VALUE OF `q` AT `z'`,
    plus a linear and a quadratic form of `H z'` that read the rest of `Ψ` alone. -/
theorem abs_mean_nearQuadratic_le {N₁' N₂' : Set X} {T' : X → X} {z' : K → ℝ} {F' a' τ' : ℝ}
    (C : ClusterFrame m l Φ N M (selfPot H f)) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) (Mv : MoveFrame m N N₁ N₂ f T z F a)
    (Mv' : MoveFrame m N N₁' N₂' f T' z' F' a') (Ev : EvenFrame m N (selfPot H f) f J)
    (hH : ∀ k l, H k l = H l k) (hf : ∀ k, Measurable (f k))
    (hd : massOf H * (2 * F * a + a ^ 2) ≤ 2) (hd' : massOf H * (2 * F' * a' + a' ^ 2) ≤ 2)
    (hτ : ∫ x in N₂ \ N₁, Real.exp (-selfPot H f x) ∂m ≤ τ * nearNum m N (selfPot H f))
    (hτ' : ∫ x in N₂' \ N₁', Real.exp (-selfPot H f x) ∂m ≤ τ' * nearNum m N (selfPot H f))
    (hδ : tiltErr H F a τ ≤ 1 / 4) (hδ' : tiltErr H F' a' τ' ≤ 1 / 8) {η ε σ : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 8) (hn : ∀ x ∈ N, ∀ y ∈ M,
      |Φ (x, y) - Φ₀ y - selfPot H f x + quadOf H (fun k ↦ f k x) z| ≤ η)
    (hε : ε ≤ 1 / 8) (hE : ∀ x ∈ N, |quadOf H (fun k ↦ f k x) z'| ≤ ε)
    (hσ : (jointLaw m l Φ).real (N ×ˢ M)ᶜ ≤ σ) {Ψ : X → ℝ} (hΨ : Measurable Ψ) {b E : ℝ}
    (hb0 : 0 ≤ b) (hΨb : ∀ x, |Ψ x| ≤ b) (hΨg : ∀ x ∈ N₁, x ∈ N₁' → Ψ (T x) = Ψ (T' x))
    (hΨq : ∀ x ∈ N, |Ψ x - quadOf q (fun k ↦ f k x) fun k ↦ f k x| ≤ E) :
    |∫ p, Ψ p.1 ∂jointLaw m l Φ -
        ((∫ x, quadOf q (fun k ↦ f k x) (fun k ↦ f k x) ∂nearLaw m N (selfPot H f) +
            ∫ x, restOf N f q Ψ x ∂nearLaw m N (selfPot H f)) + quadOf q z' z' +
          (∑ k, (∑ l, z' l * H k l) * linPart (nearLaw m N (selfPot H f)) f (restOf N f q Ψ) k +
            quadOf (quadPart (nearLaw m N (selfPot H f)) f (restOf N f q Ψ))
              (fun k ↦ ∑ l, z' l * H k l) fun k ↦ ∑ l, z' l * H k l))| ≤
      b * (3 * σ + 5 * η + 4 * tiltErr H F a τ + 2 * (τ + τ') + tiltErr H F' a' τ') +
        E * (4 * ε ^ 3 + 2 * tiltErr H F' a' τ') + quadErr H q F' a' τ' := by
  have p1 := isProbabilityMeasure_nearLaw C.near_pos C.self_int
  have hN0 := nearNum_pos C.near_pos C.self_int
  have k1 := abs_mean_sub_moved_le C h0 Mv hH hf hd hτ hδ hη0 hη hn hσ hΨ hb0 hΨb
  have k3 := abs_moved_mean_nearQuadratic_le C.near_pos Mv' Ev hH hf hd' hτ' hδ' hε hE hΨ hΨb hΨq
  have k2 : |∫ x, Ψ (T x) ∂nearLaw m N (selfPot H f) - ∫ x, Ψ (T' x) ∂nearLaw m N (selfPot H f)| ≤
      b * (2 * (τ + τ')) := by
    have i1 : Integrable (fun x ↦ Ψ (T x)) (nearLaw m N (selfPot H f)) := integrable_of_abs_le
      (hΨ.comp Mv.pres.measurable) (Filter.Eventually.of_forall fun x ↦ hΨb (T x))
    have i2 : Integrable (fun x ↦ Ψ (T' x)) (nearLaw m N (selfPot H f)) := integrable_of_abs_le
      (hΨ.comp Mv'.pres.measurable) (Filter.Eventually.of_forall fun x ↦ hΨb (T' x))
    have hB : MeasurableSet (N₁ᶜ ∪ N₁'ᶜ) := Mv.inner_meas.compl.union Mv'.inner_meas.compl
    rw [← integral_sub i1 i2]
    have k := norm_integral_le_of_norm_le (μ := nearLaw m N (selfPot H f))
      (f := fun x ↦ Ψ (T x) - Ψ (T' x)) (g := (N₁ᶜ ∪ N₁'ᶜ).indicator fun _ ↦ 2 * b)
      ((integrable_const (2 * b)).indicator hB) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ N₁ᶜ ∪ N₁'ᶜ
        · rw [Set.indicator_of_mem hx]
          exact (abs_sub _ _).trans (by linarith [hΨb (T x), hΨb (T' x)])
        · rw [Set.indicator_of_notMem hx]
          have h1 : x ∈ N₁ := by
            by_contra h
            exact hx (Or.inl h)
          have h2 : x ∈ N₁' := by
            by_contra h
            exact hx (Or.inr h)
          rw [hΨg x h1 h2, sub_self, abs_zero])
    rw [Real.norm_eq_abs, integral_indicator_const _ hB, smul_eq_mul] at k
    have c1 := Mv.compl_le hf hN0 hτ
    have c2 := Mv'.compl_le hf hN0 hτ'
    have c3 := (measureReal_union_le (μ := nearLaw m N (selfPot H f)) N₁ᶜ N₁'ᶜ).trans
      (add_le_add c1 c2)
    refine k.trans ((mul_le_mul_of_nonneg_right c3 (by linarith)).trans (le_of_eq ?_))
    ring
  obtain ⟨I0, hI0⟩ : ∃ I0, I0 = ∫ p, Ψ p.1 ∂jointLaw m l Φ := ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ I1, I1 = ∫ x, Ψ (T x) ∂nearLaw m N (selfPot H f) := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I2, I2 = ∫ x, Ψ (T' x) ∂nearLaw m N (selfPot H f) := ⟨_, rfl⟩
  rw [← hI0, ← hI1] at k1
  rw [← hI1, ← hI2] at k2
  rw [← hI2] at k3
  rw [← hI0]
  have e1 : ∀ w : ℝ, I0 - w = (I0 - I1) + (I1 - I2) + (I2 - w) := fun w ↦ by ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add k1 k2) k3).trans (le_of_eq ?_))
  ring

end Cluster



end

end Aperanton.TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D
