/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
import Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-!
# The mean under a perturbed potential when only the reference is convex, and through nested regions

Namespace `Aperanton.MeanWithOnlyTheReferenceConvex4D`.

## What it proves

`P` is a potential on the box `[a, b]^D` with the midpoint modulus `κ > 0`, `h` any continuous
function that is Lipschitz with the constant `L_h`; `P + h` need not be convex.

1. `boxMean_perturbed_exp_le`: for a Lipschitz `f` the mean of `exp (t (f - mean_P f))` UNDER
   `P + h` is at most `exp ((|t| L_f + L_h)² / κ)`: the Gaussian concentration about the mean of
   the reference holds under the perturbed potential.
2. `abs_boxMean_perturbed_sub_le`: THE COMPARISON WITH ONLY THE REFERENCE CONVEX,
   `|mean_(P + h) f - mean_P f| ≤ 4 L_f L_h / κ`, with no number of coordinates.
3. `boxFreeEnergy_perturbed_bounds`, `abs_boxFreeEnergy_fourPoint_le`: the free energy of `P + h`
   lies between `F(P) + mean_P h - L_h² / κ` and `F(P) + mean_P h`, and the mixed difference of
   the free energies of `P + h₁ + h₂` is at most `(L₁ + L₂)² / κ`.
4. `midConvexOn_slice_right`, `abs_boxMean_perturbed_sub_le_of_two_blocks`: TWO BLOCKS. With the
   coordinates in an outer block `y` and an inner block `x`, a pickup `g` with the constant `L_g`
   in `x`, a perturbation with the constant `L_I` in `x` and `L_h` on the whole box, and a
   conditional mean of `g` under the reference that is Lipschitz in `y` with the constant `ε`:
   `|mean_(W + h) g - mean_W g| ≤ 4 L_g L_I / κ + 4 ε L_h / κ`. The large forces of the outer
   block enter with the faded constant `ε` alone.
5. `abs_E_sub_E_le_of_two_towers`: NESTED REGIONS. Two towers of conditional means over the same
   regions, `T` and the reference `R`: the difference of the means of `f` over the region `n` is
   at most the sum over `k ≤ n` of the mean under `T` of a bound of the difference of the two
   means over the region `k` alone, taken at the pickup `R_(k-1) f`, which has already faded
   through the regions below `k`.

## The row

The library compares two box means when BOTH potentials are convex with one modulus
(`boxProbExpect_two_density_two_obs_le_eclf`, `boxProbExpect_mean_response_le_of_family`) or when
the perturbation is small in the supremum (`boxProbExpect_abs_sub_le_of_diff_bounds`,
`boxProbExpect_osc_tilt_response`). A fine field that is far from the unit outside a region acts
on the region through a potential that is not convex and not small in the supremum; what is small
is its force. The Gaussian bound of root 2593 (`boxMean_exp_centred_le`) is used at the
one function `t f - h`.

## The constants at the values the hypotheses force

For `P = κ |x|² / 2`, `f` and `h` linear, a wide box: the difference is `L_f L_h / κ`, a quarter
of the bound 2. For a step at the sharpness `κ` a pickup of the size of the forces of the kernel
has `L_f = C κ`, a perturbation with the forces `κ φ` has `L_h = κ φ`: the bound 2 is `4 C κ φ`,
AGAINST the size `C κ` of the pickup's own oscillation: the ratio is `4 φ`, free of the sharpness.
With the forces `κ φ_k` on the region `k` and the fading `ε_k` the sum 5 is `Σ 4 C ε_(k-1) φ_k`.

## The controls

`h = 0`: both sides of 2 are zero. `h = - L |x|` in one coordinate: `P + h` is not convex, the
statement holds, and no statement of the library with two convex potentials reads it. In 4 with
`ε` the constant `L_g` (no fading) the bound is that of 2 up to a factor two.

## The field it works towards

The member of the class of a level on the forces of the fine weight at a field that is near the
unit in a ball and arbitrary outside, and its return at the next level: the difference of the
forces at two outsides is a difference of means of a two-block pickup under two potentials of
which only the one with the unit outside is convex. The class carries the periodic arrangements
of the cube field through the levels (`PeriodicArrangementBound`, root 2728), the first of the
three statements of the second premise of the end theorem
`complete_of_cold_schedule_and_arrangements_base`.

## Domain of the theorems

Sections 1 to 4: every dimension, every box with `a < b`, every `κ > 0`, continuous functions.
Section 5: every pair of towers of conditional means with one class of admissible functions.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D (boxIterIntegral boxProbExpect)
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D (boxFreeEnergy
  boxProbExpect_exp_neg_ge boxFreeEnergy_sub_le)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxProbExpect_sub
  boxProbExpect_add boxProbExpect_const boxProbExpect_const_mul boxProbExpect_mono
  boxPartition_pos)
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D (continuous_fibreFreeEnergy)
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (continuous_boxIterIntegral_parameter)
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D (continuous_append_pair)
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
  (boxProbExpect_param_total_variance)
open Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
  (boxMean_exp_centred_le)
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D (ClassCondExpectTower)

namespace Aperanton.MeanWithOnlyTheReferenceConvex4D

noncomputable section

/-! ## Section 1. A box: the mean under a perturbed potential -/

variable {D : ℕ} {a b κ : ℝ}

/-- `f` is Lipschitz with the constant `L` on the box `[a, b]^D`, in the Euclidean norm. On the
    box `[-r, r]^D` it is the predicate `LipOnBox` of root 2164. -/
def LipOnIccBox (D : ℕ) (a b : ℝ) (f : (Fin D → ℝ) → ℝ) (L : ℝ) : Prop :=
  ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
    |f x - f y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)

/-- The constant of `t f - h`. -/
theorem LipOnIccBox.smul_sub {f h : (Fin D → ℝ) → ℝ} {Lf Lh : ℝ} (hf : LipOnIccBox D a b f Lf)
    (hh : LipOnIccBox D a b h Lh) (t : ℝ) :
    LipOnIccBox D a b (fun x ↦ t * f x - h x) (|t| * Lf + Lh) := by
  intro x y hx hy
  have h1 := mul_le_mul_of_nonneg_left (hf x y hx hy) (abs_nonneg t)
  have h2 := hh x y hx hy
  have e : t * f x - h x - (t * f y - h y) = t * (f x - f y) - (h x - h y) := by ring
  have key : |t * f x - h x - (t * f y - h y)| ≤
      (|t| * Lf + Lh) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith
  exact key

/-- The constant of a sum. -/
theorem LipOnIccBox.add {f h : (Fin D → ℝ) → ℝ} {Lf Lh : ℝ} (hf : LipOnIccBox D a b f Lf)
    (hh : LipOnIccBox D a b h Lh) : LipOnIccBox D a b (fun x ↦ f x + h x) (Lf + Lh) := by
  intro x y hx hy
  have h1 := hf x y hx hy
  have h2 := hh x y hx hy
  have e : f x + h x - (f y + h y) = f x - f y + (h x - h y) := by ring
  have key : |f x + h x - (f y + h y)| ≤
      (Lf + Lh) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  exact key

/-- The mean under `P + h` as a quotient of two means under `P`. -/
theorem boxMean_perturbed_eq_div (hlt : a < b) {P : (Fin D → ℝ) → ℝ} (hP : Continuous P)
    (h f : (Fin D → ℝ) → ℝ) :
    boxProbExpect D a b (fun x ↦ P x + h x) f =
      boxProbExpect D a b P (fun x ↦ f x * Real.exp (-h x)) /
        boxProbExpect D a b P (fun x ↦ Real.exp (-h x)) := by
  have hZ : boxIterIntegral D a b (fun x ↦ Real.exp (-P x)) ≠ 0 := (boxPartition_pos hlt hP).ne'
  have e0 : ∀ x : Fin D → ℝ, Real.exp (-h x) * Real.exp (-P x) = Real.exp (-(P x + h x)) :=
    fun x ↦ by
      have e : -(P x + h x) = -h x + -P x := by ring
      rw [e, Real.exp_add]
  have e1 : (fun x : Fin D → ℝ ↦ f x * Real.exp (-h x) * Real.exp (-P x)) =
      fun x ↦ f x * Real.exp (-(P x + h x)) := by
    funext x
    rw [mul_assoc, e0]
  have e2 : (fun x : Fin D → ℝ ↦ Real.exp (-h x) * Real.exp (-P x)) =
      fun x ↦ Real.exp (-(P x + h x)) := by
    funext x
    exact e0 x
  unfold boxProbExpect
  rw [e1, e2, div_div_div_cancel_right₀ hZ]

/-- **(1) `boxMean_perturbed_exp_le`.** THE GAUSSIAN CONCENTRATION ABOUT THE MEAN OF THE
    REFERENCE HOLDS UNDER THE PERTURBED POTENTIAL. For a continuous `P` with the modulus `κ > 0`
    and continuous Lipschitz `f` and `h`, the mean under `P + h` of
    `exp (t (f - mean_P f))` is at most `exp ((|t| L_f + L_h)² / κ)`. -/
theorem boxMean_perturbed_exp_le (hlt : a < b) (hκ : 0 < κ) {Lf Lh : ℝ} (hLf : 0 ≤ Lf)
    (hLh : 0 ≤ Lh) {P h f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hh : Continuous h)
    (hf : Continuous f) (hmid : MidConvexOn D a b P κ) (hfL : LipOnIccBox D a b f Lf)
    (hhL : LipOnIccBox D a b h Lh) (t : ℝ) :
    boxProbExpect D a b (fun x ↦ P x + h x)
        (fun x ↦ Real.exp (t * (f x - boxProbExpect D a b P f))) ≤
      Real.exp ((|t| * Lf + Lh) ^ 2 / κ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b P f := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = boxProbExpect D a b P h := ⟨_, rfl⟩
  have hgc : Continuous fun x : Fin D → ℝ ↦ t * f x - h x := (continuous_const.mul hf).sub hh
  have hLip : 0 ≤ |t| * Lf + Lh := add_nonneg (mul_nonneg (abs_nonneg t) hLf) hLh
  have hmean : boxProbExpect D a b P (fun x ↦ t * f x - h x) = t * m - n := by
    rw [boxProbExpect_sub (φ := fun x ↦ t * f x) (ψ := h) hP (continuous_const.mul hf) hh,
      boxProbExpect_const_mul hP hf t, ← hm, ← hn]
  have h1 := boxMean_exp_centred_le hlt hκ hLip hP hgc hmid (hfL.smul_sub hhL t) 1
  rw [hmean, one_pow, mul_one] at h1
  have h2 := boxProbExpect_exp_neg_ge hlt hP hh
  rw [← hn] at h2
  have hD : 0 < boxProbExpect D a b P (fun x ↦ Real.exp (-h x)) := (Real.exp_pos _).trans_le h2
  have e : (fun x : Fin D → ℝ ↦ Real.exp (t * (f x - m)) * Real.exp (-h x)) =
      fun x ↦ Real.exp (-n) * Real.exp (1 * (t * f x - h x - (t * m - n))) := by
    funext x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hec : Continuous fun x : Fin D → ℝ ↦
      Real.exp (1 * (t * f x - h x - (t * m - n))) :=
    Real.continuous_exp.comp (continuous_const.mul (hgc.sub continuous_const))
  rw [← hm, boxMean_perturbed_eq_div hlt hP, e,
    boxProbExpect_const_mul hP hec (Real.exp (-n)), div_le_iff₀ hD]
  calc Real.exp (-n) * boxProbExpect D a b P
        (fun x ↦ Real.exp (1 * (t * f x - h x - (t * m - n))))
      ≤ Real.exp (-n) * Real.exp ((|t| * Lf + Lh) ^ 2 / κ) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp ((|t| * Lf + Lh) ^ 2 / κ) * Real.exp (-n) := mul_comm _ _
    _ ≤ Real.exp ((|t| * Lf + Lh) ^ 2 / κ) *
          boxProbExpect D a b P (fun x ↦ Real.exp (-h x)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- The displacement of the mean, before the choice of the scale `t`. -/
theorem mul_boxMean_perturbed_sub_le (hlt : a < b) (hκ : 0 < κ) {Lf Lh : ℝ} (hLf : 0 ≤ Lf)
    (hLh : 0 ≤ Lh) {P h f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hh : Continuous h)
    (hf : Continuous f) (hmid : MidConvexOn D a b P κ) (hfL : LipOnIccBox D a b f Lf)
    (hhL : LipOnIccBox D a b h Lh) (t : ℝ) :
    t * (boxProbExpect D a b (fun x ↦ P x + h x) f - boxProbExpect D a b P f) ≤
      (|t| * Lf + Lh) ^ 2 / κ := by
  have h1 := boxMean_perturbed_exp_le hlt hκ hLf hLh hP hh hf hmid hfL hhL t
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b P f := ⟨_, rfl⟩
  rw [← hm] at h1 ⊢
  have hQ : Continuous fun x : Fin D → ℝ ↦ P x + h x := hP.add hh
  have hfm : Continuous fun x : Fin D → ℝ ↦ f x - m := hf.sub continuous_const
  have h2 := boxProbExpect_exp_neg_ge (c := fun x ↦ -t * (f x - m)) hlt hQ
    (continuous_const.mul hfm)
  have h3 : boxProbExpect D a b (fun x ↦ P x + h x) (fun x ↦ -t * (f x - m)) =
      -(t * (boxProbExpect D a b (fun x ↦ P x + h x) f - m)) := by
    rw [boxProbExpect_const_mul (φ := fun x ↦ f x - m) hQ hfm (-t),
      boxProbExpect_sub (φ := f) (ψ := fun _ ↦ m) hQ hf continuous_const,
      boxProbExpect_const hlt hQ]
    ring
  have e4 : (fun x : Fin D → ℝ ↦ Real.exp (-(-t * (f x - m)))) =
      fun x ↦ Real.exp (t * (f x - m)) := by
    funext x
    congr 1
    ring
  rw [h3, neg_neg, e4] at h2
  exact Real.exp_le_exp.mp (h2.trans h1)

/-- The best scale: `t x ≤ (t A + B)² / κ` for every `t > 0` gives `x ≤ 4 A B / κ`. -/
private lemma le_four_mul_of_forall_scale {x A B : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → t * x ≤ (t * A + B) ^ 2 / κ) : x ≤ 4 * A * B / κ := by
  have hstep : ∀ ε : ℝ, 0 < ε → x ≤ 4 * (A + ε) * (B + ε) / κ := by
    intro ε hε
    have hAe : 0 < A + ε := by linarith
    have hBe : 0 < B + ε := by linarith
    have h1 := h ((B + ε) / (A + ε)) (div_pos hBe hAe)
    have h2 : (B + ε) / (A + ε) * A + B ≤ 2 * (B + ε) := by
      have h3 : (B + ε) / (A + ε) * A ≤ B + ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hAe]
        exact mul_le_mul_of_nonneg_left (by linarith) hBe.le
      linarith
    have h0 : 0 ≤ (B + ε) / (A + ε) * A + B :=
      add_nonneg (mul_nonneg (div_pos hBe hAe).le hA) hB
    have h4 := h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h2 2) hκ.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ hAe] at h4
    have h5 : (2 * (B + ε)) ^ 2 / κ * (A + ε) =
        (B + ε) * (4 * (A + ε) * (B + ε) / κ) := by ring
    rw [h5] at h4
    exact le_of_mul_le_mul_left h4 hBe
  have hc : Continuous fun ε : ℝ ↦ 4 * (A + ε) * (B + ε) / κ :=
    ((continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add continuous_id)).div_const κ
  have hT : Tendsto (fun ε : ℝ ↦ 4 * (A + ε) * (B + ε) / κ) (𝓝[>] 0)
      (𝓝 (4 * (A + 0) * (B + 0) / κ)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at hT
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun ε hε ↦ hstep ε hε)

/-- **(2) `abs_boxMean_perturbed_sub_le`.** THE COMPARISON WITH ONLY THE REFERENCE CONVEX. For a
    continuous `P` with the modulus `κ > 0` and continuous Lipschitz `f` and `h`, `P + h` convex
    or not: the means of `f` under `P + h` and under `P` differ by at most `4 L_f L_h / κ`. -/
theorem abs_boxMean_perturbed_sub_le (hlt : a < b) (hκ : 0 < κ) {Lf Lh : ℝ} (hLf : 0 ≤ Lf)
    (hLh : 0 ≤ Lh) {P h f : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hh : Continuous h)
    (hf : Continuous f) (hmid : MidConvexOn D a b P κ) (hfL : LipOnIccBox D a b f Lf)
    (hhL : LipOnIccBox D a b h Lh) :
    |boxProbExpect D a b (fun x ↦ P x + h x) f - boxProbExpect D a b P f| ≤
      4 * Lf * Lh / κ := by
  have key := mul_boxMean_perturbed_sub_le hlt hκ hLf hLh hP hh hf hmid hfL hhL
  rw [abs_le]
  constructor
  · have h1 : -(boxProbExpect D a b (fun x ↦ P x + h x) f - boxProbExpect D a b P f) ≤
        4 * Lf * Lh / κ :=
      le_four_mul_of_forall_scale hκ hLf hLh fun t ht ↦ by
        have h := key (-t)
        rw [abs_neg, abs_of_pos ht] at h
        linarith
    linarith
  · exact le_four_mul_of_forall_scale hκ hLf hLh fun t ht ↦ by
      have h := key t
      rw [abs_of_pos ht] at h
      exact h

/-- **(3) `boxFreeEnergy_perturbed_bounds`.** THE FREE ENERGY OF THE PERTURBED POTENTIAL lies
    between `mean_P h - L_h² / κ` and `mean_P h` above that of the reference. -/
theorem boxFreeEnergy_perturbed_bounds (hlt : a < b) (hκ : 0 < κ) {Lh : ℝ} (hLh : 0 ≤ Lh)
    {P h : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hh : Continuous h)
    (hmid : MidConvexOn D a b P κ) (hhL : LipOnIccBox D a b h Lh) :
    boxProbExpect D a b P h - Lh ^ 2 / κ ≤
        boxFreeEnergy D a b (fun x ↦ P x + h x) - boxFreeEnergy D a b P ∧
      boxFreeEnergy D a b (fun x ↦ P x + h x) - boxFreeEnergy D a b P ≤
        boxProbExpect D a b P h := by
  have hQ : Continuous fun x : Fin D → ℝ ↦ P x + h x := hP.add hh
  constructor
  · obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b P h := ⟨_, rfl⟩
    have h1 := boxMean_exp_centred_le hlt hκ hLh hP hh hmid hhL (-1)
    rw [← hm] at h1 ⊢
    have e3 : Lh ^ 2 * (-1) ^ 2 / κ = Lh ^ 2 / κ := by ring
    rw [e3] at h1
    have hZ := boxPartition_pos hlt hP
    have hZ' := boxPartition_pos hlt hQ
    have hec : Continuous fun x : Fin D → ℝ ↦ Real.exp (-1 * (h x - m)) :=
      Real.continuous_exp.comp (continuous_const.mul (hh.sub continuous_const))
    have e : (fun x : Fin D → ℝ ↦ Real.exp (-h x)) =
        fun x ↦ Real.exp (-m) * Real.exp (-1 * (h x - m)) := by
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : boxProbExpect D a b P (fun x ↦ Real.exp (-h x)) ≤
        Real.exp (-m + Lh ^ 2 / κ) := by
      rw [e, boxProbExpect_const_mul hP hec (Real.exp (-m)), Real.exp_add]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hq : boxProbExpect D a b P (fun x ↦ Real.exp (-h x)) =
        boxIterIntegral D a b (fun x ↦ Real.exp (-(P x + h x))) /
          boxIterIntegral D a b (fun x ↦ Real.exp (-P x)) := by
      have e2 : (fun x : Fin D → ℝ ↦ Real.exp (-h x) * Real.exp (-P x)) =
          fun x ↦ Real.exp (-(P x + h x)) := by
        funext x
        have e0 : -(P x + h x) = -h x + -P x := by ring
        rw [e0, Real.exp_add]
      unfold boxProbExpect
      rw [e2]
    rw [hq] at h2
    have h3 := Real.log_le_log (div_pos hZ' hZ) h2
    rw [Real.log_exp, Real.log_div hZ'.ne' hZ.ne'] at h3
    unfold boxFreeEnergy
    linarith
  · have h1 := boxFreeEnergy_sub_le hlt hP hQ
    have e : (fun x : Fin D → ℝ ↦ P x + h x - P x) = h := by
      funext x
      ring
    rw [e] at h1
    exact h1

/-- **(3) `abs_boxFreeEnergy_fourPoint_le`.** THE MIXED DIFFERENCE OF THE FREE ENERGIES of a
    reference with two perturbations is at most `(L₁ + L₂)² / κ`. -/
theorem abs_boxFreeEnergy_fourPoint_le (hlt : a < b) (hκ : 0 < κ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁)
    (hL₂ : 0 ≤ L₂) {P h₁ h₂ : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hh₁ : Continuous h₁)
    (hh₂ : Continuous h₂) (hmid : MidConvexOn D a b P κ) (hhL₁ : LipOnIccBox D a b h₁ L₁)
    (hhL₂ : LipOnIccBox D a b h₂ L₂) :
    |boxFreeEnergy D a b (fun x ↦ P x + (h₁ x + h₂ x)) -
        boxFreeEnergy D a b (fun x ↦ P x + h₁ x) -
        boxFreeEnergy D a b (fun x ↦ P x + h₂ x) + boxFreeEnergy D a b P| ≤
      (L₁ + L₂) ^ 2 / κ := by
  have b1 := boxFreeEnergy_perturbed_bounds hlt hκ hL₁ hP hh₁ hmid hhL₁
  have b2 := boxFreeEnergy_perturbed_bounds hlt hκ hL₂ hP hh₂ hmid hhL₂
  have b3 := boxFreeEnergy_perturbed_bounds (h := fun x ↦ h₁ x + h₂ x) hlt hκ
    (add_nonneg hL₁ hL₂) hP (hh₁.add hh₂) hmid (hhL₁.add hhL₂)
  have hm : boxProbExpect D a b P (fun x ↦ h₁ x + h₂ x) =
      boxProbExpect D a b P h₁ + boxProbExpect D a b P h₂ := boxProbExpect_add hP hh₁ hh₂
  rw [hm] at b3
  have hsq : L₁ ^ 2 / κ + L₂ ^ 2 / κ ≤ (L₁ + L₂) ^ 2 / κ := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    have h12 := mul_nonneg hL₁ hL₂
    have e : (L₁ + L₂) ^ 2 = L₁ ^ 2 + L₂ ^ 2 + 2 * (L₁ * L₂) := by ring
    linarith
  rw [abs_le]
  constructor
  · linarith [b1.2, b2.2, b3.1]
  · linarith [b1.1, b2.1, b3.2]

/-! ## Section 2. Two blocks of coordinates -/

/-- The points of two boxes form a point of the box of all coordinates. -/
private lemma append_mem {D₁ D₂ : ℕ} {y : Fin D₁ → ℝ} {x : Fin D₂ → ℝ}
    (hy : ∀ j, y j ∈ Set.Icc a b) (hx : ∀ i, x i ∈ Set.Icc a b) (k : Fin (D₁ + D₂)) :
    Fin.append y x k ∈ Set.Icc a b := by
  induction k using Fin.addCases with
  | left j => rw [Fin.append_left]; exact hy j
  | right i => rw [Fin.append_right]; exact hx i

/-- The square of the distance of two points in two blocks. -/
private lemma sum_append_sub_sq {D₁ D₂ : ℕ} (y y' : Fin D₁ → ℝ) (x x' : Fin D₂ → ℝ) :
    ∑ k : Fin (D₁ + D₂), (Fin.append y x k - Fin.append y' x' k) ^ 2 =
      ∑ j : Fin D₁, (y j - y' j) ^ 2 + ∑ i : Fin D₂, (x i - x' i) ^ 2 := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **(4) `midConvexOn_slice_right`.** THE REFERENCE KEEPS ITS MODULUS on the inner block at every
    value of the outer one. -/
theorem midConvexOn_slice_right {D₁ D₂ : ℕ} {W : (Fin (D₁ + D₂) → ℝ) → ℝ}
    (hW : MidConvexOn (D₁ + D₂) a b W κ) {y : Fin D₁ → ℝ} (hy : ∀ j, y j ∈ Set.Icc a b) :
    MidConvexOn D₂ a b (fun x ↦ W (Fin.append y x)) κ := by
  intro x x' hx hx'
  have h := hW (Fin.append y x) (Fin.append y x') (append_mem hy hx) (append_mem hy hx')
  have e1 : (fun k : Fin (D₁ + D₂) ↦ (Fin.append y x k + Fin.append y x' k) / 2) =
      Fin.append y (fun i ↦ (x i + x' i) / 2) := by
    funext k
    induction k using Fin.addCases with
    | left j => simp only [Fin.append_left]; ring
    | right i => simp only [Fin.append_right]
  have e2 : ∑ j : Fin D₁, (y j - y j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [sub_self, zero_pow two_ne_zero]
  rw [e1, sum_append_sub_sq, e2, zero_add] at h
  exact h

/-- A mean of a function bounded by `c` on the box is bounded by `c`. -/
private lemma abs_boxMean_le {D : ℕ} (hlt : a < b) {W φ : (Fin D → ℝ) → ℝ} {c : ℝ}
    (hW : Continuous W) (hφ : Continuous φ)
    (h : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |φ x| ≤ c) :
    |boxProbExpect D a b W φ| ≤ c := by
  rw [abs_le]
  constructor
  · have h1 := boxProbExpect_mono hlt hW (φ := fun _ ↦ -c) continuous_const hφ
      fun x hx ↦ (abs_le.mp (h x hx)).1
    rw [boxProbExpect_const hlt hW] at h1
    exact h1
  · have h1 := boxProbExpect_mono hlt hW (ψ := fun _ ↦ c) hφ continuous_const
      fun x hx ↦ (abs_le.mp (h x hx)).2
    rw [boxProbExpect_const hlt hW] at h1
    exact h1

/-- The conditional mean of a function of both blocks is continuous in the outer block. -/
theorem continuous_boxMean_slice {D₁ D₂ : ℕ} (hlt : a < b) {W g : (Fin (D₁ + D₂) → ℝ) → ℝ}
    (hW : Continuous W) (hg : Continuous g) :
    Continuous fun y : Fin D₁ → ℝ ↦
      boxProbExpect D₂ a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x)) := by
  have hc := continuous_append_pair D₁ D₂
  have hjd : Continuous fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) ↦
      Real.exp (-W (Fin.append p.1 p.2)) := Real.continuous_exp.comp (hW.comp hc).neg
  have hjn : Continuous fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) ↦
      g (Fin.append p.1 p.2) * Real.exp (-W (Fin.append p.1 p.2)) := (hg.comp hc).mul hjd
  have hn := continuous_boxIterIntegral_parameter D₂ a b
    (F := fun y x ↦ g (Fin.append y x) * Real.exp (-W (Fin.append y x))) hjn
  have hd := continuous_boxIterIntegral_parameter D₂ a b
    (F := fun y x ↦ Real.exp (-W (Fin.append y x))) hjd
  exact hn.div hd fun y ↦ (boxPartition_pos hlt
    ((hW.comp hc).comp ((continuous_const (y := y)).prodMk continuous_id))).ne'

/-- **(4) `abs_boxMean_perturbed_sub_le_of_two_blocks`.** TWO BLOCKS. The coordinates are an outer
    block `y` and an inner block `x`; the reference `W` has the modulus `κ > 0`; the pickup `g`
    has the constant `L_g` in `x`, the perturbation `h` the constant `L_I` in `x` and `L_h` on
    the whole box; the conditional mean of `g` under the reference is Lipschitz in `y` with the
    constant `ε`. Then the means of `g` under `W + h` and under `W` differ by at most
    `4 L_g L_I / κ + 4 ε L_h / κ`: the forces of `h` in the outer block enter with the faded
    constant alone. -/
theorem abs_boxMean_perturbed_sub_le_of_two_blocks {D₁ D₂ : ℕ} (hlt : a < b) (hκ : 0 < κ)
    {Lg LI Lh ε : ℝ} (hLg : 0 ≤ Lg) (hLI : 0 ≤ LI) (hLh : 0 ≤ Lh) (hε : 0 ≤ ε)
    {W h g : (Fin (D₁ + D₂) → ℝ) → ℝ} (hW : Continuous W) (hh : Continuous h)
    (hg : Continuous g) (hmid : MidConvexOn (D₁ + D₂) a b W κ)
    (hgx : ∀ y : Fin D₁ → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      LipOnIccBox D₂ a b (fun x ↦ g (Fin.append y x)) Lg)
    (hhx : ∀ y : Fin D₁ → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      LipOnIccBox D₂ a b (fun x ↦ h (Fin.append y x)) LI)
    (hhL : LipOnIccBox (D₁ + D₂) a b h Lh)
    (hgy : LipOnIccBox D₁ a b (fun y ↦ boxProbExpect D₂ a b (fun x ↦ W (Fin.append y x))
      (fun x ↦ g (Fin.append y x))) ε) :
    |boxProbExpect (D₁ + D₂) a b (fun z ↦ W z + h z) g -
        boxProbExpect (D₁ + D₂) a b W g| ≤ 4 * Lg * LI / κ + 4 * ε * Lh / κ := by
  have hc := continuous_append_pair D₁ D₂
  have hW' : Continuous fun z : Fin (D₁ + D₂) → ℝ ↦ W z + h z := hW.add hh
  have hslice : ∀ {φ : (Fin (D₁ + D₂) → ℝ) → ℝ}, Continuous φ → ∀ y : Fin D₁ → ℝ,
      Continuous fun x : Fin D₂ → ℝ ↦ φ (Fin.append y x) := fun hφ y ↦
    (hφ.comp hc).comp ((continuous_const (y := y)).prodMk continuous_id)
  -- the conditional mean under the reference, as a function of the outer block
  obtain ⟨f, hf⟩ : ∃ f : (Fin D₁ → ℝ) → ℝ, f = fun y ↦
      boxProbExpect D₂ a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x)) :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_boxMean_slice hlt hW hg
  have hπ : Continuous fun z : Fin (D₁ + D₂) → ℝ ↦ fun j : Fin D₁ ↦ z (Fin.castAdd D₂ j) :=
    continuous_pi fun j ↦ continuous_apply _
  have hGc : Continuous fun z : Fin (D₁ + D₂) → ℝ ↦ f fun j ↦ z (Fin.castAdd D₂ j) :=
    hfc.comp hπ
  have hGapp : ∀ (y : Fin D₁ → ℝ) (x : Fin D₂ → ℝ),
      (f fun j ↦ Fin.append y x (Fin.castAdd D₂ j)) = f y := fun y x ↦ by
    congr 1
    funext j
    exact Fin.append_left y x j
  -- the tower under the two potentials
  have hT0 : boxProbExpect (D₁ + D₂) a b W g =
      boxProbExpect (D₁ + D₂) a b W (fun z ↦ f fun j ↦ z (Fin.castAdd D₂ j)) := by
    have h1 := (boxProbExpect_param_total_variance hlt D₁ D₂ hW hg).1
    have h2 := (boxProbExpect_param_total_variance hlt D₁ D₂ hW hGc).1
    rw [← h1, ← h2]
    congr 1
    funext y
    simp only [hGapp]
    rw [boxProbExpect_const hlt (hslice hW y), hf]
  have hM : Continuous fun y : Fin D₁ → ℝ ↦
      boxFreeEnergy D₂ a b (fun x ↦ W (Fin.append y x) + h (Fin.append y x)) := by
    have hE := continuous_fibreFreeEnergy (a := a) (b := b) hlt
      (A := fun y x ↦ W (Fin.append y x) + h (Fin.append y x)) (E₀ := fun _ ↦ 0)
      (hW'.comp hc) continuous_const
    simp only [add_zero] at hE
    exact hE
  have hS1 : |boxProbExpect (D₁ + D₂) a b (fun z ↦ W z + h z) g -
      boxProbExpect (D₁ + D₂) a b (fun z ↦ W z + h z)
        (fun z ↦ f fun j ↦ z (Fin.castAdd D₂ j))| ≤ 4 * Lg * LI / κ := by
    have h1 := (boxProbExpect_param_total_variance hlt D₁ D₂ hW' hg).1
    have h2 := (boxProbExpect_param_total_variance hlt D₁ D₂ hW' hGc).1
    have h3 : (fun y : Fin D₁ → ℝ ↦ boxProbExpect D₂ a b
        (fun x ↦ W (Fin.append y x) + h (Fin.append y x))
        (fun x ↦ f fun j ↦ Fin.append y x (Fin.castAdd D₂ j))) = f := by
      funext y
      simp only [hGapp]
      exact boxProbExpect_const hlt (hslice hW' y) _
    rw [← h1, ← h2, h3, ← boxProbExpect_sub hM (continuous_boxMean_slice hlt hW' hg) hfc]
    refine abs_boxMean_le hlt hM ((continuous_boxMean_slice hlt hW' hg).sub hfc) fun y hy ↦ ?_
    rw [hf]
    exact abs_boxMean_perturbed_sub_le hlt hκ hLg hLI (hslice hW y) (hslice hh y) (hslice hg y)
      (midConvexOn_slice_right hmid hy) (hgx y hy) (hhx y hy)
  have hGL : LipOnIccBox (D₁ + D₂) a b (fun z ↦ f fun j ↦ z (Fin.castAdd D₂ j)) ε := by
    intro z z' hz hz'
    have h1 := hgy (fun j ↦ z (Fin.castAdd D₂ j)) (fun j ↦ z' (Fin.castAdd D₂ j))
      (fun j ↦ hz _) (fun j ↦ hz' _)
    have h2 : ∑ j : Fin D₁, (z (Fin.castAdd D₂ j) - z' (Fin.castAdd D₂ j)) ^ 2 ≤
        ∑ k : Fin (D₁ + D₂), (z k - z' k) ^ 2 := by
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [hf]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hε)
  have hS2 := abs_boxMean_perturbed_sub_le hlt hκ hε hLh hW hh hGc hmid hGL hhL
  rw [hT0]
  exact (abs_sub_le _ _ _).trans (add_le_add hS1 hS2)

/-! ## Section 3. Nested regions: two towers of conditional means -/

/-- The mean of a function bounded by `ψ` in absolute value is bounded by the mean of `ψ`. -/
private lemma abs_E_le_of_abs_le {Ω : Type*} (T : ClassCondExpectTower Ω) (n : ℕ)
    {φ ψ : Ω → ℝ} (hφ : T.Adm φ) (hψ : T.Adm ψ) (hle : ∀ x, |φ x| ≤ ψ x) (x : Ω) :
    |T.E n φ x| ≤ T.E n ψ x := by
  rw [abs_le]
  constructor
  · have h1 := T.E_mono n (T.adm_smul (-1) hψ) hφ
      (fun y ↦ by linarith [(abs_le.mp (hle y)).1]) x
    rw [T.E_smul n (-1) hψ x] at h1
    linarith
  · exact T.E_mono n hφ hψ (fun y ↦ (abs_le.mp (hle y)).2) x

/-- **(5) `abs_E_sub_E_le_of_two_towers`.** NESTED REGIONS. `T` and the reference `R` are two
    towers of conditional means over the same regions `0, 1, …, n`, with one class of admissible
    functions. If over the region `0` the two means of `f` differ by at most `d 0`, and over the
    region `k + 1` the two means of the function `R_k f` (the mean of `f` over the region `k`
    under the reference) differ by at most `d (k + 1)`, then over the region `n` the means of `f`
    differ at `x` by at most the sum of the means under `T` of `d 0, …, d n`, when `T` leaves
    `R_n f`, a function of the outside of the region `n`, unchanged at `x`. -/
theorem abs_E_sub_E_le_of_two_towers {Ω : Type*} (T R : ClassCondExpectTower Ω)
    (hTR : ∀ f, R.Adm f → T.Adm f) {f : Ω → ℝ} (hf : R.Adm f) (n : ℕ) {d : ℕ → Ω → ℝ}
    (hd : ∀ k, T.Adm (d k)) (h0 : ∀ y, |T.E 0 f y - R.E 0 f y| ≤ d 0 y)
    (hstep : ∀ k, k < n → ∀ y,
      |T.E (k + 1) (R.E k f) y - R.E (k + 1) (R.E k f) y| ≤ d (k + 1) y)
    (x : Ω) (hfix : T.E n (R.E n f) x = R.E n f x) :
    |T.E n f x - R.E n f x| ≤ ∑ k ∈ Finset.range (n + 1), T.E n (d k) x := by
  have hRk : ∀ k, T.Adm (R.E k f) := fun k ↦ hTR _ (R.adm_E k hf)
  have hR1 : ∀ k, R.E (k + 1) (R.E k f) = R.E (k + 1) f := fun k ↦
    funext fun y ↦ R.E_tower (Nat.le_succ k) hf y
  have hb0 : |T.E n f x - T.E n (R.E 0 f) x| ≤ T.E n (d 0) x := by
    have h1 := abs_E_le_of_abs_le T n (T.adm_sub (T.adm_E 0 (hTR f hf)) (hRk 0)) (hd 0) h0 x
    rw [T.E_sub n (T.adm_E 0 (hTR f hf)) (hRk 0) x, T.E_tower (Nat.zero_le n) (hTR f hf) x] at h1
    exact h1
  have hbk : ∀ k, k < n →
      |T.E n (R.E k f) x - T.E n (R.E (k + 1) f) x| ≤ T.E n (d (k + 1)) x := by
    intro k hk
    have h1 := abs_E_le_of_abs_le T n
      (T.adm_sub (T.adm_E (k + 1) (hRk k)) (hTR _ (R.adm_E (k + 1) (R.adm_E k hf))))
      (hd (k + 1)) (hstep k hk) x
    rw [T.E_sub n (T.adm_E (k + 1) (hRk k)) (hTR _ (R.adm_E (k + 1) (R.adm_E k hf))) x,
      T.E_tower hk (hRk k) x, hR1 k] at h1
    exact h1
  have hsum : ∀ j, j ≤ n → |T.E n f x - T.E n (R.E j f) x| ≤
      ∑ k ∈ Finset.range (j + 1), T.E n (d k) x := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [zero_add, Finset.sum_range_one]
      exact hb0
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ]
      exact (abs_sub_le _ _ _).trans (add_le_add (ih (by omega)) (hbk j (by omega)))
  have h1 := hsum n le_rfl
  rw [hfix] at h1
  exact h1

end

end Aperanton.MeanWithOnlyTheReferenceConvex4D
