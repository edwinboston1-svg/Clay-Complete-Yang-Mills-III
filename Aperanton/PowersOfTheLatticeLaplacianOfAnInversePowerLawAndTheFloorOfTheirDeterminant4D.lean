/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# Powers of the lattice Laplacian of an inverse power law, and the floor of their determinant

Namespace `Aperanton.LatticeLaplacianPowers4D`.

The scalar channel of the lattice theory has a two-point function close to `|z|^(-8)` at short
distances. Here the fields made from one such field by the powers of the lattice Laplacian are shown
to be independent, in any number: the matrix of their pairings with test functions at different
distances has a determinant that stays away from zero, uniformly in the lattice spacing.

## What it proves

1. `stepLap h u z`: the sum of the second differences of `u` along the four axes with the step `h`,
   the lattice Laplacian without its factor `h⁻²`. `tendsto_of_laplacian`: for a smooth function
   its `j`-th power divided by `h^(2j)` tends to the `j`-th power of the Laplacian, jointly in the
   step and in the point.
2. `laplacian_invPow`: in four dimensions `Δ |z|^(-2n) = 4 n (n - 1) |z|^(-2n - 2)`.
   `tendsto_invPow`: hence the `j`-th power of the second difference sum of `|z|^(-2n)`, divided by
   `h^(2j)`, tends to `lapConst n j · |z|^(-2(n + j))`, and the constant is positive for `n ≥ 2`
   (`lapConst_pos`).
3. `exists_bound`, `iterate_eq_zero`: for a smooth function with compact support the powers are
   bounded by a constant times `h^(2j)`, at every step, and their supports grow by `j h`.
4. `integral_stepLap_mul`, `integral_iterate_mul`: SUMMATION BY PARTS on pairs of points: the second
   differences pass from the test function at the first point to the bounded measurable function
   `S` of the two points (`pairLap`).
5. `det_limitMatrix_ne_zero`: the matrix of the limits, the powers `i < D` of the Laplacian of
   `|z|^(-8)` at the distances `1, ..., D` on one axis, is invertible: up to factors of its rows and
   columns it is the Vandermonde matrix of the inverse squares of the distances.
6. `exists_det_floor`: THE FLOOR OF THE DETERMINANT. In every dimension `D` there is a radius `δ`
   such that for nonnegative test functions `F` within `δ` of the origin and `G j` within `δ` of the
   point at the distance `j + 1` on the axis there are `ε`, `h₁`, `v > 0` with: for every step
   `h < h₁` and every bounded measurable function `S` of two points within `ε` of
   `|x₁ - x₀|^(-8)` near these points, the determinant of the pairings of `S` with
   `h^(-2i) (stepLap h)^i F` and `G j` is at least `v` in absolute value.

## The constants at the values the hypotheses force

`δ ≤ 1/16`, so that the points of the pairs stay at the distance at least `1/2`; `v` is half the
determinant of the limit matrix times the product of the integrals of `F` and `G j`; `ε` is the
smallest of the numbers `η I_j / 2` over the bounds of the pairings, `η` the radius within which the
determinant keeps half its size. No constant depends on the step.

## The controls

`|z|^(-2)` is harmonic in four dimensions (`n = 1` in 2), and there the floor fails: the constant
of 2 vanishes for `n = 1` and is positive from `n = 2` on. With `n` in the place of `n - 1` the
formula of 2 is false: that is the forged claim. `S` is any bounded measurable function near the
law; a correlation function of a lattice field, constant on the cells, is one.

## The field it works towards

The independent families of channels in the third premise of the end theorems of SU(2)
(`ChannelFamiliesOfTheTowerAtTheLatticeHyp`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace Aperanton.LatticeLaplacianPowers4D

/-! ## Section 1. Second differences along the axes, and their powers -/

/-- The unit vector of an axis. -/
def axisVec (μ : Fin 4) : Fin 4 → ℝ := Pi.single μ 1

/-- The unit vector of an axis has norm one. -/
theorem norm_axisVec (μ : Fin 4) : ‖axisVec μ‖ = 1 := by
  unfold axisVec
  rw [Pi.norm_single, norm_one]

/-- The distance of a point from its shift along an axis. -/
theorem dist_add_axis (z : Fin 4 → ℝ) (t : ℝ) (μ : Fin 4) :
    dist (z + t • axisVec μ) z = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs]

/-- The distance of a point from its shift back along an axis. -/
theorem dist_sub_axis (z : Fin 4 → ℝ) (t : ℝ) (μ : Fin 4) :
    dist (z - t • axisVec μ) z = |t| := by
  rw [sub_eq_add_neg, ← neg_smul, dist_add_axis, abs_neg]

/-- **THE SUM OF THE SECOND DIFFERENCES** of a function along the four axes, with the step `h`. -/
def stepLap (h : ℝ) (u : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ :=
  fun z ↦ ∑ μ : Fin 4, (u (z + h • axisVec μ) + u (z - h • axisVec μ) - 2 * u z)

/-- The derivative of a function along an axis. -/
def axisDeriv (μ : Fin 4) (u : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ :=
  fun z ↦ fderiv ℝ u z (axisVec μ)

/-- The powers of the second difference sum are additive. -/
theorem stepLap_iterate_sum {ι : Type*} (s : Finset ι) (h : ℝ) (j : ℕ)
    (w : ι → (Fin 4 → ℝ) → ℝ) :
    (stepLap h)^[j] (fun z ↦ ∑ i ∈ s, w i z) = fun z ↦ ∑ i ∈ s, (stepLap h)^[j] (w i) z := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext z
      simp only [Function.iterate_succ_apply']
      unfold stepLap
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- The powers of the second difference sum commute with the multiplication by a number. -/
theorem stepLap_iterate_const_mul (c h : ℝ) (j : ℕ) (u : (Fin 4 → ℝ) → ℝ) :
    (stepLap h)^[j] (fun z ↦ c * u z) = fun z ↦ c * (stepLap h)^[j] u z := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext z
      simp only [Function.iterate_succ_apply']
      unfold stepLap
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- A closed ball around a point near `z` lies in a ball around `z` with one step more. -/
theorem closedBall_step {z y : Fin 4 → ℝ} {h : ℝ} (j : ℕ) (hy : dist y z ≤ |h|) :
    closedBall y (j * |h|) ⊆ closedBall z ((j + 1 : ℕ) * |h|) := by
  refine closedBall_subset_closedBall' ?_
  push_cast
  linarith

/-- The centre lies in the ball of the reach. -/
theorem mem_reach (z : Fin 4 → ℝ) (h : ℝ) (j : ℕ) : z ∈ closedBall z (j * |h|) :=
  mem_closedBall_self (mul_nonneg j.cast_nonneg (abs_nonneg h))

/-- The `j`-th power of the second difference sum at `z` reads the function in the ball of radius
`j |h|` around `z`. -/
theorem stepLap_iterate_congr {U : Set (Fin 4 → ℝ)} {u v : (Fin 4 → ℝ) → ℝ} (huv : EqOn u v U)
    (h : ℝ) (j : ℕ) : ∀ z : Fin 4 → ℝ, closedBall z (j * |h|) ⊆ U →
      (stepLap h)^[j] u z = (stepLap h)^[j] v z := by
  induction j with
  | zero => exact fun z hz ↦ huv (hz (mem_reach z h 0))
  | succ j ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      unfold stepLap
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have h1 := ih (z + h • axisVec μ)
        ((closedBall_step j (dist_add_axis z h μ).le).trans hz)
      have h2 := ih (z - h • axisVec μ)
        ((closedBall_step j (dist_sub_axis z h μ).le).trans hz)
      have h3 := ih z ((closedBall_step j ((dist_self z).le.trans (abs_nonneg h))).trans hz)
      unfold stepLap at h1 h2 h3
      rw [h1, h2, h3]

/-- The line through a point along an axis has the unit vector as its derivative. -/
theorem hasDerivAt_line (z : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z + s • axisVec μ) (axisVec μ) t := by
  have h := ((hasDerivAt_id t).smul_const (axisVec μ)).const_add z
  rwa [one_smul] at h

/-- **THE DERIVATIVE ALONG AN AXIS PASSES THROUGH THE POWERS OF THE SECOND DIFFERENCE SUM.** -/
theorem hasDerivAt_stepLap_iterate {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {u : (Fin 4 → ℝ) → ℝ} (hu : DifferentiableOn ℝ u U) (μ : Fin 4) (h : ℝ) (j : ℕ) :
    ∀ (z : Fin 4 → ℝ) (t : ℝ), closedBall (z + t • axisVec μ) (j * |h|) ⊆ U →
      HasDerivAt (fun s : ℝ ↦ (stepLap h)^[j] u (z + s • axisVec μ))
        ((stepLap h)^[j] (axisDeriv μ u) (z + t • axisVec μ)) t := by
  induction j with
  | zero =>
      intro z t hz
      have hmem : z + t • axisVec μ ∈ U := hz (mem_reach _ h 0)
      exact ((hu _ hmem).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_line z μ t)
  | succ j ih =>
      intro z t hz
      have e1 : ∀ (ν : Fin 4) (s : ℝ),
          z + s • axisVec μ + h • axisVec ν = z + h • axisVec ν + s • axisVec μ :=
        fun ν s ↦ add_right_comm _ _ _
      have e2 : ∀ (ν : Fin 4) (s : ℝ),
          z + s • axisVec μ - h • axisVec ν = z - h • axisVec ν + s • axisVec μ :=
        fun ν s ↦ by abel
      simp only [Function.iterate_succ_apply']
      unfold stepLap
      refine HasDerivAt.fun_sum fun ν _ ↦ ?_
      have h1 := ih (z + h • axisVec ν) t (by
        rw [← e1 ν t]
        exact (closedBall_step j (dist_add_axis _ h ν).le).trans hz)
      have h2 := ih (z - h • axisVec ν) t (by
        rw [← e2 ν t]
        exact (closedBall_step j (dist_sub_axis _ h ν).le).trans hz)
      have h3 := ih z t ((closedBall_step j ((dist_self _).le.trans (abs_nonneg h))).trans hz)
      unfold stepLap at h1 h2 h3
      simp only [e1, e2]
      exact (h1.add h2).sub (h3.const_mul 2)

/-- **A SECOND DIFFERENCE IS THE SECOND DERIVATIVE AT A POINT BETWEEN**, times the square of the
step. -/
theorem exists_second_difference {ψ ψ₁ ψ₂ : ℝ → ℝ} {h : ℝ}
    (h1 : ∀ t, |t| ≤ |h| → HasDerivAt ψ (ψ₁ t) t)
    (h2 : ∀ t, |t| ≤ |h| → HasDerivAt ψ₁ (ψ₂ t) t) :
    ∃ s, |s| ≤ |h| ∧ ψ h + ψ (-h) - 2 * ψ 0 = h ^ 2 * ψ₂ s := by
  rcases eq_or_ne h 0 with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    rw [h0]
    ring_nf
  have hH : 0 < |h| := abs_pos.2 h0
  have hsym : ψ h + ψ (-h) = ψ |h| + ψ (-|h|) := by
    rcases abs_cases h with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]
    · rw [he, neg_neg, add_comm]
  let H := |h|
  have hin : ∀ {t : ℝ}, t ∈ Icc 0 H → |t| ≤ |h| ∧ |(-t)| ≤ |h| := by
    intro t ht
    rw [abs_neg, abs_of_nonneg ht.1]
    exact ⟨ht.2, ht.2⟩
  have hd : ∀ t ∈ Icc 0 H, HasDerivAt (fun s ↦ ψ s + ψ (-s)) (ψ₁ t - ψ₁ (-t)) t := by
    intro t ht
    have h3 := (h1 (-t) (hin ht).2).comp t (hasDerivAt_neg t)
    refine ((h1 t (hin ht).1).add h3).congr_deriv ?_
    ring
  obtain ⟨c, hc, hc'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun s : ℝ ↦ s ^ 2)
    (fun s ↦ 2 * s) hH (continuous_pow 2).continuousOn
    (fun t _ ↦ by simpa using hasDerivAt_pow 2 t) (fun s ↦ ψ s + ψ (-s))
    (fun t ↦ ψ₁ t - ψ₁ (-t))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
  have hcc : -c < c := by linarith [hc.1]
  have hin' : ∀ {t : ℝ}, t ∈ Icc (-c) c → |t| ≤ |h| := fun ht ↦
    (abs_le.2 ht).trans hc.2.le
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope ψ₁ ψ₂ hcc
    (fun t ht ↦ (h2 t (hin' ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ h2 t (hin' (Ioo_subset_Icc_self ht)))
  refine ⟨s, hin' (Ioo_subset_Icc_self hs), ?_⟩
  have h2c : c - -c ≠ 0 := by linarith [hc.1]
  rw [eq_div_iff h2c] at hs'
  have hc2 : (2 * c) ≠ 0 := by linarith [hc.1]
  refine mul_right_cancel₀ hc2 ?_
  rw [hsym]
  have hsq : H ^ 2 = h ^ 2 := sq_abs h
  simp only [neg_zero] at hc'
  rw [← hsq]
  linear_combination hc' - H ^ 2 * hs'

/-- **THE POWERS OF THE SECOND DIFFERENCE SUM, ONE STEP DOWN.** The power `j + 1` of a function that
is smooth on an open set, at a point whose ball of radius `(j + 1) |h|` lies in the set, is `h²`
times the sum over the axes of the powers `j` of the second derivatives, each at a point at a
distance at most `|h|`. -/
theorem exists_points {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (h : ℝ) (j : ℕ) (z : Fin 4 → ℝ) :
    ∃ ξ : Fin 4 → Fin 4 → ℝ, (∀ μ, dist (ξ μ) z ≤ |h|) ∧
      (closedBall z ((j + 1 : ℕ) * |h|) ⊆ U →
        (stepLap h)^[j + 1] u z =
          h ^ 2 * ∑ μ, (stepLap h)^[j] (axisDeriv μ (axisDeriv μ u)) (ξ μ)) := by
  by_cases hz : closedBall z ((j + 1 : ℕ) * |h|) ⊆ U
  · have hu0 : DifferentiableOn ℝ u U := hu.differentiableOn (by simp)
    have hu1 : ∀ μ, DifferentiableOn ℝ (axisDeriv μ u) U := fun μ ↦
      ((hu.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).differentiableOn
        (by simp)
    have hball : ∀ (μ : Fin 4) (t : ℝ), |t| ≤ |h| →
        closedBall (z + t • axisVec μ) (j * |h|) ⊆ U := fun μ t ht ↦
      (closedBall_step j ((dist_add_axis z t μ).le.trans ht)).trans hz
    have key : ∀ μ : Fin 4, ∃ s : ℝ, |s| ≤ |h| ∧
        (stepLap h)^[j] u (z + h • axisVec μ) + (stepLap h)^[j] u (z + (-h) • axisVec μ) -
          2 * (stepLap h)^[j] u (z + (0 : ℝ) • axisVec μ) =
        h ^ 2 * (stepLap h)^[j] (axisDeriv μ (axisDeriv μ u)) (z + s • axisVec μ) := fun μ ↦
      exists_second_difference
        (ψ := fun s ↦ (stepLap h)^[j] u (z + s • axisVec μ))
        (ψ₁ := fun s ↦ (stepLap h)^[j] (axisDeriv μ u) (z + s • axisVec μ))
        (ψ₂ := fun s ↦ (stepLap h)^[j] (axisDeriv μ (axisDeriv μ u)) (z + s • axisVec μ))
        (fun t ht ↦ hasDerivAt_stepLap_iterate hU hu0 μ h j z t (hball μ t ht))
        (fun t ht ↦ hasDerivAt_stepLap_iterate hU (hu1 μ) μ h j z t (hball μ t ht))
    choose s hs hs' using key
    refine ⟨fun μ ↦ z + s μ • axisVec μ, fun μ ↦ (dist_add_axis z (s μ) μ).le.trans (hs μ),
      fun _ ↦ ?_⟩
    rw [Function.iterate_succ_apply', Finset.mul_sum]
    unfold stepLap
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have h3 := hs' μ
    unfold stepLap at h3
    rwa [neg_smul, ← sub_eq_add_neg, zero_smul, add_zero] at h3
  · exact ⟨fun _ ↦ z, fun _ ↦ (dist_self z).le.trans (abs_nonneg h), fun h' ↦ absurd h' hz⟩

/-! ## Section 2. The limits of the scaled powers -/

/-- The steps that tend to zero through values other than zero, and the points that tend to
`z₀`. -/
def smallSteps (z₀ : Fin 4 → ℝ) : Filter (ℝ × (Fin 4 → ℝ)) := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 z₀

instance smallSteps_neBot (z₀ : Fin 4 → ℝ) : (smallSteps z₀).NeBot := by
  unfold smallSteps
  infer_instance

/-- The step tends to zero. -/
theorem tendsto_step (z₀ : Fin 4 → ℝ) :
    Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ |p.1|) (smallSteps z₀) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ p.1) (smallSteps z₀) (𝓝[≠] (0 : ℝ)) :=
    tendsto_fst
  have h2 := (h1.mono_right nhdsWithin_le_nhds).abs
  rwa [abs_zero] at h2

/-- The step is not zero. -/
theorem eventually_step_ne (z₀ : Fin 4 → ℝ) : ∀ᶠ p in smallSteps z₀, p.1 ≠ 0 := by
  have h1 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ p.1) (smallSteps z₀) (𝓝[≠] (0 : ℝ)) :=
    tendsto_fst
  exact h1.eventually self_mem_nhdsWithin

/-- Balls of a radius that tends to zero around points that tend to `z₀` lie in every
neighbourhood of `z₀`. -/
theorem eventually_reach {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {z₀ : Fin 4 → ℝ} (hz₀ : z₀ ∈ U)
    (j : ℕ) : ∀ᶠ p in smallSteps z₀, closedBall p.2 (j * |p.1|) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have h1 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ (j : ℝ) * |p.1|) (smallSteps z₀) (𝓝 0) := by
    simpa using (tendsto_step z₀).const_mul (j : ℝ)
  have h2 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2) (smallSteps z₀) (𝓝 z₀) := tendsto_snd
  filter_upwards [h1.eventually_lt_const (half_pos hε),
    h2.eventually (ball_mem_nhds z₀ (half_pos hε))] with p hp hp'
  refine Subset.trans (fun y hy ↦ ?_) hεU
  rw [mem_closedBall] at hy
  rw [mem_ball]
  linarith [dist_triangle y p.2 z₀]

/-- **THE LIMIT ONE POWER UP** is the sum of the limits of the second derivatives. -/
theorem tendsto_succ {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {z₀ : Fin 4 → ℝ} (hz₀ : z₀ ∈ U)
    (j : ℕ) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u U) {ℓ : Fin 4 → ℝ}
    (h : ∀ μ, Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦
      ((p.1 ^ 2) ^ j)⁻¹ * (stepLap p.1)^[j] (axisDeriv μ (axisDeriv μ u)) p.2)
      (smallSteps z₀) (𝓝 (ℓ μ))) :
    Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ ((p.1 ^ 2) ^ (j + 1))⁻¹ * (stepLap p.1)^[j + 1] u p.2)
      (smallSteps z₀) (𝓝 (∑ μ, ℓ μ)) := by
  choose ξ hξ hξ' using fun p : ℝ × (Fin 4 → ℝ) ↦ exists_points hU hu p.1 j p.2
  have hpt : ∀ μ, Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ (p.1, ξ p μ)) (smallSteps z₀)
      (smallSteps z₀) := by
    intro μ
    refine Tendsto.prodMk (tendsto_fst : Tendsto _ (smallSteps z₀) (𝓝[≠] (0 : ℝ))) ?_
    have h2 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2) (smallSteps z₀) (𝓝 z₀) := tendsto_snd
    refine h2.congr_dist ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) (tendsto_step z₀)
    rw [dist_comm]
    exact hξ p μ
  have hsum := tendsto_finsetSum Finset.univ fun μ _ ↦ (h μ).comp (hpt μ)
  refine hsum.congr' ?_
  filter_upwards [eventually_reach hU hz₀ (j + 1), eventually_step_ne z₀] with p hp hp0
  rw [hξ' p hp, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h3 : ((p.1 ^ 2) ^ (j + 1))⁻¹ * p.1 ^ 2 = ((p.1 ^ 2) ^ j)⁻¹ := by
    have h4 : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp0
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ h4, mul_one]
  rw [h3]
  rfl

/-- The scaled powers of a function that is smooth near a point have a limit there. -/
theorem exists_limit {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {z₀ : Fin 4 → ℝ} (hz₀ : z₀ ∈ U)
    (j : ℕ) : ∀ {u : (Fin 4 → ℝ) → ℝ}, ContDiffOn ℝ ∞ u U →
      ∃ ℓ : ℝ, Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ ((p.1 ^ 2) ^ j)⁻¹ * (stepLap p.1)^[j] u p.2)
        (smallSteps z₀) (𝓝 ℓ) := by
  induction j with
  | zero =>
      intro u hu
      refine ⟨u z₀, ?_⟩
      have h1 : ContinuousAt u z₀ := hu.continuousOn.continuousAt (hU.mem_nhds hz₀)
      have h2 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2) (smallSteps z₀) (𝓝 z₀) := tendsto_snd
      refine (h1.tendsto.comp h2).congr fun p ↦ ?_
      rw [pow_zero, inv_one, one_mul]
      rfl
  | succ j ih =>
      intro u hu
      have hu2 : ∀ μ, ContDiffOn ℝ ∞ (axisDeriv μ (axisDeriv μ u)) U := fun μ ↦
        (((hu.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
          contDiffOn_const).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
      choose ℓ hℓ using fun μ ↦ ih (hu2 μ)
      exact ⟨_, tendsto_succ hU hz₀ j hu hℓ⟩

/-- **THE LIMIT ONE POWER UP IS THE LIMIT OF THE LAPLACIAN.** -/
theorem tendsto_of_laplacian {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {z₀ : Fin 4 → ℝ}
    (hz₀ : z₀ ∈ U) (j : ℕ) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u U) {ℓ : ℝ}
    (h : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ ((p.1 ^ 2) ^ j)⁻¹ *
      (stepLap p.1)^[j] (fun z ↦ ∑ μ, axisDeriv μ (axisDeriv μ u) z) p.2)
      (smallSteps z₀) (𝓝 ℓ)) :
    Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ ((p.1 ^ 2) ^ (j + 1))⁻¹ * (stepLap p.1)^[j + 1] u p.2)
      (smallSteps z₀) (𝓝 ℓ) := by
  have hu2 : ∀ μ, ContDiffOn ℝ ∞ (axisDeriv μ (axisDeriv μ u)) U := fun μ ↦
    (((hu.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
      contDiffOn_const).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  choose ℓ' hℓ' using fun μ ↦ exists_limit hU hz₀ j (hu2 μ)
  have h1 := tendsto_finsetSum Finset.univ fun μ _ ↦ hℓ' μ
  have h2 : ∑ μ, ℓ' μ = ℓ := by
    refine tendsto_nhds_unique (h1.congr fun p ↦ ?_) h
    rw [stepLap_iterate_sum, Finset.mul_sum]
  rw [← h2]
  exact tendsto_succ hU hz₀ j hu hℓ'

/-! ## Section 3. The inverse powers of the distance -/

/-- The square of the Euclidean norm. -/
def normSq (z : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, z μ ^ 2

/-- **THE INVERSE POWER** `|z|^(-2n)` of the Euclidean norm. -/
def invPow (n : ℕ) (z : Fin 4 → ℝ) : ℝ := (normSq z ^ n)⁻¹

/-- The square of the norm is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ normSq := by
  unfold normSq
  fun_prop

/-- The points at which the norm is not zero form an open set. -/
theorem isOpen_ne : IsOpen {z : Fin 4 → ℝ | normSq z ≠ 0} :=
  isOpen_ne_fun contDiff_normSq.continuous continuous_const

/-- An inverse power is smooth away from the origin. -/
theorem contDiffOn_invPow (n : ℕ) : ContDiffOn ℝ ∞ (invPow n) {z | normSq z ≠ 0} := by
  unfold invPow
  exact ((contDiff_normSq.pow n).contDiffOn).inv fun z hz ↦ pow_ne_zero n hz

/-- The derivative of the square of the norm along an axis. -/
theorem hasDerivAt_normSq (z : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ normSq (z + s • axisVec μ)) (2 * z μ) 0 := by
  have h1 : ∀ ν : Fin 4, HasDerivAt (fun s : ℝ ↦ (z + s • axisVec μ) ν ^ 2)
      (if ν = μ then 2 * z μ else 0) 0 := by
    intro ν
    have h2 : HasDerivAt (fun s : ℝ ↦ (z + s • axisVec μ) ν) (axisVec μ ν) 0 :=
      (hasDerivAt_pi.1 (hasDerivAt_line z μ 0)) ν
    refine (h2.pow 2).congr_deriv ?_
    by_cases h : ν = μ
    · subst h
      simp [axisVec]
    · simp [axisVec, h]
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦ h1 ν
  unfold normSq
  simpa using h3

/-- The derivative of a function along an axis from the derivative along the line. -/
theorem axisDeriv_eq {u : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ} (hu : DifferentiableAt ℝ u z)
    {μ : Fin 4} {d : ℝ} (h : HasDerivAt (fun s : ℝ ↦ u (z + s • axisVec μ)) d 0) :
    axisDeriv μ u z = d := by
  have h1 : HasFDerivAt u (fderiv ℝ u z) (z + (0 : ℝ) • axisVec μ) := by
    rw [zero_smul, add_zero]
    exact hu.hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line z μ 0)).unique h

/-- **THE FIRST DERIVATIVE OF AN INVERSE POWER.** -/
theorem axisDeriv_invPow (n : ℕ) (μ : Fin 4) {z : Fin 4 → ℝ} (hz : normSq z ≠ 0) :
    axisDeriv μ (invPow n) z = -(2 * n) * (z μ * invPow (n + 1) z) := by
  refine axisDeriv_eq (((contDiffOn_invPow n).contDiffAt
    (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)) ?_
  have h1 := hasDerivAt_normSq z μ
  have h0 : normSq (z + (0 : ℝ) • axisVec μ) = normSq z := by rw [zero_smul, add_zero]
  have h2 := (h1.pow n).inv (by
    simp only [Pi.pow_apply]
    rw [h0]
    exact pow_ne_zero n hz)
  refine h2.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [h0]
  unfold invPow
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **THE SECOND DERIVATIVE OF AN INVERSE POWER.** -/
theorem axisDeriv_axisDeriv_invPow (n : ℕ) (μ : Fin 4) {z : Fin 4 → ℝ} (hz : normSq z ≠ 0) :
    axisDeriv μ (axisDeriv μ (invPow n)) z =
      -(2 * n) * invPow (n + 1) z + 4 * n * (n + 1) * (z μ ^ 2 * invPow (n + 2) z) := by
  have hev : axisDeriv μ (invPow n) =ᶠ[𝓝 z]
      fun y ↦ -(2 * n : ℝ) * (y μ * invPow (n + 1) y) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact axisDeriv_invPow n μ hy
  have h1 : axisDeriv μ (axisDeriv μ (invPow n)) z =
      axisDeriv μ (fun y ↦ -(2 * n : ℝ) * (y μ * invPow (n + 1) y)) z :=
    congrArg (fun T : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ T (axisVec μ)) hev.fderiv_eq
  have hd : DifferentiableAt ℝ (invPow (n + 1)) z :=
    ((contDiffOn_invPow (n + 1)).contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hp : HasDerivAt (fun s : ℝ ↦ invPow (n + 1) (z + s • axisVec μ))
      (axisDeriv μ (invPow (n + 1)) z) 0 := by
    have h2 : HasFDerivAt (invPow (n + 1)) (fderiv ℝ (invPow (n + 1)) z)
        (z + (0 : ℝ) • axisVec μ) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line z μ 0)
  have hc : HasDerivAt (fun s : ℝ ↦ (z + s • axisVec μ) μ) 1 0 := by
    have h2 := (hasDerivAt_pi.1 (hasDerivAt_line z μ 0)) μ
    simpa [axisVec] using h2
  have h0 : z + (0 : ℝ) • axisVec μ = z := by rw [zero_smul, add_zero]
  rw [h1]
  refine axisDeriv_eq ?_ ?_
  · exact (((differentiableAt_apply μ z)).mul hd).const_mul _
  · refine ((hc.mul hp).const_mul (-(2 * n : ℝ))).congr_deriv ?_
    rw [h0, axisDeriv_invPow (n + 1) μ hz]
    push_cast
    ring

/-- **THE LAPLACIAN OF AN INVERSE POWER IN FOUR DIMENSIONS**: `Δ |z|^(-2n) = 4 n (n - 1)
|z|^(-2n - 2)`. -/
theorem laplacian_invPow (n : ℕ) {z : Fin 4 → ℝ} (hz : normSq z ≠ 0) :
    ∑ μ, axisDeriv μ (axisDeriv μ (invPow n)) z =
      4 * n * ((n : ℝ) - 1) * invPow (n + 1) z := by
  have h1 : normSq z * invPow (n + 2) z = invPow (n + 1) z := by
    unfold invPow
    rw [pow_succ (normSq z) (n + 1), mul_inv]
    field_simp
  rw [Finset.sum_congr rfl fun μ _ ↦ axisDeriv_axisDeriv_invPow n μ hz, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul]
  change (4 : ℕ) * (-(2 * n : ℝ) * invPow (n + 1) z) +
    4 * n * (n + 1) * (normSq z * invPow (n + 2) z) = _
  rw [h1]
  push_cast
  ring

/-- The constant of the `j`-th power of the Laplacian at the inverse power `n`. -/
def lapConst (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => lapConst n j * (4 * (n + j : ℕ) * (((n + j : ℕ) : ℝ) - 1))

/-- The constants are positive from the inverse power two on. -/
theorem lapConst_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : 0 < lapConst n j := by
  induction j with
  | zero => exact one_pos
  | succ j ih =>
      have h1 : (2 : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_add_right n j)
      unfold lapConst
      exact mul_pos ih (mul_pos (by linarith) (by linarith))

/-- The first factor of the constant can be taken out. -/
theorem lapConst_succ' (n j : ℕ) :
    lapConst n (j + 1) = 4 * n * ((n : ℝ) - 1) * lapConst (n + 1) j := by
  induction j with
  | zero => simp [lapConst]
  | succ j ih =>
      have h1 : lapConst n (j + 1 + 1) =
        lapConst n (j + 1) * (4 * (n + (j + 1) : ℕ) * (((n + (j + 1) : ℕ) : ℝ) - 1)) := rfl
      have h2 : lapConst (n + 1) (j + 1) =
        lapConst (n + 1) j * (4 * (n + 1 + j : ℕ) * (((n + 1 + j : ℕ) : ℝ) - 1)) := rfl
      rw [h1, h2, ih]
      push_cast
      ring

/-- **THE POWERS OF THE LATTICE LAPLACIAN AT AN INVERSE POWER OF THE DISTANCE.** The `j`-th power of
the second difference sum of `|z|^(-2n)`, divided by `h^(2j)`, tends to a constant times
`|z₀|^(-2(n + j))` when the step tends to zero and the point to `z₀ ≠ 0`. -/
theorem tendsto_invPow {z₀ : Fin 4 → ℝ} (hz₀ : normSq z₀ ≠ 0) (j : ℕ) : ∀ n : ℕ,
    Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ ((p.1 ^ 2) ^ j)⁻¹ * (stepLap p.1)^[j] (invPow n) p.2)
      (smallSteps z₀) (𝓝 (lapConst n j * invPow (n + j) z₀)) := by
  induction j with
  | zero =>
      intro n
      have h1 : ContinuousAt (invPow n) z₀ :=
        (contDiffOn_invPow n).continuousOn.continuousAt (isOpen_ne.mem_nhds hz₀)
      have h2 : Tendsto (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2) (smallSteps z₀) (𝓝 z₀) := tendsto_snd
      have h3 : lapConst n 0 * invPow (n + 0) z₀ = invPow n z₀ := one_mul _
      rw [h3]
      refine (h1.tendsto.comp h2).congr fun p ↦ ?_
      rw [pow_zero, inv_one, one_mul]
      rfl
  | succ j ih =>
      intro n
      refine tendsto_of_laplacian isOpen_ne hz₀ j (contDiffOn_invPow n) ?_
      have h1 := (ih (n + 1)).const_mul (4 * n * ((n : ℝ) - 1))
      have h2 : 4 * n * ((n : ℝ) - 1) * (lapConst (n + 1) j * invPow (n + 1 + j) z₀) =
          lapConst n (j + 1) * invPow (n + (j + 1)) z₀ := by
        rw [lapConst_succ', ← mul_assoc, show n + 1 + j = n + (j + 1) by ring]
      rw [h2] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_reach isOpen_ne hz₀ j] with p hp
      have h3 : (stepLap p.1)^[j] (fun z ↦ ∑ μ, axisDeriv μ (axisDeriv μ (invPow n)) z) p.2 =
          (stepLap p.1)^[j] (fun z ↦ 4 * n * ((n : ℝ) - 1) * invPow (n + 1) z) p.2 :=
        stepLap_iterate_congr (fun z hz ↦ laplacian_invPow n hz) p.1 j p.2 hp
      rw [h3, stepLap_iterate_const_mul]
      ring

/-! ## Section 4. Bounds, continuity and supports -/

/-- **A BOUND OF THE POWERS THAT IS UNIFORM IN THE STEP**, for a smooth function with compact
support. -/
theorem exists_bound (j : ℕ) : ∀ {u : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (z : Fin 4 → ℝ), |(stepLap h)^[j] u z| ≤ C * (h ^ 2) ^ j := by
  induction j with
  | zero =>
      intro u hu hs
      obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hu.continuous
      refine ⟨max C 0, le_max_right _ _, fun h z ↦ ?_⟩
      rw [pow_zero, mul_one]
      exact (hC z).trans (le_max_left _ _)
  | succ j ih =>
      intro u hu hs
      have h1 : ∀ μ, ContDiff ℝ ∞ (axisDeriv μ u) := fun μ ↦
        (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have h2 : ∀ μ, ContDiff ℝ ∞ (axisDeriv μ (axisDeriv μ u)) := fun μ ↦
        ((h1 μ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hs2 : ∀ μ, HasCompactSupport (axisDeriv μ (axisDeriv μ u)) := fun μ ↦
        (hs.fderiv_apply ℝ (axisVec μ)).fderiv_apply ℝ (axisVec μ)
      choose C hC0 hC using fun μ ↦ ih (h2 μ) (hs2 μ)
      refine ⟨∑ μ, C μ, Finset.sum_nonneg fun μ _ ↦ hC0 μ, fun h z ↦ ?_⟩
      obtain ⟨ξ, _, hξ⟩ := exists_points isOpen_univ hu.contDiffOn h j z
      rw [hξ (subset_univ _), abs_mul, abs_of_nonneg (sq_nonneg h), pow_succ (h ^ 2) j,
        Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg h)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hC μ h (ξ μ)) (sq_nonneg h)).trans (le_of_eq (by ring))

/-- The powers of a continuous function are continuous. -/
theorem continuous_iterate {u : (Fin 4 → ℝ) → ℝ} (hu : Continuous u) (h : ℝ) (j : ℕ) :
    Continuous ((stepLap h)^[j] u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      unfold stepLap
      refine continuous_finsetSum _ fun μ _ ↦ ?_
      exact ((ih.comp (continuous_id.add continuous_const)).add
        (ih.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul ih)

/-- The support of a power grows by the step at every order. -/
theorem iterate_eq_zero {u : (Fin 4 → ℝ) → ℝ} {δ : ℝ} (hu : ∀ z, u z ≠ 0 → ‖z‖ ≤ δ) (h : ℝ)
    (j : ℕ) : ∀ z, (stepLap h)^[j] u z ≠ 0 → ‖z‖ ≤ δ + j * |h| := by
  intro z
  contrapose!
  intro hz
  have h1 : (stepLap h)^[j] u z = (stepLap h)^[j] (fun _ ↦ 0) z := by
    refine stepLap_iterate_congr (U := {y | δ < ‖y‖}) (fun y hy ↦ ?_) h j z fun y hy ↦ ?_
    · by_contra hne
      exact absurd (hu y hne) (not_le.2 hy)
    · rw [mem_closedBall, dist_eq_norm] at hy
      have h2 := norm_sub_norm_le z y
      rw [norm_sub_rev] at h2
      change δ < ‖y‖
      linarith
  rw [h1]
  have h2 := congrFun (stepLap_iterate_const_mul 0 h j (fun _ ↦ 0)) z
  simp only [zero_mul] at h2
  exact h2

/-! ## Section 5. Summation by parts on pairs of points -/

/-- The pair of points whose first point is `v` and whose second point is the origin. -/
def firstVec (v : Fin 4 → ℝ) : Fin 2 → Fin 4 → ℝ := Pi.single 0 v

/-- The first point of the pair. -/
theorem firstVec_zero (v : Fin 4 → ℝ) : firstVec v 0 = v := Pi.single_eq_same _ _

/-- The second point of the pair. -/
theorem firstVec_one (v : Fin 4 → ℝ) : firstVec v 1 = 0 := Pi.single_eq_of_ne (by decide) _

/-- **THE SUM OF THE SECOND DIFFERENCES IN THE FIRST POINT** of a function of two points. -/
def pairLap (h : ℝ) (S : (Fin 2 → Fin 4 → ℝ) → ℝ) : (Fin 2 → Fin 4 → ℝ) → ℝ :=
  fun x ↦ ∑ μ : Fin 4, (S (x + firstVec (h • axisVec μ)) + S (x - firstVec (h • axisVec μ)) -
    2 * S x)

/-- A bounded measurable function of two points. -/
def BddMeas (S : (Fin 2 → Fin 4 → ℝ) → ℝ) : Prop := Measurable S ∧ ∃ B : ℝ, ∀ x, |S x| ≤ B

/-- A shift of a bounded measurable function is one. -/
theorem BddMeas.shift {S : (Fin 2 → Fin 4 → ℝ) → ℝ} (hS : BddMeas S) (v : Fin 2 → Fin 4 → ℝ) :
    BddMeas fun x ↦ S (x + v) :=
  ⟨hS.1.comp (measurable_id.add_const v), hS.2.imp fun _ h x ↦ h (x + v)⟩

/-- The second difference sum of a bounded measurable function is one. -/
theorem BddMeas.pairLap {S : (Fin 2 → Fin 4 → ℝ) → ℝ} (hS : BddMeas S) (h : ℝ) :
    BddMeas (pairLap h S) := by
  have h1 : ∀ v : Fin 2 → Fin 4 → ℝ, BddMeas fun x ↦ S (x - v) := fun v ↦ by
    simpa only [sub_eq_add_neg] using hS.shift (-v)
  obtain ⟨B, hB⟩ := hS.2
  refine ⟨?_, ∑ _μ : Fin 4, (B + B + 2 * B), fun x ↦ ?_⟩
  · unfold LatticeLaplacianPowers4D.pairLap
    refine Finset.measurable_fun_sum _ fun μ _ ↦ ?_
    exact ((hS.shift _).1.add (h1 _).1).sub (hS.1.const_mul 2)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hB _) (hB _))) ?_)
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hB x) zero_le_two

/-- The powers of the second difference sum of a bounded measurable function are such. -/
theorem BddMeas.iterate {S : (Fin 2 → Fin 4 → ℝ) → ℝ} (hS : BddMeas S) (h : ℝ) (j : ℕ) :
    BddMeas ((LatticeLaplacianPowers4D.pairLap h)^[j] S) := by
  induction j with
  | zero => exact hS
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.pairLap h

/-- A product of two continuous functions with compact support, one at each point, is continuous
with compact support. -/
theorem prod_cont_compact {F G : (Fin 4 → ℝ) → ℝ} (hF : Continuous F) (hFs : HasCompactSupport F)
    (hG : Continuous G) (hGs : HasCompactSupport G) :
    Continuous (fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0) * G (x 1)) ∧
      HasCompactSupport (fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0) * G (x 1)) := by
  refine ⟨(hF.comp (continuous_apply 0)).mul (hG.comp (continuous_apply 1)), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Set.pi univ ![tsupport F, tsupport G]) (isCompact_univ_pi fun i ↦ ?_) fun x hx ↦ ?_
  · fin_cases i
    · exact hFs
    · exact hGs
  · rw [Function.mem_support] at hx
    rw [Set.mem_univ_pi, Fin.forall_fin_two]
    exact ⟨subset_tsupport F (left_ne_zero_of_mul hx),
      subset_tsupport G (right_ne_zero_of_mul hx)⟩

/-- The product with a bounded measurable function is integrable. -/
theorem integrable_prod {F G : (Fin 4 → ℝ) → ℝ} (hF : Continuous F) (hFs : HasCompactSupport F)
    (hG : Continuous G) (hGs : HasCompactSupport G) {S : (Fin 2 → Fin 4 → ℝ) → ℝ}
    (hS : BddMeas S) :
    Integrable (fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0) * G (x 1) * S x) := by
  obtain ⟨h1, h2⟩ := prod_cont_compact hF hFs hG hGs
  obtain ⟨B, hB⟩ := hS.2
  exact (h1.integrable_of_hasCompactSupport h2).mul_bdd (c := B) hS.1.aestronglyMeasurable
    (Eventually.of_forall hB)

/-- A shift of the first function is the opposite shift of the function of the pair. -/
theorem integral_shift (F G : (Fin 4 → ℝ) → ℝ) (S : (Fin 2 → Fin 4 → ℝ) → ℝ)
    (v : Fin 4 → ℝ) :
    ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0 + v) * G (x 1) * S x =
      ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S (x - firstVec v) := by
  rw [← integral_add_right_eq_self
    (fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0) * G (x 1) * S (x - firstVec v)) (firstVec v)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.add_apply, Pi.add_apply, firstVec_zero, firstVec_one, add_zero, add_sub_cancel_right]

/-- The integral of a second difference of integrable functions. -/
theorem integral_second {f g k : (Fin 2 → Fin 4 → ℝ) → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hk : Integrable k) :
    Integrable (fun x ↦ f x + g x - 2 * k x) ∧
      ∫ x, (f x + g x - 2 * k x) = (∫ x, f x) + (∫ x, g x) - 2 * ∫ x, k x := by
  refine ⟨(hf.add hg).sub (hk.const_mul 2), ?_⟩
  refine (integral_sub (hf.add hg) (hk.const_mul 2)).trans ?_
  exact congrArg₂ (fun a b : ℝ ↦ a - b) (integral_add hf hg) (integral_const_mul 2 k)

/-- **SUMMATION BY PARTS.** -/
theorem integral_stepLap_mul {F G : (Fin 4 → ℝ) → ℝ} (hF : Continuous F)
    (hFs : HasCompactSupport F) (hG : Continuous G) (hGs : HasCompactSupport G)
    {S : (Fin 2 → Fin 4 → ℝ) → ℝ} (hS : BddMeas S) (h : ℝ) :
    ∫ x : Fin 2 → Fin 4 → ℝ, stepLap h F (x 0) * G (x 1) * S x =
      ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * pairLap h S x := by
  have hFv : ∀ v : Fin 4 → ℝ,
      Continuous (fun z ↦ F (z + v)) ∧ HasCompactSupport (fun z ↦ F (z + v)) := fun v ↦
    ⟨hF.comp (continuous_id.add continuous_const), hFs.comp_homeomorph (Homeomorph.addRight v)⟩
  have hi1 : ∀ v : Fin 4 → ℝ, Integrable
      (fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0 + v) * G (x 1) * S x) := fun v ↦
    integrable_prod (hFv v).1 (hFv v).2 hG hGs hS
  have hi0 := integrable_prod hF hFs hG hGs hS
  have hi2 : ∀ v : Fin 2 → Fin 4 → ℝ, Integrable
      (fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0) * G (x 1) * S (x + v)) := fun v ↦
    integrable_prod hF hFs hG hGs (hS.shift v)
  have hL : ∫ x : Fin 2 → Fin 4 → ℝ, stepLap h F (x 0) * G (x 1) * S x =
      ∑ μ : Fin 4, ((∫ x : Fin 2 → Fin 4 → ℝ, F (x 0 + h • axisVec μ) * G (x 1) * S x) +
        (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0 + -(h • axisVec μ)) * G (x 1) * S x) -
        2 * ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S x) := by
    have h1 : ∀ μ : Fin 4,
        (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0 + h • axisVec μ) * G (x 1) * S x) +
          (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0 + -(h • axisVec μ)) * G (x 1) * S x) -
          2 * (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S x) =
        ∫ x : Fin 2 → Fin 4 → ℝ, (F (x 0 + h • axisVec μ) * G (x 1) * S x +
          F (x 0 + -(h • axisVec μ)) * G (x 1) * S x - 2 * (F (x 0) * G (x 1) * S x)) := by
      exact fun μ ↦ (integral_second (hi1 _) (hi1 _) hi0).2.symm
    rw [Finset.sum_congr rfl fun μ _ ↦ h1 μ, ← integral_finsetSum _ fun μ _ ↦
      (integral_second (hi1 _) (hi1 _) hi0).1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    unfold stepLap
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← sub_eq_add_neg]
    ring
  have hR : ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * pairLap h S x =
      ∑ μ : Fin 4,
        ((∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S (x + firstVec (h • axisVec μ))) +
        (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S (x + -firstVec (h • axisVec μ))) -
        2 * ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S x) := by
    have h1 : ∀ μ : Fin 4,
        (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S (x + firstVec (h • axisVec μ))) +
          (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S (x + -firstVec (h • axisVec μ))) -
          2 * (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * S x) =
        ∫ x : Fin 2 → Fin 4 → ℝ, (F (x 0) * G (x 1) * S (x + firstVec (h • axisVec μ)) +
          F (x 0) * G (x 1) * S (x + -firstVec (h • axisVec μ)) -
          2 * (F (x 0) * G (x 1) * S x)) := by
      exact fun μ ↦ (integral_second (hi2 _) (hi2 _) hi0).2.symm
    rw [Finset.sum_congr rfl fun μ _ ↦ h1 μ, ← integral_finsetSum _ fun μ _ ↦
      (integral_second (hi2 _) (hi2 _) hi0).1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    unfold pairLap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← sub_eq_add_neg]
    ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [integral_shift F G S (h • axisVec μ), integral_shift F G S (-(h • axisVec μ)),
    show firstVec (-(h • axisVec μ)) = -firstVec (h • axisVec μ) from Pi.single_neg _ _]
  simp only [sub_eq_add_neg, neg_neg]
  ring

/-- A power of the second difference sum of a function with compact support has compact support. -/
theorem compactSupport_iterate {F : (Fin 4 → ℝ) → ℝ} (hFs : HasCompactSupport F) (h : ℝ) (j : ℕ) :
    HasCompactSupport ((stepLap h)^[j] F) := by
  obtain ⟨δ, hδ⟩ := hFs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (δ + j * |h|))
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  refine iterate_eq_zero (fun y hy ↦ ?_) h j z hz
  have h1 := hδ (subset_tsupport F hy)
  rwa [mem_closedBall_zero_iff] at h1

/-- **SUMMATION BY PARTS FOR THE POWERS.** -/
theorem integral_iterate_mul {F G : (Fin 4 → ℝ) → ℝ} (hF : Continuous F)
    (hFs : HasCompactSupport F) (hG : Continuous G) (hGs : HasCompactSupport G) (h : ℝ) (j : ℕ) :
    ∀ {S : (Fin 2 → Fin 4 → ℝ) → ℝ}, BddMeas S →
      ∫ x : Fin 2 → Fin 4 → ℝ, (stepLap h)^[j] F (x 0) * G (x 1) * S x =
        ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) * (pairLap h)^[j] S x := by
  induction j with
  | zero => exact fun _ ↦ rfl
  | succ j ih =>
      intro S hS
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        integral_stepLap_mul (continuous_iterate hF h j) (compactSupport_iterate hFs h j) hG hGs
          hS h]
      exact ih (hS.pairLap h)

/-- The second difference sum in the first point of a function of the difference of the points. -/
theorem pairLap_iterate_kernel (h : ℝ) (Q : (Fin 4 → ℝ) → ℝ) (j : ℕ) :
    (pairLap h)^[j] (fun x : Fin 2 → Fin 4 → ℝ ↦ Q (x 1 - x 0)) =
      fun x ↦ (stepLap h)^[j] Q (x 1 - x 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [Function.iterate_succ_apply']
      generalize (stepLap h)^[j] Q = W
      unfold pairLap stepLap
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have e1 : (x + firstVec (h • axisVec μ)) 1 - (x + firstVec (h • axisVec μ)) 0 =
          x 1 - x 0 - h • axisVec μ := by
        rw [Pi.add_apply, Pi.add_apply, firstVec_zero, firstVec_one, add_zero, sub_sub]
      have e2 : (x - firstVec (h • axisVec μ)) 1 - (x - firstVec (h • axisVec μ)) 0 =
          x 1 - x 0 + h • axisVec μ := by
        rw [Pi.sub_apply, Pi.sub_apply, firstVec_zero, firstVec_one, sub_zero]
        abel
      dsimp only
      rw [e1, e2, add_comm (W _)]

/-! ## Section 6. The points on the time axis and the limit of the determinant -/

/-- The point of the time axis at the distance `j + 1` from the origin. -/
def axisPoint (j : ℕ) : Fin 4 → ℝ := ((j : ℝ) + 1) • axisVec 0

/-- The time coordinate of the point. -/
theorem axisPoint_zero (j : ℕ) : axisPoint j 0 = (j : ℝ) + 1 := by
  simp [axisPoint, axisVec]

/-- The square of the norm of the point. -/
theorem normSq_axisPoint (j : ℕ) : normSq (axisPoint j) = ((j : ℝ) + 1) ^ 2 := by
  simp [normSq, axisPoint, axisVec, Fin.sum_univ_four]

/-- **THE LIMIT MATRIX**: the powers `i < D` of the Laplacian of `|z|^(-8)` at the distances
`1, ..., D`. -/
def limitMatrix (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ lapConst 4 i * invPow (4 + i) (axisPoint j)

/-- **THE LIMIT MATRIX IS INVERTIBLE**: up to factors of its rows and columns it is a Vandermonde
matrix of the inverse squares of the distances. -/
theorem det_limitMatrix_ne_zero (D : ℕ) : (limitMatrix D).det ≠ 0 := by
  let w : Fin D → ℝ := fun j ↦ ((((j : ℕ) : ℝ) + 1) ^ 2)⁻¹
  have hpos : ∀ j : Fin D, (0 : ℝ) < ((j : ℕ) : ℝ) + 1 := fun j ↦ by positivity
  have hw : Function.Injective w := by
    intro j k h
    have h1 : (((j : ℕ) : ℝ) + 1) ^ 2 = (((k : ℕ) : ℝ) + 1) ^ 2 := inv_injective h
    have h2 := (pow_left_inj₀ (hpos j).le (hpos k).le two_ne_zero).1 h1
    exact Fin.ext (by exact_mod_cast add_right_cancel h2)
  have h1 : limitMatrix D = Matrix.of fun i j : Fin D ↦ lapConst 4 (i : ℕ) *
      (Matrix.of fun i j : Fin D ↦ w j ^ 4 * (Matrix.vandermonde w).transpose i j) i j := by
    ext i j
    simp only [limitMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
    unfold invPow
    rw [normSq_axisPoint, pow_add, mul_inv]
    simp only [w, inv_pow]
  rw [h1, Matrix.det_mul_column, Matrix.det_mul_row, Matrix.det_transpose]
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ (lapConst_pos (by norm_num) _).ne')
    (mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (inv_ne_zero (pow_pos (hpos j) 2).ne'))
      (Matrix.det_vandermonde_ne_zero_iff.2 hw))

/-- A matrix near an invertible one has at least half its determinant. -/
theorem exists_det_near {D : ℕ} (V : Matrix (Fin D) (Fin D) ℝ) (hV : V.det ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ M : Matrix (Fin D) (Fin D) ℝ, (∀ i j, |M i j - V i j| ≤ η) →
      |V.det| / 2 ≤ |M.det| := by
  have hc : Continuous fun M : Fin D → Fin D → ℝ ↦ |(Matrix.of M).det| :=
    (Continuous.matrix_det (A := fun M : Fin D → Fin D → ℝ ↦ Matrix.of M) continuous_id).abs
  have ho : IsOpen {M : Fin D → Fin D → ℝ | |V.det| / 2 < |(Matrix.of M).det|} :=
    isOpen_lt continuous_const hc
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 ho (fun i j ↦ V i j) (half_lt_self (abs_pos.2 hV))
  refine ⟨ε / 2, half_pos hε, fun M hM ↦ ?_⟩
  have h1 : (fun i j ↦ M i j) ∈ ball (fun i j ↦ V i j) ε := by
    rw [mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).2 fun i ↦
      (dist_pi_le_iff (half_pos hε).le).2 fun j ↦ ?_) (half_lt_self hε)
    exact hM i j
  exact le_of_lt (hεs h1)

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le_all {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ f i := by
  have := Fintype.ofFinite ι
  have h1 : 0 < 1 + ∑ i, (f i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hf i)).le)
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, inv_pos.2 h1, fun i ↦ inv_le_of_inv_le₀ (hf i) ?_⟩
  exact (Finset.single_le_sum (f := fun i ↦ (f i)⁻¹) (fun k _ ↦ (inv_pos.2 (hf k)).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

/-- A property that holds for small steps near a point holds within one radius. -/
theorem exists_radius {z₀ : Fin 4 → ℝ} {P : ℝ × (Fin 4 → ℝ) → Prop}
    (h : ∀ᶠ p in smallSteps z₀, P p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (s : ℝ) (z : Fin 4 → ℝ), 0 < s → s < ρ → dist z z₀ < ρ → P (s, z) := by
  unfold smallSteps at h
  obtain ⟨pa, ha, pb, hb, H⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ha)
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s z hs hs' hz ↦
    H (h₁ ?_ hs.ne') (h₂ (hz.trans_le (min_le_right _ _)))⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hs]
  exact hs'.trans_le (min_le_left _ _)

/-- The inverse eighth power of the distance, cut off near the origin. -/
def cutPow (z : Fin 4 → ℝ) : ℝ := ((max (normSq z) (1 / 4)) ^ 4)⁻¹

/-- Away from the origin the cut does not act. -/
theorem cutPow_eq {z : Fin 4 → ℝ} (hz : 1 / 4 ≤ normSq z) : cutPow z = invPow 4 z := by
  unfold cutPow invPow
  rw [max_eq_left hz]

/-- The function of a pair of points given by the cut power of their difference. -/
theorem bddMeas_cut : BddMeas fun x : Fin 2 → Fin 4 → ℝ ↦ cutPow (x 1 - x 0) := by
  have h1 : ∀ z : Fin 4 → ℝ, (1 / 4 : ℝ) ≤ max (normSq z) (1 / 4) := fun z ↦ le_max_right _ _
  have h2 : ∀ z : Fin 4 → ℝ, (0 : ℝ) < (max (normSq z) (1 / 4)) ^ 4 := fun z ↦
    pow_pos (lt_of_lt_of_le (by norm_num) (h1 z)) 4
  have hc : Continuous cutPow := by
    unfold cutPow
    exact ((contDiff_normSq.continuous.max continuous_const).pow 4).inv₀ fun z ↦ (h2 z).ne'
  refine ⟨(hc.comp ((continuous_apply 1).sub (continuous_apply 0))).measurable, 256, fun x ↦ ?_⟩
  unfold cutPow
  rw [abs_of_pos (inv_pos.2 (h2 _))]
  refine inv_le_of_inv_le₀ (by norm_num) ?_
  calc ((256 : ℝ))⁻¹ = (1 / 4) ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (h1 _) 4

/-- Near a point of the axis the square of the norm is at least one quarter. -/
theorem quarter_le_normSq {j : ℕ} {z : Fin 4 → ℝ} (hz : dist z (axisPoint j) ≤ 1 / 2) :
    1 / 4 ≤ normSq z := by
  have h1 : |z 0 - axisPoint j 0| ≤ 1 / 2 := (dist_le_pi_dist z (axisPoint j) 0).trans hz
  rw [axisPoint_zero] at h1
  have h2 : 1 / 2 ≤ z 0 := by
    have h3 := (abs_le.1 h1).1
    have h4 : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have h3 : z 0 ^ 2 ≤ normSq z :=
    Finset.single_le_sum (f := fun μ ↦ z μ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  nlinarith

/-- The pair of points whose first point is the origin and whose second point is `v`. -/
def secondVec (v : Fin 4 → ℝ) : Fin 2 → Fin 4 → ℝ := Pi.single 1 v

/-! ## Section 7. One entry of the matrix, and the floor of the determinant -/

/-- **ONE ENTRY.** For nonnegative functions `F` near the origin and `G` near the point `j` of the
axis, and a function `S` of two points within `ε` of the inverse eighth power of the distance near
these points: the pairing of `S` with the scaled `i`-th power of the second difference sum of `F`
and with `G` is close to the integral of `F` and `G` times the limit value `V`. -/
theorem entry_near {F G : (Fin 4 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F)
    (hG : Continuous G) (hGs : HasCompactSupport G) (hF0 : ∀ z, 0 ≤ F z) (hG0 : ∀ z, 0 ≤ G z)
    {δ : ℝ} (hδ' : δ ≤ 1 / 16) {j : ℕ}
    (hFδ : ∀ z, F z ≠ 0 → ‖z‖ ≤ δ) (hGδ : ∀ z, G z ≠ 0 → ‖z - axisPoint j‖ ≤ δ)
    {i : ℕ} {V η ρ : ℝ} (hρδ : 2 * δ < ρ)
    (hlim : ∀ (s : ℝ) (z : Fin 4 → ℝ), 0 < s → s < ρ → dist z (axisPoint j) < ρ →
      |((s ^ 2) ^ i)⁻¹ * (stepLap s)^[i] (invPow 4) z - V| ≤ η)
    {C Γ : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (h : ℝ) (z : Fin 4 → ℝ), |(stepLap h)^[i] F z| ≤ C * (h ^ 2) ^ i)
    (hΓ : ∀ z, ‖G z‖ ≤ Γ) {h : ℝ} (hh : 0 < h) (hhρ : h < ρ) (hhi : i * h ≤ δ)
    {S : (Fin 2 → Fin 4 → ℝ) → ℝ} (hS : BddMeas S) {ε : ℝ} (hε : 0 ≤ ε)
    (hSK : ∀ x : Fin 2 → Fin 4 → ℝ, ‖x 0‖ ≤ 2 * δ → ‖x 1 - axisPoint j‖ ≤ δ →
      |S x - invPow 4 (x 1 - x 0)| ≤ ε) :
    |(∫ x : Fin 2 → Fin 4 → ℝ, ((h ^ 2) ^ i)⁻¹ * ((stepLap h)^[i] F (x 0) * G (x 1) * S x)) -
        (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1)) * V| ≤
      C * Γ * ε * volume.real (closedBall (secondVec (axisPoint j)) (2 * δ)) +
        η * ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) := by
  have hpow : 0 < (h ^ 2) ^ i := pow_pos (pow_pos hh 2) i
  have hΓ0 : 0 ≤ Γ := (norm_nonneg _).trans (hΓ 0)
  have habs : |h| = h := abs_of_pos hh
  have hFic := continuous_iterate hF.continuous h i
  have hFis := compactSupport_iterate hFs h i
  have hFi : ∀ z, (stepLap h)^[i] F z ≠ 0 → ‖z‖ ≤ 2 * δ := fun z hz ↦ by
    have h1 := iterate_eq_zero hFδ h i z hz
    rw [habs] at h1
    linarith
  have hδ0 : 0 ≤ δ := le_trans (mul_nonneg i.cast_nonneg hh.le) hhi
  -- the function of the pair near the points
  have hcut : ∀ x : Fin 2 → Fin 4 → ℝ, ‖x 0‖ ≤ 2 * δ → ‖x 1 - axisPoint j‖ ≤ δ →
      dist (x 1 - x 0) (axisPoint j) ≤ 3 * δ := fun x h0 h1 ↦ by
    rw [dist_eq_norm, sub_right_comm]
    linarith [norm_sub_le (x 1 - axisPoint j) (x 0)]
  -- first part: the error of `S`
  have h1 : |(∫ x : Fin 2 → Fin 4 → ℝ, ((h ^ 2) ^ i)⁻¹ *
      ((stepLap h)^[i] F (x 0) * G (x 1) * S x)) -
      ∫ x : Fin 2 → Fin 4 → ℝ, ((h ^ 2) ^ i)⁻¹ *
        ((stepLap h)^[i] F (x 0) * G (x 1) * cutPow (x 1 - x 0))| ≤
      C * Γ * ε * volume.real (closedBall (secondVec (axisPoint j)) (2 * δ)) := by
    rw [← integral_sub ((integrable_prod hFic hFis hG hGs hS).const_mul _)
      ((integrable_prod hFic hFis hG hGs bddMeas_cut).const_mul _)]
    have hpt : ∀ x : Fin 2 → Fin 4 → ℝ,
        (stepLap h)^[i] F (x 0) * G (x 1) ≠ 0 → ‖x 0‖ ≤ 2 * δ ∧ ‖x 1 - axisPoint j‖ ≤ δ :=
      fun x hx ↦ ⟨hFi _ (left_ne_zero_of_mul hx), hGδ _ (right_ne_zero_of_mul hx)⟩
    have hzero : ∀ x : Fin 2 → Fin 4 → ℝ, (stepLap h)^[i] F (x 0) * G (x 1) = 0 →
        ((h ^ 2) ^ i)⁻¹ * ((stepLap h)^[i] F (x 0) * G (x 1) * S x) -
          ((h ^ 2) ^ i)⁻¹ * ((stepLap h)^[i] F (x 0) * G (x 1) * cutPow (x 1 - x 0)) = 0 :=
      fun x hx ↦ by rw [hx]; ring
    rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := closedBall (secondVec (axisPoint j)) (2 * δ)) fun x hx ↦ ?_]
    · refine norm_setIntegral_le_of_norm_le_const (μ := volume) measure_closedBall_lt_top
        fun x _ ↦ ?_
      by_cases h0 : (stepLap h)^[i] F (x 0) * G (x 1) = 0
      · rw [hzero x h0, norm_zero]
        positivity
      · obtain ⟨hx0, hx1⟩ := hpt x h0
        have h2 : cutPow (x 1 - x 0) = invPow 4 (x 1 - x 0) :=
          cutPow_eq (quarter_le_normSq ((hcut x hx0 hx1).trans (by linarith)))
        rw [h2, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul, norm_inv,
          Real.norm_of_nonneg hpow.le]
        have h3 : ‖(stepLap h)^[i] F (x 0)‖ * ‖G (x 1)‖ * ‖S x - invPow 4 (x 1 - x 0)‖ ≤
            C * (h ^ 2) ^ i * Γ * ε :=
          mul_le_mul (mul_le_mul (hC h _) (hΓ _) (norm_nonneg _)
            (mul_nonneg hC0 hpow.le)) (hSK x hx0 hx1) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC0 hpow.le) hΓ0)
        refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpow.le)).trans (le_of_eq ?_)
        field_simp
    · by_contra hne
      refine hx ?_
      have h0 : (stepLap h)^[i] F (x 0) * G (x 1) ≠ 0 := fun h0 ↦ hne (hzero x h0)
      obtain ⟨hx0, hx1⟩ := hpt x h0
      rw [mem_closedBall, dist_pi_le_iff (by linarith), Fin.forall_fin_two]
      constructor
      · rw [show secondVec (axisPoint j) 0 = 0 from Pi.single_eq_of_ne (by decide) _,
          dist_zero_right]
        exact hx0
      · rw [show secondVec (axisPoint j) 1 = axisPoint j from Pi.single_eq_same _ _,
          dist_eq_norm]
        linarith
  -- second part: the kernel carries the powers
  have h2 : ∫ x : Fin 2 → Fin 4 → ℝ, ((h ^ 2) ^ i)⁻¹ *
      ((stepLap h)^[i] F (x 0) * G (x 1) * cutPow (x 1 - x 0)) =
      ∫ x : Fin 2 → Fin 4 → ℝ, ((h ^ 2) ^ i)⁻¹ *
        (F (x 0) * G (x 1) * (stepLap h)^[i] cutPow (x 1 - x 0)) := by
    rw [integral_const_mul, integral_const_mul,
      integral_iterate_mul hF.continuous hFs hG hGs h i bddMeas_cut,
      pairLap_iterate_kernel h cutPow i]
  have hFG : Integrable fun x : Fin 2 → Fin 4 → ℝ ↦ F (x 0) * G (x 1) := by
    obtain ⟨h3, h4⟩ := prod_cont_compact hF.continuous hFs hG hGs
    exact h3.integrable_of_hasCompactSupport h4
  have hint : Integrable fun x : Fin 2 → Fin 4 → ℝ ↦ ((h ^ 2) ^ i)⁻¹ *
      (F (x 0) * G (x 1) * (stepLap h)^[i] cutPow (x 1 - x 0)) := by
    have h3 := bddMeas_cut.iterate h i
    rw [pairLap_iterate_kernel h cutPow i] at h3
    exact (integrable_prod hF.continuous hFs hG hGs h3).const_mul _
  have h3 : |(∫ x : Fin 2 → Fin 4 → ℝ, ((h ^ 2) ^ i)⁻¹ *
        (F (x 0) * G (x 1) * (stepLap h)^[i] cutPow (x 1 - x 0))) -
      (∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1)) * V| ≤
      η * ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G (x 1) := by
    rw [← integral_mul_const, ← integral_sub hint (hFG.mul_const V), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hFG.const_mul η) (Eventually.of_forall fun x ↦ ?_)
    by_cases h0 : F (x 0) * G (x 1) = 0
    · rw [h0]
      simp
    · have hx0 := hFδ _ (left_ne_zero_of_mul h0)
      have hx1 := hGδ _ (right_ne_zero_of_mul h0)
      have hz : dist (x 1 - x 0) (axisPoint j) ≤ 2 * δ := by
        rw [dist_eq_norm, sub_right_comm]
        linarith [norm_sub_le (x 1 - axisPoint j) (x 0)]
      have h4 : (stepLap h)^[i] cutPow (x 1 - x 0) =
          (stepLap h)^[i] (invPow 4) (x 1 - x 0) := by
        refine stepLap_iterate_congr (U := {y | 1 / 4 ≤ normSq y})
          (fun y hy ↦ cutPow_eq hy) h i _ fun y hy ↦ ?_
        rw [mem_closedBall, habs] at hy
        exact quarter_le_normSq (j := j) (by
          linarith [dist_triangle y (x 1 - x 0) (axisPoint j)])
      have h5 := hlim h (x 1 - x 0) hh hhρ (hz.trans_lt hρδ)
      have h6 : 0 ≤ F (x 0) * G (x 1) := mul_nonneg (hF0 _) (hG0 _)
      rw [h4, show ((h ^ 2) ^ i)⁻¹ * (F (x 0) * G (x 1) *
          (stepLap h)^[i] (invPow 4) (x 1 - x 0)) - F (x 0) * G (x 1) * V =
        F (x 0) * G (x 1) * (((h ^ 2) ^ i)⁻¹ * (stepLap h)^[i] (invPow 4) (x 1 - x 0) - V) by
          ring, norm_mul, Real.norm_of_nonneg h6, mul_comm η]
      exact mul_le_mul_of_nonneg_left h5 h6
  rw [h2] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h3)

/-- **THE FLOOR OF THE DETERMINANT.** In every dimension `D` there is a radius `δ` such that for
nonnegative test functions `F` within `δ` of the origin and `G j` within `δ` of the points of the
axis at the distances `1, ..., D`: for every small step `h` and every bounded function `S` of two
points that is close enough to `|x₁ - x₀|^(-8)` near these points, the determinant of the
pairings of `S` with the powers `i < D` of the lattice Laplacian of `F`, each divided by `h^(2i)`,
and with `G j`, stays at or above one positive number in absolute value. -/
theorem exists_det_floor (D : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
    ∀ {F : (Fin 4 → ℝ) → ℝ} {G : Fin D → (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ F →
      HasCompactSupport F → (∀ z, 0 ≤ F z) → (∀ z, F z ≠ 0 → ‖z‖ ≤ δ) →
      (∀ j, Continuous (G j)) → (∀ j, HasCompactSupport (G j)) → (∀ j z, 0 ≤ G j z) →
      (∀ j z, G j z ≠ 0 → ‖z - axisPoint j‖ ≤ δ) →
      (∀ j, 0 < ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G j (x 1)) →
      ∃ ε h₁ v : ℝ, 0 < ε ∧ 0 < h₁ ∧ 0 < v ∧ ∀ h : ℝ, 0 < h → h < h₁ →
        ∀ S : (Fin 2 → Fin 4 → ℝ) → ℝ, BddMeas S →
          (∀ (j : Fin D) (x : Fin 2 → Fin 4 → ℝ), ‖x 0‖ ≤ 2 * δ → ‖x 1 - axisPoint j‖ ≤ δ →
            |S x - invPow 4 (x 1 - x 0)| ≤ ε) →
          v ≤ |(Matrix.of fun i j : Fin D ↦ ∫ x : Fin 2 → Fin 4 → ℝ,
            ((h ^ 2) ^ (i : ℕ))⁻¹ * ((stepLap h)^[i] F (x 0) * G j (x 1) * S x)).det| := by
  obtain ⟨η, hη, hdet⟩ := exists_det_near (limitMatrix D) (det_limitMatrix_ne_zero D)
  have hne : ∀ j : ℕ, normSq (axisPoint j) ≠ 0 := fun j ↦ by
    rw [normSq_axisPoint]
    positivity
  have hrad : ∀ p : Fin D × Fin D, ∃ ρ : ℝ, 0 < ρ ∧ ∀ (s : ℝ) (z : Fin 4 → ℝ), 0 < s → s < ρ →
      dist z (axisPoint p.2) < ρ →
      |((s ^ 2) ^ (p.1 : ℕ))⁻¹ * (stepLap s)^[p.1] (invPow 4) z - limitMatrix D p.1 p.2| ≤
        η / 2 := by
    intro p
    refine exists_radius (P := fun q : ℝ × (Fin 4 → ℝ) ↦
      |((q.1 ^ 2) ^ (p.1 : ℕ))⁻¹ * (stepLap q.1)^[p.1] (invPow 4) q.2 -
        limitMatrix D p.1 p.2| ≤ η / 2) ?_
    exact (tendsto_invPow (hne p.2) p.1 4).eventually (closedBall_mem_nhds _ (half_pos hη))
  choose r hr hr' using hrad
  obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_le_all hr
  refine ⟨min (ρ / 4) (1 / 16), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  intro F G hF hFs hF0 hFδ hG hGs hG0 hGδ hI
  set δ : ℝ := min (ρ / 4) (1 / 16) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδρ : 2 * δ < ρ := by
    have h1 : δ ≤ ρ / 4 := min_le_left _ _
    linarith
  choose C hC0 hC using fun i : Fin D ↦ exists_bound i hF hFs
  choose Γ hΓ using fun j ↦ (hGs j).exists_bound_of_continuous (hG j)
  have hΓ0 : ∀ j, 0 ≤ Γ j := fun j ↦ (norm_nonneg _).trans (hΓ j 0)
  let I : Fin D → ℝ := fun j ↦ ∫ x : Fin 2 → Fin 4 → ℝ, F (x 0) * G j (x 1)
  let vol : Fin D → ℝ := fun j ↦ volume.real (closedBall (secondVec (axisPoint j)) (2 * δ))
  have hden : ∀ p : Fin D × Fin D, 0 < C p.1 * Γ p.2 * vol p.2 + 1 := fun p ↦
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (hC0 _) (hΓ0 _)) measureReal_nonneg) one_pos
  obtain ⟨ε, hε, hε'⟩ := exists_pos_le_all
    (f := fun p : Fin D × Fin D ↦ η / 2 * I p.2 / (C p.1 * Γ p.2 * vol p.2 + 1))
    fun p ↦ div_pos (mul_pos (half_pos hη) (hI p.2)) (hden p)
  have hD : (0 : ℝ) < D + 1 := by positivity
  refine ⟨ε, min ρ (δ / (D + 1)), (∏ j, I j) * (|(limitMatrix D).det| / 2), hε,
    lt_min hρ (div_pos hδ hD), mul_pos (Finset.prod_pos fun j _ ↦ hI j)
      (half_pos (abs_pos.2 (det_limitMatrix_ne_zero D))), ?_⟩
  intro h hh hh₁ S hS hSK
  have hhρ : h < ρ := hh₁.trans_le (min_le_left _ _)
  have hhD : h * (D + 1) < δ := (lt_div_iff₀ hD).1 (hh₁.trans_le (min_le_right _ _))
  let A : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j : Fin D ↦ ∫ x : Fin 2 → Fin 4 → ℝ,
    ((h ^ 2) ^ (i : ℕ))⁻¹ * ((stepLap h)^[i] F (x 0) * G j (x 1) * S x)
  have hentry : ∀ i j : Fin D, |A i j - I j * limitMatrix D i j| ≤ η * I j := by
    intro i j
    have hi : ((i : ℕ) : ℝ) * h ≤ δ := by
      have h1 : ((i : ℕ) : ℝ) ≤ D := by exact_mod_cast i.2.le
      nlinarith
    have h1 := entry_near hF hFs (hG j) (hGs j) hF0 (hG0 j) (min_le_right _ _) hFδ (hGδ j) hδρ
      (fun s z hs hs' hz ↦ hr' (i, j) s z hs (hs'.trans_le (hρ' (i, j)))
        (hz.trans_le (hρ' (i, j)))) (hC0 i) (hC i) (hΓ j) hh hhρ hi hS hε.le (hSK j)
    have h2 := (le_div_iff₀ (hden (i, j))).1 (hε' (i, j))
    have h3 : C i * Γ j * ε * vol j ≤ η / 2 * I j := by
      have h4 : C i * Γ j * ε * vol j = ε * (C i * Γ j * vol j + 1) - ε := by ring
      rw [h4]
      exact (sub_le_self _ hε.le).trans h2
    refine h1.trans ?_
    calc _ ≤ η / 2 * I j + η / 2 * I j := add_le_add h3 le_rfl
      _ = η * I j := by ring
  have hA : A = Matrix.of fun i j : Fin D ↦
      I j * (Matrix.of fun i j : Fin D ↦ A i j / I j) i j := by
    ext i j
    simp only [Matrix.of_apply]
    rw [mul_div_cancel₀ _ (hI j).ne']
  change _ ≤ |A.det|
  rw [hA, Matrix.det_mul_row, abs_mul, abs_of_pos (Finset.prod_pos fun j _ ↦ hI j)]
  refine mul_le_mul_of_nonneg_left (hdet _ fun i j ↦ ?_)
    (Finset.prod_nonneg fun j _ ↦ (hI j).le)
  rw [Matrix.of_apply, show A i j / I j - limitMatrix D i j =
    (A i j - I j * limitMatrix D i j) / I j by
      rw [sub_div, mul_div_cancel_left₀ _ (hI j).ne'], abs_div, abs_of_pos (hI j),
    div_le_iff₀ (hI j)]
  exact hentry i j

end Aperanton.LatticeLaplacianPowers4D
