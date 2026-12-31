/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
import Aperanton.CubeFieldStaticResponse4D

/-!
# The slope in the coupling of the levels of a ladder, and one size of the block of the action

Namespace `Aperanton.SlopeInTheCouplingOfTheLevelsOfALadder4D`.

## What it binds

`LadderSteps`, `LadderLaws`, `ladWeight`, `ladBlock` (root 2840): the kernels and the costs of a
ladder of block steps over the lattices `scaleBox4D j Nc`, its laws, the weight of the level `k`
when Wilson's weight at the coupling `β` stands at the level `r`, and the block at the level `k` of
a function of the finest field, its mean given the field of the level. `plaqSum s`: the sum of
`s (U_p)` over the plaquettes; `plaqCubeCellField s x`: the cell field, the mean of `s (U_p) / s 1`
over the 24 faces of the unit cube at `x`. `reading c X f`: the finite combination
`∑ i, c i * f (X i)` of the values of `f` at given fields. `ladSpread`: the variance of the action
under the law of the finest field given the field of a level.

## What it proves

1. THE SLOPES IN THE COUPLING, EXACT AT EVERY LEVEL AND EVERY FIELD, the kernels and the costs held
   fixed: that of the weight is the weight times the block of the action (`hasDerivAt_ladWeight`),
   that of its logarithm is THE BLOCK OF THE ACTION (`hasDerivAt_log_ladWeight`), and that of the
   block of a continuous function `F` is the block of `F S` less the product of the blocks of `F`
   and of the action `S` (`hasDerivAt_ladBlock`).
2. THE CELL FIELD: at every level its blocks over all places sum up to the block of the action over
   `6 s 1` (`sum_ladBlock_cell`, `sum_reading_cell`).
3. A SLOPE FROM VALUES (`abs_slope_le_of_interval`): a function that is at most `E` on the interval
   of the half length `h` about `β`, with a second derivative at most `M` there, has at `β` a slope
   at most `E / h + M h`.
4. ONE SIZE OF THE BLOCK AT EVERY LEVEL, FROM TWO HYPOTHESES (`abs_reading_block_sub_le`). With
   (V) `StepValues`: on the interval of the half length `h j` the readings of the logarithms of the
       weights at the levels `j` and `j + 1` differ as given numbers `g j` do, up to `E j`, and
   (M) `StepBends`: the readings of the spreads differ as the second derivatives of `g j` do, up to
       `M j`,
   the reading of the block of the action at the level `k` is the reading of the action itself plus
   the difference of the slopes of `g`, up to the sum of `E j / h j + M j h j` over the steps
   between.
5. THE SUM IS FREE OF THE NUMBER OF THE LEVELS (`sum_errors_le`,
   `abs_reading_block_sub_le_uniform`): with numbers `K j ≥ K₀ + b (j - k)`, half lengths `K j /
   8`, `E j ≤ C K j ^ (-ε)` and `M j ≤ C K j ^ (-(2 + ε))` it is at most `9 C (K₀ ^ (-(1 + ε)) + K₀
   ^ (-ε) / (ε b))`.

## The proof

The weight of a level times the block of `F` is one integral of the weight of the level above times
the block there (`ladNum_step`), so it is linear in the finest function `exp (β S) F`. The second
order remainder of the exponential, at most `(B h) ^ 2` where `|S| ≤ B` and `|h| B ≤ 1`, is a
multiple of the finest weight, and a multiple of the weight passes to every level with the same
constant (`abs_ladNum_add_sub_le`). So the slope at the finest level is the slope at every level.
For 3: the mean value theorem gives a point with the slope of the chord, at most `E / h`, and the
second derivative the way back to `β`. For 4: 3 at every step, for the difference of two
neighbouring levels less the difference of the numbers. For 5: `ε b (x + b) ^ (-(1 + ε)) ≤ x ^ (-ε)
- (x + b) ^ (-ε)`, by Bernoulli's inequality.

## The row

Root 2840 has the levels of a ladder, their blocks and covariances at one coupling. Here the
coupling moves, and the block of the action is read off the logarithm of the weight of the level
alone. (V) speaks of values at neighbouring couplings and (M) of a crude second derivative; neither
names the block whose size is concluded.

## The constants at the values the hypotheses force

With `h j = K j / 8` a value error of the order `K j ^ (-ε)` costs `8 K j ^ (-(1 + ε))` in the
slope: the interval pays one power of `K j`, and that power is what makes the sum over the levels
converge when `K j` grows linearly. In the recursion of Migdal and Kadanoff for SU(2) in four
dimensions, nine levels with fixed kernels, computed apart from the proof: `E j` is about `0.08 / K
j` and `M j` about `0.15 / K j ^ 3`, so `ε = 1`, `C = 0.15`; with the growth `b = 0.1287` a level
the bound is `1.35 / K₀ ^ 2 + 10.5 / K₀`, below one half from `K₀ = 22` on. AGAINST THE QUANTITY IT
STANDS BESIDE: the slope itself, `1.0236` at `K₀ = 3.06`, `1.0045` at `9.12`, `1.0009` at `23.1` in
the same recursion.

## The controls

With one level, `k = r`, both sides of 4 are zero. With `F = 1` the slope of the block is zero, the
block of one being one (`ladBlock_one`). A chain of numbers `κ j` whose values keep the distance of
the comparison numbers up to `E j` on an interval that does not grow with `K j` has the sum of `E j
/ h` in 4, which grows with the number of the levels when `E j` is of the order `1 / K j`. The
forged claim is 3 without the term `M h`; the function `E sin (π (b - β) / (2 h))`, with the slope
`π E / (2 h)` at `β`, refutes it.

## The field it works towards

The size of the block of the cell field at every level, asked by the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371) for every order with one constant: the second premise of
the end theorem of SU(2) (root 2769). (V) is the member of the class of a level that holds its
quadratic form at the unit field, read with a kernel held fixed at couplings within an eighth of the
sharpness; (M) is asked with a crude constant.

## The names it supplies

`hasDerivAt_of_abs_sub_le_sq`; `abs_slope_le_of_interval`; `abs_slope_sub_le_sum`;
`rpow_neg_step_le`; `sum_rpow_neg_le`; `exists_abs_le_of_continuous`; `integrable_of_continuous`;
`ladNum`; `ladNum_top`; `ladNum_step`; `continuous_ladNum`; `abs_ladNum_add_sub_le`;
`hasDerivAt_ladNum`; `ladBlock_one`; `hasDerivAt_ladWeight`; `hasDerivAt_log_ladWeight`;
`hasDerivAt_ladBlock`; `ladSpread`; `ladBlock_const_mul`; `ladBlock_finsetSum`;
`sum_ladBlock_cell`; `reading`; `hasDerivAt_reading_log`; `hasDerivAt_reading_block`;
`StepValues`; `StepBends`; `abs_reading_block_sub_le`; `sum_errors_le`;
`abs_reading_block_sub_le_uniform`; `sum_reading_cell`.

## The domain of the statements

Section 1: real functions. Sections 2 to 5: every compact group with a second countable Hausdorff
topology, every continuous real function `s` of the group, every ladder with the laws of root 2840
(any link kernels, any continuous positive gauge invariant costs), every coupling, every number of
levels, the lattices `scaleBox4D j Nc` over every box. Every statement is one about a finite
lattice.
-/

set_option autoImplicit false

namespace Aperanton.SlopeInTheCouplingOfTheLevelsOfALadder4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.ContinuumO4Restoration4D (plaqCubeCellField continuous_plaqCubeCellField)
open Aperanton.Klitys (plaqSum continuous_plaqSum)
open Aperanton.CubeFieldStaticResponse4D (sum_plaqCubeCellField)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D

noncomputable section
/-! ## Section 1. Facts on one real variable -/

section Real

/-- A function whose increment at `β` is linear up to a multiple of the square of the step has the
    slope of the linear part as its derivative. -/
theorem hasDerivAt_of_abs_sub_le_sq {f : ℝ → ℝ} {D β K h₀ : ℝ} (h0 : 0 < h₀)
    (H : ∀ h : ℝ, |h| ≤ h₀ → |f (β + h) - f β - h * D| ≤ K * h ^ 2) : HasDerivAt f D β := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ ↦ h ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h0] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), smul_eq_mul]
  exact H h hh.le

/-- **THE SLOPE FROM THE VALUES**: on an interval of the half length `h` about `β`, a function with
    values at most `E` and a second derivative at most `M` has at `β` a slope at most
    `E / h + M h`. -/
theorem abs_slope_le_of_interval {e e₁ e₂ : ℝ → ℝ} {β h E M : ℝ} (hh : 0 < h)
    (h1 : ∀ b, |b - β| ≤ h → HasDerivAt e (e₁ b) b)
    (h2 : ∀ b, |b - β| ≤ h → HasDerivAt e₁ (e₂ b) b)
    (hE : ∀ b, |b - β| ≤ h → |e b| ≤ E) (hM : ∀ b, |b - β| ≤ h → |e₂ b| ≤ M) :
    |e₁ β| ≤ E / h + M * h := by
  have hmem : ∀ b, b ∈ Set.Icc (β - h) (β + h) → |b - β| ≤ h := fun b hb ↦
    abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope e e₁ (by linarith : β - h < β + h)
    (fun b hb ↦ (h1 b (hmem b hb)).continuousAt.continuousWithinAt)
    fun b hb ↦ h1 b (hmem b ⟨hb.1.le, hb.2.le⟩)
  have hξ' := hmem ξ ⟨hξ.1.le, hξ.2.le⟩
  have a1 : |e₁ ξ| ≤ E / h := by
    have hup := hE (β + h) (by rw [add_sub_cancel_left, abs_of_pos hh])
    have hdn := hE (β - h) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh])
    have t := (abs_sub (e (β + h)) (e (β - h))).trans (add_le_add hup hdn)
    have hw : β + h - (β - h) = 2 * h := by ring
    rw [hs, hw, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * h),
      div_le_div_iff₀ (by linarith) hh]
    have := mul_le_mul_of_nonneg_right t hh.le
    linarith
  have a2 : |e₁ ξ - e₁ β| ≤ M * h := by
    have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := e₁) (f' := e₂)
      (s := Set.Icc (β - h) (β + h)) (C := M) (x := β) (y := ξ)
      (fun b hb ↦ (h2 b (hmem b hb)).hasDerivWithinAt)
      (fun b hb ↦ by rw [Real.norm_eq_abs]; exact hM b (hmem b hb)) (convex_Icc _ _)
      ⟨by linarith, by linarith⟩ ⟨hξ.1.le, hξ.2.le⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at k
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM β (by rw [sub_self, abs_zero]; exact hh.le))
    exact k.trans (mul_le_mul_of_nonneg_left hξ' hM0)
  have e : e₁ β = e₁ ξ - (e₁ ξ - e₁ β) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add a1 a2)

/-- **THE SLOPES ALONG A CHAIN OF NUMBERS.** `κ j` is the number of the level `j` as a function of
    the coupling, `g j` a comparison number. If on the interval of the half length `h j` about `β`
    the difference of two neighbouring levels is the difference of the comparison numbers up to
    `E j`, and the second derivatives agree up to `M j`, then the slope at the level `k` is the
    slope at the level `r` plus the difference of the slopes of `g`, up to the sum of
    `E j / h j + M j h j` over the levels between. -/
theorem abs_slope_sub_le_sum {κ σ τ g g₁ g₂ : ℕ → ℝ → ℝ} {β H : ℝ} {h E M : ℕ → ℝ} {r : ℕ}
    (hκ : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (κ j) (σ j b) b)
    (hσ : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (σ j) (τ j b) b)
    (hg : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (g j) (g₁ j b) b)
    (hg₁ : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (g₁ j) (g₂ j b) b)
    (hh : ∀ j < r, 0 < h j ∧ h j ≤ H)
    (hE : ∀ j < r, ∀ b, |b - β| ≤ h j →
      |κ j b - κ (j + 1) b - (g j b - g (j + 1) b)| ≤ E j)
    (hM : ∀ j < r, ∀ b, |b - β| ≤ h j →
      |τ j b - τ (j + 1) b - (g₂ j b - g₂ (j + 1) b)| ≤ M j) :
    ∀ n k : ℕ, k + n = r →
      |σ k β - σ r β - (g₁ k β - g₁ r β)| ≤
        ∑ j ∈ Finset.Ico k r, (E j / h j + M j * h j) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have e : k = r := by omega
    rw [e, Finset.Ico_self, Finset.sum_empty, sub_self, sub_self, sub_self, abs_zero]
  | succ n ih =>
    intro k hk
    have hkr : k < r := by omega
    have hk1 : k + 1 ≤ r := hkr
    have one := abs_slope_le_of_interval (β := β)
      (e := fun b ↦ κ k b - κ (k + 1) b - (g k b - g (k + 1) b))
      (e₁ := fun b ↦ σ k b - σ (k + 1) b - (g₁ k b - g₁ (k + 1) b))
      (e₂ := fun b ↦ τ k b - τ (k + 1) b - (g₂ k b - g₂ (k + 1) b)) (hh k hkr).1
      (fun b hb ↦ ((hκ k hkr.le b (hb.trans (hh k hkr).2)).fun_sub
        (hκ (k + 1) hk1 b (hb.trans (hh k hkr).2))).fun_sub
          ((hg k hkr.le b (hb.trans (hh k hkr).2)).fun_sub
            (hg (k + 1) hk1 b (hb.trans (hh k hkr).2))))
      (fun b hb ↦ ((hσ k hkr.le b (hb.trans (hh k hkr).2)).fun_sub
        (hσ (k + 1) hk1 b (hb.trans (hh k hkr).2))).fun_sub
          ((hg₁ k hkr.le b (hb.trans (hh k hkr).2)).fun_sub
            (hg₁ (k + 1) hk1 b (hb.trans (hh k hkr).2)))) (hE k hkr) (hM k hkr)
    rw [Finset.sum_eq_sum_Ico_succ_bot hkr]
    have e : σ k β - σ r β - (g₁ k β - g₁ r β) =
        (σ k β - σ (k + 1) β - (g₁ k β - g₁ (k + 1) β)) +
          (σ (k + 1) β - σ r β - (g₁ (k + 1) β - g₁ r β)) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add one (ih (k + 1) (by omega)))

/-- One step of a sum of powers of numbers that grow by `b`: `ε b (x + b) ^ (-(1 + ε))` is at most
    the fall of `x ^ (-ε)`. -/
theorem rpow_neg_step_le {x b ε : ℝ} (hx : 0 < x) (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * b * (x + b) ^ (-(1 + ε)) ≤ x ^ (-ε) - (x + b) ^ (-ε) := by
  have hy : 0 < x + b := by linarith
  have ht0 : 0 < b / (x + b) := div_pos hb hy
  have ht1 : b / (x + b) < 1 := (div_lt_one hy).mpr (by linarith)
  have hxy : x = (x + b) * (1 + -(b / (x + b))) := by
    field_simp
    ring
  have hu : 0 < 1 + -(b / (x + b)) := by linarith
  have hbern : (1 + -(b / (x + b))) ^ ε ≤ 1 + ε * -(b / (x + b)) :=
    rpow_one_add_le_one_add_mul_self (by linarith) hε.le hε1
  have hu' : 0 < (1 + -(b / (x + b))) ^ ε := Real.rpow_pos_of_pos hu ε
  have hεt : ε * (b / (x + b)) < 1 := by nlinarith
  have hinv : 1 + ε * (b / (x + b)) ≤ (1 + -(b / (x + b))) ^ (-ε) := by
    rw [Real.rpow_neg hu.le, ← one_div, le_div_iff₀ hu']
    have h1 : 0 ≤ 1 + ε * (b / (x + b)) := by positivity
    refine (mul_le_mul_of_nonneg_left hbern h1).trans ?_
    nlinarith [sq_nonneg (ε * (b / (x + b)))]
  have hyε : 0 < (x + b) ^ (-ε) := Real.rpow_pos_of_pos hy _
  have hxε : x ^ (-ε) = (x + b) ^ (-ε) * (1 + -(b / (x + b))) ^ (-ε) := by
    conv_lhs => rw [hxy]
    exact Real.mul_rpow hy.le hu.le
  have hsplit : (x + b) ^ (-(1 + ε)) = (x + b) ^ (-ε) / (x + b) := by
    rw [show -(1 + ε) = -ε - 1 by ring, Real.rpow_sub_one hy.ne']
  rw [hsplit, hxε]
  have k := mul_le_mul_of_nonneg_left hinv hyε.le
  have e : ε * b * ((x + b) ^ (-ε) / (x + b)) = (x + b) ^ (-ε) * (ε * (b / (x + b))) := by ring
  rw [e]
  linarith

/-- **A SUM OVER LEVELS WHOSE NUMBERS GROW BY AT LEAST `b` A LEVEL**: the sum of
    `(K + b i) ^ (-(1 + ε))` over any number of levels is at most
    `K ^ (-(1 + ε)) + K ^ (-ε) / (ε b)`. -/
theorem sum_rpow_neg_le {K b ε : ℝ} (hK : 0 < K) (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (K + b * i) ^ (-(1 + ε)) ≤ K ^ (-(1 + ε)) + K ^ (-ε) / (ε * b) := by
  have hεb : 0 < ε * b := mul_pos hε hb
  have main : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (K + b * i) ^ (-(1 + ε)) ≤
      K ^ (-(1 + ε)) + (K ^ (-ε) - (K + b * m) ^ (-ε)) / (ε * b) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hx : 0 < K + b * m := by positivity
      have k := rpow_neg_step_le hx hb hε hε1
      have e : K + b * ((m + 1 : ℕ) : ℝ) = K + b * m + b := by push_cast; ring
      rw [e]
      have k' : (K + b * m + b) ^ (-(1 + ε)) ≤
          ((K + b * m) ^ (-ε) - (K + b * m + b) ^ (-ε)) / (ε * b) := by
        rw [le_div_iff₀ hεb]
        linarith
      have s : (K ^ (-ε) - (K + b * m) ^ (-ε)) / (ε * b) +
          ((K + b * m) ^ (-ε) - (K + b * m + b) ^ (-ε)) / (ε * b) =
          (K ^ (-ε) - (K + b * m + b) ^ (-ε)) / (ε * b) := by ring
      linarith
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Finset.sum_range_zero]
    positivity
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine (main m).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hεb.le))
    have : 0 ≤ (K + b * m) ^ (-ε) := Real.rpow_nonneg (by positivity) _
    linarith

end Real

/-! ## Section 2. The weight of a level is linear in its finest function -/

section Ladder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {s : G → ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc}
  {Rd : LadderReads Nc}

omit [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
/-- A continuous function of the links has a bound. -/
theorem exists_abs_le_of_continuous {N : Fin 4 → ℕ} {f : (Link4D N → G) → ℝ}
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ U, |f U| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun U ↦ by
    have h := hC U (Set.mem_univ U)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)⟩

theorem integrable_of_continuous {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {f : (Link4D N → G) → ℝ}
    (hf : Continuous f) : Integrable f (linkHaar4D G N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **THE WEIGHT OF A LEVEL TIMES THE BLOCK** of a function `F` of the finest field at the level. -/
def ladNum (s : G → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc)
    (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (k : ℕ)
    (V : Link4D (scaleBox4D k Nc) → G) : ℝ :=
  ladWeight G s β Nc Kr r k V * ladBlock s β Nc Kr r F k V

omit [T2Space G] [SecondCountableTopology G] in
theorem ladNum_top (β : ℝ) {r : ℕ} (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (U : Link4D (scaleBox4D r Nc) → G) :
    ladNum s β Nc Kr r F r U = Real.exp (β * plaqSum s U) * F U := by
  unfold ladNum
  rw [ladWeight_top, ladBlock_top]
  rfl

/-- **ONE STEP**: below the finest level the weight times the block is one integral, linear in the
    weight times the block of the level above. -/
theorem ladNum_step (hs : Continuous s) (β : ℝ) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k < r) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D (scaleBox4D k Nc) → G) :
    ladNum s β Nc Kr r F k V = Kr.cost k V *
      ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G, kerOf (Kr.ker k) U V *
        (ladNum s β Nc Kr r F (k + 1) U / facMass G (Kr.ker k) (Kr.cost k) U)
          ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)) := by
  obtain ⟨hWc, hWp⟩ := ladFine_props G hs β Nc hKr r k
  have hpos := (hKr.step k).link.kerStepWeight_pos G hWc hWp V
  have h1 : ladBlock s β Nc Kr r F k V =
      ladStep s β Nc Kr r k (ladBlock s β Nc Kr r F (k + 1)) V := by
    rw [ladBlock_step s β Nc Kr hk F]
  unfold ladNum
  rw [ladWeight_step_apply G s β Nc Kr hk V, h1, ladStep_eq_quot, mul_assoc,
    mul_div_cancel₀ _ hpos.ne']
  refine congrArg (Kr.cost k V * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change kerOf (Kr.ker k) U V * (ladWeight G s β Nc Kr r (k + 1) U /
      facMass G (Kr.ker k) (Kr.cost k) U * ladBlock s β Nc Kr r F (k + 1) U) =
    kerOf (Kr.ker k) U V * (ladWeight G s β Nc Kr r (k + 1) U *
      ladBlock s β Nc Kr r F (k + 1) U / facMass G (Kr.ker k) (Kr.cost k) U)
  ring

theorem continuous_ladNum (hs : Continuous s) (β : ℝ) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    Continuous (ladNum s β Nc Kr r F k) :=
  (ladWeight_props G hs β Nc hKr r k).1.mul (continuous_ladBlock hs β Nc hKr r hF k hk)

/-- **THE INCREMENT IN THE COUPLING AT EVERY LEVEL AT ONCE.** With `|S| ≤ B` for the action `S` and
    `|F| ≤ C`, for a step `h` with `|h| B ≤ 1`: at every level the weight times the block of `F`
    moves by `h` times the weight times the block of `F S`, up to `C (B h) ^ 2` times the weight,
    one constant for all levels. -/
theorem abs_ladNum_add_sub_le (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) (β : ℝ) {r : ℕ}
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) {B C : ℝ} (_hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C) (hB : ∀ U : Link4D (scaleBox4D r Nc) → G, |plaqSum s U| ≤ B)
    (hC : ∀ U, |F U| ≤ C) {h : ℝ} (hh : |h| * B ≤ 1) :
    ∀ n k : ℕ, k + n = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      |ladNum s (β + h) Nc Kr r F k V - ladNum s β Nc Kr r F k V -
          h * ladNum s β Nc Kr r (fun U ↦ F U * plaqSum s U) k V| ≤
        C * (B * h) ^ 2 * ladWeight G s β Nc Kr r k V := by
  have hFS : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ F U * plaqSum s U :=
    hF.mul (continuous_plaqSum hs)
  intro n
  induction n with
  | zero =>
    intro k hk V
    obtain rfl : k = r := by omega
    rw [ladNum_top, ladNum_top, ladNum_top, ladWeight_top]
    have hS := hB V
    have hx : |h * plaqSum s V| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hS (abs_nonneg h)).trans hh
    have hexp := Real.abs_exp_sub_one_sub_id_le hx
    have e : Real.exp ((β + h) * plaqSum s V) * F V - Real.exp (β * plaqSum s V) * F V -
        h * (Real.exp (β * plaqSum s V) * (F V * plaqSum s V)) =
        Real.exp (β * plaqSum s V) * F V *
          (Real.exp (h * plaqSum s V) - 1 - h * plaqSum s V) := by
      rw [add_mul, Real.exp_add]
      ring
    have hsq : (h * plaqSum s V) ^ 2 ≤ (B * h) ^ 2 := by
      rw [mul_pow, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
      rw [← sq_abs (plaqSum s V)]
      exact pow_le_pow_left₀ (abs_nonneg _) hS 2
    have hw : wilsonBoltzmann4D s β V = Real.exp (β * plaqSum s V) := rfl
    rw [e, abs_mul, abs_mul, Real.abs_exp, hw]
    calc Real.exp (β * plaqSum s V) * |F V| *
          |Real.exp (h * plaqSum s V) - 1 - h * plaqSum s V|
        ≤ Real.exp (β * plaqSum s V) * C * (B * h) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hC V) (Real.exp_pos _).le) (hexp.trans hsq)
            (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hC0)
      _ = C * (B * h) ^ 2 * Real.exp (β * plaqSum s V) := by ring
  | succ n ih =>
    intro k hk V
    have hkr : k < r := by omega
    have IH := ih (k + 1) (by omega)
    have hmc : Continuous (facMass G (Kr.ker k) (Kr.cost k)) :=
      (hKr.step k).continuous_facMass (hKr.cost_cont k)
    have hmp : ∀ U, 0 < facMass G (Kr.ker k) (Kr.cost k) U :=
      (hKr.step k).facMass_pos (hKr.cost_cont k) (hKr.cost_pos k)
    have hkc : Continuous fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦ kerOf (Kr.ker k) U V :=
      (hKr.step k).link.continuous_kerOf V
    have hkp : ∀ U : Link4D (scaleBox4D (k + 1) Nc) → G, 0 < kerOf (Kr.ker k) U V :=
      fun U ↦ (hKr.step k).link.kerOf_pos U V
    have hWc := (ladWeight_props G hs β Nc hKr r (k + 1)).1
    let μ := linkHaar4D G (scaleBox4D (k + 1) Nc)
    let f₁ : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ := fun U ↦ kerOf (Kr.ker k) U V *
      (ladNum s (β + h) Nc Kr r F (k + 1) U / facMass G (Kr.ker k) (Kr.cost k) U)
    let f₂ : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ := fun U ↦ kerOf (Kr.ker k) U V *
      (ladNum s β Nc Kr r F (k + 1) U / facMass G (Kr.ker k) (Kr.cost k) U)
    let f₃ : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ := fun U ↦ kerOf (Kr.ker k) U V *
      (ladNum s β Nc Kr r (fun U ↦ F U * plaqSum s U) (k + 1) U /
        facMass G (Kr.ker k) (Kr.cost k) U)
    let w : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ := fun U ↦ kerOf (Kr.ker k) U V *
      (ladWeight G s β Nc Kr r (k + 1) U / facMass G (Kr.ker k) (Kr.cost k) U)
    have c₁ : Continuous f₁ := hkc.mul ((continuous_ladNum hs (β + h) hKr hkr hF).div hmc
      fun U ↦ (hmp U).ne')
    have c₂ : Continuous f₂ := hkc.mul ((continuous_ladNum hs β hKr hkr hF).div hmc
      fun U ↦ (hmp U).ne')
    have c₃ : Continuous f₃ := hkc.mul ((continuous_ladNum hs β hKr hkr hFS).div hmc
      fun U ↦ (hmp U).ne')
    have cw : Continuous w := hkc.mul (hWc.div hmc fun U ↦ (hmp U).ne')
    have i₁ : Integrable f₁ μ := integrable_of_continuous c₁
    have i₂ : Integrable f₂ μ := integrable_of_continuous c₂
    have i₃ : Integrable f₃ μ := integrable_of_continuous c₃
    have i₁₂ : Integrable (fun U ↦ f₁ U - f₂ U) μ := i₁.sub i₂
    have i₄ : Integrable (fun U ↦ h * f₃ U) μ := i₃.const_mul h
    have s₁ : ∫ U, (f₁ U - f₂ U) ∂μ = (∫ U, f₁ U ∂μ) - ∫ U, f₂ U ∂μ := integral_sub i₁ i₂
    have s₂ : ∫ U, (f₁ U - f₂ U - h * f₃ U) ∂μ =
        (∫ U, (f₁ U - f₂ U) ∂μ) - ∫ U, h * f₃ U ∂μ := integral_sub i₁₂ i₄
    have s₃ : ∫ U, h * f₃ U ∂μ = h * ∫ U, f₃ U ∂μ := integral_const_mul h f₃
    have sw : ∫ U, C * (B * h) ^ 2 * w U ∂μ = C * (B * h) ^ 2 * ∫ U, w U ∂μ :=
      integral_const_mul _ w
    have hcost := hKr.cost_pos k V
    have n₁ : ladNum s (β + h) Nc Kr r F k V = Kr.cost k V * ∫ U, f₁ U ∂μ :=
      ladNum_step hs (β + h) hKr hkr F V
    have n₂ : ladNum s β Nc Kr r F k V = Kr.cost k V * ∫ U, f₂ U ∂μ :=
      ladNum_step hs β hKr hkr F V
    have n₃ : ladNum s β Nc Kr r (fun U ↦ F U * plaqSum s U) k V = Kr.cost k V * ∫ U, f₃ U ∂μ :=
      ladNum_step hs β hKr hkr _ V
    have nw : ladWeight G s β Nc Kr r k V = Kr.cost k V * ∫ U, w U ∂μ :=
      ladWeight_step_apply G s β Nc Kr hkr V
    have point : ∀ U, |f₁ U - f₂ U - h * f₃ U| ≤ C * (B * h) ^ 2 * w U := fun U ↦ by
      have e : f₁ U - f₂ U - h * f₃ U = kerOf (Kr.ker k) U V *
          ((ladNum s (β + h) Nc Kr r F (k + 1) U - ladNum s β Nc Kr r F (k + 1) U -
            h * ladNum s β Nc Kr r (fun U ↦ F U * plaqSum s U) (k + 1) U) /
              facMass G (Kr.ker k) (Kr.cost k) U) := by
        change kerOf (Kr.ker k) U V * _ - kerOf (Kr.ker k) U V * _ -
          h * (kerOf (Kr.ker k) U V * _) = _
        ring
      have e' : C * (B * h) ^ 2 * w U = kerOf (Kr.ker k) U V *
          (C * (B * h) ^ 2 * ladWeight G s β Nc Kr r (k + 1) U /
            facMass G (Kr.ker k) (Kr.cost k) U) := by
        change C * (B * h) ^ 2 * (kerOf (Kr.ker k) U V * _) = _
        ring
      rw [e, e', abs_mul, abs_div, abs_of_pos (hkp U), abs_of_pos (hmp U)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (IH U) (hmp U).le) (hkp U).le
    have whole : |∫ U, (f₁ U - f₂ U - h * f₃ U) ∂μ| ≤ ∫ U, C * (B * h) ^ 2 * w U ∂μ :=
      (abs_integral_le_integral_abs).trans (integral_mono
        (integrable_of_continuous ((c₁.sub c₂).sub (continuous_const.mul c₃)).abs)
        (integrable_of_continuous (continuous_const.mul cw)) point)
    have e : Kr.cost k V * (∫ U, f₁ U ∂μ) - Kr.cost k V * (∫ U, f₂ U ∂μ) -
        h * (Kr.cost k V * ∫ U, f₃ U ∂μ) =
        Kr.cost k V * ∫ U, (f₁ U - f₂ U - h * f₃ U) ∂μ := by
      rw [s₂, s₁, s₃]
      ring
    rw [n₁, n₂, n₃, nw, e, abs_mul, abs_of_pos hcost]
    refine (mul_le_mul_of_nonneg_left whole hcost.le).trans (le_of_eq ?_)
    rw [sw]
    ring

/-- **THE SLOPE IN THE COUPLING OF THE WEIGHT TIMES THE BLOCK** of `F` is the weight times the block
    of `F` times the action. -/
theorem hasDerivAt_ladNum (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) (β : ℝ)
    (V : Link4D (scaleBox4D k Nc) → G) :
    HasDerivAt (fun b ↦ ladNum s b Nc Kr r F k V)
      (ladNum s β Nc Kr r (fun U ↦ F U * plaqSum s U) k V) β := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_continuous
    (continuous_plaqSum hs : Continuous (plaqSum s : (Link4D (scaleBox4D r Nc) → G) → ℝ))
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_continuous hF
  have hB1 : 0 < B + 1 := by linarith
  refine hasDerivAt_of_abs_sub_le_sq (h₀ := 1 / (B + 1))
    (K := C * B ^ 2 * ladWeight G s β Nc Kr r k V) (div_pos one_pos hB1) fun h hh ↦ ?_
  have hh' : |h| * B ≤ 1 := by
    rw [le_div_iff₀ hB1] at hh
    linarith [abs_nonneg h]
  exact (abs_ladNum_add_sub_le hs hKr β hF hB0 hC0 hB hC hh' (r - k) k (by omega) V).trans
    (le_of_eq (by ring))

/-! ## Section 3. The slopes of the weight, of its logarithm and of a block -/

/-- The block of the function one is one at every level. -/
theorem ladBlock_one (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) (β : ℝ) {r : ℕ} :
    ∀ n k : ℕ, k + n = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      ladBlock s β Nc Kr r (fun _ ↦ 1) k V = 1 := by
  intro n
  induction n with
  | zero =>
    intro k hk V
    obtain rfl : k = r := by omega
    rw [ladBlock_top]
  | succ n ih =>
    intro k hk V
    have hkr : k < r := by omega
    have e : ladBlock s β Nc Kr r (fun _ ↦ 1) (k + 1) = fun _ ↦ 1 :=
      funext fun U ↦ ih (k + 1) (by omega) U
    obtain ⟨hWc, hWp⟩ := ladFine_props G hs β Nc hKr r k
    have hpos := (hKr.step k).link.kerStepWeight_pos G hWc hWp V
    have h1 : ladBlock s β Nc Kr r (fun _ ↦ 1) k V =
        ladStep s β Nc Kr r k (ladBlock s β Nc Kr r (fun _ ↦ 1) (k + 1)) V := by
      rw [ladBlock_step s β Nc Kr hkr]
    have h2 : (fun U ↦ ladFine G s β Nc Kr r k U * (1 : ℝ)) = ladFine G s β Nc Kr r k :=
      funext fun U ↦ mul_one _
    rw [h1, e, ladStep_eq_quot, h2]
    exact div_self hpos.ne'

/-- **THE SLOPE OF THE WEIGHT OF A LEVEL IN THE COUPLING**, the kernels and the costs of the ladder
    held fixed: the weight times the block of the action. -/
theorem hasDerivAt_ladWeight (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) (β : ℝ) (V : Link4D (scaleBox4D k Nc) → G) :
    HasDerivAt (fun b ↦ ladWeight G s b Nc Kr r k V)
      (ladWeight G s β Nc Kr r k V * ladBlock s β Nc Kr r (plaqSum s) k V) β := by
  have k1 := hasDerivAt_ladNum hs hKr hk
    (continuous_const : Continuous fun _ : Link4D (scaleBox4D r Nc) → G ↦ (1 : ℝ)) β V
  have e1 : (fun b ↦ ladNum s b Nc Kr r (fun _ ↦ 1) k V) =
      fun b ↦ ladWeight G s b Nc Kr r k V := funext fun b ↦ by
    unfold ladNum
    rw [ladBlock_one hs hKr b (r - k) k (by omega) V, mul_one]
  have e2 : (fun U : Link4D (scaleBox4D r Nc) → G ↦ 1 * plaqSum s U) = plaqSum s :=
    funext fun U ↦ one_mul _
  rw [e1, e2] at k1
  exact k1

/-- **THE SLOPE OF THE LOGARITHM OF THE WEIGHT OF A LEVEL IS THE BLOCK OF THE ACTION**, exactly, at
    every field of the level. -/
theorem hasDerivAt_log_ladWeight (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) (β : ℝ) (V : Link4D (scaleBox4D k Nc) → G) :
    HasDerivAt (fun b ↦ Real.log (ladWeight G s b Nc Kr r k V))
      (ladBlock s β Nc Kr r (plaqSum s) k V) β := by
  have hw := ((ladWeight_props G hs β Nc hKr r k).2 V).ne'
  have h := (hasDerivAt_ladWeight hs hKr hk β V).log hw
  rwa [mul_div_cancel_left₀ _ hw] at h

/-- **THE SLOPE OF THE BLOCK OF A FUNCTION** of the finest field in the coupling: the covariance of
    the function and the action under the law of the finest field given the field of the level. -/
theorem hasDerivAt_ladBlock (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) (β : ℝ)
    (V : Link4D (scaleBox4D k Nc) → G) :
    HasDerivAt (fun b ↦ ladBlock s b Nc Kr r F k V)
      (ladBlock s β Nc Kr r (fun U ↦ F U * plaqSum s U) k V -
        ladBlock s β Nc Kr r F k V * ladBlock s β Nc Kr r (plaqSum s) k V) β := by
  have hw : ∀ b, ladWeight G s b Nc Kr r k V ≠ 0 := fun b ↦
    ((ladWeight_props G hs b Nc hKr r k).2 V).ne'
  have e : (fun b ↦ ladBlock s b Nc Kr r F k V) =
      fun b ↦ ladNum s b Nc Kr r F k V / ladWeight G s b Nc Kr r k V := funext fun b ↦ by
    unfold ladNum
    rw [mul_div_cancel_left₀ _ (hw b)]
  rw [e]
  have h := (hasDerivAt_ladNum hs hKr hk hF β V).fun_div (hasDerivAt_ladWeight hs hKr hk β V) (hw β)
  refine h.congr_deriv ?_
  unfold ladNum
  have h0 := hw β
  field_simp

/-- **THE SPREAD OF THE ACTION AT A LEVEL**: its variance under the law of the finest field given
    the field of the level. -/
def ladSpread (s : G → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc)
    (r k : ℕ) (V : Link4D (scaleBox4D k Nc) → G) : ℝ :=
  ladBlock s β Nc Kr r (fun U ↦ plaqSum s U * plaqSum s U) k V -
    ladBlock s β Nc Kr r (plaqSum s) k V * ladBlock s β Nc Kr r (plaqSum s) k V

/-! ## Section 4. The sum of the cell field over its places -/

/-- The block of a multiple. -/
theorem ladBlock_const_mul (β : ℝ) {r : ℕ} (c : ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    ∀ n k : ℕ, k + n = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      ladBlock s β Nc Kr r (fun U ↦ c * F U) k V = c * ladBlock s β Nc Kr r F k V := by
  intro n
  induction n with
  | zero =>
    intro k hk V
    obtain rfl : k = r := by omega
    rw [ladBlock_top, ladBlock_top]
  | succ n ih =>
    intro k hk V
    have hkr : k < r := by omega
    have e : ladBlock s β Nc Kr r (fun U ↦ c * F U) (k + 1) =
        fun U ↦ c * ladBlock s β Nc Kr r F (k + 1) U := funext fun U ↦ ih (k + 1) (by omega) U
    have h1 : ladBlock s β Nc Kr r (fun U ↦ c * F U) k V =
        ladStep s β Nc Kr r k (ladBlock s β Nc Kr r (fun U ↦ c * F U) (k + 1)) V := by
      rw [ladBlock_step s β Nc Kr hkr]
    have h2 : ladBlock s β Nc Kr r F k V =
        ladStep s β Nc Kr r k (ladBlock s β Nc Kr r F (k + 1)) V := by
      rw [ladBlock_step s β Nc Kr hkr]
    rw [h1, h2, e, ladStep_const_mul]

/-- The block of a finite sum of continuous functions is the sum of the blocks. -/
theorem ladBlock_finsetSum (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) (β : ℝ) {r : ℕ}
    {ι : Type*} (t : Finset ι) {F : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    ∀ n k : ℕ, k + n = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      ladBlock s β Nc Kr r (fun U ↦ ∑ i ∈ t, F i U) k V =
        ∑ i ∈ t, ladBlock s β Nc Kr r (F i) k V := by
  intro n
  induction n with
  | zero =>
    intro k hk V
    obtain rfl : k = r := by omega
    rw [ladBlock_top]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ladBlock_top]
  | succ n ih =>
    intro k hk V
    have hkr : k < r := by omega
    have hk1 : k + 1 ≤ r := hkr
    have e : ladBlock s β Nc Kr r (fun U ↦ ∑ i ∈ t, F i U) (k + 1) =
        fun U ↦ ∑ i ∈ t, ladBlock s β Nc Kr r (F i) (k + 1) U :=
      funext fun U ↦ ih (k + 1) (by omega) U
    have h1 : ∀ F' : (Link4D (scaleBox4D r Nc) → G) → ℝ, ladBlock s β Nc Kr r F' k V =
        ladStep s β Nc Kr r k (ladBlock s β Nc Kr r F' (k + 1)) V := fun F' ↦ by
      rw [ladBlock_step s β Nc Kr hkr]
    obtain ⟨hWc, _⟩ := ladFine_props G hs β Nc hKr r k
    have hkc := (hKr.step k).link.continuous_kerOf V
    rw [h1, e, ladStep_eq_quot, Finset.sum_congr rfl fun i _ ↦ (h1 (F i)).trans
      (ladStep_eq_quot s β Nc Kr r k _ V), ← Finset.sum_div]
    refine congrArg (· / _) ?_
    unfold kerStepWeight
    have hi : ∀ i ∈ t, Integrable (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
        kerOf (Kr.ker k) U V * (ladFine G s β Nc Kr r k U *
          ladBlock s β Nc Kr r (F i) (k + 1) U)) (linkHaar4D G (scaleBox4D (k + 1) Nc)) :=
      fun i _ ↦ integrable_of_continuous (hkc.mul (hWc.mul
        (continuous_ladBlock hs β Nc hKr r (hF i) (k + 1) hk1)))
    rw [← integral_finsetSum t hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change kerOf (Kr.ker k) U V * (ladFine G s β Nc Kr r k U *
      ∑ i ∈ t, ladBlock s β Nc Kr r (F i) (k + 1) U) = _
    rw [Finset.mul_sum, Finset.mul_sum]

/-- **THE BLOCKS OF THE CELL FIELD OVER ALL ITS PLACES** sum up at every level to the block of the
    action over `6 s(1)`. -/
theorem sum_ladBlock_cell (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) (β : ℝ) {r k : ℕ}
    (hk : k ≤ r) (V : Link4D (scaleBox4D k Nc) → G) :
    ∑ x : Site4D (scaleBox4D r Nc), ladBlock s β Nc Kr r (plaqCubeCellField s x) k V =
      ladBlock s β Nc Kr r (plaqSum s) k V / (6 * s 1) := by
  rw [← ladBlock_finsetSum hs hKr β Finset.univ
    (fun x ↦ continuous_plaqCubeCellField hs x) (r - k) k (by omega) V]
  have e : (fun U : Link4D (scaleBox4D r Nc) → G ↦ ∑ x : Site4D (scaleBox4D r Nc),
      plaqCubeCellField s x U) = fun U ↦ (6 * s 1)⁻¹ * plaqSum s U := funext fun U ↦ by
    rw [sum_plaqCubeCellField, div_eq_inv_mul]
  rw [e, ladBlock_const_mul β _ _ (r - k) k (by omega) V, div_eq_inv_mul]

/-! ## Section 5. The size of the block of the action at every level -/

/-- **A READING OF A LEVEL**: a finite combination of the values of a function at given fields. -/
def reading {N : Fin 4 → ℕ} {n : ℕ} (c : Fin n → ℝ) (X : Fin n → Link4D N → G)
    (f : (Link4D N → G) → ℝ) : ℝ :=
  ∑ i, c i * f (X i)

/-- The slope of a reading of the logarithm of the weight is the reading of the block. -/
theorem hasDerivAt_reading_log (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) {n : ℕ} (c : Fin n → ℝ) (X : Fin n → Link4D (scaleBox4D k Nc) → G) (β : ℝ) :
    HasDerivAt (fun b ↦ reading c X fun V ↦ Real.log (ladWeight G s b Nc Kr r k V))
      (reading c X (ladBlock s β Nc Kr r (plaqSum s) k)) β := by
  unfold reading
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_log_ladWeight hs hKr hk β (X i)).const_mul (c i)

/-- The slope of a reading of the block of the action is the reading of its spread. -/
theorem hasDerivAt_reading_block (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k ≤ r) {n : ℕ} (c : Fin n → ℝ) (X : Fin n → Link4D (scaleBox4D k Nc) → G) (β : ℝ) :
    HasDerivAt (fun b ↦ reading c X (ladBlock s b Nc Kr r (plaqSum s) k))
      (reading c X (ladSpread s β Nc Kr r k)) β := by
  unfold reading
  exact HasDerivAt.fun_sum fun i _ ↦
    (hasDerivAt_ladBlock hs hKr hk (continuous_plaqSum hs) β (X i)).const_mul (c i)

/-- **THE VALUES OF THE STEPS, the hypothesis (V)**: for every step `j < r` and every coupling `b`
    within `h j` of `β`, the kernels held fixed, the readings of the logarithms of the weights at
    the levels `j` and `j + 1` differ as the comparison numbers `g j b` and `g (j + 1) b` do, up to
    `E j`. -/
def StepValues (s : G → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) (r : ℕ)
    {n : ℕ → ℕ} (c : (j : ℕ) → Fin (n j) → ℝ)
    (X : (j : ℕ) → Fin (n j) → Link4D (scaleBox4D j Nc) → G) (g : ℕ → ℝ → ℝ) (β : ℝ)
    (h E : ℕ → ℝ) : Prop :=
  ∀ j < r, ∀ b, |b - β| ≤ h j →
    |(reading (c j) (X j) fun V ↦ Real.log (ladWeight G s b Nc Kr r j V)) -
        (reading (c (j + 1)) (X (j + 1)) fun V ↦ Real.log (ladWeight G s b Nc Kr r (j + 1) V)) -
      (g j b - g (j + 1) b)| ≤ E j

/-- **THE BENDS OF THE STEPS, the hypothesis (M)**: for the same steps and couplings the readings of
    the spreads of the action differ as the second derivatives `g₂` of the comparison numbers do, up
    to `M j`. -/
def StepBends (s : G → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) (r : ℕ)
    {n : ℕ → ℕ} (c : (j : ℕ) → Fin (n j) → ℝ)
    (X : (j : ℕ) → Fin (n j) → Link4D (scaleBox4D j Nc) → G) (g₂ : ℕ → ℝ → ℝ) (β : ℝ)
    (h M : ℕ → ℝ) : Prop :=
  ∀ j < r, ∀ b, |b - β| ≤ h j →
    |reading (c j) (X j) (ladSpread s b Nc Kr r j) -
        reading (c (j + 1)) (X (j + 1)) (ladSpread s b Nc Kr r (j + 1)) -
      (g₂ j b - g₂ (j + 1) b)| ≤ M j

/-- **THE SIZE OF THE BLOCK OF THE ACTION AT EVERY LEVEL, FROM (V) AND (M)**: the reading of the
    block of the action at the level `k` is the reading of the action itself plus the difference of
    the slopes of the comparison numbers, up to the sum of `E j / h j + M j h j` over the steps
    between. -/
theorem abs_reading_block_sub_le (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {β H : ℝ}
    {r : ℕ} {n : ℕ → ℕ} (c : (j : ℕ) → Fin (n j) → ℝ)
    (X : (j : ℕ) → Fin (n j) → Link4D (scaleBox4D j Nc) → G) {g g₁ g₂ : ℕ → ℝ → ℝ}
    (hg : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (g j) (g₁ j b) b)
    (hg₁ : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (g₁ j) (g₂ j b) b) {h E M : ℕ → ℝ}
    (hh : ∀ j < r, 0 < h j ∧ h j ≤ H) (hV : StepValues s Nc Kr r c X g β h E)
    (hM : StepBends s Nc Kr r c X g₂ β h M) {k : ℕ} (hk : k ≤ r) :
    |reading (c k) (X k) (ladBlock s β Nc Kr r (plaqSum s) k) - reading (c r) (X r) (plaqSum s) -
        (g₁ k β - g₁ r β)| ≤ ∑ j ∈ Finset.Ico k r, (E j / h j + M j * h j) := by
  have main := abs_slope_sub_le_sum (β := β) (H := H) (r := r)
    (κ := fun j b ↦ reading (c j) (X j) fun V ↦ Real.log (ladWeight G s b Nc Kr r j V))
    (σ := fun j b ↦ reading (c j) (X j) (ladBlock s b Nc Kr r (plaqSum s) j))
    (τ := fun j b ↦ reading (c j) (X j) (ladSpread s b Nc Kr r j))
    (fun j hj b _ ↦ hasDerivAt_reading_log hs hKr hj (c j) (X j) b)
    (fun j hj b _ ↦ hasDerivAt_reading_block hs hKr hj (c j) (X j) b) hg hg₁ hh hV hM
    (r - k) k (by omega)
  have e : ladBlock s β Nc Kr r (plaqSum s) r = plaqSum s := ladBlock_top s β Nc Kr r _
  simpa only [e] using main

/-- **ONE BOUND FOR EVERY NUMBER OF LEVELS.** Let `K j` be numbers of the levels with
    `K₀ + b (j - k) ≤ K j`, `K₀ > 0`, `b > 0`. If the errors of the values are at most
    `C K j ^ (-ε)` and those of the second derivatives at most `C K j ^ (-(2 + ε))` on the interval
    of the half length `K j / 8`, then the sum of the last theorem is at most
    `9 C (K₀ ^ (-(1 + ε)) + K₀ ^ (-ε) / (ε b))`, which holds no number of levels and tends to zero
    as `K₀` grows. -/
theorem sum_errors_le {K E M : ℕ → ℝ} {K₀ b C ε : ℝ} {k r : ℕ} (hK₀ : 0 < K₀) (hb : 0 < b)
    (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hK : ∀ j ∈ Finset.Ico k r, K₀ + b * ((j - k : ℕ) : ℝ) ≤ K j)
    (hE : ∀ j ∈ Finset.Ico k r, E j ≤ C * K j ^ (-ε))
    (hM : ∀ j ∈ Finset.Ico k r, M j ≤ C * K j ^ (-(2 + ε))) :
    ∑ j ∈ Finset.Ico k r, (E j / (K j / 8) + M j * (K j / 8)) ≤
      9 * C * (K₀ ^ (-(1 + ε)) + K₀ ^ (-ε) / (ε * b)) := by
  have term : ∀ j ∈ Finset.Ico k r, E j / (K j / 8) + M j * (K j / 8) ≤
      9 * C * (K₀ + b * ((j - k : ℕ) : ℝ)) ^ (-(1 + ε)) := fun j hj ↦ by
    have hlow : 0 < K₀ + b * ((j - k : ℕ) : ℝ) := by positivity
    have hKj : 0 < K j := hlow.trans_le (hK j hj)
    have p1 : K j ^ (-ε) / K j = K j ^ (-(1 + ε)) := by
      rw [show -(1 + ε) = -ε - 1 by ring, Real.rpow_sub_one hKj.ne']
    have p2 : K j ^ (-(2 + ε)) * K j = K j ^ (-(1 + ε)) := by
      rw [show -(1 + ε) = -(2 + ε) + 1 by ring, Real.rpow_add_one hKj.ne']
    have hpow : 0 ≤ K j ^ (-(1 + ε)) := Real.rpow_nonneg hKj.le _
    have t1 : E j / (K j / 8) ≤ 8 * C * K j ^ (-(1 + ε)) := by
      refine (div_le_div_of_nonneg_right (hE j hj) (by positivity)).trans (le_of_eq ?_)
      rw [← p1]
      field_simp
    have t2 : M j * (K j / 8) ≤ C * K j ^ (-(1 + ε)) := by
      refine (mul_le_mul_of_nonneg_right (hM j hj) (by positivity)).trans ?_
      have e : C * K j ^ (-(2 + ε)) * (K j / 8) = C * K j ^ (-(1 + ε)) / 8 := by
        rw [← p2]
        ring
      rw [e]
      linarith [mul_nonneg hC hpow]
    have mono : K j ^ (-(1 + ε)) ≤ (K₀ + b * ((j - k : ℕ) : ℝ)) ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_nonpos hlow (hK j hj) (by linarith)
    have t3 := mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ 9 * C)
    linarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (sum_rpow_neg_le hK₀ hb hε hε1 _)
  rw [Nat.add_sub_cancel_left]

/-- **THE BLOCK OF THE ACTION HAS ONE SIZE AT EVERY LEVEL, WITH AN ERROR FREE OF THE NUMBER OF THE
    LEVELS**, from (V) and (M) on the intervals of the half lengths `K j / 8` with the errors
    `C K j ^ (-ε)` and `C K j ^ (-(2 + ε))`, for numbers `K j` that grow by at least `b` a level. -/
theorem abs_reading_block_sub_le_uniform (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd)
    {β H : ℝ} {r : ℕ} {n : ℕ → ℕ} (c : (j : ℕ) → Fin (n j) → ℝ)
    (X : (j : ℕ) → Fin (n j) → Link4D (scaleBox4D j Nc) → G) {g g₁ g₂ : ℕ → ℝ → ℝ}
    (hg : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (g j) (g₁ j b) b)
    (hg₁ : ∀ j ≤ r, ∀ b, |b - β| ≤ H → HasDerivAt (g₁ j) (g₂ j b) b) {K : ℕ → ℝ}
    {K₀ b C ε : ℝ} (hK₀ : 0 < K₀) (hb : 0 < b) (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hKH : ∀ j < r, 0 < K j ∧ K j / 8 ≤ H)
    (hV : StepValues s Nc Kr r c X g β (fun j ↦ K j / 8) fun j ↦ C * K j ^ (-ε))
    (hM : StepBends s Nc Kr r c X g₂ β (fun j ↦ K j / 8) fun j ↦ C * K j ^ (-(2 + ε)))
    {k : ℕ} (hk : k ≤ r) (hK : ∀ j ∈ Finset.Ico k r, K₀ + b * ((j - k : ℕ) : ℝ) ≤ K j) :
    |reading (c k) (X k) (ladBlock s β Nc Kr r (plaqSum s) k) - reading (c r) (X r) (plaqSum s) -
        (g₁ k β - g₁ r β)| ≤ 9 * C * (K₀ ^ (-(1 + ε)) + K₀ ^ (-ε) / (ε * b)) :=
  (abs_reading_block_sub_le hs hKr c X hg hg₁
    (fun j hj ↦ ⟨div_pos (hKH j hj).1 (by norm_num), (hKH j hj).2⟩) hV hM hk).trans
      (sum_errors_le hK₀ hb hC hε hε1 hK (fun _ _ ↦ le_rfl) fun _ _ ↦ le_rfl)

/-- **THE CELL FIELD SUMMED OVER ITS PLACES**: the readings of its blocks sum up to the reading of
    the block of the action over `6 s(1)`. -/
theorem sum_reading_cell (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) (β : ℝ) {r k : ℕ}
    (hk : k ≤ r) {n : ℕ} (c : Fin n → ℝ) (X : Fin n → Link4D (scaleBox4D k Nc) → G) :
    ∑ x : Site4D (scaleBox4D r Nc), reading c X (ladBlock s β Nc Kr r (plaqCubeCellField s x) k) =
      reading c X (ladBlock s β Nc Kr r (plaqSum s) k) / (6 * s 1) := by
  unfold reading
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_ladBlock_cell hs hKr β hk (X i), mul_div_assoc]

end Ladder

end

end Aperanton.SlopeInTheCouplingOfTheLevelsOfALadder4D
