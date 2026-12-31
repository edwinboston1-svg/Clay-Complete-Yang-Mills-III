/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogSumOfLevelsCurvaturePlusSpread4D

/-!
# The weighted level condition, and the Rényi defect of a family of levels
(`Aperanton.WeightedLevelConditionAndTheRenyiDefectOfLevels4D`, `WLC1` to `WLC10`)

Root 1099 writes the second derivative of the log of a sum of levels as the mean curvature plus
the spread of the slopes. Root 1107 derives the sign from one band that holds every slope. This
module derives it from conditions under the level weights, which a family of levels of any size
can meet, and reads the first derivative of the exact form `2 log Z₁ - log Z₂`.

## What it binds

`levelSum`, `slopeSum`, `curvSum`, `curvature_plus_spread`, `concaveOn_log_levelSum`,
`hasDerivAt_log_levelSum`, `levelSum_pos` of root 1099.

## What it proves

1. **`WLC1` (`curvature_beats_spread_of_weighted`).** If the mean curvature plus the variance
   of the slopes, under the level weights, is not positive, the curvature beats the spread.
2. **`WLC2` (`curvature_beats_spread_of_proportional_slopes`).** With the heights
   `x_i = - f_i ≥ 0`: FROM `γ₁ x_i ≤ f_i' ≤ γ₂ x_i`, `f_i'' ≤ - κ x_i` and
   `γ₂² E[x²] - γ₁² E[x]² ≤ κ E[x]`, the curvature beats the spread.
3. **`WLC3` (`variance_le_excess_second_moment`), `WLC4` (`mean_ge_of_levels_ge`).** For weights
   of sum one: `E[x²] - E[x]² ≤ E[(x - m)²]`; if every `x_i ≥ m`, then `E[x] ≥ m`.
4. **`WLC5` (`curvature_beats_spread_of_one_scale`).** ONE SCALE: FROM `f_i' = γ x_i`,
   `f_i'' ≤ - κ x_i`, every height at least `m`, and `γ² E[(x - m)²] ≤ κ m`, the curvature beats
   the spread. With `κ = γ²` the last condition is: the second moment of the heights above the
   lowest one is at most the lowest height; it gives `Var(x) ≤ mean(x)`.
5. **`WLC6` (`concaveOn_log_of_levels_weighted`).** Root 1107's concavity of the log of the box
   test on a window, from the weighted condition at every interior point in place of the band.
6. **`WLC7` (`renyiDefect`, `hasDerivAt_renyiDefect`).** The Rényi defect `2 log Z₁ - log Z₂`
   of a family of levels, `Z₁ = Σ e^{F_i}`, `Z₂ = Σ e^{2 F_i}`, and its derivative.
7. **`WLC8` (`sum_centred_weights`), `WLC9` (`renyi_slope_nonneg`).** For positive weights with
   a largest one `w_{i₀}`, numbers `d_i ≥ d_{i₀}` and `(Σ w)² ≤ 2 Σ w²`:
   `(Σ w² d)(Σ w) ≤ (Σ w d)(Σ w²)`.
8. **`WLC10` (`renyiDefect_deriv_nonneg`).** THE EXACT FORM OF THE MONOTONE DEFECT: at a
   coupling where the Rényi defect is at most `log 2`, if every level rises at least as fast as
   the top level, the derivative of the defect is not negative.

## Its strength

Statements on a finite family of levels; none takes a hypothesis beyond the ones named. That the
box test of the lattice theory is a sum over levels on a window (the hypothesis `hrep` of root
1107) is not derived here, and neither are the three conditions on the levels (proportional
slopes, the curvature, the second moment of the heights). `Var(x) ≤ mean(x)` under the weights
`e^{-x_i}` does not hold for every family: one level at the height 6 beside `e^{10}` levels at
the height 16 has mean 11 and variance 25. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.WeightedLevelConditionAndTheRenyiDefectOfLevels4D

open Finset
open Aperanton.LogSumOfLevelsCurvaturePlusSpread4D

variable {ι : Type*} [Fintype ι]

/-- **`WLC1` (`curvature_beats_spread_of_weighted`).** The weighted form of the condition. -/
theorem curvature_beats_spread_of_weighted [Nonempty ι] (f f' f'' : ι → ℝ → ℝ) (β : ℝ)
    (h : (∑ i, Real.exp (f i β) / levelSum f β * f'' i β) +
        ((∑ i, Real.exp (f i β) / levelSum f β * f' i β ^ 2) -
          (∑ i, Real.exp (f i β) / levelSum f β * f' i β) ^ 2) ≤ 0) :
    curvSum f f' f'' β * levelSum f β ≤ slopeSum f f' β * slopeSum f f' β := by
  have hA : 0 < levelSum f β := levelSum_pos f β
  have e := curvature_plus_spread f f' f'' β
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 < (curvSum f f' f'' β * levelSum f β - slopeSum f f' β * slopeSum f f' β) /
      levelSum f β ^ 2 := div_pos (by linarith) (pow_pos hA 2)
  linarith

/-- **`WLC2` (`curvature_beats_spread_of_proportional_slopes`).** Slopes proportional to the
    heights within a factor, curvature below a multiple of the height, and one inequality of the
    first two moments of the heights. -/
theorem curvature_beats_spread_of_proportional_slopes [Nonempty ι] (f f' f'' : ι → ℝ → ℝ)
    (β : ℝ) {γ₁ γ₂ κ : ℝ} (hγ₁ : 0 ≤ γ₁) (hx : ∀ i, f i β ≤ 0)
    (hlo : ∀ i, γ₁ * (-f i β) ≤ f' i β) (hhi : ∀ i, f' i β ≤ γ₂ * (-f i β))
    (hcurv : ∀ i, f'' i β ≤ -(κ * (-f i β)))
    (hw : γ₂ ^ 2 * (∑ i, Real.exp (f i β) / levelSum f β * (f i β) ^ 2) -
        γ₁ ^ 2 * (∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) ^ 2 ≤
        κ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) :
    curvSum f f' f'' β * levelSum f β ≤ slopeSum f f' β * slopeSum f f' β := by
  have hA : 0 < levelSum f β := levelSum_pos f β
  have hp : ∀ i, 0 ≤ Real.exp (f i β) / levelSum f β :=
    fun i ↦ div_nonneg (Real.exp_pos _).le hA.le
  have hf'0 : ∀ i, 0 ≤ f' i β :=
    fun i ↦ le_trans (mul_nonneg hγ₁ (neg_nonneg.mpr (hx i))) (hlo i)
  have t1 : ∑ i, Real.exp (f i β) / levelSum f β * f'' i β ≤
      -(κ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) := by
    have h : ∑ i, Real.exp (f i β) / levelSum f β * f'' i β ≤
        ∑ i, Real.exp (f i β) / levelSum f β * (-(κ * (-f i β))) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hcurv i) (hp i))
    have e : ∑ i, Real.exp (f i β) / levelSum f β * (-(κ * (-f i β))) =
        -(κ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    linarith
  have t2 : ∑ i, Real.exp (f i β) / levelSum f β * f' i β ^ 2 ≤
      γ₂ ^ 2 * ∑ i, Real.exp (f i β) / levelSum f β * (f i β) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    have h1 : f' i β ^ 2 ≤ (γ₂ * (-f i β)) ^ 2 := pow_le_pow_left₀ (hf'0 i) (hhi i) 2
    have h2 : (γ₂ * (-f i β)) ^ 2 = γ₂ ^ 2 * (f i β) ^ 2 := by ring
    calc Real.exp (f i β) / levelSum f β * f' i β ^ 2
        ≤ Real.exp (f i β) / levelSum f β * (γ₂ ^ 2 * (f i β) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (hp i)
      _ = γ₂ ^ 2 * (Real.exp (f i β) / levelSum f β * (f i β) ^ 2) := by ring
  have t3 : γ₁ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β) ≤
      ∑ i, Real.exp (f i β) / levelSum f β * f' i β := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    calc γ₁ * (Real.exp (f i β) / levelSum f β * (-f i β))
        = Real.exp (f i β) / levelSum f β * (γ₁ * (-f i β)) := by ring
      _ ≤ Real.exp (f i β) / levelSum f β * f' i β :=
          mul_le_mul_of_nonneg_left (hlo i) (hp i)
  have hX0 : 0 ≤ ∑ i, Real.exp (f i β) / levelSum f β * (-f i β) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hp i) (neg_nonneg.mpr (hx i)))
  have t4 : (γ₁ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) ^ 2 ≤
      (∑ i, Real.exp (f i β) / levelSum f β * f' i β) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ₁ hX0) t3 2
  have t5 : (γ₁ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) ^ 2 =
      γ₁ ^ 2 * (∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) ^ 2 := mul_pow _ _ 2
  refine curvature_beats_spread_of_weighted f f' f'' β ?_
  linarith

/-- **`WLC3` (`variance_le_excess_second_moment`).** For weights of sum one, the variance is at
    most the second moment about any point. -/
theorem variance_le_excess_second_moment (p x : ι → ℝ) (m : ℝ) (hsum : ∑ i, p i = 1) :
    (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * (x i - m) ^ 2 := by
  have e : ∑ i, p i * (x i - m) ^ 2 =
      (∑ i, p i * x i ^ 2) - 2 * m * (∑ i, p i * x i) + m ^ 2 * ∑ i, p i := by
    calc ∑ i, p i * (x i - m) ^ 2
        = ∑ i, (p i * x i ^ 2 - 2 * m * (p i * x i) + m ^ 2 * p i) :=
          Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ = (∑ i, p i * x i ^ 2) - 2 * m * (∑ i, p i * x i) + m ^ 2 * ∑ i, p i := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  rw [e, hsum]
  nlinarith [sq_nonneg ((∑ i, p i * x i) - m)]

/-- **`WLC4` (`mean_ge_of_levels_ge`).** For non-negative weights of sum one, the mean of
    numbers that are at least `m` is at least `m`. -/
theorem mean_ge_of_levels_ge (p x : ι → ℝ) (m : ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hx : ∀ i, m ≤ x i) : m ≤ ∑ i, p i * x i := by
  calc m = ∑ i, p i * m := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, p i * x i :=
        Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hp i))

/-- **`WLC5` (`curvature_beats_spread_of_one_scale`).** One scale: every slope is `γ` times the
    height, the curvature is below `- κ` times the height, every height is at least `m`, and
    `γ²` times the second moment of the heights above `m` is at most `κ m`. -/
theorem curvature_beats_spread_of_one_scale [Nonempty ι] (f f' f'' : ι → ℝ → ℝ) (β : ℝ)
    {γ κ m : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hm0 : 0 ≤ m) (hm : ∀ i, m ≤ -f i β)
    (hslope : ∀ i, f' i β = γ * (-f i β)) (hcurv : ∀ i, f'' i β ≤ -(κ * (-f i β)))
    (hexc : γ ^ 2 * (∑ i, Real.exp (f i β) / levelSum f β * (-f i β - m) ^ 2) ≤ κ * m) :
    curvSum f f' f'' β * levelSum f β ≤ slopeSum f f' β * slopeSum f f' β := by
  have hA : 0 < levelSum f β := levelSum_pos f β
  have hp : ∀ i, 0 ≤ Real.exp (f i β) / levelSum f β :=
    fun i ↦ div_nonneg (Real.exp_pos _).le hA.le
  have hsum : ∑ i, Real.exp (f i β) / levelSum f β = 1 := by
    rw [← Finset.sum_div]
    exact div_self hA.ne'
  have hx : ∀ i, f i β ≤ 0 := fun i ↦ by linarith [hm i]
  have hvar : (∑ i, Real.exp (f i β) / levelSum f β * (-f i β) ^ 2) -
      (∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) ^ 2 ≤
      ∑ i, Real.exp (f i β) / levelSum f β * (-f i β - m) ^ 2 :=
    variance_le_excess_second_moment (fun i ↦ Real.exp (f i β) / levelSum f β)
      (fun i ↦ -f i β) m hsum
  have hmean : m ≤ ∑ i, Real.exp (f i β) / levelSum f β * (-f i β) :=
    mean_ge_of_levels_ge (fun i ↦ Real.exp (f i β) / levelSum f β) (fun i ↦ -f i β) m hp hsum
      hm
  refine curvature_beats_spread_of_proportional_slopes f f' f'' β hγ hx
    (fun i ↦ (hslope i).ge) (fun i ↦ (hslope i).le) hcurv ?_
  have hQ : ∑ i, Real.exp (f i β) / levelSum f β * (f i β) ^ 2 =
      ∑ i, Real.exp (f i β) / levelSum f β * (-f i β) ^ 2 :=
    Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hQ]
  have h1 : γ ^ 2 * ((∑ i, Real.exp (f i β) / levelSum f β * (-f i β) ^ 2) -
      (∑ i, Real.exp (f i β) / levelSum f β * (-f i β)) ^ 2) ≤
      γ ^ 2 * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β - m) ^ 2 :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg γ)
  have h2 : κ * m ≤ κ * ∑ i, Real.exp (f i β) / levelSum f β * (-f i β) :=
    mul_le_mul_of_nonneg_left hmean hκ
  nlinarith [h1, h2, hexc, hm0]

/-- **`WLC6` (`concaveOn_log_of_levels_weighted`).** Concavity of the log of the box test on a
    window, from a representation as a sum of levels and the weighted condition at every
    interior point. -/
theorem concaveOn_log_of_levels_weighted [Nonempty ι] {B : ℝ → ℝ} {a b : ℝ}
    {f f' f'' : ι → ℝ → ℝ}
    (hf : ∀ i β, HasDerivAt (f i) (f' i β) β) (hf' : ∀ i β, HasDerivAt (f' i) (f'' i β) β)
    (hrep : ∀ β ∈ Set.Icc a b, B β = levelSum f β)
    (hw : ∀ β ∈ Set.Ioo a b,
      curvSum f f' f'' β * levelSum f β ≤ slopeSum f f' β * slopeSum f f' β) :
    ConcaveOn ℝ (Set.Icc a b) (fun β => Real.log (B β)) := by
  have h := concaveOn_log_levelSum hf hf' (convex_Icc a b) (fun β hβ => by
    rw [interior_Icc] at hβ
    exact hw β hβ)
  refine ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩
  have hxy : s • x + t • y ∈ Set.Icc a b := (convex_Icc a b) hx hy hs ht hst
  have h2 := h.2 hx hy hs ht hst
  change s • Real.log (B x) + t • Real.log (B y) ≤ Real.log (B (s • x + t • y))
  rw [hrep x hx, hrep y hy, hrep _ hxy]
  exact h2

/-- **`WLC7` (`renyiDefect`).** The Rényi defect of a family of levels: `2 log Z₁ - log Z₂` with
    `Z₁ = Σ e^{F_i}` and `Z₂ = Σ e^{2 F_i}`. -/
noncomputable def renyiDefect (F : ι → ℝ → ℝ) (β : ℝ) : ℝ :=
  2 * Real.log (levelSum F β) - Real.log (levelSum (fun i β ↦ 2 * F i β) β)

/-- **`WLC7` (`hasDerivAt_renyiDefect`).** The derivative of the Rényi defect. -/
theorem hasDerivAt_renyiDefect [Nonempty ι] {F F' : ι → ℝ → ℝ}
    (hF : ∀ i β, HasDerivAt (F i) (F' i β) β) (β : ℝ) :
    HasDerivAt (renyiDefect F)
      (2 * (slopeSum F F' β / levelSum F β) -
        slopeSum (fun i β ↦ 2 * F i β) (fun i β ↦ 2 * F' i β) β /
          levelSum (fun i β ↦ 2 * F i β) β) β := by
  have hF2 : ∀ i β, HasDerivAt (fun β ↦ 2 * F i β) (2 * F' i β) β :=
    fun i β ↦ (hF i β).const_mul 2
  have h1 := (hasDerivAt_log_levelSum hF β).const_mul 2
  have h2 := hasDerivAt_log_levelSum (f := fun i β ↦ 2 * F i β)
    (f' := fun i β ↦ 2 * F' i β) hF2 β
  change HasDerivAt (fun β ↦ 2 * Real.log (levelSum F β) -
    Real.log (levelSum (fun i β ↦ 2 * F i β) β)) _ β
  exact h1.sub h2

/-- **`WLC8` (`sum_centred_weights`).** The sum that carries the sign. -/
theorem sum_centred_weights (w d : ι → ℝ) (c a b : ℝ) :
    ∑ i, (d i - c) * (w i * (b - w i * a)) =
      b * (∑ i, w i * d i) - a * (∑ i, w i ^ 2 * d i) - c * b * (∑ i, w i) +
        c * a * ∑ i, w i ^ 2 := by
  calc ∑ i, (d i - c) * (w i * (b - w i * a))
      = ∑ i, (b * (w i * d i) - a * (w i ^ 2 * d i) - c * b * w i + c * a * w i ^ 2) :=
        Finset.sum_congr rfl (fun i _ ↦ by ring)
    _ = b * (∑ i, w i * d i) - a * (∑ i, w i ^ 2 * d i) - c * b * (∑ i, w i) +
        c * a * ∑ i, w i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **`WLC9` (`renyi_slope_nonneg`).** For positive weights with a largest one `w_{i₀}`, numbers
    `d_i ≥ d_{i₀}` and `(Σ w)² ≤ 2 Σ w²`: `(Σ w² d)(Σ w) ≤ (Σ w d)(Σ w²)`. -/
theorem renyi_slope_nonneg (w d : ι → ℝ) (i₀ : ι) (hw : ∀ i, 0 < w i)
    (htop : ∀ i, w i ≤ w i₀) (hd : ∀ i, d i₀ ≤ d i)
    (hcold : (∑ i, w i) ^ 2 ≤ 2 * ∑ i, w i ^ 2) :
    (∑ i, w i ^ 2 * d i) * (∑ i, w i) ≤ (∑ i, w i * d i) * (∑ i, w i ^ 2) := by
  classical
  have hZ₁ : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) ⟨i₀, Finset.mem_univ _⟩
  have htopZ : ∑ i, w i ^ 2 ≤ w i₀ * ∑ i, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (htop j) (hw j).le
  have key : ∀ i, 0 ≤ (d i - d i₀) * (w i * ((∑ j, w j ^ 2) - w i * ∑ j, w j)) := by
    intro i
    by_cases hi : i = i₀
    · simp [hi]
    · refine mul_nonneg (sub_nonneg.mpr (hd i)) (mul_nonneg (hw i).le ?_)
      have hpair : w i + w i₀ ≤ ∑ j, w j := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, i₀} : Finset ι)) (f := w) (fun j _ _ ↦ (hw j).le)
        rwa [Finset.sum_pair hi] at h
      have h1 : w i * (∑ j, w j) ≤ ((∑ j, w j) - w i₀) * ∑ j, w j :=
        mul_le_mul_of_nonneg_right (by linarith) hZ₁.le
      nlinarith [h1, hcold, htopZ]
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ key i)
  rw [sum_centred_weights w d (d i₀) (∑ j, w j) (∑ j, w j ^ 2)] at hsum
  nlinarith [hsum]

/-- **`WLC10` (`renyiDefect_deriv_nonneg`).** THE EXACT FORM OF THE MONOTONE DEFECT. At a
    coupling where the Rényi defect is at most `log 2`, if `i₀` is a top level and every level
    rises at least as fast as it, the derivative of the Rényi defect is not negative. -/
theorem renyiDefect_deriv_nonneg [Nonempty ι] (F F' : ι → ℝ → ℝ) (β : ℝ) (i₀ : ι)
    (htop : ∀ i, F i β ≤ F i₀ β) (hgap : ∀ i, F' i₀ β ≤ F' i β)
    (hcold : renyiDefect F β ≤ Real.log 2) :
    0 ≤ 2 * (slopeSum F F' β / levelSum F β) -
      slopeSum (fun i β ↦ 2 * F i β) (fun i β ↦ 2 * F' i β) β /
        levelSum (fun i β ↦ 2 * F i β) β := by
  have hZ₁ : 0 < levelSum F β := levelSum_pos F β
  have hZ₂ : 0 < levelSum (fun i β ↦ 2 * F i β) β := levelSum_pos _ β
  have hexp2 : ∀ i, Real.exp (2 * F i β) = Real.exp (F i β) ^ 2 := fun i ↦ by
    rw [two_mul, Real.exp_add, sq]
  have eZ₁ : levelSum F β = ∑ i, Real.exp (F i β) := rfl
  have eZ₂ : levelSum (fun i β ↦ 2 * F i β) β = ∑ i, Real.exp (F i β) ^ 2 := by
    change ∑ i, Real.exp (2 * F i β) = ∑ i, Real.exp (F i β) ^ 2
    exact Finset.sum_congr rfl (fun i _ ↦ hexp2 i)
  have eS₁ : slopeSum F F' β = ∑ i, Real.exp (F i β) * F' i β := by
    change ∑ i, F' i β * Real.exp (F i β) = ∑ i, Real.exp (F i β) * F' i β
    exact Finset.sum_congr rfl (fun i _ ↦ mul_comm (F' i β) (Real.exp (F i β)))
  have eS₂ : slopeSum (fun i β ↦ 2 * F i β) (fun i β ↦ 2 * F' i β) β =
      2 * ∑ i, Real.exp (F i β) ^ 2 * F' i β := by
    rw [Finset.mul_sum]
    change ∑ i, 2 * F' i β * Real.exp (2 * F i β) =
      ∑ i, 2 * (Real.exp (F i β) ^ 2 * F' i β)
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [hexp2 i]; ring)
  have hc : (∑ i, Real.exp (F i β)) ^ 2 ≤ 2 * ∑ i, Real.exp (F i β) ^ 2 := by
    have h1 : Real.log (levelSum F β ^ 2) ≤
        Real.log (2 * levelSum (fun i β ↦ 2 * F i β) β) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) hZ₂.ne']
      unfold renyiDefect at hcold
      push_cast
      linarith
    have h2 := (Real.log_le_log_iff (pow_pos hZ₁ 2) (mul_pos two_pos hZ₂)).mp h1
    rwa [eZ₁, eZ₂] at h2
  have hmain : (∑ i, Real.exp (F i β) ^ 2 * F' i β) * (∑ i, Real.exp (F i β)) ≤
      (∑ i, Real.exp (F i β) * F' i β) * (∑ i, Real.exp (F i β) ^ 2) :=
    renyi_slope_nonneg (fun i ↦ Real.exp (F i β)) (fun i ↦ F' i β) i₀
      (fun i ↦ Real.exp_pos _) (fun i ↦ Real.exp_le_exp.mpr (htop i)) hgap hc
  have hZ₁' : 0 < ∑ i, Real.exp (F i β) := by rw [← eZ₁]; exact hZ₁
  have hZ₂' : 0 < ∑ i, Real.exp (F i β) ^ 2 := by rw [← eZ₂]; exact hZ₂
  have hdiv : (∑ i, Real.exp (F i β) ^ 2 * F' i β) / (∑ i, Real.exp (F i β) ^ 2) ≤
      (∑ i, Real.exp (F i β) * F' i β) / ∑ i, Real.exp (F i β) := by
    rw [div_le_div_iff₀ hZ₂' hZ₁']
    exact hmain
  rw [eS₂, eS₁, eZ₂, eZ₁, mul_div_assoc]
  linarith

end Aperanton.WeightedLevelConditionAndTheRenyiDefectOfLevels4D
