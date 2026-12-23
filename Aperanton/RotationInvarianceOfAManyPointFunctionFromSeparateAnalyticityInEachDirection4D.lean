/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D

/-!
# Rotation invariance of a many-point function, from separate analyticity in each direction

WHAT IT BINDS. The objects of the root
`RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D`: a real function
`S` of a configuration `x : κ → ι → ℝ` of points, `scaleCoord j c x` (the coordinate `j` of every
point multiplied by `c`), `rotPlane μ ν θ x` (every point turned by `θ` in the plane of the
coordinates `μ`, `ν`), and `AnalyticAlongSines`. New here: `strip β`, the open strip
`|Im z| < β` of the complex plane; `circleCoeff p n`, the `n`-th Fourier coefficient over the
period `2π` of a function on the line; `circleCoeff₂ P n m`, the double coefficient of a function
of two variables. No lattice object appears.

WHAT IT PROVES.
* `norm_circleCoeff_le_exp`: THE DECAY OF THE COEFFICIENTS. If `F` is differentiable on
  `strip β`, has the period `2π` and is bounded by `M` there, then for `0 ≤ b < β` the `n`-th
  coefficient of its restriction to the line is at most `M exp (-(b |n|))`.
* `circleCoeff_comm`: the double coefficient of a continuous function of two variables does not
  depend on the order of the two integrations.
* `hasSum_circleCoeff`: a continuous function of period `2π` with summable coefficients is the
  sum of its Fourier series at every point.
* `exists_differentiableOn_strip_of_separately`: THE DIAGONAL OF A SEPARATELY ANALYTIC FUNCTION.
  Let `P : ℝ → ℝ → ℂ` be continuous. If for every real `ψ` the function `φ ↦ P φ ψ` is the
  restriction of a function differentiable on `strip β`, of period `2π`, bounded by `M`, and for
  every real `φ` the function `ψ ↦ P φ ψ` is such a restriction too, then `φ ↦ P φ φ` is the
  restriction of a function differentiable on `strip (β / 8)`.
* `analyticAlongSines_diag_of_strip_extensions`: FROM SEPARATE STRIPS TO THE DIAGONAL ALONG
  SINES. Let `h : ℝ → ℝ → ℝ` be continuous. If, for every `T`, with one bound `M`: for every
  `|w| ≤ T` the function `s ↦ h s w` is the restriction of a function differentiable on
  `strip ρ` and bounded by `M` at the points `|Re z| ≤ T` of the strip, and the same holds for
  `w ↦ h s w` at every `|s| ≤ T`, then `t ↦ h t t` is analytic along sines.
* `rot_eq_of_strip_extensions`: ROTATION INVARIANCE OF A MANY-POINT FUNCTION FROM SEPARATE
  ANALYTICITY. `S (rotPlane μ ν θ x) = S x` at every configuration `x` of distinct points.
  `rot_eq_of_strip_extensions_at_all`: the same with the strip extensions at every configuration
  of distinct points, and no dense set.
* `strip_extension_mul`: the strip hypothesis is met by the product `h s w = s w`.

FROM WHICH HYPOTHESES (of `rot_eq_of_strip_extensions`).
* `hA1`: for every coordinate `j` other than `μ`, `ν` and every configuration `x` of distinct
  points, `c ↦ S (scaleCoord j c x)` is analytic on the positive half line.
* `hE1`, `hE2`: on a set `D` of configurations of distinct points, dense in them and mapped to
  itself by the turn, with `h s w = S (scaleCoord μ (exp s) (scaleCoord ν (exp w) x))`: the two
  strip hypotheses of `analyticAlongSines_diag_of_strip_extensions`. Each is analyticity in ONE
  logarithmic scale, with the other scale real; no statement in two complex variables is asked.
* `hC`: `S` is continuous on the configurations of distinct points.
* `hR`: the turn is a symmetry of `S` at the configurations of distinct points all of whose
  coordinates are under `r₁` in absolute value.

THE PROOF. With `P φ ψ = h (t₀ + a sin φ) (t₀ + a sin ψ)` both variables have the period `2π`.
The coefficient of `φ ↦ P φ ψ` is an integral over one period; by Cauchy's theorem on a
rectangle whose two vertical sides cancel by the period it is the same integral at the height
`y`, which gives the decay `M exp (-(b |n|))`. The double coefficient is bounded through either
variable (the order of the integrations is exchanged by Fubini's theorem), hence by
`M exp (-(β/4) (|n| + |m|))`. The double series `∑ c n m exp (i (n + m) z)` then converges on
`strip (β / 8)` to a differentiable function, and on the line it is `P φ φ` (the Fourier series
of `ψ ↦ circleCoeff (P · ψ) n` and of `φ ↦ P φ ψ`, both with summable coefficients). The
substitution `t₀ + a sin z` maps `strip 1` into `strip ρ` when `a exp 1 < ρ`, and its real part
stays within `|t₀| + exp 1`. The root named above then gives the invariance.

THE FIELD IT WORKS TOWARDS. The second conjunct of `CoverSpanningCutSetLayer2AHyp` (the midpoint
statement) at every number of points `k`: its hypothesis `hA2` of analyticity in two coordinates
at once is derived here from analyticity in one logarithmic scale at a time, which is what the
transfer semigroup of ONE direction of the lattice gives.

THE CONTROL. `rot_eq_cannot_drop_planar_analyticity` of the root named above: a continuous
function that meets `hA1`, `hC`, `hR` and is not invariant. The hypotheses `hE1`, `hE2` cannot
be dropped.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D

open Set Filter Topology
open scoped Real
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D

noncomputable section

/-! ## The strip -/

/-- The open strip of half width `β` about the real axis. -/
def strip (β : ℝ) : Set ℂ := {z : ℂ | |z.im| < β}

theorem isOpen_strip (β : ℝ) : IsOpen (strip β) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- A real point lies in every strip of positive half width. -/
theorem ofReal_mem_strip {β : ℝ} (hβ : 0 < β) (x : ℝ) : (x : ℂ) ∈ strip β := by
  change |((x : ℂ)).im| < β
  rw [Complex.ofReal_im, abs_zero]
  exact hβ

/-! ## Sums of exponentials over the integers -/

/-- `∑ exp (-(c |n|))` over the integers converges for `c > 0`. -/
theorem summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-(c * |(n : ℝ)|)) := by
  have hgeo : Summable fun n : ℕ ↦ Real.exp (-c) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : ∀ n : ℕ, Real.exp (-c) ^ n = Real.exp (-(c * |((n : ℤ) : ℝ)|)) := by
    intro n
    rw [← Real.exp_nat_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1
    ring
  have hneg : ∀ n : ℕ, Real.exp (-c) ^ n = Real.exp (-(c * |((-(n : ℤ) : ℤ) : ℝ)|)) := by
    intro n
    rw [Int.cast_neg, abs_neg]
    exact hnat n
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hgeo.congr hnat, hgeo.congr hneg⟩

/-! ## The characters -/

theorem norm_cexp_neg_I_mul (n : ℤ) (z : ℂ) :
    ‖Complex.exp (-(Complex.I * n * z))‖ = Real.exp (n * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

theorem norm_cexp_neg_I_mul_ofReal (n : ℤ) (x : ℝ) :
    ‖Complex.exp (-(Complex.I * n * x))‖ = 1 := by
  rw [norm_cexp_neg_I_mul, Complex.ofReal_im, mul_zero, Real.exp_zero]

theorem continuous_cexp_neg_I_mul (n : ℤ) :
    Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * n * x)) := by
  fun_prop

/-- On the strip `|Im z| ≤ δ` the character of index `n + m` is at most
    `exp (δ (|n| + |m|))`. -/
theorem norm_cexp_I_mul_le {δ : ℝ} {z : ℂ} (hz : |z.im| ≤ δ) (n m : ℤ) :
    ‖Complex.exp (Complex.I * ((n : ℂ) + m) * z)‖ ≤
      Real.exp (δ * (|(n : ℝ)| + |(m : ℝ)|)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Complex.I * ((n : ℂ) + m) * z).re = -(((n : ℝ) + m) * z.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im]
    ring
  rw [hre]
  calc -(((n : ℝ) + m) * z.im) ≤ |((n : ℝ) + m) * z.im| := neg_le_abs _
    _ = |(n : ℝ) + m| * |z.im| := abs_mul _ _
    _ ≤ (|(n : ℝ)| + |(m : ℝ)|) * δ :=
        mul_le_mul (abs_add_le _ _) hz (abs_nonneg _) (by positivity)
    _ = δ * (|(n : ℝ)| + |(m : ℝ)|) := mul_comm _ _

/-! ## Fourier coefficients over one period -/

theorem one_div_two_pi_mul (C : ℝ) : 1 / (2 * π) * (C * (2 * π)) = C := by
  have h : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  calc 1 / (2 * π) * (C * (2 * π)) = C * ((2 * π) / (2 * π)) := by ring
    _ = C := by rw [div_self h, mul_one]

/-- The `n`-th Fourier coefficient over the period `2π` of a function on the line. -/
def circleCoeff (p : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((1 / (2 * π) : ℝ)) • ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(Complex.I * n * x)) * p x

/-- The double Fourier coefficient of a function of two variables. -/
def circleCoeff₂ (P : ℝ → ℝ → ℂ) (n m : ℤ) : ℂ :=
  circleCoeff (fun ψ : ℝ ↦ circleCoeff (fun φ : ℝ ↦ P φ ψ) n) m

/-- A coefficient of a function bounded by `C` is bounded by `C`. -/
theorem norm_circleCoeff_le {p : ℝ → ℂ} {C : ℝ} (hC : ∀ x : ℝ, ‖p x‖ ≤ C) (n : ℤ) :
    ‖circleCoeff p n‖ ≤ C := by
  have h1 : ‖∫ x in (0 : ℝ)..2 * π, Complex.exp (-(Complex.I * n * x)) * p x‖ ≤
      C * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul]
    exact hC x
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  have h2 : (0 : ℝ) < 1 / (2 * π) := by positivity
  unfold circleCoeff
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
  calc 1 / (2 * π) * ‖∫ x in (0 : ℝ)..2 * π, Complex.exp (-(Complex.I * n * x)) * p x‖
      ≤ 1 / (2 * π) * (C * (2 * π)) := mul_le_mul_of_nonneg_left h1 h2.le
    _ = C := one_div_two_pi_mul C

/-! ## The decay of the coefficients of a function analytic in a strip -/

/-- The function `z ↦ exp (-(i n z)) F z`. -/
def twist (n : ℤ) (F : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (-(Complex.I * n * z)) * F z

theorem twist_add_two_pi {F : ℂ → ℂ} (hper : ∀ z : ℂ, F (z + 2 * π) = F z) (n : ℤ) (z : ℂ) :
    twist n F (z + 2 * π) = twist n F z := by
  have h1 : -(Complex.I * n * (z + 2 * π)) =
      -(Complex.I * n * z) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  unfold twist
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hper z]

theorem differentiableOn_twist {F : ℂ → ℂ} {s : Set ℂ} (hF : DifferentiableOn ℂ F s) (n : ℤ) :
    DifferentiableOn ℂ (twist n F) s := by
  have h : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(Complex.I * n * z)) := by fun_prop
  exact h.differentiableOn.mul hF

/-- The coefficient of the restriction to the line of a function differentiable on a strip, of
    period `2π`, bounded by `M`: the integral over one period may be taken at any height `y`
    of the strip. -/
theorem norm_circleCoeff_le_of_strip {F : ℂ → ℂ} {β M : ℝ}
    (hF : DifferentiableOn ℂ F (strip β)) (hper : ∀ z : ℂ, F (z + 2 * π) = F z)
    (hM : ∀ z ∈ strip β, ‖F z‖ ≤ M) (n : ℤ) {y : ℝ} (hy : |y| < β) :
    ‖circleCoeff (fun x : ℝ ↦ F x) n‖ ≤ M * Real.exp (n * y) := by
  have hsub : ∀ z : ℂ, z.im ∈ Set.uIcc (0 : ℝ) y → z ∈ strip β := by
    intro z hz
    change |z.im| < β
    rcases Set.mem_uIcc.mp hz with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [abs_of_nonneg h0]
      exact lt_of_le_of_lt (h1.trans (le_abs_self y)) hy
    · rw [abs_of_nonpos h0]
      exact lt_of_le_of_lt ((neg_le_neg h1).trans (neg_le_abs y)) hy
  have key : (∫ x : ℝ in (0 : ℝ)..2 * π, twist n F (x + (0 : ℝ) * Complex.I)) -
      (∫ x : ℝ in (0 : ℝ)..2 * π, twist n F (x + y * Complex.I)) +
      Complex.I • (∫ t : ℝ in (0 : ℝ)..y, twist n F ((2 * π : ℝ) + t * Complex.I)) -
      Complex.I • (∫ t : ℝ in (0 : ℝ)..y, twist n F ((0 : ℝ) + t * Complex.I)) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (twist n F) ⟨0, 0⟩ ⟨2 * π, y⟩
      ((differentiableOn_twist hF n).mono fun z hz ↦ hsub z (Complex.mem_reProdIm.mp hz).2)
  have hV : (∫ t : ℝ in (0 : ℝ)..y, twist n F ((2 * π : ℝ) + t * Complex.I)) =
      ∫ t : ℝ in (0 : ℝ)..y, twist n F ((0 : ℝ) + t * Complex.I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h1 : ((2 * π : ℝ) : ℂ) + t * Complex.I = ((0 : ℝ) : ℂ) + t * Complex.I + 2 * π := by
      push_cast
      ring
    rw [h1, twist_add_two_pi hper]
  rw [hV, add_sub_cancel_right, sub_eq_zero] at key
  have hA : (∫ x : ℝ in (0 : ℝ)..2 * π, twist n F (x + (0 : ℝ) * Complex.I)) =
      ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(Complex.I * n * x)) * F x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have h1 : (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = x := by
      rw [Complex.ofReal_zero, zero_mul, add_zero]
    unfold twist
    rw [h1]
  have hB : ‖∫ x : ℝ in (0 : ℝ)..2 * π, twist n F (x + y * Complex.I)‖ ≤
      M * Real.exp (n * y) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    have him : ((x : ℂ) + y * Complex.I).im = y := by simp
    have hmem : (x : ℂ) + y * Complex.I ∈ strip β := by
      change |((x : ℂ) + y * Complex.I).im| < β
      rw [him]
      exact hy
    unfold twist
    rw [norm_mul, norm_cexp_neg_I_mul, him, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ hmem) (Real.exp_pos _).le
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hB
  have hcoef : circleCoeff (fun x : ℝ ↦ F x) n =
      ((1 / (2 * π) : ℝ)) • ∫ x : ℝ in (0 : ℝ)..2 * π, twist n F (x + y * Complex.I) := by
    rw [← key, hA]
    rfl
  have h2 : (0 : ℝ) < 1 / (2 * π) := by positivity
  rw [hcoef, norm_smul, Real.norm_eq_abs, abs_of_pos h2]
  calc 1 / (2 * π) * ‖∫ x : ℝ in (0 : ℝ)..2 * π, twist n F (x + y * Complex.I)‖
      ≤ 1 / (2 * π) * (M * Real.exp (n * y) * (2 * π)) := mul_le_mul_of_nonneg_left hB h2.le
    _ = M * Real.exp (n * y) := one_div_two_pi_mul _

/-- THE DECAY OF THE COEFFICIENTS. For `0 ≤ b < β` the `n`-th coefficient of the restriction to
    the line of a function differentiable on `strip β`, of period `2π`, bounded by `M`, is at
    most `M exp (-(b |n|))`. -/
theorem norm_circleCoeff_le_exp {F : ℂ → ℂ} {β M b : ℝ}
    (hF : DifferentiableOn ℂ F (strip β)) (hper : ∀ z : ℂ, F (z + 2 * π) = F z)
    (hM : ∀ z ∈ strip β, ‖F z‖ ≤ M) (hb0 : 0 ≤ b) (hb : b < β) (n : ℤ) :
    ‖circleCoeff (fun x : ℝ ↦ F x) n‖ ≤ M * Real.exp (-(b * |(n : ℝ)|)) := by
  rcases le_total 0 (n : ℝ) with hn | hn
  · have h := norm_circleCoeff_le_of_strip hF hper hM n (y := -b)
      (by rw [abs_neg, abs_of_nonneg hb0]; exact hb)
    have h1 : (n : ℝ) * -b = -(b * |(n : ℝ)|) := by
      rw [abs_of_nonneg hn]
      ring
    rwa [h1] at h
  · have h := norm_circleCoeff_le_of_strip hF hper hM n (y := b)
      (by rw [abs_of_nonneg hb0]; exact hb)
    have h1 : (n : ℝ) * b = -(b * |(n : ℝ)|) := by
      rw [abs_of_nonpos hn]
      ring
    rwa [h1] at h

/-! ## The order of the two integrations -/

/-- Fubini's theorem on a rectangle for a continuous function. -/
theorem intervalIntegral_swap {f : ℝ → ℝ → ℂ} (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- An iterated coefficient as a double integral. -/
theorem circleCoeff_iterate (Q : ℝ → ℝ → ℂ) (n m : ℤ) :
    circleCoeff (fun ψ : ℝ ↦ circleCoeff (fun φ : ℝ ↦ Q φ ψ) n) m =
      ((1 / (2 * π) : ℝ)) • ((1 / (2 * π) : ℝ)) • ∫ ψ in (0 : ℝ)..2 * π,
        ∫ φ in (0 : ℝ)..2 * π,
          Complex.exp (-(Complex.I * m * ψ)) * (Complex.exp (-(Complex.I * n * φ)) * Q φ ψ) := by
  unfold circleCoeff
  congr 1
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  rw [mul_smul_comm, ← intervalIntegral.integral_const_mul]

/-- The double coefficient of a continuous function does not depend on the order of the two
    integrations. -/
theorem circleCoeff_comm {P : ℝ → ℝ → ℂ} (hP : Continuous fun p : ℝ × ℝ ↦ P p.1 p.2)
    (n m : ℤ) :
    circleCoeff (fun ψ : ℝ ↦ circleCoeff (fun φ : ℝ ↦ P φ ψ) n) m =
      circleCoeff (fun φ : ℝ ↦ circleCoeff (fun ψ : ℝ ↦ P φ ψ) m) n := by
  rw [circleCoeff_iterate P n m, circleCoeff_iterate (fun ψ φ ↦ P φ ψ) m n]
  congr 2
  have hcont : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(Complex.I * m * p.1)) *
      (Complex.exp (-(Complex.I * n * p.2)) * P p.2 p.1) :=
    ((continuous_cexp_neg_I_mul m).comp continuous_fst).mul
      (((continuous_cexp_neg_I_mul n).comp continuous_snd).mul (hP.comp continuous_swap))
  rw [intervalIntegral_swap (f := fun ψ φ ↦ Complex.exp (-(Complex.I * m * ψ)) *
    (Complex.exp (-(Complex.I * n * φ)) * P φ ψ)) hcont Real.two_pi_pos.le Real.two_pi_pos.le]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  exact mul_left_comm _ _ _

/-! ## The Fourier series of a function with summable coefficients -/

theorem fourier_coe_two_pi (k : ℤ) (x : ℝ) :
    (fourier k (x : AddCircle (2 * π)) : ℂ) = Complex.exp (Complex.I * k * x) := by
  have hne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  rw [fourier_coe_apply]
  congr 1
  rw [div_eq_iff hne]
  push_cast
  ring

/-- A continuous function of period `2π` with summable coefficients is the sum of its Fourier
    series at every point. -/
theorem hasSum_circleCoeff {p : ℝ → ℂ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * π)) (hs : Summable (circleCoeff p)) (x : ℝ) :
    HasSum (fun n : ℤ ↦ circleCoeff p n * Complex.exp (Complex.I * n * x)) (p x) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  obtain ⟨f, hf⟩ : ∃ f : C(AddCircle (2 * π), ℂ), ∀ u : ℝ, f (u : AddCircle (2 * π)) = p u :=
    ⟨⟨hper.lift, continuous_coinduced_dom.mpr hp⟩, fun _ ↦ rfl⟩
  have hcoef : ∀ n : ℤ, fourierCoeff f n = circleCoeff p n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add]
    unfold circleCoeff
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h1 : Complex.I * ((-n : ℤ) : ℂ) * u = -(Complex.I * n * u) := by
      push_cast
      ring
    rw [fourier_coe_two_pi, hf u, smul_eq_mul, h1]
  have hs' : Summable (fourierCoeff f) := by
    have h : fourierCoeff f = circleCoeff p := funext hcoef
    rw [h]
    exact hs
  have h := has_pointwise_sum_fourier_series_of_summable hs' (x : AddCircle (2 * π))
  rw [hf x] at h
  have hfun : (fun n : ℤ ↦ circleCoeff p n * Complex.exp (Complex.I * n * x)) =
      fun i : ℤ ↦ fourierCoeff f i • (fourier i (x : AddCircle (2 * π)) : ℂ) := by
    funext n
    rw [hcoef n, fourier_coe_two_pi, smul_eq_mul]
  rw [hfun]
  exact h

/-! ## The diagonal of a separately analytic function -/

/-- THE DIAGONAL OF A SEPARATELY ANALYTIC FUNCTION. A continuous function `P` of two real
    variables whose restriction to every line parallel to either axis extends to a function
    differentiable on `strip β`, of period `2π`, bounded by `M`: its diagonal `φ ↦ P φ φ`
    extends to a function differentiable on `strip (β / 8)`. -/
theorem exists_differentiableOn_strip_of_separately {P : ℝ → ℝ → ℂ} {β M : ℝ} (hβ : 0 < β)
    (hP : Continuous fun p : ℝ × ℝ ↦ P p.1 p.2)
    (h1 : ∀ ψ : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip β) ∧
      (∀ z : ℂ, F (z + 2 * π) = F z) ∧ (∀ z ∈ strip β, ‖F z‖ ≤ M) ∧ ∀ φ : ℝ, F φ = P φ ψ)
    (h2 : ∀ φ : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip β) ∧
      (∀ z : ℂ, F (z + 2 * π) = F z) ∧ (∀ z ∈ strip β, ‖F z‖ ≤ M) ∧ ∀ ψ : ℝ, F ψ = P φ ψ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (strip (β / 8)) ∧ ∀ φ : ℝ, G φ = P φ φ := by
  have hb0 : (0 : ℝ) ≤ β / 2 := by positivity
  have hbβ : β / 2 < β := half_lt_self hβ
  have hM0 : 0 ≤ M := by
    obtain ⟨F, -, -, hFM, -⟩ := h1 0
    exact (norm_nonneg _).trans (hFM ((0 : ℝ) : ℂ) (ofReal_mem_strip hβ 0))
  -- the periods of `P`
  have hper1 : ∀ φ ψ : ℝ, P (φ + 2 * π) ψ = P φ ψ := by
    intro φ ψ
    obtain ⟨F, -, hFp, -, hFr⟩ := h1 ψ
    have h : ((φ + 2 * π : ℝ) : ℂ) = (φ : ℂ) + 2 * π := by simp
    rw [← hFr, ← hFr, h, hFp]
  have hper2 : ∀ φ ψ : ℝ, P φ (ψ + 2 * π) = P φ ψ := by
    intro φ ψ
    obtain ⟨F, -, hFp, -, hFr⟩ := h2 φ
    have h : ((ψ + 2 * π : ℝ) : ℂ) = (ψ : ℂ) + 2 * π := by simp
    rw [← hFr, ← hFr, h, hFp]
  -- the decay of the coefficients in each variable
  have ha : ∀ (n : ℤ) (ψ : ℝ),
      ‖circleCoeff (fun φ : ℝ ↦ P φ ψ) n‖ ≤ M * Real.exp (-(β / 2 * |(n : ℝ)|)) := by
    intro n ψ
    obtain ⟨F, hFd, hFp, hFM, hFr⟩ := h1 ψ
    have hfun : (fun φ : ℝ ↦ P φ ψ) = fun φ : ℝ ↦ F φ := funext fun φ ↦ (hFr φ).symm
    rw [hfun]
    exact norm_circleCoeff_le_exp hFd hFp hFM hb0 hbβ n
  have hbb : ∀ (m : ℤ) (φ : ℝ),
      ‖circleCoeff (fun ψ : ℝ ↦ P φ ψ) m‖ ≤ M * Real.exp (-(β / 2 * |(m : ℝ)|)) := by
    intro m φ
    obtain ⟨F, hFd, hFp, hFM, hFr⟩ := h2 φ
    have hfun : (fun ψ : ℝ ↦ P φ ψ) = fun ψ : ℝ ↦ F ψ := funext fun ψ ↦ (hFr ψ).symm
    rw [hfun]
    exact norm_circleCoeff_le_exp hFd hFp hFM hb0 hbβ m
  -- the decay of the double coefficients
  have hc1 : ∀ n m : ℤ, ‖circleCoeff₂ P n m‖ ≤ M * Real.exp (-(β / 2 * |(n : ℝ)|)) :=
    fun n m ↦ norm_circleCoeff_le (fun ψ ↦ ha n ψ) m
  have hc2 : ∀ n m : ℤ, ‖circleCoeff₂ P n m‖ ≤ M * Real.exp (-(β / 2 * |(m : ℝ)|)) := by
    intro n m
    unfold circleCoeff₂
    rw [circleCoeff_comm hP n m]
    exact norm_circleCoeff_le (fun φ ↦ hbb m φ) n
  have hc : ∀ n m : ℤ, ‖circleCoeff₂ P n m‖ ≤
      M * Real.exp (-(β / 4 * (|(n : ℝ)| + |(m : ℝ)|))) := by
    intro n m
    rcases le_total |(n : ℝ)| |(m : ℝ)| with h | h
    · refine (hc2 n m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM0)
      have h3 := mul_nonneg hβ.le (sub_nonneg.mpr h)
      linarith
    · refine (hc1 n m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM0)
      have h3 := mul_nonneg hβ.le (sub_nonneg.mpr h)
      linarith
  -- the two Fourier series
  have hsum : Summable fun n : ℤ ↦ M * Real.exp (-(β / 2 * |(n : ℝ)|)) :=
    (summable_exp_neg_mul_abs (by positivity)).mul_left M
  have hi : ∀ φ ψ : ℝ, HasSum
      (fun n : ℤ ↦ circleCoeff (fun φ' : ℝ ↦ P φ' ψ) n * Complex.exp (Complex.I * n * φ))
      (P φ ψ) := by
    intro φ ψ
    exact hasSum_circleCoeff (p := fun φ' : ℝ ↦ P φ' ψ)
      (hP.comp (continuous_id.prodMk continuous_const)) (fun φ' ↦ hper1 φ' ψ)
      (Summable.of_norm_bounded hsum fun n ↦ ha n ψ) φ
  have hcont_a : ∀ n : ℤ, Continuous fun ψ : ℝ ↦ circleCoeff (fun φ : ℝ ↦ P φ ψ) n := by
    intro n
    have hint : Continuous fun ψ : ℝ ↦ ∫ φ in (0 : ℝ)..2 * π,
        Complex.exp (-(Complex.I * n * φ)) * P φ ψ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ψ φ ↦ Complex.exp (-(Complex.I * n * φ)) * P φ ψ)
        (((continuous_cexp_neg_I_mul n).comp continuous_snd).mul (hP.comp continuous_swap))
        0 (2 * π)
    exact hint.const_smul ((1 / (2 * π) : ℝ))
  have hper_a : ∀ n : ℤ,
      Function.Periodic (fun ψ : ℝ ↦ circleCoeff (fun φ : ℝ ↦ P φ ψ) n) (2 * π) := by
    intro n ψ
    have h : (fun φ : ℝ ↦ P φ (ψ + 2 * π)) = fun φ : ℝ ↦ P φ ψ :=
      funext fun φ ↦ hper2 φ ψ
    change circleCoeff (fun φ : ℝ ↦ P φ (ψ + 2 * π)) n = circleCoeff (fun φ : ℝ ↦ P φ ψ) n
    rw [h]
  have hii : ∀ (n : ℤ) (ψ : ℝ), HasSum
      (fun m : ℤ ↦ circleCoeff₂ P n m * Complex.exp (Complex.I * m * ψ))
      (circleCoeff (fun φ : ℝ ↦ P φ ψ) n) := by
    intro n ψ
    exact hasSum_circleCoeff (p := fun ψ' : ℝ ↦ circleCoeff (fun φ : ℝ ↦ P φ ψ') n)
      (hcont_a n) (hper_a n) (Summable.of_norm_bounded hsum fun m ↦ hc2 n m) ψ
  -- the terms of the double series on the strip
  have hw : Summable fun k : ℤ ↦ Real.exp (-(β / 8 * |(k : ℝ)|)) :=
    summable_exp_neg_mul_abs (by positivity)
  have hterm : ∀ (n m : ℤ) (z : ℂ), z ∈ strip (β / 8) →
      ‖circleCoeff₂ P n m * Complex.exp (Complex.I * ((n : ℂ) + m) * z)‖ ≤
        M * Real.exp (-(β / 8 * |(n : ℝ)|)) * Real.exp (-(β / 8 * |(m : ℝ)|)) := by
    intro n m z hz
    have hz' : |z.im| < β / 8 := hz
    have h1 := norm_cexp_I_mul_le hz'.le n m
    have h2 := hc n m
    have e1 : Real.exp (-(β / 4 * (|(n : ℝ)| + |(m : ℝ)|))) *
        Real.exp (β / 8 * (|(n : ℝ)| + |(m : ℝ)|)) =
          Real.exp (-(β / 8 * |(n : ℝ)|)) * Real.exp (-(β / 8 * |(m : ℝ)|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [norm_mul]
    calc ‖circleCoeff₂ P n m‖ * ‖Complex.exp (Complex.I * ((n : ℂ) + m) * z)‖
        ≤ M * Real.exp (-(β / 4 * (|(n : ℝ)| + |(m : ℝ)|))) *
            Real.exp (β / 8 * (|(n : ℝ)| + |(m : ℝ)|)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * (Real.exp (-(β / 4 * (|(n : ℝ)| + |(m : ℝ)|))) *
            Real.exp (β / 8 * (|(n : ℝ)| + |(m : ℝ)|))) := mul_assoc _ _ _
      _ = M * (Real.exp (-(β / 8 * |(n : ℝ)|)) * Real.exp (-(β / 8 * |(m : ℝ)|))) := by
          rw [e1]
      _ = M * Real.exp (-(β / 8 * |(n : ℝ)|)) * Real.exp (-(β / 8 * |(m : ℝ)|)) :=
          (mul_assoc _ _ _).symm
  have hgd : ∀ n : ℤ, DifferentiableOn ℂ (fun z : ℂ ↦ ∑' m : ℤ,
      circleCoeff₂ P n m * Complex.exp (Complex.I * ((n : ℂ) + m) * z)) (strip (β / 8)) := by
    intro n
    refine Complex.differentiableOn_tsum_of_summable_norm (hw.mul_left _) (fun m ↦ ?_)
      (isOpen_strip _) (fun m z hz ↦ hterm n m z hz)
    have h : Differentiable ℂ fun z : ℂ ↦
        circleCoeff₂ P n m * Complex.exp (Complex.I * ((n : ℂ) + m) * z) := by fun_prop
    exact h.differentiableOn
  have hgb : ∀ (n : ℤ) (z : ℂ), z ∈ strip (β / 8) →
      ‖∑' m : ℤ, circleCoeff₂ P n m * Complex.exp (Complex.I * ((n : ℂ) + m) * z)‖ ≤
        M * Real.exp (-(β / 8 * |(n : ℝ)|)) * ∑' m : ℤ, Real.exp (-(β / 8 * |(m : ℝ)|)) :=
    fun n z hz ↦ tsum_of_norm_bounded (hw.hasSum.mul_left _) fun m ↦ hterm n m z hz
  have hG : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℤ, ∑' m : ℤ,
      circleCoeff₂ P n m * Complex.exp (Complex.I * ((n : ℂ) + m) * z)) (strip (β / 8)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℤ ↦ M * Real.exp (-(β / 8 * |(n : ℝ)|)) *
        ∑' m : ℤ, Real.exp (-(β / 8 * |(m : ℝ)|)))
      ((hw.mul_left M).mul_right _) hgd (isOpen_strip _) hgb
  -- the values on the line
  refine ⟨_, hG, fun φ ↦ ?_⟩
  have hinner : ∀ n : ℤ, (∑' m : ℤ, circleCoeff₂ P n m *
      Complex.exp (Complex.I * ((n : ℂ) + m) * (φ : ℂ))) =
        circleCoeff (fun φ' : ℝ ↦ P φ' φ) n * Complex.exp (Complex.I * n * φ) := by
    intro n
    have h := (hii n φ).mul_right (Complex.exp (Complex.I * n * φ))
    have hfun : (fun m : ℤ ↦ circleCoeff₂ P n m *
        Complex.exp (Complex.I * ((n : ℂ) + m) * (φ : ℂ))) =
          fun m : ℤ ↦ circleCoeff₂ P n m * Complex.exp (Complex.I * m * φ) *
            Complex.exp (Complex.I * n * φ) := by
      funext m
      have he : Complex.exp (Complex.I * ((n : ℂ) + m) * (φ : ℂ)) =
          Complex.exp (Complex.I * m * φ) * Complex.exp (Complex.I * n * φ) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [he]
      exact (mul_assoc _ _ _).symm
    rw [hfun]
    exact h.tsum_eq
  change (∑' n : ℤ, ∑' m : ℤ, circleCoeff₂ P n m *
    Complex.exp (Complex.I * ((n : ℂ) + m) * (φ : ℂ))) = P φ φ
  simp only [hinner]
  exact (hi φ φ).tsum_eq

/-! ## From a strip of the complex plane to the real line -/

/-- A real function that is the restriction of a function differentiable on a strip is analytic
    on the line. -/
theorem analyticOnNhd_of_strip {G : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G (strip δ)) {g : ℝ → ℝ} (hg : ∀ x : ℝ, G x = g x) :
    AnalyticOnNhd ℝ g univ := by
  intro x _
  have h1 : AnalyticAt ℂ G (x : ℂ) :=
    hG.analyticAt ((isOpen_strip δ).mem_nhds (ofReal_mem_strip hδ x))
  have h2 : AnalyticAt ℝ G (x : ℂ) := h1.restrictScalars
  have h3 : AnalyticAt ℝ (fun u : ℝ ↦ G u) x :=
    h2.comp_of_eq (Complex.ofRealCLM.analyticAt x) rfl
  have h4 : AnalyticAt ℝ (fun u : ℝ ↦ (G u).re) x :=
    (Complex.reCLM.analyticAt _).comp h3
  have h5 : (fun u : ℝ ↦ (G u).re) = g := by
    funext u
    rw [hg u, Complex.ofReal_re]
  rwa [h5] at h4

/-! ## The sine substitution -/

theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h : (-z * Complex.I).re = z.im := by simp
    rw [h]
    exact le_abs_self _
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rw [Complex.mul_I_re]
    exact neg_le_abs _
  have h3 : Complex.sin z =
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := rfl
  have h4 : ‖(2 : ℂ)‖ = 2 := by simp
  have h5 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  rw [h3, norm_div, norm_mul, Complex.norm_I, mul_one, h4]
  linarith

theorem norm_sin_le_of_mem_strip {z : ℂ} (hz : z ∈ strip 1) :
    ‖Complex.sin z‖ ≤ Real.exp 1 := by
  have h : |z.im| < 1 := hz
  exact (norm_sin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr h.le)

/-- The substitution `t₀ + a sin z` maps `strip 1` into `strip ρ` when `a exp 1 < ρ`. -/
theorem sineMap_mem_strip {t₀ a ρ : ℝ} (ha0 : 0 ≤ a) (haρ : a * Real.exp 1 < ρ) {z : ℂ}
    (hz : z ∈ strip 1) : (t₀ : ℂ) + a * Complex.sin z ∈ strip ρ := by
  change |((t₀ : ℂ) + a * Complex.sin z).im| < ρ
  have h1 : ((t₀ : ℂ) + a * Complex.sin z).im = a * (Complex.sin z).im := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  rw [h1, abs_mul, abs_of_nonneg ha0]
  calc a * |(Complex.sin z).im| ≤ a * Real.exp 1 :=
        mul_le_mul_of_nonneg_left
          ((Complex.abs_im_le_norm _).trans (norm_sin_le_of_mem_strip hz)) ha0
    _ < ρ := haρ

theorem abs_re_sineMap_le {t₀ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {z : ℂ} (hz : z ∈ strip 1) :
    |((t₀ : ℂ) + a * Complex.sin z).re| ≤ |t₀| + Real.exp 1 := by
  have h1 : ((t₀ : ℂ) + a * Complex.sin z).re = t₀ + a * (Complex.sin z).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have h2 : |(Complex.sin z).re| ≤ Real.exp 1 :=
    (Complex.abs_re_le_norm _).trans (norm_sin_le_of_mem_strip hz)
  have h3 : |a * (Complex.sin z).re| ≤ Real.exp 1 := by
    rw [abs_mul, abs_of_nonneg ha0]
    calc a * |(Complex.sin z).re| ≤ 1 * Real.exp 1 :=
          mul_le_mul ha1 h2 (abs_nonneg _) zero_le_one
      _ = Real.exp 1 := one_mul _
  rw [h1]
  linarith [abs_add_le t₀ (a * (Complex.sin z).re)]

theorem abs_sineMap_le {t₀ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (φ : ℝ) :
    |t₀ + a * Real.sin φ| ≤ |t₀| + Real.exp 1 := by
  have h1 : |a * Real.sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha0]
    calc a * |Real.sin φ| ≤ 1 * 1 :=
          mul_le_mul ha1 (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  linarith [abs_add_le t₀ (a * Real.sin φ)]

/-- FROM SEPARATE STRIPS TO THE DIAGONAL ALONG SINES. A continuous function `h` of two real
    variables each of whose partial functions extends to `strip ρ`, with bounds uniform on the
    bounded sets of the parameters: its diagonal `t ↦ h t t` is analytic along sines. -/
theorem analyticAlongSines_diag_of_strip_extensions {h : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2)
    (h1 : ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (strip ρ) ∧ (∀ s : ℝ, F s = h s w) ∧
        ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (h2 : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (strip ρ) ∧ (∀ w : ℝ, F w = h s w) ∧
        ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M) :
    AnalyticAlongSines fun t : ℝ ↦ h t t := by
  intro t₀
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ha₀ : 0 < min 1 (ρ / Real.exp 1) := lt_min one_pos (div_pos hρ he)
  filter_upwards [Ioo_mem_nhdsGT ha₀] with a ha
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ 1 := (ha.2.trans_le (min_le_left _ _)).le
  have haρ : a * Real.exp 1 < ρ := (lt_div_iff₀ he).mp (ha.2.trans_le (min_le_right _ _))
  obtain ⟨M₁, hM₁⟩ := h1 (|t₀| + Real.exp 1)
  obtain ⟨M₂, hM₂⟩ := h2 (|t₀| + Real.exp 1)
  have hT : ∀ φ : ℝ, |t₀ + a * Real.sin φ| ≤ |t₀| + Real.exp 1 := abs_sineMap_le ha0.le ha1
  have hq : Differentiable ℂ fun z : ℂ ↦ (t₀ : ℂ) + a * Complex.sin z := by fun_prop
  have hcast : ∀ φ : ℝ, (t₀ : ℂ) + a * Complex.sin φ = ((t₀ + a * Real.sin φ : ℝ) : ℂ) := by
    intro φ
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sin]
  have hP1 : ∀ ψ : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip 1) ∧
      (∀ z : ℂ, F (z + 2 * π) = F z) ∧ (∀ z ∈ strip 1, ‖F z‖ ≤ max M₁ M₂) ∧
        ∀ φ : ℝ, F φ = ((h (t₀ + a * Real.sin φ) (t₀ + a * Real.sin ψ) : ℝ) : ℂ) := by
    intro ψ
    obtain ⟨F, hFd, hFr, hFb⟩ := hM₁ (t₀ + a * Real.sin ψ) (hT ψ)
    refine ⟨fun z ↦ F ((t₀ : ℂ) + a * Complex.sin z), ?_, ?_, ?_, ?_⟩
    · exact hFd.comp hq.differentiableOn fun z hz ↦ sineMap_mem_strip ha0.le haρ hz
    · intro z
      change F ((t₀ : ℂ) + a * Complex.sin (z + 2 * π)) = F ((t₀ : ℂ) + a * Complex.sin z)
      rw [Complex.sin_add_two_pi]
    · intro z hz
      exact (hFb _ (sineMap_mem_strip ha0.le haρ hz) (abs_re_sineMap_le ha0.le ha1 hz)).trans
        (le_max_left _ _)
    · intro φ
      change F ((t₀ : ℂ) + a * Complex.sin φ) = _
      rw [hcast φ, hFr]
  have hP2 : ∀ φ : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip 1) ∧
      (∀ z : ℂ, F (z + 2 * π) = F z) ∧ (∀ z ∈ strip 1, ‖F z‖ ≤ max M₁ M₂) ∧
        ∀ ψ : ℝ, F ψ = ((h (t₀ + a * Real.sin φ) (t₀ + a * Real.sin ψ) : ℝ) : ℂ) := by
    intro φ
    obtain ⟨F, hFd, hFr, hFb⟩ := hM₂ (t₀ + a * Real.sin φ) (hT φ)
    refine ⟨fun z ↦ F ((t₀ : ℂ) + a * Complex.sin z), ?_, ?_, ?_, ?_⟩
    · exact hFd.comp hq.differentiableOn fun z hz ↦ sineMap_mem_strip ha0.le haρ hz
    · intro z
      change F ((t₀ : ℂ) + a * Complex.sin (z + 2 * π)) = F ((t₀ : ℂ) + a * Complex.sin z)
      rw [Complex.sin_add_two_pi]
    · intro z hz
      exact (hFb _ (sineMap_mem_strip ha0.le haρ hz) (abs_re_sineMap_le ha0.le ha1 hz)).trans
        (le_max_right _ _)
    · intro ψ
      change F ((t₀ : ℂ) + a * Complex.sin ψ) = _
      rw [hcast ψ, hFr]
  have hPc : Continuous fun p : ℝ × ℝ ↦
      ((h (t₀ + a * Real.sin p.1) (t₀ + a * Real.sin p.2) : ℝ) : ℂ) := by
    have hin : Continuous fun p : ℝ × ℝ ↦
        (t₀ + a * Real.sin p.1, t₀ + a * Real.sin p.2) := by fun_prop
    exact Complex.continuous_ofReal.comp (hcont.comp hin)
  obtain ⟨G, hGd, hGr⟩ := exists_differentiableOn_strip_of_separately
    (P := fun φ ψ ↦ ((h (t₀ + a * Real.sin φ) (t₀ + a * Real.sin ψ) : ℝ) : ℂ))
    one_pos hPc hP1 hP2
  exact analyticOnNhd_of_strip (by norm_num) hGd fun φ ↦ hGr φ

/-- The strip hypothesis is met by the product `h s w = s w`: the extension is `z ↦ z w`. -/
theorem strip_extension_mul (ρ T : ℝ) :
    ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
      (∀ s : ℝ, F s = ((s * w : ℝ) : ℂ)) ∧ ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M := by
  refine ⟨(T + ρ) * T, fun w hw ↦ ⟨fun z ↦ z * w, ?_, ?_, ?_⟩⟩
  · have h : Differentiable ℂ fun z : ℂ ↦ z * (w : ℂ) := by fun_prop
    exact h.differentiableOn
  · intro s
    exact (Complex.ofReal_mul s w).symm
  · intro z hz hre
    have hz' : |z.im| < ρ := hz
    have h1 : ‖z‖ ≤ T + ρ :=
      (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre hz'.le)
    change ‖z * (w : ℂ)‖ ≤ (T + ρ) * T
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul h1 hw (abs_nonneg _) ((norm_nonneg z).trans h1)

/-! ## Rotation invariance of a many-point function -/

variable {ι : Type*} [DecidableEq ι] {κ : Type*}

theorem continuous_scaleCoord_exp_exp (μ ν : ι) (x : κ → ι → ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      scaleCoord μ (Real.exp p.1) (scaleCoord ν (Real.exp p.2) x) := by
  refine continuous_pi fun i ↦ continuous_pi fun m ↦ ?_
  change Continuous fun p : ℝ × ℝ ↦
    (if m = μ then Real.exp p.1 * (if m = ν then Real.exp p.2 * x i m else x i m)
      else (if m = ν then Real.exp p.2 * x i m else x i m))
  split_ifs <;> fun_prop

/-- ROTATION INVARIANCE OF A MANY-POINT FUNCTION FROM SEPARATE ANALYTICITY. Under `hA1`
    (analyticity in the scaling of each coordinate outside the plane), `hE1`, `hE2` (on a dense
    set mapped to itself by the turn: the scaling of each of the two coordinates of the plane
    extends to a strip of the logarithmic scale, with bounds uniform on the bounded sets of the
    two scales), `hC` (continuity) and `hR` (the turn is a symmetry at the configurations under
    `r₁`): the turn by `θ` in the plane `μ`, `ν` is a symmetry of `S` at every configuration of
    distinct points. -/
theorem rot_eq_of_strip_extensions [Finite κ] [Finite ι] {μ ν : ι} (hμν : μ ≠ ν) (θ : ℝ)
    {S : (κ → ι → ℝ) → ℝ} {r₁ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ) {D : Set (κ → ι → ℝ)}
    (hDinj : ∀ x ∈ D, Function.Injective x)
    (hDrot : ∀ x ∈ D, rotPlane μ ν θ x ∈ D)
    (hDdense : ∀ x : κ → ι → ℝ, Function.Injective x → x ∈ closure D)
    (hA1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0))
    (hE1 : ∀ x ∈ D, ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (strip ρ) ∧
        (∀ s : ℝ, F s = S (scaleCoord μ (Real.exp s) (scaleCoord ν (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hE2 : ∀ x ∈ D, ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (strip ρ) ∧
        (∀ w : ℝ, F w = S (scaleCoord μ (Real.exp s) (scaleCoord ν (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hC : ContinuousOn S {x : κ → ι → ℝ | Function.Injective x})
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = S x)
    {x : κ → ι → ℝ} (hx : Function.Injective x) : S (rotPlane μ ν θ x) = S x := by
  refine rot_eq_of_planar_analyticAlongSines hμν θ hr₁ hDinj hDrot hDdense hA1 ?_ hC hR hx
  intro y hyD
  have hy : Function.Injective y := hDinj y hyD
  have hcont : Continuous fun p : ℝ × ℝ ↦
      S (scaleCoord μ (Real.exp p.1) (scaleCoord ν (Real.exp p.2) y)) :=
    hC.comp_continuous (continuous_scaleCoord_exp_exp μ ν y) fun p ↦
      scaleCoord_injective (Real.exp_pos p.1).ne'
        (scaleCoord_injective (Real.exp_pos p.2).ne' hy)
  exact analyticAlongSines_diag_of_strip_extensions
    (h := fun s w ↦ S (scaleCoord μ (Real.exp s) (scaleCoord ν (Real.exp w) y)))
    hρ hcont (hE1 y hyD) (hE2 y hyD)

/-- The same with the strip extensions at every configuration of distinct points. -/
theorem rot_eq_of_strip_extensions_at_all [Finite κ] [Finite ι] {μ ν : ι} (hμν : μ ≠ ν)
    (θ : ℝ) {S : (κ → ι → ℝ) → ℝ} {r₁ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hA1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0))
    (hE1 : ∀ x : κ → ι → ℝ, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ s : ℝ, F s = S (scaleCoord μ (Real.exp s) (scaleCoord ν (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hE2 : ∀ x : κ → ι → ℝ, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ w : ℝ, F w = S (scaleCoord μ (Real.exp s) (scaleCoord ν (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hC : ContinuousOn S {x : κ → ι → ℝ | Function.Injective x})
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = S x)
    {x : κ → ι → ℝ} (hx : Function.Injective x) : S (rotPlane μ ν θ x) = S x :=
  rot_eq_of_strip_extensions hμν θ hr₁ hρ (D := {x : κ → ι → ℝ | Function.Injective x})
    (fun _ h ↦ h) (fun _ h ↦ rotPlane_injective hμν θ h) (fun _ h ↦ subset_closure h)
    hA1 hE1 hE2 hC hR hx

end

end Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D
