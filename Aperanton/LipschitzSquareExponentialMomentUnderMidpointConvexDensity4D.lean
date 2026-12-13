/-
  Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
  Under a density on a box that is midpoint convex with the modulus `κ`, the exponential moment
  of `t` times the SQUARE of an `L`-Lipschitz function is at most the exponential of `s` times
  its second moment, whenever `1 / t ≥ 1 / s + 4 L^2 / κ`; the centred forms; the form for the
  conditional mean along a chain of layers, with the faded slope.
-/
import Aperanton.LayerChainConditionalMeanGlobalSlope4D

/-!
# The exponential moment of the square of a Lipschitz function under a stiff weight on a box

The library's bound `maurey_box_strong_midpoint_convex_subgaussian_mgf` controls `exp (t g)` for
an `L`-Lipschitz `g` under a density `exp (-W)` on a box `[a, b]^D` with `W` midpoint convex of
modulus `κ`. This module controls `exp (t g^2)`, by the same inequality of Prekopa and Leindler
on the box, applied to the three functions `exp (t g^2) exp (-W)`, `exp (-s g^2) exp (-W)` and
`exp (-W)`.

WHAT THE MODULE PROVES (`E` is `boxProbExpect D a b W`; `W` continuous, midpoint convex with
the modulus `κ > 0` on the box; `g` continuous and `L`-Lipschitz on the box, `L ≥ 0`).

* `LSQ0` (`sq_tilt_le_of_lipschitz`). For real numbers with `|p - q| ≤ L r`,
  `4 L^2 t < κ` and `t κ ≤ s (κ - 4 L^2 t)`: `t p^2 - s q^2 ≤ (κ / 4) r^2`.
* `LSQ1` (`boxProbExpect_exp_sq_mul_exp_neg_sq_le_one`). Under the same two conditions on
  `s` and `t`: `E[exp (t g^2)] * E[exp (-s g^2)] ≤ 1`.
* `LSQ2` (`boxProbExpect_exp_sq_le_exp_mul_secondMoment`). `E[exp (t g^2)] ≤ exp (s E[g^2])`.
* `LSQ3` (`boxProbExpect_exp_sq_le_exp_two_mul_secondMoment`). For `t ≥ 0` with
  `8 L^2 t ≤ κ`: `E[exp (t g^2)] ≤ exp (2 t E[g^2])`.
* `LSQ4` (`boxProbExpect_exp_centered_sq_le`). For `t ≥ 0` with `8 L^2 t ≤ κ`:
  `E[exp (t (g - E g)^2)] ≤ exp (2 t L^2 / κ)` (the library's variance bound `L^2 / κ`).
* `LSQ5` (`boxProbExpect_exp_abs_sq_sub_secondMoment_le`). THE CENTRED SQUARE. For `a₀ ≥ 0`
  with `16 L^2 a₀ ≤ κ`:

      E[exp (a₀ |g^2 - E[g^2]|)] ≤ 2 exp (3 a₀ L^2 / κ + 8 a₀^2 (E g)^2 L^2 / κ).

  (`g^2 - E[g^2] = 2 (E g) (g - E g) + (g - E g)^2 - Var g`; the linear term by the library's
  Maurey bound, the square by `LSQ4`, the two joined by the Cauchy-Schwarz inequality.)
* `LSQ6` (`condMeanV_succ_exp_centered_sq_le`,
  `condMeanV_succ_exp_abs_sq_sub_secondMoment_le`). ALONG A CHAIN OF LAYERS: for the
  conditional mean `condMeanV … (N + 1)` of a `lam`-Lipschitz function of the layer `0`, as a
  function of the layer `N + 1` under a density of modulus `κC`, `LSQ4` and `LSQ5` hold with
  `L = chainSlopeConst κ ℓ lam N = (ℓ lam / κ) sqrt ((ℓ^2 / (ℓ^2 + κ^2))^N)`: the admitted
  `t` grows like the inverse of the fading factor of the `N` layers.

NO RADIUS OF THE BOX ENTERS ANY BOUND.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; `W` midpoint
convex with a modulus `κ > 0`; `g` continuous and Lipschitz on the box in the Euclidean norm;
for `LSQ6`, the hypotheses of `condMeanV_succ_lipschitz` (a chain of layers that is convex
jointly, each layer coupled to the next with the cross constant `ℓ`).
-/

set_option autoImplicit false

namespace Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D

noncomputable section

/-! ## Section 0 (`LSQ0`). The quadratic inequality in two real numbers -/

/-- **`LSQ0` (`sq_tilt_le_of_lipschitz`).** For real numbers with `|p - q| ≤ L r`, `4 L^2 t < κ`
    and `t κ ≤ s (κ - 4 L^2 t)`: `t p^2 - s q^2 ≤ (κ / 4) r^2`. -/
theorem sq_tilt_le_of_lipschitz {κ L s t p q r : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hΔ : 4 * L ^ 2 * t < κ) (hs : t * κ ≤ s * (κ - 4 * L ^ 2 * t))
    (hpq : |p - q| ≤ L * r) :
    t * p ^ 2 - s * q ^ 2 ≤ κ / 4 * r ^ 2 := by
  have hΔpos : 0 < κ - 4 * L ^ 2 * t := by linarith
  rcases eq_or_lt_of_le hL with hL0 | hLpos
  · subst hL0
    have h0 : |p - q| ≤ 0 := by
      have h := hpq
      rw [zero_mul] at h
      exact h
    have hpq' : p = q := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
    have hts : t ≤ s := by
      have h' : t * κ ≤ s * κ := by
        have h := hs
        have e : κ - 4 * (0 : ℝ) ^ 2 * t = κ := by ring
        rw [e] at h
        exact h
      exact le_of_mul_le_mul_right h' hκ
    rw [hpq']
    nlinarith [mul_nonneg (sub_nonneg.mpr hts) (sq_nonneg q), mul_nonneg hκ.le (sq_nonneg r)]
  · have hid : (κ - 4 * L ^ 2 * t) *
          (κ * (p - q) ^ 2 - 4 * L ^ 2 * (t * p ^ 2 - s * q ^ 2)) =
        ((κ - 4 * L ^ 2 * t) * p - κ * q) ^ 2 +
          4 * L ^ 2 * (s * (κ - 4 * L ^ 2 * t) - t * κ) * q ^ 2 := by ring
    have hA : 0 ≤ (κ - 4 * L ^ 2 * t) *
        (κ * (p - q) ^ 2 - 4 * L ^ 2 * (t * p ^ 2 - s * q ^ 2)) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs)) (sq_nonneg q))
    have hA' : 0 ≤ κ * (p - q) ^ 2 - 4 * L ^ 2 * (t * p ^ 2 - s * q ^ 2) :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact hA) hΔpos
    have hr' := abs_le.mp hpq
    have hB : (p - q) ^ 2 ≤ (L * r) ^ 2 := sq_le_sq' hr'.1 hr'.2
    have hB' : κ * (p - q) ^ 2 ≤ κ * (L * r) ^ 2 := mul_le_mul_of_nonneg_left hB hκ.le
    have h4 : (0 : ℝ) < 4 * L ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith [hA', hB']

/-- For a nonnegative `y`, `x^2 ≤ y^2` gives `x ≤ y`. -/
theorem le_of_sq_le_sq_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt
  have hlt' : y < x := not_le.mp hlt
  nlinarith [mul_pos (sub_pos.mpr hlt') (by linarith : 0 < x + y)]

/-! ## Section 1 (`LSQ1`). The product of the two exponential moments is at most one -/

/-- **`LSQ1` (`boxProbExpect_exp_sq_mul_exp_neg_sq_le_one`).** THE PRODUCT OF THE EXPONENTIAL
    MOMENT OF `t g^2` AND OF `-s g^2` IS AT MOST ONE. -/
theorem boxProbExpect_exp_sq_mul_exp_neg_sq_le_one
    {D : ℕ} {a b κ L s t : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hΔ : 4 * L ^ 2 * t < κ) (hs : t * κ ≤ s * (κ - 4 * L ^ 2 * t)) :
    boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) *
      boxProbExpect D a b W (fun y ↦ Real.exp (-(s * g y ^ 2))) ≤ 1 := by
  have hw0 : Continuous (fun x : Fin D → ℝ ↦ Real.exp (-W x)) :=
    Real.continuous_exp.comp hW.neg
  have hg₁ : Continuous (fun x : Fin D → ℝ ↦ Real.exp (t * g x ^ 2) * Real.exp (-W x)) :=
    (Real.continuous_exp.comp (continuous_const.mul (hg.pow 2))).mul hw0
  have hg₂ : Continuous (fun y : Fin D → ℝ ↦
      Real.exp (-(s * g y ^ 2)) * Real.exp (-W y)) :=
    (Real.continuous_exp.comp (continuous_const.mul (hg.pow 2)).neg).mul hw0
  have hmid : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt ((Real.exp (t * g x ^ 2) * Real.exp (-W x)) *
          (Real.exp (-(s * g y ^ 2)) * Real.exp (-W y))) ≤
        Real.exp (-W (fun i ↦ (x i + y i) / 2)) := by
    intro x y hx hy
    have hr0 : 0 ≤ ∑ i : Fin D, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hr_sq : Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) ^ 2 =
        ∑ i : Fin D, (x i - y i) ^ 2 := Real.sq_sqrt hr0
    have halg := sq_tilt_le_of_lipschitz hκ hL hΔ hs (hg_lip x y hx hy)
    rw [hr_sq] at halg
    have hsc := hW_sc x y hx hy
    have hprod : (Real.exp (t * g x ^ 2) * Real.exp (-W x)) *
        (Real.exp (-(s * g y ^ 2)) * Real.exp (-W y)) =
        Real.exp ((t * g x ^ 2 - s * g y ^ 2 - (W x + W y)) / 2) *
          Real.exp ((t * g x ^ 2 - s * g y ^ 2 - (W x + W y)) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hprod, Real.sqrt_mul_self (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hpl := prekopa_leindler_box_pos_midpoint hlt D hg₁ hg₂ hw0
    (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (fun y _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
  have hZ : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) := boxPartition_pos hlt hW
  have h1pos : 0 < boxIterIntegral D a b
      (fun x ↦ Real.exp (t * g x ^ 2) * Real.exp (-W x)) :=
    boxIterIntegral_pos_of_continuous_pos hlt D hg₁
      (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have h2pos : 0 < boxIterIntegral D a b
      (fun y ↦ Real.exp (-(s * g y ^ 2)) * Real.exp (-W y)) :=
    boxIterIntegral_pos_of_continuous_pos hlt D hg₂
      (fun y _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
  rw [Real.sq_sqrt (mul_pos h1pos h2pos).le] at hsq
  unfold boxProbExpect
  rw [div_mul_div_comm, ← sq, div_le_one (pow_pos hZ 2)]
  exact hsq

/-! ## Section 2 (`LSQ2`, `LSQ3`). The exponential moment of the square -/

/-- **`LSQ2` (`boxProbExpect_exp_sq_le_exp_mul_secondMoment`).** THE EXPONENTIAL MOMENT OF
    `t g^2` IS AT MOST THE EXPONENTIAL OF `s` TIMES THE SECOND MOMENT. -/
theorem boxProbExpect_exp_sq_le_exp_mul_secondMoment
    {D : ℕ} {a b κ L s t : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hΔ : 4 * L ^ 2 * t < κ) (hs : t * κ ≤ s * (κ - 4 * L ^ 2 * t)) :
    boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) ≤
      Real.exp (s * boxProbExpect D a b W (fun x ↦ g x ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W (fun x ↦ g x ^ 2) := ⟨_, rfl⟩
  rw [← hm]
  have h1 := boxProbExpect_exp_sq_mul_exp_neg_sq_le_one hlt hκ hL hW hg hW_sc hg_lip hΔ hs
  have hg2 : Continuous (fun x : Fin D → ℝ ↦ g x ^ 2) := hg.pow 2
  have hφ : Continuous (fun y : Fin D → ℝ ↦ (1 + s * m) - s * g y ^ 2) :=
    continuous_const.sub (continuous_const.mul hg2)
  have hlin : Continuous (fun y : Fin D → ℝ ↦
      Real.exp (-(s * m)) * ((1 + s * m) - s * g y ^ 2)) := continuous_const.mul hφ
  have hexp1 : Continuous (fun x : Fin D → ℝ ↦ Real.exp (t * g x ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul hg2)
  have hexp2 : Continuous (fun y : Fin D → ℝ ↦ Real.exp (-(s * g y ^ 2))) :=
    Real.continuous_exp.comp (continuous_const.mul hg2).neg
  have hpt : ∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      Real.exp (-(s * m)) * ((1 + s * m) - s * g y ^ 2) ≤ Real.exp (-(s * g y ^ 2)) := by
    intro y _
    have h := Real.add_one_le_exp (-(s * (g y ^ 2 - m)))
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(s * m))).le
    rw [← Real.exp_add] at hmul
    have harg : -(s * m) + -(s * (g y ^ 2 - m)) = -(s * g y ^ 2) := by ring
    rw [harg] at hmul
    have hrew : Real.exp (-(s * m)) * (-(s * (g y ^ 2 - m)) + 1) =
        Real.exp (-(s * m)) * ((1 + s * m) - s * g y ^ 2) := by ring
    rw [hrew] at hmul
    exact hmul
  have hmono := boxProbExpect_mono hlt hW hlin hexp2 hpt
  have e1 : boxProbExpect D a b W
        (fun y ↦ Real.exp (-(s * m)) * ((1 + s * m) - s * g y ^ 2)) =
      Real.exp (-(s * m)) * boxProbExpect D a b W (fun y ↦ (1 + s * m) - s * g y ^ 2) :=
    boxProbExpect_const_mul hW hφ (Real.exp (-(s * m)))
  have hc1 : Continuous (fun _ : Fin D → ℝ ↦ 1 + s * m) := continuous_const
  have hsg : Continuous (fun y : Fin D → ℝ ↦ s * g y ^ 2) := continuous_const.mul hg2
  have e2 : boxProbExpect D a b W (fun y ↦ (1 + s * m) - s * g y ^ 2) =
      boxProbExpect D a b W (fun _ ↦ 1 + s * m) -
        boxProbExpect D a b W (fun y ↦ s * g y ^ 2) :=
    boxProbExpect_sub hW hc1 hsg
  have e3 : boxProbExpect D a b W (fun _ : Fin D → ℝ ↦ 1 + s * m) = 1 + s * m :=
    boxProbExpect_const hlt hW _
  have e4 : boxProbExpect D a b W (fun y ↦ s * g y ^ 2) =
      s * boxProbExpect D a b W (fun y ↦ g y ^ 2) := boxProbExpect_const_mul hW hg2 s
  have hleft : boxProbExpect D a b W
      (fun y ↦ Real.exp (-(s * m)) * ((1 + s * m) - s * g y ^ 2)) = Real.exp (-(s * m)) := by
    rw [e1, e2, e3, e4, ← hm]
    ring
  rw [hleft] at hmono
  have hI0 : 0 ≤ boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) :=
    boxProbExpect_nonneg hlt hW hexp1 (fun x _ ↦ (Real.exp_pos _).le)
  have h3 : boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) * Real.exp (-(s * m)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmono hI0).trans h1
  have h4 : boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) =
      boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) * Real.exp (-(s * m)) *
        Real.exp (s * m) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2))
      = boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) * Real.exp (-(s * m)) *
          Real.exp (s * m) := h4
    _ ≤ 1 * Real.exp (s * m) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (s * m) := one_mul _

/-- **`LSQ3` (`boxProbExpect_exp_sq_le_exp_two_mul_secondMoment`).** For `t ≥ 0` with
    `8 L^2 t ≤ κ`, the exponential moment of `t g^2` is at most the exponential of `2 t` times
    the second moment. -/
theorem boxProbExpect_exp_sq_le_exp_two_mul_secondMoment
    {D : ℕ} {a b κ L t : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (ht : 0 ≤ t) (htκ : 8 * L ^ 2 * t ≤ κ) :
    boxProbExpect D a b W (fun x ↦ Real.exp (t * g x ^ 2)) ≤
      Real.exp (2 * t * boxProbExpect D a b W (fun x ↦ g x ^ 2)) := by
  have hΔ : 4 * L ^ 2 * t < κ := by linarith
  have hs : t * κ ≤ 2 * t * (κ - 4 * L ^ 2 * t) := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr htκ)]
  exact boxProbExpect_exp_sq_le_exp_mul_secondMoment hlt hκ hL hW hg hW_sc hg_lip hΔ hs

/-! ## Section 3 (`LSQ4`). The square of the centred function -/

/-- **`LSQ4` (`boxProbExpect_exp_centered_sq_le`).** THE EXPONENTIAL MOMENT OF `t` TIMES THE
    SQUARE OF THE CENTRED FUNCTION IS AT MOST `exp (2 t L^2 / κ)`, FOR `8 L^2 t ≤ κ`. -/
theorem boxProbExpect_exp_centered_sq_le
    {D : ℕ} {a b κ L t : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (ht : 0 ≤ t) (htκ : 8 * L ^ 2 * t ≤ κ) :
    boxProbExpect D a b W
        (fun x ↦ Real.exp (t * (g x - boxProbExpect D a b W g) ^ 2)) ≤
      Real.exp (2 * t * (L ^ 2 / κ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W g := ⟨_, rfl⟩
  rw [← hm]
  have hgc : Continuous (fun x : Fin D → ℝ ↦ g x - m) := hg.sub continuous_const
  have hlipc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(g x - m) - (g y - m)| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have e : (g x - m) - (g y - m) = g x - g y := by ring
    rw [e]
    exact hg_lip x y hx hy
  have h := boxProbExpect_exp_sq_le_exp_two_mul_secondMoment hlt hκ hL hW hgc hW_sc hlipc
    ht htκ
  have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hW hg hW_sc hg_lip
  have hcs := boxProbExpect_centered_sq hlt hW hg m hm
  have hv : boxProbExpect D a b W (fun x ↦ (g x - m) ^ 2) ≤ L ^ 2 / κ := by
    rw [hcs, hm]
    exact hvar
  refine h.trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) ht)

/-! ## Section 4 (`LSQ5`). The centred square, with the absolute value -/

/-- **`LSQ5` (`boxProbExpect_exp_abs_sq_sub_secondMoment_le`).** THE EXPONENTIAL MOMENT OF
    `a₀ |g^2 - E[g^2]|` IS AT MOST `2 exp (3 a₀ L^2 / κ + 8 a₀^2 (E g)^2 L^2 / κ)`, FOR
    `16 L^2 a₀ ≤ κ`. -/
theorem boxProbExpect_exp_abs_sq_sub_secondMoment_le
    {D : ℕ} {a b κ L a₀ : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (ha₀ : 0 ≤ a₀) (ha₀κ : 16 * L ^ 2 * a₀ ≤ κ) :
    boxProbExpect D a b W
        (fun x ↦ Real.exp (a₀ * |g x ^ 2 - boxProbExpect D a b W (fun x ↦ g x ^ 2)|)) ≤
      2 * Real.exp (3 * a₀ * (L ^ 2 / κ) +
        8 * a₀ ^ 2 * (boxProbExpect D a b W g) ^ 2 * (L ^ 2 / κ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W g := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℝ, m₂ = boxProbExpect D a b W (fun x ↦ g x ^ 2) := ⟨_, rfl⟩
  rw [← hm, ← hm₂]
  have hκne : κ ≠ 0 := hκ.ne'
  -- the variance
  have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hW hg hW_sc hg_lip
  rw [← hm, ← hm₂] at hvar
  have hcs := boxProbExpect_centered_sq hlt hW hg m hm
  rw [← hm₂] at hcs
  have hgc : Continuous (fun x : Fin D → ℝ ↦ g x - m) := hg.sub continuous_const
  have hv0 : 0 ≤ m₂ - m ^ 2 := by
    rw [← hcs]
    exact boxProbExpect_nonneg hlt hW (hgc.pow 2) (fun x _ ↦ sq_nonneg _)
  -- the two factors
  have hu : Continuous (fun x : Fin D → ℝ ↦ Real.exp (2 * a₀ * |m * (g x - m)|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hgc).abs)
  have hw : Continuous (fun x : Fin D → ℝ ↦ Real.exp (a₀ * (g x - m) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (hgc.pow 2))
  have huw : Continuous (fun x : Fin D → ℝ ↦
      Real.exp (2 * a₀ * |m * (g x - m)|) * Real.exp (a₀ * (g x - m) ^ 2)) := hu.mul hw
  have hLHS : Continuous (fun x : Fin D → ℝ ↦ Real.exp (a₀ * |g x ^ 2 - m₂|)) :=
    Real.continuous_exp.comp (continuous_const.mul ((hg.pow 2).sub continuous_const).abs)
  -- the pointwise bound
  have hpt : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      Real.exp (a₀ * |g x ^ 2 - m₂|) ≤
        Real.exp (a₀ * (m₂ - m ^ 2)) *
          (Real.exp (2 * a₀ * |m * (g x - m)|) * Real.exp (a₀ * (g x - m) ^ 2)) := by
    intro x _
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hid : g x ^ 2 - m₂ = 2 * (m * (g x - m)) + (g x - m) ^ 2 - (m₂ - m ^ 2) := by ring
    have habs : |g x ^ 2 - m₂| ≤ 2 * |m * (g x - m)| + (g x - m) ^ 2 + (m₂ - m ^ 2) := by
      rw [hid]
      have h1 := abs_sub (2 * (m * (g x - m)) + (g x - m) ^ 2) (m₂ - m ^ 2)
      have h2 := abs_add_le (2 * (m * (g x - m))) ((g x - m) ^ 2)
      have h3 : |2 * (m * (g x - m))| = 2 * |m * (g x - m)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h4 : |(g x - m) ^ 2| = (g x - m) ^ 2 := abs_of_nonneg (sq_nonneg _)
      have h5 : |m₂ - m ^ 2| = m₂ - m ^ 2 := abs_of_nonneg hv0
      linarith
    nlinarith [mul_le_mul_of_nonneg_left habs ha₀]
  have hcuw : Continuous (fun x : Fin D → ℝ ↦ Real.exp (a₀ * (m₂ - m ^ 2)) *
      (Real.exp (2 * a₀ * |m * (g x - m)|) * Real.exp (a₀ * (g x - m) ^ 2))) :=
    continuous_const.mul huw
  have hmono := boxProbExpect_mono hlt hW hLHS hcuw hpt
  have e1 : boxProbExpect D a b W (fun x ↦ Real.exp (a₀ * (m₂ - m ^ 2)) *
        (Real.exp (2 * a₀ * |m * (g x - m)|) * Real.exp (a₀ * (g x - m) ^ 2))) =
      Real.exp (a₀ * (m₂ - m ^ 2)) * boxProbExpect D a b W (fun x ↦
        Real.exp (2 * a₀ * |m * (g x - m)|) * Real.exp (a₀ * (g x - m) ^ 2)) :=
    boxProbExpect_const_mul hW huw (Real.exp (a₀ * (m₂ - m ^ 2)))
  rw [e1] at hmono
  -- Cauchy-Schwarz
  have hCS := boxProbExpect_mul_sq_le hlt hW hu hw
  -- the first factor squared: the linear term, by the library's Maurey bound
  have hu2c : Continuous (fun x : Fin D → ℝ ↦ Real.exp (2 * a₀ * |m * (g x - m)|) ^ 2) :=
    hu.pow 2
  have hup : Continuous (fun x : Fin D → ℝ ↦ Real.exp (4 * a₀ * m * (g x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul hgc)
  have hun : Continuous (fun x : Fin D → ℝ ↦ Real.exp (-(4 * a₀ * m) * (g x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul hgc)
  have hu2pt : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      Real.exp (2 * a₀ * |m * (g x - m)|) ^ 2 ≤
        Real.exp (4 * a₀ * m * (g x - m)) + Real.exp (-(4 * a₀ * m) * (g x - m)) := by
    intro x _
    have e : Real.exp (2 * a₀ * |m * (g x - m)|) ^ 2 =
        Real.exp (4 * a₀ * |m * (g x - m)|) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    rcases le_total 0 (m * (g x - m)) with hsgn | hsgn
    · rw [abs_of_nonneg hsgn]
      have e' : 4 * a₀ * (m * (g x - m)) = 4 * a₀ * m * (g x - m) := by ring
      rw [e']
      linarith [Real.exp_pos (-(4 * a₀ * m) * (g x - m))]
    · rw [abs_of_nonpos hsgn]
      have e' : 4 * a₀ * -(m * (g x - m)) = -(4 * a₀ * m) * (g x - m) := by ring
      rw [e']
      linarith [Real.exp_pos (4 * a₀ * m * (g x - m))]
  have hM1 := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hL hW hg hW_sc
    hg_lip (4 * a₀ * m)).2
  have hM2 := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hL hW hg hW_sc
    hg_lip (-(4 * a₀ * m))).2
  rw [← hm] at hM1 hM2
  have hsq_eq : L ^ 2 * (-(4 * a₀ * m)) ^ 2 / κ = L ^ 2 * (4 * a₀ * m) ^ 2 / κ := by ring
  rw [hsq_eq] at hM2
  have hEu2 : boxProbExpect D a b W (fun x ↦ Real.exp (2 * a₀ * |m * (g x - m)|) ^ 2) ≤
      2 * Real.exp (L ^ 2 * (4 * a₀ * m) ^ 2 / κ) := by
    have hupn : Continuous (fun x : Fin D → ℝ ↦
        Real.exp (4 * a₀ * m * (g x - m)) + Real.exp (-(4 * a₀ * m) * (g x - m))) :=
      hup.add hun
    have h1 := boxProbExpect_mono hlt hW hu2c hupn hu2pt
    have h2 : boxProbExpect D a b W (fun x ↦
          Real.exp (4 * a₀ * m * (g x - m)) + Real.exp (-(4 * a₀ * m) * (g x - m))) =
        boxProbExpect D a b W (fun x ↦ Real.exp (4 * a₀ * m * (g x - m))) +
          boxProbExpect D a b W (fun x ↦ Real.exp (-(4 * a₀ * m) * (g x - m))) :=
      boxProbExpect_add hW hup hun
    rw [h2] at h1
    linarith
  -- the second factor squared: the square, by `LSQ4`
  have hw2c : Continuous (fun x : Fin D → ℝ ↦ Real.exp (a₀ * (g x - m) ^ 2) ^ 2) := hw.pow 2
  have hw2' : Continuous (fun x : Fin D → ℝ ↦ Real.exp (2 * a₀ * (g x - m) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (hgc.pow 2))
  have h4 := boxProbExpect_exp_centered_sq_le (t := 2 * a₀) hlt hκ hL hW hg hW_sc hg_lip
    (mul_nonneg (by norm_num) ha₀) (by linarith)
  rw [← hm] at h4
  have hEw2 : boxProbExpect D a b W (fun x ↦ Real.exp (a₀ * (g x - m) ^ 2) ^ 2) ≤
      Real.exp (2 * (2 * a₀) * (L ^ 2 / κ)) := by
    have hfun : (fun x : Fin D → ℝ ↦ Real.exp (a₀ * (g x - m) ^ 2) ^ 2) =
        fun x ↦ Real.exp (2 * a₀ * (g x - m) ^ 2) := by
      funext x
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hfun]
    exact h4
  -- assembling
  have hEu2_0 : 0 ≤ boxProbExpect D a b W
      (fun x ↦ Real.exp (2 * a₀ * |m * (g x - m)|) ^ 2) :=
    boxProbExpect_nonneg hlt hW hu2c (fun x _ ↦ sq_nonneg _)
  have hprod : (boxProbExpect D a b W (fun x ↦
        Real.exp (2 * a₀ * |m * (g x - m)|) * Real.exp (a₀ * (g x - m) ^ 2))) ^ 2 ≤
      (2 * Real.exp (L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ))) ^ 2 := by
    refine hCS.trans ((mul_le_mul hEu2 hEw2
      (boxProbExpect_nonneg hlt hW hw2c (fun x _ ↦ sq_nonneg _))
      (by positivity)).trans ?_)
    have e : (2 * Real.exp (L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ))) ^ 2 =
        4 * (Real.exp (L ^ 2 * (4 * a₀ * m) ^ 2 / κ) *
          Real.exp (2 * (2 * a₀) * (L ^ 2 / κ))) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
      have harg : L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ) +
          (L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ)) =
          L ^ 2 * (4 * a₀ * m) ^ 2 / κ + 2 * (2 * a₀) * (L ^ 2 / κ) := by
        field_simp
        ring
      rw [harg]
      norm_num
    rw [e]
    nlinarith [mul_pos (Real.exp_pos (L ^ 2 * (4 * a₀ * m) ^ 2 / κ))
      (Real.exp_pos (2 * (2 * a₀) * (L ^ 2 / κ)))]
  have hEuw := le_of_sq_le_sq_of_nonneg (by positivity) hprod
  have hfin : Real.exp (a₀ * (m₂ - m ^ 2)) *
        (2 * Real.exp (L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ))) ≤
      2 * Real.exp (3 * a₀ * (L ^ 2 / κ) + 8 * a₀ ^ 2 * m ^ 2 * (L ^ 2 / κ)) := by
    have e : Real.exp (a₀ * (m₂ - m ^ 2)) *
          (2 * Real.exp (L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ))) =
        2 * Real.exp (a₀ * (m₂ - m ^ 2) +
          (L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) + 2 * a₀ * (L ^ 2 / κ))) := by
      rw [Real.exp_add (a₀ * (m₂ - m ^ 2))]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : a₀ * (m₂ - m ^ 2) ≤ a₀ * (L ^ 2 / κ) := mul_le_mul_of_nonneg_left hvar ha₀
    have h2 : L ^ 2 * (4 * a₀ * m) ^ 2 / (2 * κ) = 8 * a₀ ^ 2 * m ^ 2 * (L ^ 2 / κ) := by
      field_simp
      ring
    rw [h2]
    linarith
  exact hmono.trans ((mul_le_mul_of_nonneg_left hEuw (Real.exp_pos _).le).trans hfin)

/-! ## Section 5 (`LSQ6`). The conditional mean along a chain of layers -/

/-- **`LSQ6`, first part (`condMeanV_succ_exp_centered_sq_le`).** ALONG A CHAIN OF LAYERS THAT
    IS CONVEX JOINTLY, THE SQUARE OF THE CENTRED CONDITIONAL MEAN HAS THE EXPONENTIAL MOMENT
    `exp (2 τ S^2 / κC)` FOR `8 S^2 τ ≤ κC`, `S = chainSlopeConst κ ℓ lam N`. -/
theorem condMeanV_succ_exp_centered_sq_le {D : ℕ → ℕ} {a b κ κC ℓ lam Bh : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hκC : 0 < κC) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A B t N (fun x ↦ A N y x))
    {C : (Fin (D (N + 1)) → ℝ) → ℝ} (hC : Continuous C)
    (hCconv : MidConvexOn (D (N + 1)) a b
      (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y) κC)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτκ : 8 * (chainSlopeConst κ ℓ lam N) ^ 2 * τ ≤ κC) :
    boxProbExpect (D (N + 1)) a b (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
        (fun y ↦ Real.exp (τ * (condMeanV D a b A B t h (N + 1) y -
          boxProbExpect (D (N + 1)) a b
            (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
            (condMeanV D a b A B t h (N + 1))) ^ 2)) ≤
      Real.exp (2 * τ * ((chainSlopeConst κ ℓ lam N) ^ 2 / κC)) := by
  have hW : Continuous fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y :=
    hC.add (continuous_layeredExteriorV hlt hBc (N + 1) hAc)
  have hf : Continuous (condMeanV D a b A B t h (N + 1)) :=
    continuous_condMeanV hlt hBc hh (N + 1) hAc
  exact boxProbExpect_exp_centered_sq_le hlt hκC (chainSlopeConst_nonneg hκ hℓ hlam N) hW hf
    hCconv
    (fun y y' hy hy' ↦ condMeanV_succ_lipschitz hlt hκ hℓ hlam hBc hh hhb hh_lip N hAc hX
      hCC y y' hy hy') hτ hτκ

/-- **`LSQ6`, second part (`condMeanV_succ_exp_abs_sq_sub_secondMoment_le`).** ALONG A CHAIN OF
    LAYERS THAT IS CONVEX JOINTLY, THE CENTRED SQUARE OF THE CONDITIONAL MEAN HAS THE
    EXPONENTIAL MOMENT `2 exp (3 a₀ S^2 / κC + 8 a₀^2 (mean)^2 S^2 / κC)` FOR
    `16 S^2 a₀ ≤ κC`, `S = chainSlopeConst κ ℓ lam N`. -/
theorem condMeanV_succ_exp_abs_sq_sub_secondMoment_le {D : ℕ → ℕ} {a b κ κC ℓ lam Bh : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hκC : 0 < κC) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A B t N (fun x ↦ A N y x))
    {C : (Fin (D (N + 1)) → ℝ) → ℝ} (hC : Continuous C)
    (hCconv : MidConvexOn (D (N + 1)) a b
      (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y) κC)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀κ : 16 * (chainSlopeConst κ ℓ lam N) ^ 2 * a₀ ≤ κC) :
    boxProbExpect (D (N + 1)) a b (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
        (fun y ↦ Real.exp (a₀ * |condMeanV D a b A B t h (N + 1) y ^ 2 -
          boxProbExpect (D (N + 1)) a b
            (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
            (fun y ↦ condMeanV D a b A B t h (N + 1) y ^ 2)|)) ≤
      2 * Real.exp (3 * a₀ * ((chainSlopeConst κ ℓ lam N) ^ 2 / κC) +
        8 * a₀ ^ 2 * (boxProbExpect (D (N + 1)) a b
          (fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y)
          (condMeanV D a b A B t h (N + 1))) ^ 2 *
          ((chainSlopeConst κ ℓ lam N) ^ 2 / κC)) := by
  have hW : Continuous fun y ↦ C y + layeredExteriorV D a b A B (N + 1) t y :=
    hC.add (continuous_layeredExteriorV hlt hBc (N + 1) hAc)
  have hf : Continuous (condMeanV D a b A B t h (N + 1)) :=
    continuous_condMeanV hlt hBc hh (N + 1) hAc
  exact boxProbExpect_exp_abs_sq_sub_secondMoment_le hlt hκC
    (chainSlopeConst_nonneg hκ hℓ hlam N) hW hf hCconv
    (fun y y' hy hy' ↦ condMeanV_succ_lipschitz hlt hκ hℓ hlam hBc hh hhb hh_lip N hAc hX
      hCC y y' hy hy') ha₀ ha₀κ

end

end Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
