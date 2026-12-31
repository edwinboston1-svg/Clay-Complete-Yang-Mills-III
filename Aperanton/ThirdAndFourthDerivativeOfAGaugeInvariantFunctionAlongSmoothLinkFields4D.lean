/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
import Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
/-!
# The third and the fourth derivative of a gauge-invariant function along smooth link fields

Namespace `Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `GroupField`, the local bounds `BoundTwo`, `BoundThree`, `BoundFour` at one link and
`abs_rightDers_three_le_increments`, `abs_rightDers_four_le_increments` (root 2688): the third and
the fourth derivative with the first direction at ONE link are bounded by sums of the increments of
the other directions. The inequality of the fourth powers `sum_norm_pow_four_le` and
`sum_mul_mul_le` (root 2692). The steps `coordStep` of a coordinate and `exists_nat_coord`
(root 1177), `centredNorm` (root 1047), `wrapDef` (root 1182).

## What it proves

1. `powNorm p f`, the norm of the power `p` of a function on a finite set: `powNorm_add_le`,
   `powNorm_sum_le`, `powNorm_const_mul`, `sum_three_le_powNorm` (the product of three functions
   with the exponents 4, 4, 2), `sum_four_le_powNorm`.
2. `shiftDiffNorm_le`: THE INCREMENT ALONG A DISPLACEMENT: for every function `g` of the sites of a
   torus with values in a normed space, every `p ≥ 1` and every displacement `z`,

       | g (· + z) - g |_p ≤ |z| ∑_μ | g (· + e_μ) - g |_p,

   `|z|` the sum of the sizes of the centred coordinates of `z`.
3. `powNorm_incSum_le`: the weighted sum of the increments of a link field `Y` from a site has
   the norm at most `W |∇Y|_p`, `W = ∑_z w z |z|` the first moment of the weight,
   `|∇Y|_p = gradPow p Y`.
4. `abs_rightDers_three_sum_le`: THE THIRD DERIVATIVE ALONG THREE LINK FIELDS. Let `F` be a
   gauge-invariant function with the local bounds of the orders two and three with the weights
   `B₂ w`, `B₃ w ⊗ w` at the links where `Y₃` is not zero, `U` a field with `‖U e - 1‖ ≤ ρ e ≤ r`,
   and `d` a bound of the defect `∑ w (|wrapDef| + 2 ρ |z|)` at those links. Then

       |D³F(U)(Y₃, Y₁, Y₂)| ≤ B₃ |Y₃|₄ (W |∇Y₁|₄ + d |Y₁|₄) (W |∇Y₂|₂ + d |Y₂|₂)
                              + 16 B₂ L |Y₃|₂ |Y₁|₄ |Y₂|₄,

   `L` the sum of `w (1 + |z| + |wrapDef| + 2 r |z|)²`.
5. `abs_rightDers_four_sum_le`: THE FOURTH DERIVATIVE ALONG FOUR LINK FIELDS: at most
   `B₄ |Y₄|₄ ∏ (W |∇Y_i|₄ + d |Y_i|₄) + 96 B₃ L² ∏ |Y_i|₄`.
6. `powNorm_four_siteTotal_le`, `gradPow_four_le`: `|Y|₄ ≤ 4 |Y|₂ / n + 3 |∇Y|₂` and
   `|∇Y|₄ ≤ |∇Y|₂ / n + 3 |∇²Y|₂` on a torus with sides at least `n`.

## The row

Root 2688 holds the two bounds with the first direction at one link, as sums over the links with
the weights of the local bounds; root 1177 (`sum_shift_sq_le`) statement 2 for real functions, the
square norm and the multiples of one step; root 2692 the inequality of the fourth powers. Here the
first direction is a link field, the sums over the links are closed in the norms of the directions,
and the constant of the highest order stands beside the increments of two (three) of the
directions.

## The constants at the values the hypotheses force

`16 = 4 · 2 · 2` and `96 = 3 · 4 · 8`: the constants 2 of the brackets of root 2688, two factors
for the size at the site and at the link, and three (six) terms. AGAINST THE QUANTITY THEY STAND
BESIDE: for the lift of a coarse direction of the size one through `m` levels, `|Y|₂` is of the
order `2^m`, `|Y|₄` and `|∇Y|₂` of the order one and `|∇²Y|₂` of the order `2^-m`; so with 6 the
first term of 4 is `B₃` times a number times `2^-m` as long as `d ≤ 2^(-2m)`, and the second is
`B₂` times a number of `m`. For a weight `w = exp (-θ |z|)` the numbers `W`, `L` are powers of
`1/θ`.

## The controls

`Y₁ = 0`: both sides of 4 are zero. A constant field `Y₁` on the torus (`Y₁ (x, μ) = y μ`) at
the unit field: `|∇Y₁|₄ = 0`, and the first term holds the defect of the far side of the torus
alone. A function with `B₃ = 0` and `B₂ = 0`: the derivative is zero. In 2, `z = e_μ`: both
sides are the increment along `e_μ`, up to the other three terms of the sum.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the text
(S2). In the formula of (S3) for the third derivative of minus the logarithm of the weight of the
next level the mean of the third joint derivative reads the third derivative of the weight of the
level along the lifts: by 4 and 6 it is at most `c(m) B₃` plus a number of `m` times `B₂`, with
`c(m)` of the order `2^-m`, so the constant of the third order is kept at every level, and by 5 the
constant of the fourth order. For the chart modulus of the weight of every level (the ingredient
(iii-a) of root 845; parts (d1), (d2) of the rung theorem, the plan of the seven statements,
section 3), the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`powNorm`; `powNorm_nonneg`; `powNorm_mono`; `powNorm_le_of_le`; `powNorm_add_le`;
`powNorm_const_mul`; `powNorm_zero`; `powNorm_sum_le`; `powNorm_two`; `powNorm_four`;
`sum_three_le_powNorm`; `powNorm_two_mul_le`; `sum_two_le_powNorm`; `sum_four_le_powNorm`;
`powNorm_shift`; `shiftDiffNorm`; `shiftDiffNorm_nonneg`; `shiftDiffNorm_add_le`;
`shiftDiffNorm_zero`; `shiftDiffNorm_neg`; `shiftDiffNorm_nsmul_le`; `shiftDiffNorm_sum_le`;
`shiftDiffNorm_single_le`; `shiftDiffNorm_le`; `siteTotal`; `gradPow`; `siteTotal_nonneg`;
`norm_le_siteTotal`; `gradPow_nonneg`; `sum_links_from`; `incSum`; `incSum_nonneg`;
`powNorm_incSum_le`; `pairSize`; `pairSize_nonneg`; `powNorm_pairSize_le`; `oneSum`; `sizePairSum`;
`oneSum_nonneg`; `sizePairSum_nonneg`; `powNorm_oneSum_le`; `powNorm_sizePairSum_le`;
`belowWeight`; `belowWeight_nonneg`; `sizes_le`; `sumThree_prod`; `sumFour_prod`; `defectSum`;
`sum_incSize_eq`; `sumTwo_low_le`; `sum_bracket_le`; `sum_single_le`; `sum_links_norm_mul`;
`abs_rightDers_three_sum_le`; `abs_rightDers_four_sum_le`; `gradGradPow`; `powNorm_four_norm_le`;
`powNorm_four_siteTotal_le`; `gradPow_four_le`.

## The domain of the statements

Every four-dimensional torus with nonzero sides (6: sides at least `n > 0`); 4 and 5: every
complete real normed algebra for the values, every function and field as in root 2688, every weight
`w ≥ 0` of the displacements and every `d ≥ 0` that bounds the defect at the links read.
-/

set_option autoImplicit false

namespace Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D

noncomputable section

open scoped ContDiff
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D (wrapDef)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (coordStep exists_nat_coord)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun GroupField atLink rightDers_expand sumTwo sumThree sumFour BoundTwo BoundThree
    BoundFour sumTwo_mono sumThree_mono incSize gaugeSize centredNorm_nonneg'
    abs_rightDers_three_le_increments abs_rightDers_four_le_increments)
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
  (sum_norm_pow_four_le sum_mul_mul_le)

/-! ## Section 1. The norm of the power `p` of a function on a finite set -/

section PowNorm

variable {X : Type*} [Fintype X]

/-- **The norm of the power `p` of a function on a finite set.** -/
def powNorm (p : ℕ) (f : X → ℝ) : ℝ := (∑ x, |f x| ^ p) ^ (1 / (p : ℝ))

theorem powNorm_nonneg (p : ℕ) (f : X → ℝ) : 0 ≤ powNorm p f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) p) _

theorem powNorm_mono (p : ℕ) {f g : X → ℝ} (h : ∀ x, |f x| ≤ |g x|) :
    powNorm p f ≤ powNorm p g :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ pow_nonneg (abs_nonneg _) p)
    (Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (abs_nonneg _) (h x) p) (by positivity)

/-- The monotone rule for two functions that are at least zero. -/
theorem powNorm_le_of_le (p : ℕ) {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    powNorm p f ≤ powNorm p g :=
  powNorm_mono p fun x ↦ by
    rw [abs_of_nonneg (hf x), abs_of_nonneg ((hf x).trans (h x))]
    exact h x

theorem powNorm_add_le {p : ℕ} (hp : 1 ≤ p) (f g : X → ℝ) :
    powNorm p (fun x ↦ f x + g x) ≤ powNorm p f + powNorm p g := by
  have h := Real.Lp_add_le Finset.univ f g (p := (p : ℝ)) (by exact_mod_cast hp)
  simp only [Real.rpow_natCast] at h
  exact h

theorem powNorm_const_mul {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    powNorm p (fun x ↦ c * f x) = c * powNorm p f := by
  have e : ∀ x, |c * f x| ^ p = c ^ p * |f x| ^ p := fun x ↦ by
    rw [abs_mul, abs_of_nonneg hc, mul_pow]
  unfold powNorm
  simp only [e]
  rw [← Finset.mul_sum, Real.mul_rpow (pow_nonneg hc p)
    (Finset.sum_nonneg fun x _ ↦ pow_nonneg (abs_nonneg _) p), one_div,
    Real.pow_rpow_inv_natCast hc (Nat.one_le_iff_ne_zero.mp hp)]

theorem powNorm_zero {p : ℕ} (hp : 1 ≤ p) : powNorm p (fun _ : X ↦ (0 : ℝ)) = 0 := by
  have h := powNorm_const_mul hp (le_refl (0 : ℝ)) (fun _ : X ↦ (0 : ℝ))
  simp only [zero_mul] at h
  exact h

theorem powNorm_sum_le {p : ℕ} (hp : 1 ≤ p) {κ : Type*} (s : Finset κ) (f : κ → X → ℝ) :
    powNorm p (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, powNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_of_eq (powNorm_zero hp)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (powNorm_add_le hp _ _).trans (add_le_add (le_refl _) ih)

theorem powNorm_two (f : X → ℝ) : powNorm 2 f = √(∑ x, f x ^ 2) := by
  unfold powNorm
  rw [Real.sqrt_eq_rpow]
  simp only [sq_abs, Nat.cast_ofNat]

theorem powNorm_four (f : X → ℝ) : powNorm 4 f = √(√(∑ x, f x ^ 4)) := by
  have e : ∀ x, |f x| ^ 4 = f x ^ 4 := fun x ↦ by
    have h : f x ^ 4 = (f x ^ 2) ^ 2 := by ring
    have h' : |f x| ^ 4 = (|f x| ^ 2) ^ 2 := by ring
    rw [h, h', sq_abs]
  have h0 : 0 ≤ ∑ x, f x ^ 4 := Finset.sum_nonneg fun x _ ↦ by
    rw [← e x]
    exact pow_nonneg (abs_nonneg _) 4
  unfold powNorm
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
  simp only [e]
  norm_num

/-- **The product of three functions**, with the exponents four, four and two. -/
theorem sum_three_le_powNorm (a b c : X → ℝ) :
    ∑ x, a x * b x * c x ≤ powNorm 4 a * powNorm 4 b * powNorm 2 c := by
  have h := sum_mul_mul_le a b c
  rwa [Real.sqrt_mul (Real.sqrt_nonneg _), ← powNorm_four, ← powNorm_four, ← powNorm_two] at h

theorem powNorm_two_mul_le (f g : X → ℝ) :
    powNorm 2 (fun x ↦ f x * g x) ≤ powNorm 4 f * powNorm 4 g := by
  rw [powNorm_two, powNorm_four, powNorm_four, ← Real.sqrt_mul (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x ↦ f x ^ 2) (fun x ↦ g x ^ 2)
  have e1 : ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 := fun x ↦ by ring
  have e2 : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x ↦ by ring
  have e3 : ∀ x, f x ^ 2 * g x ^ 2 = (f x * g x) ^ 2 := fun x ↦ by ring
  simp only [e1, e2, e3] at h
  exact h

theorem sum_two_le_powNorm (a b : X → ℝ) :
    ∑ x, a x * b x ≤ powNorm 2 a * powNorm 2 b := by
  rw [powNorm_two, powNorm_two]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b

/-- **The product of four functions**, each with the exponent four. -/
theorem sum_four_le_powNorm (a b c d : X → ℝ) :
    ∑ x, a x * b x * (c x * d x) ≤
      powNorm 4 a * powNorm 4 b * (powNorm 4 c * powNorm 4 d) :=
  (sum_three_le_powNorm a b fun x ↦ c x * d x).trans (mul_le_mul_of_nonneg_left
    (powNorm_two_mul_le c d) (mul_nonneg (powNorm_nonneg 4 a) (powNorm_nonneg 4 b)))

end PowNorm

/-! ## Section 2. The increments of a function on the torus along a displacement -/

section Shifts

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [SeminormedAddCommGroup E]

/-- The norm does not change under a shift. -/
theorem powNorm_shift (p : ℕ) (f : Site4D N → ℝ) (z : Site4D N) :
    powNorm p (fun x ↦ f (x + z)) = powNorm p f := by
  unfold powNorm
  rw [← Equiv.sum_comp (Equiv.addRight z) fun x ↦ |f x| ^ p]
  rfl

/-- **The norm of the increment of a function along the displacement `z`.** -/
def shiftDiffNorm (p : ℕ) (g : Site4D N → E) (z : Site4D N) : ℝ :=
  powNorm p fun x ↦ ‖g (x + z) - g x‖

theorem shiftDiffNorm_nonneg (p : ℕ) (g : Site4D N → E) (z : Site4D N) :
    0 ≤ shiftDiffNorm p g z := powNorm_nonneg p _

theorem shiftDiffNorm_add_le {p : ℕ} (hp : 1 ≤ p) (g : Site4D N → E) (z w : Site4D N) :
    shiftDiffNorm p g (z + w) ≤ shiftDiffNorm p g z + shiftDiffNorm p g w := by
  have h1 : shiftDiffNorm p g (z + w) ≤
      powNorm p fun x ↦ ‖g (x + z) - g x‖ + ‖g (x + z + w) - g (x + z)‖ :=
    powNorm_le_of_le p (fun x ↦ norm_nonneg _) fun x ↦ by
      have h := norm_add_le (g (x + z + w) - g (x + z)) (g (x + z) - g x)
      rw [sub_add_sub_cancel, add_assoc x z w] at h
      rw [add_assoc x z w]
      linarith
  have h2 := powNorm_add_le hp (fun x ↦ ‖g (x + z) - g x‖)
    fun x ↦ ‖g (x + z + w) - g (x + z)‖
  have h3 : powNorm p (fun x ↦ ‖g (x + z + w) - g (x + z)‖) = shiftDiffNorm p g w :=
    powNorm_shift p (fun x ↦ ‖g (x + w) - g x‖) z
  rw [h3] at h2
  exact h1.trans h2

theorem shiftDiffNorm_zero {p : ℕ} (hp : 1 ≤ p) (g : Site4D N → E) :
    shiftDiffNorm p g 0 = 0 := by
  unfold shiftDiffNorm
  simp only [add_zero, sub_self, norm_zero]
  exact powNorm_zero hp

theorem shiftDiffNorm_neg (p : ℕ) (g : Site4D N → E) (z : Site4D N) :
    shiftDiffNorm p g (-z) = shiftDiffNorm p g z := by
  unfold shiftDiffNorm
  rw [← powNorm_shift p (fun x ↦ ‖g (x + -z) - g x‖) z]
  congr 1
  funext x
  rw [add_neg_cancel_right]
  exact norm_sub_rev _ _

theorem shiftDiffNorm_nsmul_le {p : ℕ} (hp : 1 ≤ p) (g : Site4D N → E) (z : Site4D N) (k : ℕ) :
    shiftDiffNorm p g (k • z) ≤ k * shiftDiffNorm p g z := by
  induction k with
  | zero =>
    rw [zero_nsmul, shiftDiffNorm_zero hp, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (shiftDiffNorm_add_le hp g _ _).trans (add_le_add ih (le_refl _))

theorem shiftDiffNorm_sum_le {p : ℕ} (hp : 1 ≤ p) (g : Site4D N → E) {κ : Type*}
    (s : Finset κ) (z : κ → Site4D N) :
    shiftDiffNorm p g (∑ i ∈ s, z i) ≤ ∑ i ∈ s, shiftDiffNorm p g (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, shiftDiffNorm_zero hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (shiftDiffNorm_add_le hp g _ _).trans (add_le_add (le_refl _) ih)

theorem shiftDiffNorm_single_le {p : ℕ} (hp : 1 ≤ p) (g : Site4D N → E) (μ : Fin 4)
    (t : ZMod (N μ)) :
    shiftDiffNorm p g (Pi.single μ t : Site4D N) ≤
      |centredCoord t| * shiftDiffNorm p g (coordStep μ) := by
  obtain ⟨k, hk, hk2, -⟩ := exists_nat_coord t
  have habs : |centredCoord t| = (k : ℝ) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hk2
  have hs : (Pi.single μ (k : ZMod (N μ)) : Site4D N) = k • coordStep μ := by
    unfold coordStep
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
  rw [habs]
  rcases hk with hk | hk
  · rw [hk, hs]
    exact shiftDiffNorm_nsmul_le hp g _ k
  · rw [hk, Pi.single_neg, hs, shiftDiffNorm_neg]
    exact shiftDiffNorm_nsmul_le hp g _ k

/-- **THE INCREMENT ALONG A DISPLACEMENT** is at most the size of the displacement times the sum
    of the increments along the four steps, in the norm of every power. -/
theorem shiftDiffNorm_le {p : ℕ} (hp : 1 ≤ p) (g : Site4D N → E) (z : Site4D N) :
    shiftDiffNorm p g z ≤ centredNorm z * ∑ μ, shiftDiffNorm p g (coordStep μ) := by
  have e : z = ∑ μ, (Pi.single μ (z μ) : Site4D N) := (Finset.univ_sum_single z).symm
  have h1 := shiftDiffNorm_sum_le hp g Finset.univ fun μ ↦ (Pi.single μ (z μ) : Site4D N)
  rw [← e] at h1
  refine h1.trans ?_
  unfold centredNorm
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun μ _ ↦ (shiftDiffNorm_single_le hp g μ (z μ)).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun ν ↦ shiftDiffNorm p g (coordStep ν))
      (fun ν _ ↦ shiftDiffNorm_nonneg p g _) (Finset.mem_univ μ)) (abs_nonneg _))

/-! ## Section 3. Weighted sums over the links -/

/-- The size of a link field at a site: the sum of the norms over the four directions. -/
def siteTotal (Y : Link4D N → E) (x : Site4D N) : ℝ := ∑ μ, ‖Y (x, μ)‖

/-- **The norm of the increments of a link field** along the four steps, in the power `p`. -/
def gradPow (p : ℕ) (Y : Link4D N → E) : ℝ :=
  ∑ ν, ∑ μ, shiftDiffNorm p (fun x ↦ Y (x, ν)) (coordStep μ)

omit [∀ μ, NeZero (N μ)] in
theorem siteTotal_nonneg (Y : Link4D N → E) (x : Site4D N) : 0 ≤ siteTotal Y x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

omit [∀ μ, NeZero (N μ)] in
theorem norm_le_siteTotal (Y : Link4D N → E) (x : Site4D N) (μ : Fin 4) :
    ‖Y (x, μ)‖ ≤ siteTotal Y x :=
  Finset.single_le_sum (f := fun μ ↦ ‖Y (x, μ)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ μ)

theorem gradPow_nonneg (p : ℕ) (Y : Link4D N → E) : 0 ≤ gradPow p Y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ shiftDiffNorm_nonneg p _ _

/-- A sum over the links read from a site. -/
theorem sum_links_from (x : Site4D N) (f : Link4D N → ℝ) :
    ∑ e, f e = ∑ e : Link4D N, f (x + e.1, e.2) := by
  rw [← Equiv.sum_comp ((Equiv.addLeft x).prodCongr (Equiv.refl (Fin 4))) f]
  rfl

/-- **The weighted sum of the increments of a link field from a site.** -/
def incSum (w : Site4D N → ℝ) (Y : Link4D N → E) (x : Site4D N) : ℝ :=
  ∑ e, w (e.1 - x) * ‖Y e - Y (x, e.2)‖

theorem incSum_nonneg {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) (Y : Link4D N → E)
    (x : Site4D N) : 0 ≤ incSum w Y x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw _) (norm_nonneg _)

/-- **THE WEIGHTED SUM OF THE INCREMENTS** has a norm at most the first moment of the weight times
    the norm of the increments along the four steps. -/
theorem powNorm_incSum_le {p : ℕ} (hp : 1 ≤ p) {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z)
    (Y : Link4D N → E) :
    powNorm p (incSum w Y) ≤ (∑ z, w z * centredNorm z) * gradPow p Y := by
  have e1 : incSum w Y = fun x ↦ ∑ e : Link4D N, w e.1 * ‖Y (x + e.1, e.2) - Y (x, e.2)‖ := by
    funext x
    unfold incSum
    rw [sum_links_from x]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change w (x + e.1 - x) * ‖Y (x + e.1, e.2) - Y (x, e.2)‖ = _
    rw [add_sub_cancel_left]
  rw [e1]
  refine (powNorm_sum_le hp Finset.univ
    fun (e : Link4D N) x ↦ w e.1 * ‖Y (x + e.1, e.2) - Y (x, e.2)‖).trans ?_
  have h2 : ∀ e : Link4D N, powNorm p (fun x ↦ w e.1 * ‖Y (x + e.1, e.2) - Y (x, e.2)‖) ≤
      w e.1 * centredNorm e.1 *
        ∑ μ, shiftDiffNorm p (fun x ↦ Y (x, e.2)) (coordStep μ) := fun e ↦ by
    rw [powNorm_const_mul hp (hw e.1), mul_assoc]
    exact mul_le_mul_of_nonneg_left (shiftDiffNorm_le hp (fun x ↦ Y (x, e.2)) e.1) (hw e.1)
  refine (Finset.sum_le_sum fun e _ ↦ h2 e).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  unfold gradPow
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum Finset.univ
    (fun ν ↦ ∑ μ, shiftDiffNorm p (fun x ↦ Y (x, ν)) (coordStep μ)) (w z * centredNorm z)).symm

/-- The size of a link field at a site and at a link. -/
def pairSize (Y : Link4D N → E) (x : Site4D N) (e : Link4D N) : ℝ := siteTotal Y x + ‖Y e‖

omit [∀ μ, NeZero (N μ)] in
theorem pairSize_nonneg (Y : Link4D N → E) (x : Site4D N) (e : Link4D N) :
    0 ≤ pairSize Y x e := add_nonneg (siteTotal_nonneg Y x) (norm_nonneg _)

theorem powNorm_pairSize_le {p : ℕ} (hp : 1 ≤ p) (Y : Link4D N → E) (z : Site4D N)
    (ν : Fin 4) :
    powNorm p (fun x ↦ pairSize Y x (x + z, ν)) ≤ 2 * powNorm p (siteTotal Y) := by
  have h1 := powNorm_add_le hp (siteTotal Y) fun x ↦ ‖Y (x + z, ν)‖
  have h2 : powNorm p (fun x ↦ ‖Y (x + z, ν)‖) ≤ powNorm p (siteTotal Y) := by
    rw [powNorm_shift p (fun x ↦ ‖Y (x, ν)‖) z]
    exact powNorm_le_of_le p (fun x ↦ norm_nonneg _) fun x ↦ norm_le_siteTotal Y x ν
  refine h1.trans ?_
  linarith

/-- The weighted sum of the size of a link field from a site. -/
def oneSum (q : Link4D N → ℝ) (Y : Link4D N → E) (x : Site4D N) : ℝ :=
  ∑ e, q (e.1 - x, e.2) * pairSize Y x e

/-- The weighted sum of the product of the sizes of two link fields from a site. -/
def sizePairSum (q : Link4D N → ℝ) (Y Y' : Link4D N → E) (x : Site4D N) : ℝ :=
  ∑ e, q (e.1 - x, e.2) * (pairSize Y x e * pairSize Y' x e)

theorem oneSum_nonneg {q : Link4D N → ℝ} (hq : ∀ e, 0 ≤ q e) (Y : Link4D N → E)
    (x : Site4D N) : 0 ≤ oneSum q Y x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hq _) (pairSize_nonneg _ _ _)

theorem sizePairSum_nonneg {q : Link4D N → ℝ} (hq : ∀ e, 0 ≤ q e) (Y Y' : Link4D N → E)
    (x : Site4D N) : 0 ≤ sizePairSum q Y Y' x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hq _)
    (mul_nonneg (pairSize_nonneg _ _ _) (pairSize_nonneg _ _ _))

theorem powNorm_oneSum_le {p : ℕ} (hp : 1 ≤ p) {q : Link4D N → ℝ} (hq : ∀ e, 0 ≤ q e)
    (Y : Link4D N → E) :
    powNorm p (oneSum q Y) ≤ (∑ e, q e) * (2 * powNorm p (siteTotal Y)) := by
  have e1 : oneSum q Y = fun x ↦ ∑ e : Link4D N, q e * pairSize Y x (x + e.1, e.2) := by
    funext x
    unfold oneSum
    rw [sum_links_from x]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change q (x + e.1 - x, e.2) * _ = _
    rw [add_sub_cancel_left]
  rw [e1, Finset.sum_mul]
  refine (powNorm_sum_le hp Finset.univ
    fun (e : Link4D N) x ↦ q e * pairSize Y x (x + e.1, e.2)).trans ?_
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [powNorm_const_mul hp (hq e)]
  exact mul_le_mul_of_nonneg_left (powNorm_pairSize_le hp Y e.1 e.2) (hq e)

theorem powNorm_sizePairSum_le {q : Link4D N → ℝ} (hq : ∀ e, 0 ≤ q e) (Y Y' : Link4D N → E) :
    powNorm 2 (sizePairSum q Y Y') ≤
      (∑ e, q e) * (2 * powNorm 4 (siteTotal Y) * (2 * powNorm 4 (siteTotal Y'))) := by
  have e1 : sizePairSum q Y Y' = fun x ↦ ∑ e : Link4D N,
      q e * (pairSize Y x (x + e.1, e.2) * pairSize Y' x (x + e.1, e.2)) := by
    funext x
    unfold sizePairSum
    rw [sum_links_from x]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change q (x + e.1 - x, e.2) * _ = _
    rw [add_sub_cancel_left]
  rw [e1, Finset.sum_mul]
  refine (powNorm_sum_le one_le_two Finset.univ fun (e : Link4D N) x ↦
    q e * (pairSize Y x (x + e.1, e.2) * pairSize Y' x (x + e.1, e.2))).trans ?_
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [powNorm_const_mul one_le_two (hq e)]
  refine mul_le_mul_of_nonneg_left ((powNorm_two_mul_le _ _).trans ?_) (hq e)
  exact mul_le_mul (powNorm_pairSize_le (by norm_num) Y e.1 e.2)
    (powNorm_pairSize_le (by norm_num) Y' e.1 e.2) (powNorm_nonneg 4 _)
    (mul_nonneg zero_le_two (powNorm_nonneg 4 _))

/-- The weight of the terms of the order below: the weight times the square of a number that
    grows with the displacement. -/
def belowWeight (w : Site4D N → ℝ) (r : ℝ) (e : Link4D N) : ℝ :=
  w e.1 * (1 + centredNorm e.1 + |wrapDef (e.1 e.2)| + 2 * (r * centredNorm e.1)) ^ 2

omit [∀ μ, NeZero (N μ)] in
theorem belowWeight_nonneg {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) (r : ℝ) (e : Link4D N) :
    0 ≤ belowWeight w r e := mul_nonneg (hw _) (sq_nonneg _)

omit [∀ μ, NeZero (N μ)] in
/-- The three sizes at a link against the size of the pair. -/
theorem sizes_le {ρ : Link4D N → ℝ} {r : ℝ} (hρ0 : ∀ e, 0 ≤ ρ e) (hr : ∀ e, ρ e ≤ r)
    (Y : Link4D N → E) (x : Site4D N) (e : Link4D N) :
    let P := 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
      2 * (r * centredNorm (e.1 - x))
    1 ≤ P ∧ ‖Y e‖ ≤ P * pairSize Y x e ∧
      0 ≤ siteTotal Y x ∧
      ‖Y e - Y (x, e.2)‖ + (|wrapDef ((e.1 - x) e.2)| +
        2 * (ρ e * centredNorm (e.1 - x))) * siteTotal Y x ≤ P * pairSize Y x e ∧
      (centredNorm (e.1 - x) + (1 + |wrapDef ((e.1 - x) e.2)|)) * siteTotal Y x + ‖Y e‖ ≤
        P * pairSize Y x e := by
  intro P
  have c0 : 0 ≤ centredNorm (e.1 - x) := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have r0 : 0 ≤ r := (hρ0 e).trans (hr e)
  have d0 : 0 ≤ |wrapDef ((e.1 - x) e.2)| := abs_nonneg _
  have rc : 0 ≤ r * centredNorm (e.1 - x) := mul_nonneg r0 c0
  have s0 := siteTotal_nonneg Y x
  have n0 := norm_nonneg (Y e)
  have hP : 1 ≤ P := by
    change 1 ≤ 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
      2 * (r * centredNorm (e.1 - x))
    linarith
  have hPn : ‖Y e‖ ≤ P * ‖Y e‖ := le_mul_of_one_le_left n0 hP
  have hPs : 0 ≤ P * siteTotal Y x := mul_nonneg (zero_le_one.trans hP) s0
  have hsp : P * pairSize Y x e = P * siteTotal Y x + P * ‖Y e‖ := mul_add _ _ _
  refine ⟨hP, ?_, s0, ?_, ?_⟩
  · rw [hsp]
    linarith
  · have h1 := norm_sub_le (Y e) (Y (x, e.2))
    have h2 := norm_le_siteTotal Y x e.2
    have h3 : ρ e * centredNorm (e.1 - x) ≤ r * centredNorm (e.1 - x) :=
      mul_le_mul_of_nonneg_right (hr e) c0
    have h4 : (1 + (|wrapDef ((e.1 - x) e.2)| + 2 * (ρ e * centredNorm (e.1 - x)))) *
        siteTotal Y x ≤ P * siteTotal Y x := by
      refine mul_le_mul_of_nonneg_right ?_ s0
      change _ ≤ 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
        2 * (r * centredNorm (e.1 - x))
      linarith
    rw [add_mul, one_mul] at h4
    rw [hsp]
    linarith
  · have h4 : (centredNorm (e.1 - x) + (1 + |wrapDef ((e.1 - x) e.2)|)) * siteTotal Y x ≤
        P * siteTotal Y x := by
      refine mul_le_mul_of_nonneg_right ?_ s0
      change _ ≤ 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
        2 * (r * centredNorm (e.1 - x))
      linarith
    rw [hsp]
    linarith

end Shifts

/-! ## Section 4. The one-link sums in the words of the weighted sums -/

section Sums

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

theorem sumThree_prod (B : ℝ) (a f g : Link4D N → ℝ) :
    sumThree (fun e e' ↦ B * (a e * a e')) f g =
      B * ((∑ e, a e * f e) * ∑ e, a e * g e) := by
  unfold sumThree
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e' _ ↦ by ring

theorem sumFour_prod (B : ℝ) (a f g k : Link4D N → ℝ) :
    sumFour (fun e e' e'' ↦ B * (a e * (a e' * a e''))) f g k =
      B * ((∑ e, a e * f e) * ((∑ e, a e * g e) * ∑ e, a e * k e)) := by
  unfold sumFour
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e'' _ ↦ by ring

/-- **The defect at a site**: the weighted sum of what the linear site function leaves beside the
    increments, the far side of the torus and the distance of the field from the unit. -/
def defectSum (w : Site4D N → ℝ) (ρ : Link4D N → ℝ) (x : Site4D N) : ℝ :=
  ∑ e, w (e.1 - x) * (|wrapDef ((e.1 - x) e.2)| + 2 * (ρ e * centredNorm (e.1 - x)))

omit [NormedAlgebra ℝ M] in
theorem sum_incSize_eq (w : Site4D N → ℝ) (ρ : Link4D N → ℝ) (Y : Link4D N → M)
    (x : Site4D N) (y : ℝ) :
    ∑ e, w (e.1 - x) * incSize x ρ Y y e = incSum w Y x + defectSum w ρ x * y := by
  unfold incSum defectSum incSize
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

omit [NormedAlgebra ℝ M] in
/-- The two sums of the second order at the third order, in one weighted sum. -/
theorem sumTwo_low_le {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {ρ : Link4D N → ℝ} {r B : ℝ}
    (hρ0 : ∀ e, 0 ≤ ρ e) (hr : ∀ e, ρ e ≤ r) (hB : 0 ≤ B) (Y₁ Y₂ : Link4D N → M)
    (x : Site4D N) :
    sumTwo (fun e ↦ B * w (e.1 - x))
        (fun e ↦ 2 * (gaugeSize x Y₂ (siteTotal Y₂ x) e * ‖Y₁ e‖)) +
      sumTwo (fun e ↦ B * w (e.1 - x))
        (fun e ↦ 2 * (gaugeSize x Y₁ (siteTotal Y₁ x) e *
          incSize x ρ Y₂ (siteTotal Y₂ x) e)) ≤
      4 * B * sizePairSum (belowWeight w r) Y₁ Y₂ x := by
  unfold sumTwo sizePairSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  obtain ⟨hP, a1, s1, i1, g1⟩ := sizes_le hρ0 hr Y₁ x e
  obtain ⟨-, a2, s2, i2, g2⟩ := sizes_le hρ0 hr Y₂ x e
  set P : ℝ := 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
    2 * (r * centredNorm (e.1 - x)) with hPdef
  have hBw : 0 ≤ B * w (e.1 - x) := mul_nonneg hB (hw _)
  have p1 := pairSize_nonneg Y₁ x e
  have p2 := pairSize_nonneg Y₂ x e
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have t1 : gaugeSize x Y₂ (siteTotal Y₂ x) e * ‖Y₁ e‖ ≤
      P * pairSize Y₂ x e * (P * pairSize Y₁ x e) :=
    mul_le_mul g2 a1 (norm_nonneg _) (mul_nonneg hP0 p2)
  have i20 : 0 ≤ incSize x ρ Y₂ (siteTotal Y₂ x) e :=
    add_nonneg (norm_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two
      (mul_nonneg (hρ0 e) (centredNorm_nonneg' _)))) s2)
  have t2 : gaugeSize x Y₁ (siteTotal Y₁ x) e * incSize x ρ Y₂ (siteTotal Y₂ x) e ≤
      P * pairSize Y₁ x e * (P * pairSize Y₂ x e) :=
    mul_le_mul g1 i2 i20 (mul_nonneg hP0 p1)
  have t3 := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hBw
  have e4 : 4 * B * (belowWeight w r (e.1 - x, e.2) * (pairSize Y₁ x e * pairSize Y₂ x e)) =
      2 * (B * w (e.1 - x) * (P * pairSize Y₂ x e * (P * pairSize Y₁ x e) +
        P * pairSize Y₁ x e * (P * pairSize Y₂ x e))) := by
    change 4 * B * (w (e.1 - x) * P ^ 2 * (pairSize Y₁ x e * pairSize Y₂ x e)) = _
    ring
  rw [e4]
  linarith

omit [NormedAlgebra ℝ M] in
/-- A bracket of two directions in one weighted sum. -/
theorem sum_bracket_le {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {ρ : Link4D N → ℝ} {r : ℝ}
    (hρ0 : ∀ e, 0 ≤ ρ e) (hr : ∀ e, ρ e ≤ r) (Y₁ Y₂ : Link4D N → M) (x : Site4D N)
    {f : Link4D N → ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hf : ∀ e, f e ≤ (1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
      2 * (r * centredNorm (e.1 - x))) * pairSize Y₂ x e) :
    ∑ e, w (e.1 - x) * (2 * (gaugeSize x Y₁ (siteTotal Y₁ x) e * f e)) ≤
      2 * sizePairSum (belowWeight w r) Y₁ Y₂ x := by
  unfold sizePairSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  obtain ⟨hP, -, -, -, g1⟩ := sizes_le hρ0 hr Y₁ x e
  have hf' := hf e
  set P : ℝ := 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
    2 * (r * centredNorm (e.1 - x)) with hPdef
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have t1 : gaugeSize x Y₁ (siteTotal Y₁ x) e * f e ≤
      P * pairSize Y₁ x e * (P * pairSize Y₂ x e) :=
    mul_le_mul g1 hf' (hf0 e) (mul_nonneg hP0 (pairSize_nonneg Y₁ x e))
  have t2 := mul_le_mul_of_nonneg_left t1 (hw (e.1 - x))
  have e4 : 2 * (belowWeight w r (e.1 - x, e.2) * (pairSize Y₁ x e * pairSize Y₂ x e)) =
      2 * (w (e.1 - x) * (P * pairSize Y₁ x e * (P * pairSize Y₂ x e))) := by
    change 2 * (w (e.1 - x) * P ^ 2 * (pairSize Y₁ x e * pairSize Y₂ x e)) = _
    ring
  rw [e4]
  linarith

omit [NormedAlgebra ℝ M] in
/-- A size of a direction in one weighted sum. -/
theorem sum_single_le {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {ρ : Link4D N → ℝ} {r : ℝ}
    (hρ0 : ∀ e, 0 ≤ ρ e) (hr : ∀ e, ρ e ≤ r) (Y : Link4D N → M) (x : Site4D N)
    {f : Link4D N → ℝ}
    (hf : ∀ e, f e ≤ (1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
      2 * (r * centredNorm (e.1 - x))) * pairSize Y x e) :
    ∑ e, w (e.1 - x) * f e ≤ oneSum (belowWeight w r) Y x := by
  unfold oneSum
  refine Finset.sum_le_sum fun e _ ↦ ?_
  obtain ⟨hP, -, -, -, -⟩ := sizes_le hρ0 hr Y x e
  have hf' := hf e
  set P : ℝ := 1 + centredNorm (e.1 - x) + |wrapDef ((e.1 - x) e.2)| +
    2 * (r * centredNorm (e.1 - x)) with hPdef
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have h1 : P * pairSize Y x e ≤ P ^ 2 * pairSize Y x e := by
    refine mul_le_mul_of_nonneg_right ?_ (pairSize_nonneg Y x e)
    rw [sq]
    exact le_mul_of_one_le_left hP0 hP
  have t2 := mul_le_mul_of_nonneg_left (hf'.trans h1) (hw (e.1 - x))
  refine t2.trans (le_of_eq ?_)
  change w (e.1 - x) * (P ^ 2 * pairSize Y x e) = w (e.1 - x) * P ^ 2 * pairSize Y x e
  ring

end Sums

/-! ## Section 5. The third and the fourth derivative along smooth directions -/

section Closing

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

omit [NormedAlgebra ℝ M] in
/-- A sum over the links with a factor of the site is a sum over the sites. -/
theorem sum_links_norm_mul (Y : Link4D N → M) (R : Site4D N → ℝ) :
    ∑ e : Link4D N, ‖Y e‖ * R e.1 = ∑ x, siteTotal Y x * R x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦
    (Finset.sum_mul Finset.univ (fun μ ↦ ‖Y (x, μ)‖) (R x)).symm

variable [CompleteSpace M]

/-- **THE THIRD DERIVATIVE OF A GAUGE-INVARIANT FUNCTION ALONG THREE LINK FIELDS.** FROM the local
    bounds of the orders two and three with the weights `B₂ w`, `B₃ w ⊗ w` at the links where the
    first direction is not zero, and the defect at those sites at most `d`. THEN the third
    derivative is at most `B₃` times `|Y₃|₄ (W |∇Y₁|₄ + d |Y₁|₄) (W |∇Y₂|₂ + d |Y₂|₂)`, `W` the
    first moment of the weight, plus `B₂` times a number of the weight times
    `|Y₃|₂ |Y₁|₄ |Y₂|₄`. -/
theorem abs_rightDers_three_sum_le {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {ρ : Link4D N → ℝ} {r d B₂ B₃ : ℝ} {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hd : 0 ≤ d) (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) (hr : ∀ e, ρ e ≤ r)
    {Y₁ Y₂ Y₃ : Link4D N → M} (hY₁ : ∀ e, Y₁ e ∈ T₀) (hY₂ : ∀ e, Y₂ e ∈ T₀)
    (hY₃ : ∀ e, Y₃ e ∈ T₀)
    (hb2 : ∀ e₀, Y₃ e₀ ≠ 0 → BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    (hb3 : ∀ e₀, Y₃ e₀ ≠ 0 →
      BoundThree F T₀ U e₀ fun e e' ↦ B₃ * (w (e.1 - e₀.1) * w (e'.1 - e₀.1)))
    (hdef : ∀ e₀, Y₃ e₀ ≠ 0 → defectSum w ρ e₀.1 ≤ d) :
    |rightDers [Y₃, Y₁, Y₂] F U| ≤
      B₃ * (powNorm 4 (siteTotal Y₃) *
        ((∑ z, w z * centredNorm z) * gradPow 4 Y₁ + d * powNorm 4 (siteTotal Y₁)) *
        ((∑ z, w z * centredNorm z) * gradPow 2 Y₂ + d * powNorm 2 (siteTotal Y₂))) +
      16 * B₂ * (∑ e, belowWeight w r e) *
        (powNorm 2 (siteTotal Y₃) * (powNorm 4 (siteTotal Y₁) * powNorm 4 (siteTotal Y₂))) := by
  have hρ0 : ∀ e, 0 ≤ ρ e := fun e ↦ (norm_nonneg _).trans (hρ e)
  set A₁ : Site4D N → ℝ := fun x ↦ incSum w Y₁ x + d * siteTotal Y₁ x with hA₁
  set A₂ : Site4D N → ℝ := fun x ↦ incSum w Y₂ x + d * siteTotal Y₂ x with hA₂
  set L : Site4D N → ℝ := sizePairSum (belowWeight w r) Y₁ Y₂ with hL
  have hL0 : ∀ x, 0 ≤ L x := sizePairSum_nonneg (belowWeight_nonneg hw r) Y₁ Y₂
  have hA₁0 : ∀ x, 0 ≤ A₁ x := fun x ↦
    add_nonneg (incSum_nonneg hw Y₁ x) (mul_nonneg hd (siteTotal_nonneg Y₁ x))
  have hA₂0 : ∀ x, 0 ≤ A₂ x := fun x ↦
    add_nonneg (incSum_nonneg hw Y₂ x) (mul_nonneg hd (siteTotal_nonneg Y₂ x))
  -- one link of the first direction
  have hone : ∀ e₀ : Link4D N, |rightDers [atLink e₀ (Y₃ e₀), Y₁, Y₂] F U| ≤
      ‖Y₃ e₀‖ * (B₃ * (A₁ e₀.1 * A₂ e₀.1) + 4 * B₂ * L e₀.1) := by
    intro e₀
    by_cases h0 : Y₃ e₀ = 0
    · have hz : atLink e₀ (Y₃ e₀) = (0 : Link4D N → M) := by
        rw [h0]
        unfold atLink
        exact Pi.single_zero e₀
      have h1 : rightDers [atLink e₀ (Y₃ e₀), Y₁, Y₂] F U = 0 := by
        rw [hz]
        change fderiv ℝ (rightDers [Y₁, Y₂] F) U (U * 0) = 0
        rw [mul_zero, map_zero]
      rw [h1, h0, abs_zero, norm_zero, zero_mul]
    · have h1 := abs_rightDers_three_le_increments hF hU hρ (e₀ := e₀) (hY₃ e₀) hY₁ hY₂
        (fun e ↦ mul_nonneg hB₂ (hw _)) (fun e e' ↦ mul_nonneg hB₃ (mul_nonneg (hw _) (hw _)))
        (hb2 e₀ h0) (hb3 e₀ h0) (fun μ ↦ norm_le_siteTotal Y₁ e₀.1 μ)
        fun μ ↦ norm_le_siteTotal Y₂ e₀.1 μ
      refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_
        (sumTwo_low_le hw hρ0 hr hB₂ Y₁ Y₂ e₀.1)) (norm_nonneg _))
      rw [sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1)), sum_incSize_eq, sum_incSize_eq]
      have hds : ∀ Y : Link4D N → M, incSum w Y e₀.1 + defectSum w ρ e₀.1 * siteTotal Y e₀.1 ≤
          incSum w Y e₀.1 + d * siteTotal Y e₀.1 := fun Y ↦
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hdef e₀ h0) (siteTotal_nonneg Y _))
      have hds0 : 0 ≤ defectSum w ρ e₀.1 := Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw _)
        (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two
          (mul_nonneg (hρ0 e) (centredNorm_nonneg' _))))
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hds Y₁) (hds Y₂)
        (add_nonneg (incSum_nonneg hw Y₂ _) (mul_nonneg hds0 (siteTotal_nonneg Y₂ _)))
        (hA₁0 _)) hB₃
  -- the sum over the links of the first direction
  have hexp : rightDers [Y₃, Y₁, Y₂] F U =
      ∑ e₀, rightDers [atLink e₀ (Y₃ e₀), Y₁, Y₂] F U :=
    congrFun (rightDers_expand hF.smooth [] [Y₁, Y₂] Y₃) U
  have hsum : |rightDers [Y₃, Y₁, Y₂] F U| ≤
      B₃ * (∑ x, siteTotal Y₃ x * A₁ x * A₂ x) + 4 * B₂ * ∑ x, siteTotal Y₃ x * L x := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun e₀ _ ↦ hone e₀).trans (le_of_eq ?_))
    rw [sum_links_norm_mul Y₃ fun x ↦ B₃ * (A₁ x * A₂ x) + 4 * B₂ * L x, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  -- the norms of the weighted sums
  have hW0 : 0 ≤ ∑ z, w z * centredNorm z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (hw z) (centredNorm_nonneg' z)
  have nA : ∀ {p : ℕ}, 1 ≤ p → ∀ Y : Link4D N → M,
      powNorm p (fun x ↦ incSum w Y x + d * siteTotal Y x) ≤
        (∑ z, w z * centredNorm z) * gradPow p Y + d * powNorm p (siteTotal Y) :=
    fun {p} hp Y ↦ (powNorm_add_le hp _ _).trans (add_le_add (powNorm_incSum_le hp hw Y)
      (le_of_eq (powNorm_const_mul hp hd _)))
  have n3 := powNorm_nonneg 4 (siteTotal Y₃)
  have m1 : ∑ x, siteTotal Y₃ x * A₁ x * A₂ x ≤ powNorm 4 (siteTotal Y₃) *
      ((∑ z, w z * centredNorm z) * gradPow 4 Y₁ + d * powNorm 4 (siteTotal Y₁)) *
      ((∑ z, w z * centredNorm z) * gradPow 2 Y₂ + d * powNorm 2 (siteTotal Y₂)) := by
    refine (sum_three_le_powNorm _ _ _).trans ?_
    have g1 := nA (p := 4) (by norm_num) Y₁
    have g2 := nA (p := 2) (by norm_num) Y₂
    exact mul_le_mul (mul_le_mul_of_nonneg_left g1 n3) g2 (powNorm_nonneg 2 _)
      (mul_nonneg n3 ((powNorm_nonneg 4 _).trans g1))
  have m2 : ∑ x, siteTotal Y₃ x * L x ≤ powNorm 2 (siteTotal Y₃) *
      ((∑ e, belowWeight w r e) *
        (2 * powNorm 4 (siteTotal Y₁) * (2 * powNorm 4 (siteTotal Y₂)))) :=
    (sum_two_le_powNorm _ _).trans (mul_le_mul_of_nonneg_left
      (powNorm_sizePairSum_le (belowWeight_nonneg hw r) Y₁ Y₂) (powNorm_nonneg 2 _))
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left m1 hB₃)
    (mul_le_mul_of_nonneg_left m2 (mul_nonneg (by norm_num) hB₂))).trans (le_of_eq ?_))
  ring

/-- **THE FOURTH DERIVATIVE OF A GAUGE-INVARIANT FUNCTION ALONG FOUR LINK FIELDS**: at most `B₄`
    times `|Y₄|₄` times the three factors `W |∇Y_i|₄ + d |Y_i|₄`, plus `B₃` times a number of the
    weight times the four norms `|Y_i|₄`. -/
theorem abs_rightDers_four_sum_le {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {ρ : Link4D N → ℝ} {r d B₃ B₄ : ℝ} {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) (hB₃ : 0 ≤ B₃)
    (hB₄ : 0 ≤ B₄) (hd : 0 ≤ d) (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) (hr : ∀ e, ρ e ≤ r)
    {Y₁ Y₂ Y₃ Y₄ : Link4D N → M} (hY₁ : ∀ e, Y₁ e ∈ T₀) (hY₂ : ∀ e, Y₂ e ∈ T₀)
    (hY₃ : ∀ e, Y₃ e ∈ T₀) (hY₄ : ∀ e, Y₄ e ∈ T₀)
    (hb3 : ∀ e₀, Y₄ e₀ ≠ 0 →
      BoundThree F T₀ U e₀ fun e e' ↦ B₃ * (w (e.1 - e₀.1) * w (e'.1 - e₀.1)))
    (hb4 : ∀ e₀, Y₄ e₀ ≠ 0 → BoundFour F T₀ U e₀ fun e e' e'' ↦
      B₄ * (w (e.1 - e₀.1) * (w (e'.1 - e₀.1) * w (e''.1 - e₀.1))))
    (hdef : ∀ e₀, Y₄ e₀ ≠ 0 → defectSum w ρ e₀.1 ≤ d) :
    |rightDers [Y₄, Y₁, Y₂, Y₃] F U| ≤
      B₄ * (powNorm 4 (siteTotal Y₄) *
        ((∑ z, w z * centredNorm z) * gradPow 4 Y₁ + d * powNorm 4 (siteTotal Y₁)) *
        (((∑ z, w z * centredNorm z) * gradPow 4 Y₂ + d * powNorm 4 (siteTotal Y₂)) *
          ((∑ z, w z * centredNorm z) * gradPow 4 Y₃ + d * powNorm 4 (siteTotal Y₃)))) +
      96 * B₃ * (∑ e, belowWeight w r e) ^ 2 *
        (powNorm 4 (siteTotal Y₄) * (powNorm 4 (siteTotal Y₁) *
          (powNorm 4 (siteTotal Y₂) * powNorm 4 (siteTotal Y₃)))) := by
  have hρ0 : ∀ e, 0 ≤ ρ e := fun e ↦ (norm_nonneg _).trans (hρ e)
  set A : (Link4D N → M) → Site4D N → ℝ := fun Y x ↦ incSum w Y x + d * siteTotal Y x with hA
  set L : (Link4D N → M) → (Link4D N → M) → Site4D N → ℝ := sizePairSum (belowWeight w r) with hL
  set O : (Link4D N → M) → Site4D N → ℝ := oneSum (belowWeight w r) with hO
  have hq := belowWeight_nonneg (N := N) hw r
  have hA0 : ∀ Y x, 0 ≤ A Y x := fun Y x ↦
    add_nonneg (incSum_nonneg hw Y x) (mul_nonneg hd (siteTotal_nonneg Y x))
  have hL0 : ∀ Y Y' x, 0 ≤ L Y Y' x := fun Y Y' x ↦ sizePairSum_nonneg hq Y Y' x
  have hO0 : ∀ Y x, 0 ≤ O Y x := fun Y x ↦ oneSum_nonneg hq Y x
  -- one link of the first direction
  have hone : ∀ e₀ : Link4D N, |rightDers [atLink e₀ (Y₄ e₀), Y₁, Y₂, Y₃] F U| ≤
      ‖Y₄ e₀‖ * (B₄ * (A Y₁ e₀.1 * (A Y₂ e₀.1 * A Y₃ e₀.1)) +
        4 * B₃ * (L Y₁ Y₃ e₀.1 * O Y₂ e₀.1 + L Y₂ Y₃ e₀.1 * O Y₁ e₀.1 +
          L Y₁ Y₂ e₀.1 * O Y₃ e₀.1)) := by
    intro e₀
    by_cases h0 : Y₄ e₀ = 0
    · have hz : atLink e₀ (Y₄ e₀) = (0 : Link4D N → M) := by
        rw [h0]
        unfold atLink
        exact Pi.single_zero e₀
      have h1 : rightDers [atLink e₀ (Y₄ e₀), Y₁, Y₂, Y₃] F U = 0 := by
        rw [hz]
        change fderiv ℝ (rightDers [Y₁, Y₂, Y₃] F) U (U * 0) = 0
        rw [mul_zero, map_zero]
      rw [h1, h0, abs_zero, norm_zero, zero_mul]
    · have hds0 : 0 ≤ defectSum w ρ e₀.1 := Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw _)
        (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two
          (mul_nonneg (hρ0 e) (centredNorm_nonneg' _))))
      have h1 := abs_rightDers_four_le_increments hF hU hρ (e₀ := e₀) (hY₄ e₀) hY₁ hY₂ hY₃
        (fun e e' ↦ mul_nonneg hB₃ (mul_nonneg (hw _) (hw _)))
        (fun e e' e'' ↦ mul_nonneg hB₄ (mul_nonneg (hw _) (mul_nonneg (hw _) (hw _))))
        (hb3 e₀ h0) (hb4 e₀ h0) (fun μ ↦ norm_le_siteTotal Y₁ e₀.1 μ)
        (fun μ ↦ norm_le_siteTotal Y₂ e₀.1 μ) fun μ ↦ norm_le_siteTotal Y₃ e₀.1 μ
      refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg _))
      · rw [sumFour_prod B₄ (fun e ↦ w (e.1 - e₀.1)), sum_incSize_eq, sum_incSize_eq,
          sum_incSize_eq]
        have hds : ∀ Y : Link4D N → M,
            incSum w Y e₀.1 + defectSum w ρ e₀.1 * siteTotal Y e₀.1 ≤ A Y e₀.1 := fun Y ↦
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hdef e₀ h0)
            (siteTotal_nonneg Y _))
        have hds1 : ∀ Y : Link4D N → M,
            0 ≤ incSum w Y e₀.1 + defectSum w ρ e₀.1 * siteTotal Y e₀.1 := fun Y ↦
          add_nonneg (incSum_nonneg hw Y _) (mul_nonneg hds0 (siteTotal_nonneg Y _))
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hds Y₁) (mul_le_mul (hds Y₂) (hds Y₃)
          (hds1 Y₃) (hA0 _ _)) (mul_nonneg (hds1 Y₂) (hds1 Y₃)) (hA0 _ _)) hB₄
      · -- the six sums of the third order
        have sz := fun Y : Link4D N → M ↦ sizes_le hρ0 hr Y e₀.1
        have i0 : ∀ (Y : Link4D N → M) e, 0 ≤ incSize e₀.1 ρ Y (siteTotal Y e₀.1) e :=
          fun Y e ↦ add_nonneg (norm_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg _)
            (mul_nonneg zero_le_two (mul_nonneg (hρ0 e) (centredNorm_nonneg' _))))
            (siteTotal_nonneg Y _))
        have g0 : ∀ (Y : Link4D N → M) e, 0 ≤ gaugeSize e₀.1 Y (siteTotal Y e₀.1) e :=
          fun Y e ↦ add_nonneg (mul_nonneg (add_nonneg (centredNorm_nonneg' _)
            (add_nonneg zero_le_one (abs_nonneg _))) (siteTotal_nonneg Y _)) (norm_nonneg _)
        have hbr : ∀ (Y Y' : Link4D N → M) {f : Link4D N → ℝ}, (∀ e, 0 ≤ f e) →
            (∀ e, f e ≤ (1 + centredNorm (e.1 - e₀.1) + |wrapDef ((e.1 - e₀.1) e.2)| +
              2 * (r * centredNorm (e.1 - e₀.1))) * pairSize Y' e₀.1 e) →
            0 ≤ ∑ e, w (e.1 - e₀.1) * (2 * (gaugeSize e₀.1 Y (siteTotal Y e₀.1) e * f e)) ∧
              ∑ e, w (e.1 - e₀.1) * (2 * (gaugeSize e₀.1 Y (siteTotal Y e₀.1) e * f e)) ≤
                2 * L Y Y' e₀.1 := fun Y Y' f hf0 hf ↦
          ⟨Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw _) (mul_nonneg zero_le_two
            (mul_nonneg (g0 Y e) (hf0 e))), sum_bracket_le hw hρ0 hr Y Y' e₀.1 hf0 hf⟩
        have hsi : ∀ (Y : Link4D N → M) {f : Link4D N → ℝ}, (∀ e, 0 ≤ f e) →
            (∀ e, f e ≤ (1 + centredNorm (e.1 - e₀.1) + |wrapDef ((e.1 - e₀.1) e.2)| +
              2 * (r * centredNorm (e.1 - e₀.1))) * pairSize Y e₀.1 e) →
            0 ≤ ∑ e, w (e.1 - e₀.1) * f e ∧ ∑ e, w (e.1 - e₀.1) * f e ≤ O Y e₀.1 :=
          fun Y f hf0 hf ↦ ⟨Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw _) (hf0 e),
            sum_single_le hw hρ0 hr Y e₀.1 hf⟩
        have hsymm : ∀ Y Y' : Link4D N → M, L Y Y' e₀.1 = L Y' Y e₀.1 := fun Y Y' ↦
          Finset.sum_congr rfl fun e _ ↦ by ring
        have b31 := hbr Y₃ Y₁ (fun e ↦ norm_nonneg (Y₁ e)) fun e ↦ (sz Y₁ e).2.1
        have b32 := hbr Y₃ Y₂ (fun e ↦ norm_nonneg (Y₂ e)) fun e ↦ (sz Y₂ e).2.1
        have b23 := hbr Y₂ Y₃ (i0 Y₃) fun e ↦ (sz Y₃ e).2.2.2.1
        have b21 := hbr Y₂ Y₁ (fun e ↦ norm_nonneg (Y₁ e)) fun e ↦ (sz Y₁ e).2.1
        have b12 := hbr Y₁ Y₂ (i0 Y₂) fun e ↦ (sz Y₂ e).2.2.2.1
        have b13 := hbr Y₁ Y₃ (i0 Y₃) fun e ↦ (sz Y₃ e).2.2.2.1
        have s1 := hsi Y₁ (fun e ↦ norm_nonneg (Y₁ e)) fun e ↦ (sz Y₁ e).2.1
        have s2 := hsi Y₂ (fun e ↦ norm_nonneg (Y₂ e)) fun e ↦ (sz Y₂ e).2.1
        have s2' := hsi Y₂ (i0 Y₂) fun e ↦ (sz Y₂ e).2.2.2.1
        have s3 := hsi Y₃ (i0 Y₃) fun e ↦ (sz Y₃ e).2.2.2.1
        rw [sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1)), sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1)),
          sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1)), sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1)),
          sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1)), sumThree_prod B₃ (fun e ↦ w (e.1 - e₀.1))]
        have t1 := mul_le_mul_of_nonneg_left (mul_le_mul b31.2 s2.2 s2.1
          (mul_nonneg zero_le_two (hL0 _ _ _))) hB₃
        have t2 := mul_le_mul_of_nonneg_left (mul_le_mul s1.2 b32.2 b32.1 (hO0 _ _)) hB₃
        have t3 := mul_le_mul_of_nonneg_left (mul_le_mul b23.2 s1.2 s1.1
          (mul_nonneg zero_le_two (hL0 _ _ _))) hB₃
        have t4 := mul_le_mul_of_nonneg_left (mul_le_mul s3.2 b21.2 b21.1 (hO0 _ _)) hB₃
        have t5 := mul_le_mul_of_nonneg_left (mul_le_mul b12.2 s3.2 s3.1
          (mul_nonneg zero_le_two (hL0 _ _ _))) hB₃
        have t6 := mul_le_mul_of_nonneg_left (mul_le_mul s2'.2 b13.2 b13.1 (hO0 _ _)) hB₃
        rw [hsymm Y₃ Y₁] at t1
        rw [hsymm Y₃ Y₂] at t2
        rw [hsymm Y₂ Y₁] at t4
        refine (add_le_add (add_le_add (add_le_add t1 t2) (add_le_add t3 t4))
          (add_le_add t5 t6)).trans (le_of_eq ?_)
        ring
  -- the sum over the links of the first direction
  have hexp : rightDers [Y₄, Y₁, Y₂, Y₃] F U =
      ∑ e₀, rightDers [atLink e₀ (Y₄ e₀), Y₁, Y₂, Y₃] F U :=
    congrFun (rightDers_expand hF.smooth [] [Y₁, Y₂, Y₃] Y₄) U
  have hsum : |rightDers [Y₄, Y₁, Y₂, Y₃] F U| ≤
      B₄ * (∑ x, siteTotal Y₄ x * A Y₁ x * (A Y₂ x * A Y₃ x)) +
        4 * B₃ * ((∑ x, siteTotal Y₄ x * O Y₂ x * L Y₁ Y₃ x) +
          (∑ x, siteTotal Y₄ x * O Y₁ x * L Y₂ Y₃ x) +
          ∑ x, siteTotal Y₄ x * O Y₃ x * L Y₁ Y₂ x) := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun e₀ _ ↦ hone e₀).trans (le_of_eq ?_))
    rw [sum_links_norm_mul Y₄ fun x ↦ B₄ * (A Y₁ x * (A Y₂ x * A Y₃ x)) +
        4 * B₃ * (L Y₁ Y₃ x * O Y₂ x + L Y₂ Y₃ x * O Y₁ x + L Y₁ Y₂ x * O Y₃ x),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  -- the norms of the weighted sums
  have h14 : 1 ≤ 4 := by norm_num
  have nA : ∀ Y : Link4D N → M, powNorm 4 (A Y) ≤
      (∑ z, w z * centredNorm z) * gradPow 4 Y + d * powNorm 4 (siteTotal Y) := fun Y ↦
    (powNorm_add_le h14 _ _).trans (add_le_add (powNorm_incSum_le h14 hw Y)
      (le_of_eq (powNorm_const_mul h14 hd _)))
  have n4 := powNorm_nonneg 4 (siteTotal Y₄)
  have nn := fun Y : Link4D N → M ↦ powNorm_nonneg 4 (A Y)
  have m1 : ∑ x, siteTotal Y₄ x * A Y₁ x * (A Y₂ x * A Y₃ x) ≤ powNorm 4 (siteTotal Y₄) *
      ((∑ z, w z * centredNorm z) * gradPow 4 Y₁ + d * powNorm 4 (siteTotal Y₁)) *
      (((∑ z, w z * centredNorm z) * gradPow 4 Y₂ + d * powNorm 4 (siteTotal Y₂)) *
        ((∑ z, w z * centredNorm z) * gradPow 4 Y₃ + d * powNorm 4 (siteTotal Y₃))) := by
    refine (sum_four_le_powNorm _ _ _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (nA Y₁) n4)
      (mul_le_mul (nA Y₂) (nA Y₃) (nn Y₃) ((nn Y₂).trans (nA Y₂)))
      (mul_nonneg (nn Y₂) (nn Y₃)) (mul_nonneg n4 ((nn Y₁).trans (nA Y₁)))
  have m2 : ∀ Y Y' Y'' : Link4D N → M, ∑ x, siteTotal Y₄ x * O Y x * L Y' Y'' x ≤
      powNorm 4 (siteTotal Y₄) * ((∑ e, belowWeight w r e) * (2 * powNorm 4 (siteTotal Y))) *
        ((∑ e, belowWeight w r e) *
          (2 * powNorm 4 (siteTotal Y') * (2 * powNorm 4 (siteTotal Y'')))) := by
    intro Y Y' Y''
    have o1 := powNorm_oneSum_le h14 hq Y
    refine (sum_three_le_powNorm _ _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left o1 n4) (powNorm_sizePairSum_le hq Y' Y'')
      (powNorm_nonneg 2 _) (mul_nonneg n4 ((powNorm_nonneg 4 _).trans o1))
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left m1 hB₄)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (m2 Y₂ Y₁ Y₃) (m2 Y₁ Y₂ Y₃))
      (m2 Y₃ Y₁ Y₂)) (mul_nonneg (by norm_num) hB₃))).trans (le_of_eq ?_))
  ring

end Closing

/-! ## Section 6. The norms of the power four in the words of the square norms -/

section Sobolev

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [SeminormedAddCommGroup E]

/-- The norm of the second increments of a link field along pairs of steps, in the power two. -/
def gradGradPow (Y : Link4D N → E) : ℝ :=
  ∑ ν, ∑ μ, ∑ l, shiftDiffNorm 2 (fun x ↦ Y (x + coordStep μ, ν) - Y (x, ν)) (coordStep l)

theorem powNorm_four_norm_le {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) (g : Site4D N → E) :
    powNorm 4 (fun x ↦ ‖g x‖) ≤
      powNorm 2 (fun x ↦ ‖g x‖) / n + 3 * ∑ μ, shiftDiffNorm 2 g (coordStep μ) := by
  have h := sum_norm_pow_four_le hn hN g
  have es : ∀ (x : Site4D N) (μ : Fin 4), shiftSite4D x μ = x + coordStep μ := by
    intro x μ
    funext ν
    unfold shiftSite4D coordStep
    by_cases hν : ν = μ
    · subst hν
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [Function.update_of_ne hν, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
  simp only [es] at h
  have e2 : ∀ μ, √(∑ x, ‖g (x + coordStep μ) - g x‖ ^ 2) = shiftDiffNorm 2 g (coordStep μ) :=
    fun μ ↦ (powNorm_two _).symm
  simp only [e2] at h
  rw [← powNorm_two] at h
  set K : ℝ := powNorm 2 (fun x ↦ ‖g x‖) / n + 3 * ∑ μ, shiftDiffNorm 2 g (coordStep μ) with hK
  have hK0 : 0 ≤ K := add_nonneg (div_nonneg (powNorm_nonneg 2 _) hn.le)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun μ _ ↦ shiftDiffNorm_nonneg 2 g _))
  have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
  have e4 : √(√(K ^ 4)) = K := by
    have e5 : K ^ 4 = (K ^ 2) ^ 2 := by ring
    rw [e5, Real.sqrt_sq (sq_nonneg K), Real.sqrt_sq hK0]
  rw [e4, ← powNorm_four] at h1
  exact h1

/-- **The size of a link field in the power four** from its square norm over the side and the
    square norm of its increments. -/
theorem powNorm_four_siteTotal_le {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    (Y : Link4D N → E) :
    powNorm 4 (siteTotal Y) ≤ 4 * powNorm 2 (siteTotal Y) / n + 3 * gradPow 2 Y := by
  have h1 : powNorm 4 (siteTotal Y) ≤ ∑ ν, powNorm 4 fun x ↦ ‖Y (x, ν)‖ :=
    powNorm_sum_le (by norm_num) Finset.univ fun ν x ↦ ‖Y (x, ν)‖
  have h2 : ∀ ν, powNorm 4 (fun x ↦ ‖Y (x, ν)‖) ≤ powNorm 2 (siteTotal Y) / n +
      3 * ∑ μ, shiftDiffNorm 2 (fun x ↦ Y (x, ν)) (coordStep μ) := fun ν ↦
    (powNorm_four_norm_le hn hN fun x ↦ Y (x, ν)).trans (add_le_add
      (div_le_div_of_nonneg_right (powNorm_le_of_le 2 (fun x ↦ norm_nonneg _)
        fun x ↦ norm_le_siteTotal Y x ν) hn.le) (le_refl _))
  refine h1.trans ((Finset.sum_le_sum fun ν _ ↦ h2 ν).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, nsmul_eq_mul]
  unfold gradPow
  push_cast
  ring

/-- **The increments of a link field in the power four** from the square norm of the increments
    over the side and the square norm of the second increments. -/
theorem gradPow_four_le {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) (Y : Link4D N → E) :
    gradPow 4 Y ≤ gradPow 2 Y / n + 3 * gradGradPow Y := by
  have h : ∀ ν μ, shiftDiffNorm 4 (fun x ↦ Y (x, ν)) (coordStep μ) ≤
      shiftDiffNorm 2 (fun x ↦ Y (x, ν)) (coordStep μ) / n +
        3 * ∑ l, shiftDiffNorm 2 (fun x ↦ Y (x + coordStep μ, ν) - Y (x, ν)) (coordStep l) :=
    fun ν μ ↦ powNorm_four_norm_le hn hN fun x ↦ Y (x + coordStep μ, ν) - Y (x, ν)
  unfold gradPow gradGradPow
  refine (Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun μ _ ↦ h ν μ).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]

end Sobolev

end

end Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
