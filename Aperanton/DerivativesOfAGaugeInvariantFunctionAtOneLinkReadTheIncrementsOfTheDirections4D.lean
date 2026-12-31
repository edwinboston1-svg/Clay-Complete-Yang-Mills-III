/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
import Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
/-!
# The third and the fourth derivative at one link read the increments of the directions

Namespace
`Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`rightDer`, `rightDers`, `brk`, `brkDers`, `RightStable`, `GaugeInvariantOn`, `srcField`,
`tgtField`, `rightDers_append_sub_eq_brkDers`, `rightDers_cons_eq` (root 2684); `centredCoord`,
`centredNorm` (`GaugeNullFormOnLinkFieldsHasNoMassTerm4D`); `wrapDef`, `shift_coord_same`,
`shift_coord_ne` (`MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D`).

## What it proves

`F` a smooth function of the link fields that does not change under the gauge changes
(`GaugeFun`); `U` a link field with values in the group and its inverse field `U'`
(`GroupField`); `D_U φ` the covariant gradient of a site function `φ`, its value at the target of
the link less its value at the source carried through the link (`covGrad`); `a` a direction at ONE
link `e₀` (`atLink e₀ a`).

1. `rightDers_cons_append_eq`, `cycle_link`: THE LAST ENTRY OF A LIST CARRIED TO THE FRONT, at
   every order and at every field. For `φ` zero at the source of `e₀`, the iterated derivative
   along `a, W₁, …, W_j, Y` is the one along `a, Y - D_U φ, W₁, …, W_j`, plus the sum over the
   `W_i` of the iterated derivatives in which `W_i` is replaced by its bracket with
   `φ (target) - Y`.
2. `rightDers_three_eq`: with `Z_i = Y_i - D_U φ_i`,

       D³F (a, Y₁, Y₂) = D³F (a, Z₁, Z₂) + D²F (a, [φ₂ (target) - Y₂, Y₁])
                                         + D²F (a, [φ₁ (target) - Y₁, Z₂]);

   `rightDers_four_eq`: the same at the fourth order, with six third derivatives.
3. `BoundTwo`, `BoundThree`, `BoundFour`, the local bounds at a link with weights `h`, `τ`, `σ`,
   and `boundTwo_of_links`, `boundThree_of_links`, `boundFour_of_links`: they follow from the
   bounds on directions at single links. `abs_rightDers_three_le`, `abs_rightDers_four_le`: the
   bounds of the two orders by the sizes of `Z_i` and of `φ_i (target) - Y_i`.
4. `linGauge x₀ y`, the site function that is linear in the centred coordinates from `x₀` with
   the slopes `y μ`; `linGauge_shift_sub`: its gradient is `y ν` up to the defect of the centred
   coordinate at the far side of the torus; `norm_sub_covGrad_linGauge_le`: with the slopes of `Y`
   at `x₀`, what is left of `Y` at a link is at most its INCREMENT from the link of the same
   direction at `x₀`, plus terms with that defect and with the distance of `U` from the unit.
5. `abs_rightDers_three_le_increments`, `abs_rightDers_four_le_increments`: THE THIRD AND THE
   FOURTH DERIVATIVE AT ONE LINK READ THE INCREMENTS OF THE DIRECTIONS, up to sums with the
   weights of the order below.

## The row

On file before this module, read on 2026-12-25. Root 2684: the identity of a gauge-invariant
function at every order of its derivatives along right moves; it is used here. Root 1408 (sections
1 to 8): the first order. Roots 1048, 1050, 1059: the kernel of the second order at the unit field
along one one-parameter subgroup is null on gradients. Roots 1177 to 1189: the moments of such a
kernel in the centred coordinates and the invariants of its symbol at the second order. Here the
field is any field, the order is three and four (the first statement: any order), and the
directions have values in the whole algebra.

## The constants at the values the hypotheses force

The identities hold no constant. In the bounds the `2` is the constant of `‖[c, w]‖ ≤ 2 ‖c‖ ‖w‖`
and of `‖b - U⁻¹ b U‖ ≤ 2 ‖U - 1‖ ‖b‖`. AGAINST THE QUANTITY THEY STAND BESIDE: for a direction of
the size `s` with increments of the size `s / ℓ` a step, weights that decay at a rate of the order
one, and a field at the unit, the first sum of the third order is of the order `C₃ s² / ℓ²` and the
two sums with the second order of the order `C₂ s²`; summed against a direction of the size `s` on
`ℓ⁴` links with `s = 1 / ℓ` they are `C₃ / ℓ` and `C₂ ℓ`: THE CONSTANT OF THE THIRD ORDER IS
MULTIPLIED BY `1 / ℓ`.

## The controls

`φ_i = 0` in 2: `Z_i = Y_i` and the two sides differ by
`D²F (a, [- Y₂, Y₁]) + D²F (a, [- Y₁, Y₂]) = 0`, since `[Y₂, Y₁] = - [Y₁, Y₂]`. A direction with the
same value at all links of each direction, at the unit field: `Z_i = 0` but at the far side of the
torus, and the third derivative is a second derivative. A commutative algebra: the brackets are
zero, and the third derivative is the one along the `Z_i`.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the text
(E3). The third derivative of minus the logarithm of the weight of a level, read on the lift of a
coarse direction through `m` levels, is at most the constant of the third order times the sum of
the size of the lift and the squares of its increments, plus a multiple of the constant of the
second order that depends on `m`. With the bounds of the lift in the square norm and the
inequality of the fourth powers on the torus the first factor is a multiple of `2^-m`, so the
constant of the third order at the next level is at most half of the constant at the level plus a
number: the class of weights with bounds of the orders two to four in units of the stiffness is
kept at every level. For the chart modulus of the weight of every level (the ingredient (iii-a) of
root 845; parts (d1), (d2) of the rung theorem, the plan of the seven statements, section 3), the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`GaugeFun`; `GroupField`; `atLink`; `carriedField`; `covGrad`; `brkDers_sub_dir`;
`rightDer_brkDers_pair`; `rightDers_cons_append_eq`; `cycle_link`; `rightDers_three_eq`;
`rightDers_four_eq`; `sumTwo`; `sumThree`; `sumFour`; `BoundTwo`; `BoundThree`; `BoundFour`;
`rightDers_expand`; `boundTwo_of_links`; `boundThree_of_links`; `boundFour_of_links`;
`abs_rightDers_three_le`; `abs_rightDers_four_le`; `linGauge`; `linGauge_shift_sub`;
`norm_linGauge_le`; `incSize`; `gaugeSize`; `norm_sub_covGrad_linGauge_le`;
`abs_rightDers_three_le_increments`; `abs_rightDers_four_le_increments`.

## The domain of the statements

Every four-dimensional torus with nonzero sides; every complete real normed algebra for the values;
every set `S₀` of values and every space `T₀` of directions that is closed under the bracket and
under the conjugation by the values, with `u exp (t a)` in `S₀`; the bounds of 4 and 5 for link
fields whose products do not raise the norm (unitary matrices with the norm of the operator or of
the square sum).
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D

noncomputable section

open Set
open scoped ContDiff
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
  (wrapDef shift_coord_same shift_coord_ne centredCoord_succ_eq)

/-! ## Section 1. A derivative carried from the end of a list to its front -/

section Cycle

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

omit [NormedAlgebra ℝ A] in
theorem brk_sub_left (a b X : A) : brk (a - b) X = brk a X - brk b X := by
  unfold brk
  noncomm_ring

theorem rightDer_sub_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (X U : A) :
    rightDer X (fun V ↦ F V - H V) U = rightDer X F U - rightDer X H U :=
  linDer_sub_fun hF hH _ U

theorem rightDer_add_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (X U : A) :
    rightDer X (fun V ↦ F V + H V) U = rightDer X F U + rightDer X H U :=
  linDer_add_fun hF hH _ U

theorem rightDer_sum_fun {ι : Type*} (s : Finset ι) {F : ι → A → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (X U : A) :
    rightDer X (fun V ↦ ∑ i ∈ s, F i V) U = ∑ i ∈ s, rightDer X (F i) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact linDer_zero_fun _ U
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rightDer_add_fun (hF i) (ContDiff.sum fun j _ ↦ hF j), ih]

/-- The sum of the brackets is additive in the direction of the bracket. -/
theorem brkDers_sub_dir {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (c c' : A) (l : List A) :
    brkDers (c - c') l F = fun U ↦ brkDers c l F U - brkDers c' l F U := by
  induction l with
  | nil =>
    funext U
    exact (sub_zero (0 : ℝ)).symm
  | cons X l ih =>
    funext U
    have h : rightDers (brk (c - c') X :: l) F U =
        rightDers (brk c X :: l) F U - rightDers (brk c' X :: l) F U := by
      rw [brk_sub_left]
      exact rightDer_sub_dir (brk c X) (brk c' X) (rightDers l F) U
    have h2 : rightDer X (brkDers (c - c') l F) U =
        rightDer X (brkDers c l F) U - rightDer X (brkDers c' l F) U := by
      rw [ih]
      exact rightDer_sub_fun (contDiff_brkDers hF c l) (contDiff_brkDers hF c' l) X U
    change rightDers (brk (c - c') X :: l) F U + rightDer X (brkDers (c - c') l F) U =
      (rightDers (brk c X :: l) F U + rightDer X (brkDers c l F) U) -
        (rightDers (brk c' X :: l) F U + rightDer X (brkDers c' l F) U)
    rw [h, h2]
    ring

theorem rightDer_brkDers_pair {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (X c W W' U : A) :
    rightDer X (brkDers c [W, W'] F) U =
      rightDers [X, brk c W, W'] F U + rightDers [X, W, brk c W'] F U := by
  have e : brkDers c [W, W'] F =
      fun V ↦ rightDers [brk c W, W'] F V + rightDers [W, brk c W'] F V := by
    rw [brkDers_cons, brkDers_singleton]
    rfl
  rw [e]
  exact rightDer_add_fun (contDiff_rightDers hF [brk c W, W'])
    (contDiff_rightDers hF [W, brk c W']) X U

variable [CompleteSpace A]

/-- **THE LAST ENTRY CARRIED TO THE FRONT.** FROM: on a stable set the derivative of `F` along
    the right move of `R` is the one along the left move of `L`; `L U = U ψ`; the bracket of `ψ`
    with the outer direction `X` is zero. THEN the iterated derivative with `Y` applied first is
    the one with `Y - (R - ψ)` applied last but `X`, plus the derivative along `X` of the sum over
    the other entries of the iterated derivatives in which the entry is replaced by its bracket
    with `R - Y`. -/
theorem rightDers_cons_append_eq {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {L R : A} (h1 : ∀ U ∈ S, rightDer R F U = leftDer L F U) {U ψ : A}
    (hU : U ∈ S) (hψ : L * U = U * ψ) {X : A} (hX : X ∈ T) (h0 : brk ψ X = 0) (l : List A)
    (hl : ∀ W ∈ l, W ∈ T) (Y : A) :
    rightDers (X :: (l ++ [Y])) F U =
      rightDers (X :: (Y - (R - ψ)) :: l) F U + rightDer X (brkDers (R - Y) l F) U := by
  have hXl : ∀ W ∈ X :: l, W ∈ T := fun W hW ↦ by
    rcases List.mem_cons.mp hW with h | h
    · rw [h]
      exact hX
    · exact hl W h
  have h2 : rightDers (X :: (l ++ [R - ψ])) F U = rightDer X (brkDers ψ l F) U := by
    have h := rightDers_append_sub_eq_brkDers hS hF h1 hU hψ (X :: l) hXl
    have h3 : brkDers ψ (X :: l) F U =
        rightDer (brk ψ X) (rightDers l F) U + rightDer X (brkDers ψ l F) U := rfl
    rw [h3, h0, rightDer_zero_dir, zero_add] at h
    exact h
  have h4 : rightDers (X :: (l ++ [Y - (R - ψ)])) F U =
      rightDers (X :: (l ++ [Y])) F U - rightDers (X :: (l ++ [R - ψ])) F U := by
    have e : rightDer (Y - (R - ψ)) F = fun V ↦ rightDer Y F V - rightDer (R - ψ) F V :=
      funext fun V ↦ rightDer_sub_dir Y (R - ψ) F V
    have h := congrFun (rightDers_sub_fun (contDiff_rightDer hF Y)
      (contDiff_rightDer hF (R - ψ)) (X :: l)) U
    rw [← e] at h
    have a1 : ∀ W : A, rightDers (X :: (l ++ [W])) F U = rightDers (X :: l) (rightDer W F) U :=
      fun W ↦ congrFun (rightDers_append (X :: l) [W] F) U
    rw [a1, a1, a1]
    exact h
  have h5 : rightDers (X :: (Y - (R - ψ)) :: l) F U =
      rightDers (X :: (l ++ [Y - (R - ψ)])) F U +
        rightDer X (brkDers (Y - (R - ψ)) l F) U := by
    have e := rightDers_cons_eq hF (Y - (R - ψ)) l
    change rightDer X (rightDers ((Y - (R - ψ)) :: l) F) U = _
    rw [e]
    exact rightDer_add_fun (contDiff_rightDers hF (l ++ [Y - (R - ψ)]))
      (contDiff_brkDers hF (Y - (R - ψ)) l) X U
  have h6 : rightDer X (brkDers (R - Y) l F) U =
      rightDer X (brkDers ψ l F) U - rightDer X (brkDers (Y - (R - ψ)) l F) U := by
    have e : R - Y = ψ - (Y - (R - ψ)) := by abel
    rw [e, brkDers_sub_dir hF]
    exact rightDer_sub_fun (contDiff_brkDers hF ψ l) (contDiff_brkDers hF (Y - (R - ψ)) l) X U
  linarith

end Cycle

/-! ## Section 2. A gauge-invariant function, a link field with its inverse field -/

section LinkFields

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **A gauge-invariant smooth function of the link fields**, with the values `S₀` and the space
    `T₀` of directions, closed under the bracket. -/
structure GaugeFun (F : (Link4D N → M) → ℝ) (S₀ : Set M) (T₀ : Submodule ℝ M) : Prop where
  smooth : ContDiff ℝ ∞ F
  move : ∀ u ∈ S₀, ∀ a ∈ (T₀ : Set M), ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀
  inv : GaugeInvariantOn F S₀ (T₀ : Set M)
  brk_mem : ∀ a ∈ T₀, ∀ b ∈ T₀, brk a b ∈ T₀

/-- **A link field `U` with values in `S₀` and its inverse field `U'`**: the conjugation keeps
    the directions, and the products with the values do not raise the norm. -/
structure GroupField (S₀ : Set M) (T₀ : Submodule ℝ M) (U U' : Link4D N → M) : Prop where
  mem : ∀ e, U e ∈ S₀
  mul_inv : ∀ e, U e * U' e = 1
  inv_mul : ∀ e, U' e * U e = 1
  conj_mem : ∀ e, ∀ a ∈ T₀, U' e * a * U e ∈ T₀
  norm_left : ∀ (e : Link4D N) (a : M), ‖U' e * a‖ ≤ ‖a‖
  norm_right : ∀ (e : Link4D N) (a : M), ‖a * U e‖ ≤ ‖a‖

/-- The direction `a` at one link. -/
def atLink (e₀ : Link4D N) (a : M) : Link4D N → M := Pi.single e₀ a

/-- The values of a site function at the sources, carried to the targets through the links. -/
def carriedField (U U' : Link4D N → M) (φ : Site4D N → M) : Link4D N → M :=
  fun e ↦ U' e * φ e.1 * U e

/-- **The covariant gradient of a site function**: its value at the target of the link less its
    value at the source carried through the link. -/
def covGrad (U U' : Link4D N → M) (φ : Site4D N → M) : Link4D N → M :=
  tgtField φ - carriedField U U' φ

omit [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] in
theorem atLink_same (e₀ : Link4D N) (a : M) : atLink e₀ a e₀ = a := by
  unfold atLink
  rw [Pi.single_eq_same]

omit [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] in
theorem atLink_ne {e₀ e : Link4D N} (h : e ≠ e₀) (a : M) : atLink e₀ a e = 0 := by
  unfold atLink
  rw [Pi.single_eq_of_ne h]

omit [NormedAlgebra ℝ M] in
theorem sum_atLink (W : Link4D N → M) : ∑ e, atLink e (W e) = W := Finset.univ_sum_single W

omit [∀ μ, NeZero (N μ)] in
theorem atLink_mem {T₀ : Submodule ℝ M} (e₀ : Link4D N) {a : M} (ha : a ∈ T₀) (e : Link4D N) :
    atLink e₀ a e ∈ T₀ := by
  by_cases he : e = e₀
  · rw [he, atLink_same]
    exact ha
  · rw [atLink_ne he]
    exact T₀.zero_mem

omit [∀ μ, NeZero (N μ)] in
theorem srcField_mul_eq {S₀ : Set M} {T₀ : Submodule ℝ M} {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') (φ : Site4D N → M) :
    srcField φ * U = U * carriedField U U' φ := by
  funext e
  change φ e.1 * U e = U e * (U' e * φ e.1 * U e)
  rw [← mul_assoc, ← mul_assoc, hU.mul_inv e, one_mul]

omit [NormedAlgebra ℝ M] in
theorem brk_carriedField_atLink (U U' : Link4D N → M) {φ : Site4D N → M} {e₀ : Link4D N}
    (h0 : φ e₀.1 = 0) (a : M) : brk (carriedField U U' φ) (atLink e₀ a) = 0 := by
  funext e
  change U' e * φ e.1 * U e * atLink e₀ a e - atLink e₀ a e * (U' e * φ e.1 * U e) = 0
  by_cases he : e = e₀
  · rw [he, h0, mul_zero, zero_mul, zero_mul, mul_zero, sub_zero]
  · rw [atLink_ne he, mul_zero, zero_mul, sub_zero]

omit [∀ μ, NeZero (N μ)] in
theorem covGrad_mem {S₀ : Set M} {T₀ : Submodule ℝ M} {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀) (e : Link4D N) :
    covGrad U U' φ e ∈ T₀ :=
  T₀.sub_mem (hφ _) (hU.conj_mem e _ (hφ e.1))

omit [∀ μ, NeZero (N μ)] in
theorem sub_covGrad_mem {S₀ : Set M} {T₀ : Submodule ℝ M} {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀) {Y : Link4D N → M}
    (hY : ∀ e, Y e ∈ T₀) (e : Link4D N) : (Y - covGrad U U' φ) e ∈ T₀ :=
  T₀.sub_mem (hY e) (covGrad_mem hU hφ e)

omit [∀ μ, NeZero (N μ)] in
theorem tgtField_sub_mem {T₀ : Submodule ℝ M} {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀)
    {Y : Link4D N → M} (hY : ∀ e, Y e ∈ T₀) (e : Link4D N) : (tgtField φ - Y) e ∈ T₀ :=
  T₀.sub_mem (hφ _) (hY e)

/-! ## Section 3. The identities of the orders three and four at one link of any field -/

variable [CompleteSpace M]

/-- **The last entry of a list carried to the front, at one link of any field**: the site
    function `φ` is zero at the source of the link `e₀`. -/
theorem cycle_link {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀) {e₀ : Link4D N} (h0 : φ e₀.1 = 0) {a : M}
    (ha : a ∈ T₀) (l : List (Link4D N → M)) (hl : ∀ W ∈ l, ∀ e, W e ∈ T₀) (Y : Link4D N → M) :
    rightDers (atLink e₀ a :: (l ++ [Y])) F U =
      rightDers (atLink e₀ a :: (Y - covGrad U U' φ) :: l) F U +
        rightDer (atLink e₀ a) (brkDers (tgtField φ - Y) l F) U :=
  rightDers_cons_append_eq (rightStable_links hF.move) hF.smooth
    (fun _ hV ↦ rightDer_tgtField_eq_leftDer_srcField hF.smooth hF.inv hφ hV) hU.mem
    (srcField_mul_eq hU φ) (atLink_mem e₀ ha) (brk_carriedField_atLink U U' h0 a) l hl Y

/-- **THE THIRD ORDER AT ONE LINK, ANY FIELD.** With site functions `φ₁`, `φ₂` that are zero at
    the source of the link, the third derivative along `a` at the link, `Y₁` and `Y₂` is the one
    along `a`, `Y₁` and `Y₂` less their covariant gradients, plus two second derivatives. -/
theorem rightDers_three_eq {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ₁ φ₂ : Site4D N → M} (hφ₁ : ∀ x, φ₁ x ∈ T₀) (hφ₂ : ∀ x, φ₂ x ∈ T₀) {e₀ : Link4D N}
    (h01 : φ₁ e₀.1 = 0) (h02 : φ₂ e₀.1 = 0) {a : M} (ha : a ∈ T₀) {Y₁ Y₂ : Link4D N → M}
    (hY₁ : ∀ e, Y₁ e ∈ T₀) (hY₂ : ∀ e, Y₂ e ∈ T₀) :
    rightDers [atLink e₀ a, Y₁, Y₂] F U =
      rightDers [atLink e₀ a, Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂] F U +
        (rightDers [atLink e₀ a, brk (tgtField φ₂ - Y₂) Y₁] F U +
          rightDers [atLink e₀ a, brk (tgtField φ₁ - Y₁) (Y₂ - covGrad U U' φ₂)] F U) := by
  have m1 : ∀ W ∈ [Y₁], ∀ e, W e ∈ T₀ := fun W hW ↦ by
    rw [List.mem_singleton.mp hW]
    exact hY₁
  have m2 : ∀ W ∈ [Y₂ - covGrad U U' φ₂], ∀ e, W e ∈ T₀ := fun W hW ↦ by
    rw [List.mem_singleton.mp hW]
    exact sub_covGrad_mem hU hφ₂ hY₂
  have c1 := cycle_link hF hU hφ₂ h02 ha [Y₁] m1 Y₂
  have c2 := cycle_link hF hU hφ₁ h01 ha [Y₂ - covGrad U U' φ₂] m2 Y₁
  rw [brkDers_singleton] at c1 c2
  have d1 : rightDers [atLink e₀ a, Y₁, Y₂] F U =
      rightDers [atLink e₀ a, Y₂ - covGrad U U' φ₂, Y₁] F U +
        rightDers [atLink e₀ a, brk (tgtField φ₂ - Y₂) Y₁] F U := c1
  have d2 : rightDers [atLink e₀ a, Y₂ - covGrad U U' φ₂, Y₁] F U =
      rightDers [atLink e₀ a, Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂] F U +
        rightDers [atLink e₀ a, brk (tgtField φ₁ - Y₁) (Y₂ - covGrad U U' φ₂)] F U := c2
  linarith

/-- **THE FOURTH ORDER AT ONE LINK, ANY FIELD**: the fourth derivative along `a` at the link and
    the three directions less their covariant gradients, plus six third derivatives. -/
theorem rightDers_four_eq {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ₁ φ₂ φ₃ : Site4D N → M} (hφ₁ : ∀ x, φ₁ x ∈ T₀) (hφ₂ : ∀ x, φ₂ x ∈ T₀)
    (hφ₃ : ∀ x, φ₃ x ∈ T₀) {e₀ : Link4D N} (h01 : φ₁ e₀.1 = 0) (h02 : φ₂ e₀.1 = 0)
    (h03 : φ₃ e₀.1 = 0) {a : M} (ha : a ∈ T₀) {Y₁ Y₂ Y₃ : Link4D N → M}
    (hY₁ : ∀ e, Y₁ e ∈ T₀) (hY₂ : ∀ e, Y₂ e ∈ T₀) (hY₃ : ∀ e, Y₃ e ∈ T₀) :
    rightDers [atLink e₀ a, Y₁, Y₂, Y₃] F U =
      rightDers [atLink e₀ a, Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂,
          Y₃ - covGrad U U' φ₃] F U +
        ((rightDers [atLink e₀ a, brk (tgtField φ₃ - Y₃) Y₁, Y₂] F U +
            rightDers [atLink e₀ a, Y₁, brk (tgtField φ₃ - Y₃) Y₂] F U) +
          (rightDers [atLink e₀ a, brk (tgtField φ₂ - Y₂) (Y₃ - covGrad U U' φ₃), Y₁] F U +
            rightDers [atLink e₀ a, Y₃ - covGrad U U' φ₃, brk (tgtField φ₂ - Y₂) Y₁] F U) +
          (rightDers [atLink e₀ a, brk (tgtField φ₁ - Y₁) (Y₂ - covGrad U U' φ₂),
              Y₃ - covGrad U U' φ₃] F U +
            rightDers [atLink e₀ a, Y₂ - covGrad U U' φ₂,
              brk (tgtField φ₁ - Y₁) (Y₃ - covGrad U U' φ₃)] F U)) := by
  have m : ∀ {P Q : Link4D N → M}, (∀ e, P e ∈ T₀) → (∀ e, Q e ∈ T₀) →
      ∀ W ∈ [P, Q], ∀ e, W e ∈ T₀ := fun {P Q} hP hQ W hW ↦ by
    rcases List.mem_cons.mp hW with h | h
    · rw [h]
      exact hP
    · rw [List.mem_singleton.mp h]
      exact hQ
  have hZ₂ := sub_covGrad_mem hU hφ₂ hY₂
  have hZ₃ := sub_covGrad_mem hU hφ₃ hY₃
  have c1 := cycle_link hF hU hφ₃ h03 ha [Y₁, Y₂] (m hY₁ hY₂) Y₃
  have c2 := cycle_link hF hU hφ₂ h02 ha [Y₃ - covGrad U U' φ₃, Y₁] (m hZ₃ hY₁) Y₂
  have c3 := cycle_link hF hU hφ₁ h01 ha [Y₂ - covGrad U U' φ₂, Y₃ - covGrad U U' φ₃]
    (m hZ₂ hZ₃) Y₁
  rw [rightDer_brkDers_pair hF.smooth] at c1 c2 c3
  have d1 : rightDers [atLink e₀ a, Y₁, Y₂, Y₃] F U =
      rightDers [atLink e₀ a, Y₃ - covGrad U U' φ₃, Y₁, Y₂] F U +
        (rightDers [atLink e₀ a, brk (tgtField φ₃ - Y₃) Y₁, Y₂] F U +
          rightDers [atLink e₀ a, Y₁, brk (tgtField φ₃ - Y₃) Y₂] F U) := c1
  have d2 : rightDers [atLink e₀ a, Y₃ - covGrad U U' φ₃, Y₁, Y₂] F U =
      rightDers [atLink e₀ a, Y₂ - covGrad U U' φ₂, Y₃ - covGrad U U' φ₃, Y₁] F U +
        (rightDers [atLink e₀ a, brk (tgtField φ₂ - Y₂) (Y₃ - covGrad U U' φ₃), Y₁] F U +
          rightDers [atLink e₀ a, Y₃ - covGrad U U' φ₃, brk (tgtField φ₂ - Y₂) Y₁] F U) := c2
  have d3 : rightDers [atLink e₀ a, Y₂ - covGrad U U' φ₂, Y₃ - covGrad U U' φ₃, Y₁] F U =
      rightDers [atLink e₀ a, Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂,
          Y₃ - covGrad U U' φ₃] F U +
        (rightDers [atLink e₀ a, brk (tgtField φ₁ - Y₁) (Y₂ - covGrad U U' φ₂),
            Y₃ - covGrad U U' φ₃] F U +
          rightDers [atLink e₀ a, Y₂ - covGrad U U' φ₂,
            brk (tgtField φ₁ - Y₁) (Y₃ - covGrad U U' φ₃)] F U) := c3
  linarith

/-! ## Section 4. Local bounds: from single links to link fields -/

/-- The sum of `f` with the weights `h`. -/
def sumTwo (h f : Link4D N → ℝ) : ℝ := ∑ e, h e * f e

/-- The sum of `f ⊗ g` with the weights `τ`. -/
def sumThree (τ : Link4D N → Link4D N → ℝ) (f g : Link4D N → ℝ) : ℝ :=
  ∑ e, ∑ e', τ e e' * (f e * g e')

/-- The sum of `f ⊗ g ⊗ k` with the weights `σ`. -/
def sumFour (σ : Link4D N → Link4D N → Link4D N → ℝ) (f g k : Link4D N → ℝ) : ℝ :=
  ∑ e, ∑ e', ∑ e'', σ e e' e'' * (f e * (g e' * k e''))

/-- **The local bound of the second order at the link `e₀`** with the weights `h`. -/
def BoundTwo (F : (Link4D N → M) → ℝ) (T₀ : Submodule ℝ M) (U : Link4D N → M) (e₀ : Link4D N)
    (h : Link4D N → ℝ) : Prop :=
  ∀ a ∈ T₀, ∀ W : Link4D N → M, (∀ e, W e ∈ T₀) →
    |rightDers [atLink e₀ a, W] F U| ≤ ‖a‖ * sumTwo h fun e ↦ ‖W e‖

/-- **The local bound of the third order at the link `e₀`** with the weights `τ`. -/
def BoundThree (F : (Link4D N → M) → ℝ) (T₀ : Submodule ℝ M) (U : Link4D N → M)
    (e₀ : Link4D N) (τ : Link4D N → Link4D N → ℝ) : Prop :=
  ∀ a ∈ T₀, ∀ W W' : Link4D N → M, (∀ e, W e ∈ T₀) → (∀ e, W' e ∈ T₀) →
    |rightDers [atLink e₀ a, W, W'] F U| ≤ ‖a‖ * sumThree τ (fun e ↦ ‖W e‖) fun e ↦ ‖W' e‖

/-- **The local bound of the fourth order at the link `e₀`** with the weights `σ`. -/
def BoundFour (F : (Link4D N → M) → ℝ) (T₀ : Submodule ℝ M) (U : Link4D N → M)
    (e₀ : Link4D N) (σ : Link4D N → Link4D N → Link4D N → ℝ) : Prop :=
  ∀ a ∈ T₀, ∀ W W' W'' : Link4D N → M, (∀ e, W e ∈ T₀) → (∀ e, W' e ∈ T₀) →
    (∀ e, W'' e ∈ T₀) → |rightDers [atLink e₀ a, W, W', W''] F U| ≤
      ‖a‖ * sumFour σ (fun e ↦ ‖W e‖) (fun e ↦ ‖W' e‖) fun e ↦ ‖W'' e‖

omit [CompleteSpace M] in
/-- An entry of a list expanded over the links. -/
theorem rightDers_expand {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (l l' : List (Link4D N → M)) (W : Link4D N → M) :
    rightDers (l ++ W :: l') F = fun U ↦ ∑ e, rightDers (l ++ atLink e (W e) :: l') F U := by
  induction l with
  | nil =>
    funext U
    have h := rightDer_sum_dir Finset.univ (fun e ↦ atLink e (W e)) (rightDers l' F) U
    rw [sum_atLink] at h
    exact h
  | cons X l ih =>
    funext U
    change rightDer X (rightDers (l ++ W :: l') F) U = _
    rw [ih]
    exact rightDer_sum_fun Finset.univ (fun e ↦ contDiff_rightDers hF _) X U

omit [CompleteSpace M] in
theorem boundTwo_of_links {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) {T₀ : Submodule ℝ M}
    {U : Link4D N → M} {e₀ : Link4D N} {h : Link4D N → ℝ}
    (hb : ∀ e, ∀ a ∈ T₀, ∀ b ∈ T₀,
      |rightDers [atLink e₀ a, atLink e b] F U| ≤ h e * (‖a‖ * ‖b‖)) :
    BoundTwo F T₀ U e₀ h := by
  intro a ha W hW
  have e1 : rightDers [atLink e₀ a, W] F U =
      ∑ e, rightDers [atLink e₀ a, atLink e (W e)] F U :=
    congrFun (rightDers_expand hF [atLink e₀ a] [] W) U
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold sumTwo
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ (hb e a ha (W e) (hW e)).trans (le_of_eq ?_)
  ring

omit [CompleteSpace M] in
theorem boundThree_of_links {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {e₀ : Link4D N} {τ : Link4D N → Link4D N → ℝ}
    (hb : ∀ e e', ∀ a ∈ T₀, ∀ b ∈ T₀, ∀ c ∈ T₀,
      |rightDers [atLink e₀ a, atLink e b, atLink e' c] F U| ≤
        τ e e' * (‖a‖ * (‖b‖ * ‖c‖))) :
    BoundThree F T₀ U e₀ τ := by
  intro a ha W W' hW hW'
  have e1 : rightDers [atLink e₀ a, W, W'] F U =
      ∑ e, rightDers [atLink e₀ a, atLink e (W e), W'] F U :=
    congrFun (rightDers_expand hF [atLink e₀ a] [W'] W) U
  have e2 : ∀ e, rightDers [atLink e₀ a, atLink e (W e), W'] F U =
      ∑ e', rightDers [atLink e₀ a, atLink e (W e), atLink e' (W' e')] F U := fun e ↦
    congrFun (rightDers_expand hF [atLink e₀ a, atLink e (W e)] [] W') U
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold sumThree
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [e2 e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e' _ ↦
    (hb e e' a ha (W e) (hW e) (W' e') (hW' e')).trans (le_of_eq ?_)
  ring

omit [CompleteSpace M] in
theorem boundFour_of_links {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {e₀ : Link4D N}
    {σ : Link4D N → Link4D N → Link4D N → ℝ}
    (hb : ∀ e e' e'', ∀ a ∈ T₀, ∀ b ∈ T₀, ∀ c ∈ T₀, ∀ d ∈ T₀,
      |rightDers [atLink e₀ a, atLink e b, atLink e' c, atLink e'' d] F U| ≤
        σ e e' e'' * (‖a‖ * (‖b‖ * (‖c‖ * ‖d‖)))) :
    BoundFour F T₀ U e₀ σ := by
  intro a ha W W' W'' hW hW' hW''
  have e1 : rightDers [atLink e₀ a, W, W', W''] F U =
      ∑ e, rightDers [atLink e₀ a, atLink e (W e), W', W''] F U :=
    congrFun (rightDers_expand hF [atLink e₀ a] [W', W''] W) U
  have e2 : ∀ e, rightDers [atLink e₀ a, atLink e (W e), W', W''] F U =
      ∑ e', rightDers [atLink e₀ a, atLink e (W e), atLink e' (W' e'), W''] F U := fun e ↦
    congrFun (rightDers_expand hF [atLink e₀ a, atLink e (W e)] [W''] W') U
  have e3 : ∀ e e', rightDers [atLink e₀ a, atLink e (W e), atLink e' (W' e'), W''] F U =
      ∑ e'', rightDers [atLink e₀ a, atLink e (W e), atLink e' (W' e'),
        atLink e'' (W'' e'')] F U := fun e e' ↦
    congrFun (rightDers_expand hF [atLink e₀ a, atLink e (W e), atLink e' (W' e')] [] W'') U
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold sumFour
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [e2 e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e' _ ↦ ?_
  rw [e3 e e']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e'' _ ↦
    (hb e e' e'' a ha (W e) (hW e) (W' e') (hW' e') (W'' e'') (hW'' e'')).trans (le_of_eq ?_)
  ring

theorem sumTwo_mono {h : Link4D N → ℝ} (hh : ∀ e, 0 ≤ h e) {f f' : Link4D N → ℝ}
    (hf : ∀ e, f e ≤ f' e) : sumTwo h f ≤ sumTwo h f' :=
  Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hf e) (hh e)

theorem sumThree_mono {τ : Link4D N → Link4D N → ℝ} (hτ : ∀ e e', 0 ≤ τ e e')
    {f f' g g' : Link4D N → ℝ} (hf0 : ∀ e, 0 ≤ f e) (hg0 : ∀ e, 0 ≤ g e)
    (hf : ∀ e, f e ≤ f' e) (hg : ∀ e, g e ≤ g' e) : sumThree τ f g ≤ sumThree τ f' g' :=
  Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' _ ↦
    mul_le_mul_of_nonneg_left
      (mul_le_mul (hf e) (hg e') (hg0 e') ((hf0 e).trans (hf e))) (hτ e e')

theorem sumFour_mono {σ : Link4D N → Link4D N → Link4D N → ℝ}
    (hσ : ∀ e e' e'', 0 ≤ σ e e' e'') {f f' g g' k k' : Link4D N → ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hg0 : ∀ e, 0 ≤ g e) (hk0 : ∀ e, 0 ≤ k e) (hf : ∀ e, f e ≤ f' e) (hg : ∀ e, g e ≤ g' e)
    (hk : ∀ e, k e ≤ k' e) : sumFour σ f g k ≤ sumFour σ f' g' k' :=
  Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' _ ↦ Finset.sum_le_sum fun e'' _ ↦
    mul_le_mul_of_nonneg_left
      (mul_le_mul (hf e) (mul_le_mul (hg e') (hk e'') (hk0 e'') ((hg0 e').trans (hg e')))
        (mul_nonneg (hg0 e') (hk0 e'')) ((hf0 e).trans (hf e))) (hσ e e' e'')

/-! ## Section 5. The bounds of the orders three and four at one link -/

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem norm_brk_link_le (c W : Link4D N → M) (e : Link4D N) :
    ‖brk c W e‖ ≤ 2 * (‖c e‖ * ‖W e‖) := by
  change ‖c e * W e - W e * c e‖ ≤ _
  have h1 := norm_sub_le (c e * W e) (W e * c e)
  have h2 := norm_mul_le (c e) (W e)
  have h3 := norm_mul_le (W e) (c e)
  linarith [mul_comm ‖W e‖ ‖c e‖]

/-- **THE THIRD ORDER AT ONE LINK, BOUNDED BY THE PARTS LEFT OF THE DIRECTIONS.** `I₁`, `I₂`
    bound the directions less the covariant gradients of `φ₁`, `φ₂`; `g₁`, `g₂` bound the
    differences of the site functions at the targets and the directions. -/
theorem abs_rightDers_three_le {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ₁ φ₂ : Site4D N → M} (hφ₁ : ∀ x, φ₁ x ∈ T₀) (hφ₂ : ∀ x, φ₂ x ∈ T₀) {e₀ : Link4D N}
    (h01 : φ₁ e₀.1 = 0) (h02 : φ₂ e₀.1 = 0) {a : M} (ha : a ∈ T₀) {Y₁ Y₂ : Link4D N → M}
    (hY₁ : ∀ e, Y₁ e ∈ T₀) (hY₂ : ∀ e, Y₂ e ∈ T₀) {h : Link4D N → ℝ}
    {τ : Link4D N → Link4D N → ℝ} (hh : ∀ e, 0 ≤ h e) (hτ : ∀ e e', 0 ≤ τ e e')
    (hb2 : BoundTwo F T₀ U e₀ h) (hb3 : BoundThree F T₀ U e₀ τ) {I₁ I₂ g₁ g₂ : Link4D N → ℝ}
    (hI₁ : ∀ e, ‖(Y₁ - covGrad U U' φ₁) e‖ ≤ I₁ e) (hI₂ : ∀ e, ‖(Y₂ - covGrad U U' φ₂) e‖ ≤ I₂ e)
    (hg₁ : ∀ e, ‖(tgtField φ₁ - Y₁) e‖ ≤ g₁ e) (hg₂ : ∀ e, ‖(tgtField φ₂ - Y₂) e‖ ≤ g₂ e) :
    |rightDers [atLink e₀ a, Y₁, Y₂] F U| ≤
      ‖a‖ * (sumThree τ I₁ I₂ + (sumTwo h (fun e ↦ 2 * (g₂ e * ‖Y₁ e‖)) +
        sumTwo h fun e ↦ 2 * (g₁ e * I₂ e))) := by
  have n0 := norm_nonneg a
  have hZ₁ := sub_covGrad_mem hU hφ₁ hY₁
  have hZ₂ := sub_covGrad_mem hU hφ₂ hY₂
  have hk : ∀ {c W : Link4D N → M} {g f : Link4D N → ℝ}, (∀ e, ‖c e‖ ≤ g e) →
      (∀ e, ‖W e‖ ≤ f e) → ∀ e, ‖brk c W e‖ ≤ 2 * (g e * f e) := fun {c W g f} hc hW e ↦
    (norm_brk_link_le c W e).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hc e) (hW e)
      (norm_nonneg _) ((norm_nonneg _).trans (hc e))) zero_le_two)
  have hm : ∀ {c W : Link4D N → M}, (∀ e, c e ∈ T₀) → (∀ e, W e ∈ T₀) →
      ∀ e, brk c W e ∈ T₀ := fun {c W} hc hW e ↦ hF.brk_mem (c e) (hc e) (W e) (hW e)
  have h2 : ∀ {W : Link4D N → M} {f : Link4D N → ℝ}, (∀ e, W e ∈ T₀) →
      (∀ e, ‖W e‖ ≤ f e) → |rightDers [atLink e₀ a, W] F U| ≤ ‖a‖ * sumTwo h f :=
    fun {W f} hW hf ↦ (hb2 a ha W hW).trans
      (mul_le_mul_of_nonneg_left (sumTwo_mono hh hf) n0)
  have b1 := (hb3 a ha _ _ hZ₁ hZ₂).trans (mul_le_mul_of_nonneg_left
    (sumThree_mono hτ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hI₁ hI₂) n0)
  have b2 := h2 (hm (tgtField_sub_mem hφ₂ hY₂) hY₁) (hk hg₂ fun e ↦ le_refl ‖Y₁ e‖)
  have b3 := h2 (hm (tgtField_sub_mem hφ₁ hY₁) hZ₂) (hk hg₁ hI₂)
  rw [rightDers_three_eq hF hU hφ₁ hφ₂ h01 h02 ha hY₁ hY₂, mul_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add b1 ((abs_add_le _ _).trans (add_le_add b2 b3)))

/-- **THE FOURTH ORDER AT ONE LINK, BOUNDED BY THE PARTS LEFT OF THE DIRECTIONS.** -/
theorem abs_rightDers_four_le {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ₁ φ₂ φ₃ : Site4D N → M} (hφ₁ : ∀ x, φ₁ x ∈ T₀) (hφ₂ : ∀ x, φ₂ x ∈ T₀)
    (hφ₃ : ∀ x, φ₃ x ∈ T₀) {e₀ : Link4D N} (h01 : φ₁ e₀.1 = 0) (h02 : φ₂ e₀.1 = 0)
    (h03 : φ₃ e₀.1 = 0) {a : M} (ha : a ∈ T₀) {Y₁ Y₂ Y₃ : Link4D N → M}
    (hY₁ : ∀ e, Y₁ e ∈ T₀) (hY₂ : ∀ e, Y₂ e ∈ T₀) (hY₃ : ∀ e, Y₃ e ∈ T₀)
    {τ : Link4D N → Link4D N → ℝ} {σ : Link4D N → Link4D N → Link4D N → ℝ}
    (hτ : ∀ e e', 0 ≤ τ e e') (hσ : ∀ e e' e'', 0 ≤ σ e e' e'')
    (hb3 : BoundThree F T₀ U e₀ τ) (hb4 : BoundFour F T₀ U e₀ σ)
    {I₁ I₂ I₃ g₁ g₂ g₃ : Link4D N → ℝ}
    (hI₁ : ∀ e, ‖(Y₁ - covGrad U U' φ₁) e‖ ≤ I₁ e) (hI₂ : ∀ e, ‖(Y₂ - covGrad U U' φ₂) e‖ ≤ I₂ e)
    (hI₃ : ∀ e, ‖(Y₃ - covGrad U U' φ₃) e‖ ≤ I₃ e) (hg₁ : ∀ e, ‖(tgtField φ₁ - Y₁) e‖ ≤ g₁ e)
    (hg₂ : ∀ e, ‖(tgtField φ₂ - Y₂) e‖ ≤ g₂ e) (hg₃ : ∀ e, ‖(tgtField φ₃ - Y₃) e‖ ≤ g₃ e) :
    |rightDers [atLink e₀ a, Y₁, Y₂, Y₃] F U| ≤
      ‖a‖ * (sumFour σ I₁ I₂ I₃ +
        ((sumThree τ (fun e ↦ 2 * (g₃ e * ‖Y₁ e‖)) (fun e ↦ ‖Y₂ e‖) +
            sumThree τ (fun e ↦ ‖Y₁ e‖) (fun e ↦ 2 * (g₃ e * ‖Y₂ e‖))) +
          (sumThree τ (fun e ↦ 2 * (g₂ e * I₃ e)) (fun e ↦ ‖Y₁ e‖) +
            sumThree τ I₃ (fun e ↦ 2 * (g₂ e * ‖Y₁ e‖))) +
          (sumThree τ (fun e ↦ 2 * (g₁ e * I₂ e)) I₃ +
            sumThree τ I₂ (fun e ↦ 2 * (g₁ e * I₃ e))))) := by
  have n0 := norm_nonneg a
  have hZ₁ := sub_covGrad_mem hU hφ₁ hY₁
  have hZ₂ := sub_covGrad_mem hU hφ₂ hY₂
  have hZ₃ := sub_covGrad_mem hU hφ₃ hY₃
  have nn : ∀ (W : Link4D N → M) (e : Link4D N), 0 ≤ ‖W e‖ := fun W e ↦ norm_nonneg (W e)
  -- the bracket of a difference with a direction
  have hk : ∀ {c W : Link4D N → M} {g f : Link4D N → ℝ}, (∀ e, ‖c e‖ ≤ g e) →
      (∀ e, ‖W e‖ ≤ f e) → ∀ e, ‖brk c W e‖ ≤ 2 * (g e * f e) := fun {c W g f} hc hW e ↦
    (norm_brk_link_le c W e).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hc e) (hW e)
      (norm_nonneg _) ((norm_nonneg _).trans (hc e))) zero_le_two)
  have hm : ∀ {c W : Link4D N → M}, (∀ e, c e ∈ T₀) → (∀ e, W e ∈ T₀) →
      ∀ e, brk c W e ∈ T₀ := fun {c W} hc hW e ↦ hF.brk_mem (c e) (hc e) (W e) (hW e)
  have h3 : ∀ {W W' : Link4D N → M} {f g : Link4D N → ℝ}, (∀ e, W e ∈ T₀) →
      (∀ e, W' e ∈ T₀) → (∀ e, ‖W e‖ ≤ f e) → (∀ e, ‖W' e‖ ≤ g e) →
      |rightDers [atLink e₀ a, W, W'] F U| ≤ ‖a‖ * sumThree τ f g :=
    fun {W W' f g} hW hW' hf hg ↦ (hb3 a ha W W' hW hW').trans
      (mul_le_mul_of_nonneg_left (sumThree_mono hτ (nn W) (nn W') hf hg) n0)
  have c₁ := tgtField_sub_mem hφ₁ hY₁
  have c₂ := tgtField_sub_mem hφ₂ hY₂
  have c₃ := tgtField_sub_mem hφ₃ hY₃
  have b0 := (hb4 a ha _ _ _ hZ₁ hZ₂ hZ₃).trans (mul_le_mul_of_nonneg_left
    (sumFour_mono hσ (nn _) (nn _) (nn _) hI₁ hI₂ hI₃) n0)
  have b1 := h3 (hm c₃ hY₁) hY₂ (hk hg₃ fun e ↦ le_refl ‖Y₁ e‖) fun e ↦ le_refl ‖Y₂ e‖
  have b2 := h3 hY₁ (hm c₃ hY₂) (fun e ↦ le_refl ‖Y₁ e‖) (hk hg₃ fun e ↦ le_refl ‖Y₂ e‖)
  have b3 := h3 (hm c₂ hZ₃) hY₁ (hk hg₂ hI₃) fun e ↦ le_refl ‖Y₁ e‖
  have b4 := h3 hZ₃ (hm c₂ hY₁) hI₃ (hk hg₂ fun e ↦ le_refl ‖Y₁ e‖)
  have b5 := h3 (hm c₁ hZ₂) hZ₃ (hk hg₁ hI₂) hI₃
  have b6 := h3 hZ₂ (hm c₁ hZ₃) hI₂ (hk hg₁ hI₃)
  rw [rightDers_four_eq hF hU hφ₁ hφ₂ hφ₃ h01 h02 h03 ha hY₁ hY₂ hY₃]
  simp only [mul_add]
  refine (abs_add_le _ _).trans (add_le_add b0 ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2))
      ((abs_add_le _ _).trans (add_le_add b3 b4))))
    ((abs_add_le _ _).trans (add_le_add b5 b6)))))

/-! ## Section 6. The site function that is linear in the centred coordinates of a link -/

/-- **The site function that is linear in the centred coordinates from `x₀`**, with the slopes
    `y μ`. -/
def linGauge (x₀ : Site4D N) (y : Fin 4 → M) : Site4D N → M :=
  fun x ↦ ∑ μ, centredCoord ((x - x₀) μ) • y μ

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem linGauge_self (x₀ : Site4D N) (y : Fin 4 → M) : linGauge x₀ y x₀ = 0 := by
  unfold linGauge
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have h : centredCoord ((x₀ - x₀) μ) = 0 := by
    rw [sub_self]
    unfold centredCoord
    rw [Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero]
  rw [h, zero_smul]

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem linGauge_mem {T₀ : Submodule ℝ M} (x₀ : Site4D N) {y : Fin 4 → M}
    (hy : ∀ μ, y μ ∈ T₀) (x : Site4D N) : linGauge x₀ y x ∈ T₀ :=
  T₀.sum_mem fun μ _ ↦ T₀.smul_mem _ (hy μ)

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
/-- **The gradient of the linear site function** is the slope of the direction of the link, up to
    the defect of the centred coordinate at the far side of the torus. -/
theorem linGauge_shift_sub (x₀ : Site4D N) (y : Fin 4 → M) (x : Site4D N) (ν : Fin 4) :
    linGauge x₀ y (shiftSite4D x ν) - linGauge x₀ y x =
      (1 + wrapDef ((x - x₀) ν)) • y ν := by
  have hc : ∀ μ, centredCoord ((shiftSite4D x ν - x₀) μ) • y μ -
      centredCoord ((x - x₀) μ) • y μ =
        if μ = ν then (1 + wrapDef ((x - x₀) ν)) • y ν else 0 := by
    intro μ
    by_cases h : μ = ν
    · rw [ite_eq_left h, h]
      have e : (shiftSite4D x ν - x₀) ν = (x - x₀) ν + 1 := by
        rw [Pi.sub_apply, Pi.sub_apply, shift_coord_same, add_sub_right_comm]
      rw [e, centredCoord_succ_eq, ← sub_smul]
      congr 1
      ring
    · rw [ite_eq_right h]
      have e : (shiftSite4D x ν - x₀) μ = (x - x₀) μ := by
        rw [Pi.sub_apply, Pi.sub_apply, shift_coord_ne x h]
      rw [e, sub_self]
  unfold linGauge
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun μ _ ↦ hc μ, Finset.sum_ite_eq']
  exact ite_eq_left (Finset.mem_univ ν)

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem norm_linGauge_le (x₀ : Site4D N) {y : Fin 4 → M} {y₀ : ℝ} (hy : ∀ μ, ‖y μ‖ ≤ y₀)
    (x : Site4D N) : ‖linGauge x₀ y x‖ ≤ centredNorm (x - x₀) * y₀ := by
  unfold linGauge centredNorm
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hy μ) (abs_nonneg _)

/-- **The size left of a direction** after the gradient of the linear site function is taken off:
    its increment from the link of the same direction at `x₀`, plus terms with the defect of the
    centred coordinate and with the distance `ρ` of the link field from the unit. -/
def incSize (x₀ : Site4D N) (ρ : Link4D N → ℝ) (Y : Link4D N → M) (y₀ : ℝ) (e : Link4D N) : ℝ :=
  ‖Y e - Y (x₀, e.2)‖ +
    (|wrapDef ((e.1 - x₀) e.2)| + 2 * (ρ e * centredNorm (e.1 - x₀))) * y₀

/-- **The size of the linear site function at the target of a link** and of the direction. -/
def gaugeSize (x₀ : Site4D N) (Y : Link4D N → M) (y₀ : ℝ) (e : Link4D N) : ℝ :=
  (centredNorm (e.1 - x₀) + (1 + |wrapDef ((e.1 - x₀) e.2)|)) * y₀ + ‖Y e‖

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem norm_sub_conj_le {S₀ : Set M} {T₀ : Submodule ℝ M} {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') (e : Link4D N) (b : M) :
    ‖b - U' e * b * U e‖ ≤ 2 * (‖U e - 1‖ * ‖b‖) := by
  have h : b - U' e * b * U e = U' e * ((U e - 1) * b - b * (U e - 1)) := by
    have e1 : U' e * ((U e - 1) * b - b * (U e - 1)) = U' e * U e * b - U' e * b * U e := by
      noncomm_ring
    rw [e1, hU.inv_mul e, one_mul]
  rw [h]
  refine (hU.norm_left e _).trans ?_
  have h1 := norm_sub_le ((U e - 1) * b) (b * (U e - 1))
  have h2 := norm_mul_le (U e - 1) b
  have h3 := norm_mul_le b (U e - 1)
  linarith [mul_comm ‖b‖ ‖U e - 1‖]

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem centredNorm_nonneg' (z : Site4D N) : 0 ≤ centredNorm z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
/-- **What is left of a direction** when the covariant gradient of the linear site function with
    the slopes of the direction at `x₀` is taken off. -/
theorem norm_sub_covGrad_linGauge_le {S₀ : Set M} {T₀ : Submodule ℝ M} {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e)
    (x₀ : Site4D N) {Y : Link4D N → M} {y₀ : ℝ} (hy : ∀ μ, ‖Y (x₀, μ)‖ ≤ y₀) (e : Link4D N) :
    ‖(Y - covGrad U U' (linGauge x₀ fun μ ↦ Y (x₀, μ))) e‖ ≤ incSize x₀ ρ Y y₀ e := by
  set φ : Site4D N → M := linGauge x₀ fun μ ↦ Y (x₀, μ) with hφ
  have hs := linGauge_shift_sub x₀ (fun μ ↦ Y (x₀, μ)) e.1 e.2
  rw [← hφ] at hs
  have e1 : (Y - covGrad U U' φ) e =
      (Y e - Y (x₀, e.2)) - wrapDef ((e.1 - x₀) e.2) • Y (x₀, e.2) -
        (φ e.1 - U' e * φ e.1 * U e) := by
    change Y e - (φ (shiftSite4D e.1 e.2) - U' e * φ e.1 * U e) = _
    have h2 : φ (shiftSite4D e.1 e.2) =
        φ e.1 + (1 + wrapDef ((e.1 - x₀) e.2)) • Y (x₀, e.2) := by
      rw [← hs]
      abel
    rw [h2, add_smul, one_smul]
    abel
  have hy0 : 0 ≤ y₀ := (norm_nonneg _).trans (hy 0)
  have n1 : ‖wrapDef ((e.1 - x₀) e.2) • Y (x₀, e.2)‖ ≤ |wrapDef ((e.1 - x₀) e.2)| * y₀ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy e.2) (abs_nonneg _)
  have n2 : ‖φ e.1 - U' e * φ e.1 * U e‖ ≤ 2 * (ρ e * (centredNorm (e.1 - x₀) * y₀)) :=
    (norm_sub_conj_le hU e (φ e.1)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hρ e) (norm_linGauge_le x₀ hy e.1) (norm_nonneg _)
        ((norm_nonneg _).trans (hρ e))) zero_le_two)
  have n3 := norm_sub_le ((Y e - Y (x₀, e.2)) - wrapDef ((e.1 - x₀) e.2) • Y (x₀, e.2))
    (φ e.1 - U' e * φ e.1 * U e)
  have n4 := norm_sub_le (Y e - Y (x₀, e.2)) (wrapDef ((e.1 - x₀) e.2) • Y (x₀, e.2))
  rw [e1]
  unfold incSize
  have e3 : (|wrapDef ((e.1 - x₀) e.2)| + 2 * (ρ e * centredNorm (e.1 - x₀))) * y₀ =
      |wrapDef ((e.1 - x₀) e.2)| * y₀ + 2 * (ρ e * (centredNorm (e.1 - x₀) * y₀)) := by ring
  rw [e3]
  linarith

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem norm_tgtField_linGauge_sub_le (x₀ : Site4D N) {Y : Link4D N → M} {y₀ : ℝ}
    (hy : ∀ μ, ‖Y (x₀, μ)‖ ≤ y₀) (e : Link4D N) :
    ‖(tgtField (linGauge x₀ fun μ ↦ Y (x₀, μ)) - Y) e‖ ≤ gaugeSize x₀ Y y₀ e := by
  set φ : Site4D N → M := linGauge x₀ fun μ ↦ Y (x₀, μ) with hφ
  have hs := linGauge_shift_sub x₀ (fun μ ↦ Y (x₀, μ)) e.1 e.2
  rw [← hφ] at hs
  have hy0 : 0 ≤ y₀ := (norm_nonneg _).trans (hy 0)
  have h2 : φ (shiftSite4D e.1 e.2) =
      φ e.1 + (1 + wrapDef ((e.1 - x₀) e.2)) • Y (x₀, e.2) := by
    rw [← hs]
    abel
  have n1 : ‖(1 + wrapDef ((e.1 - x₀) e.2)) • Y (x₀, e.2)‖ ≤
      (1 + |wrapDef ((e.1 - x₀) e.2)|) * y₀ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h := abs_add_le (1 : ℝ) (wrapDef ((e.1 - x₀) e.2))
    rw [abs_one] at h
    exact mul_le_mul h (hy e.2) (norm_nonneg _) (by positivity)
  have n2 := norm_linGauge_le x₀ hy e.1
  rw [← hφ] at n2
  change ‖φ (shiftSite4D e.1 e.2) - Y e‖ ≤ _
  have n3 := norm_sub_le (φ (shiftSite4D e.1 e.2)) (Y e)
  have n4 := norm_add_le (φ e.1) ((1 + wrapDef ((e.1 - x₀) e.2)) • Y (x₀, e.2))
  rw [← h2] at n4
  unfold gaugeSize
  rw [add_mul]
  linarith

/-! ## Section 7. The bounds with the increments of the directions -/

/-- **THE THIRD DERIVATIVE OF A GAUGE-INVARIANT FUNCTION AT ONE LINK READS THE INCREMENTS OF THE
    DIRECTIONS.** FROM: a gauge-invariant smooth function, a link field within `ρ e` of the unit
    at the link `e`, the local bounds of the orders two and three at the link `e₀`. THEN the third
    derivative along `a` at the link, `Y₁` and `Y₂` is at most `‖a‖` times the sum with the
    weights of the third order of the INCREMENTS of `Y₁` and `Y₂` from the link, plus sums with
    the weights of the SECOND order. -/
theorem abs_rightDers_three_le_increments {F : (Link4D N → M) → ℝ} {S₀ : Set M}
    {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e)
    {e₀ : Link4D N} {a : M} (ha : a ∈ T₀) {Y₁ Y₂ : Link4D N → M} (hY₁ : ∀ e, Y₁ e ∈ T₀)
    (hY₂ : ∀ e, Y₂ e ∈ T₀) {h : Link4D N → ℝ} {τ : Link4D N → Link4D N → ℝ}
    (hh : ∀ e, 0 ≤ h e) (hτ : ∀ e e', 0 ≤ τ e e') (hb2 : BoundTwo F T₀ U e₀ h)
    (hb3 : BoundThree F T₀ U e₀ τ) {y₁ y₂ : ℝ} (hy₁ : ∀ μ, ‖Y₁ (e₀.1, μ)‖ ≤ y₁)
    (hy₂ : ∀ μ, ‖Y₂ (e₀.1, μ)‖ ≤ y₂) :
    |rightDers [atLink e₀ a, Y₁, Y₂] F U| ≤
      ‖a‖ * (sumThree τ (incSize e₀.1 ρ Y₁ y₁) (incSize e₀.1 ρ Y₂ y₂) +
        (sumTwo h (fun e ↦ 2 * (gaugeSize e₀.1 Y₂ y₂ e * ‖Y₁ e‖)) +
          sumTwo h fun e ↦ 2 * (gaugeSize e₀.1 Y₁ y₁ e * incSize e₀.1 ρ Y₂ y₂ e))) :=
  abs_rightDers_three_le hF hU (linGauge_mem e₀.1 fun μ ↦ hY₁ (e₀.1, μ))
    (linGauge_mem e₀.1 fun μ ↦ hY₂ (e₀.1, μ)) (linGauge_self _ _) (linGauge_self _ _) ha hY₁ hY₂
    hh hτ hb2 hb3 (norm_sub_covGrad_linGauge_le hU hρ e₀.1 hy₁)
    (norm_sub_covGrad_linGauge_le hU hρ e₀.1 hy₂) (norm_tgtField_linGauge_sub_le e₀.1 hy₁)
    (norm_tgtField_linGauge_sub_le e₀.1 hy₂)

/-- **THE FOURTH DERIVATIVE OF A GAUGE-INVARIANT FUNCTION AT ONE LINK READS THE INCREMENTS OF THE
    DIRECTIONS**, up to sums with the weights of the THIRD order. -/
theorem abs_rightDers_four_le_increments {F : (Link4D N → M) → ℝ} {S₀ : Set M}
    {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e)
    {e₀ : Link4D N} {a : M} (ha : a ∈ T₀) {Y₁ Y₂ Y₃ : Link4D N → M} (hY₁ : ∀ e, Y₁ e ∈ T₀)
    (hY₂ : ∀ e, Y₂ e ∈ T₀) (hY₃ : ∀ e, Y₃ e ∈ T₀) {τ : Link4D N → Link4D N → ℝ}
    {σ : Link4D N → Link4D N → Link4D N → ℝ} (hτ : ∀ e e', 0 ≤ τ e e')
    (hσ : ∀ e e' e'', 0 ≤ σ e e' e'') (hb3 : BoundThree F T₀ U e₀ τ)
    (hb4 : BoundFour F T₀ U e₀ σ) {y₁ y₂ y₃ : ℝ} (hy₁ : ∀ μ, ‖Y₁ (e₀.1, μ)‖ ≤ y₁)
    (hy₂ : ∀ μ, ‖Y₂ (e₀.1, μ)‖ ≤ y₂) (hy₃ : ∀ μ, ‖Y₃ (e₀.1, μ)‖ ≤ y₃) :
    |rightDers [atLink e₀ a, Y₁, Y₂, Y₃] F U| ≤
      ‖a‖ * (sumFour σ (incSize e₀.1 ρ Y₁ y₁) (incSize e₀.1 ρ Y₂ y₂) (incSize e₀.1 ρ Y₃ y₃) +
        ((sumThree τ (fun e ↦ 2 * (gaugeSize e₀.1 Y₃ y₃ e * ‖Y₁ e‖)) (fun e ↦ ‖Y₂ e‖) +
            sumThree τ (fun e ↦ ‖Y₁ e‖) (fun e ↦ 2 * (gaugeSize e₀.1 Y₃ y₃ e * ‖Y₂ e‖))) +
          (sumThree τ (fun e ↦ 2 * (gaugeSize e₀.1 Y₂ y₂ e * incSize e₀.1 ρ Y₃ y₃ e))
              (fun e ↦ ‖Y₁ e‖) +
            sumThree τ (incSize e₀.1 ρ Y₃ y₃)
              (fun e ↦ 2 * (gaugeSize e₀.1 Y₂ y₂ e * ‖Y₁ e‖))) +
          (sumThree τ (fun e ↦ 2 * (gaugeSize e₀.1 Y₁ y₁ e * incSize e₀.1 ρ Y₂ y₂ e))
              (incSize e₀.1 ρ Y₃ y₃) +
            sumThree τ (incSize e₀.1 ρ Y₂ y₂)
              (fun e ↦ 2 * (gaugeSize e₀.1 Y₁ y₁ e * incSize e₀.1 ρ Y₃ y₃ e))))) :=
  abs_rightDers_four_le hF hU (linGauge_mem e₀.1 fun μ ↦ hY₁ (e₀.1, μ))
    (linGauge_mem e₀.1 fun μ ↦ hY₂ (e₀.1, μ)) (linGauge_mem e₀.1 fun μ ↦ hY₃ (e₀.1, μ))
    (linGauge_self _ _) (linGauge_self _ _) (linGauge_self _ _) ha hY₁ hY₂ hY₃ hτ hσ hb3 hb4
    (norm_sub_covGrad_linGauge_le hU hρ e₀.1 hy₁) (norm_sub_covGrad_linGauge_le hU hρ e₀.1 hy₂)
    (norm_sub_covGrad_linGauge_le hU hρ e₀.1 hy₃) (norm_tgtField_linGauge_sub_le e₀.1 hy₁)
    (norm_tgtField_linGauge_sub_le e₀.1 hy₂) (norm_tgtField_linGauge_sub_le e₀.1 hy₃)

end LinkFields

end

end Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
