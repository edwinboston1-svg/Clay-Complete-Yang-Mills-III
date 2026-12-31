/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
/-!
# The identity of a gauge-invariant function at every order of its derivatives along right moves

Namespace
`Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`latticeGrad4D` (`GaugeFormSchurComplementAndTrilinearCochainBlockStep4D`); `Site4D`, `Link4D`,
`shiftSite4D` (the frame of the library).

## What it proves

In a normed algebra the derivative of `F` along the right move of `X` is, at `U`, the derivative
in the direction `U X` (`rightDer X F`); along the left move of `L` it is the derivative in the
direction `L U` (`leftDer L F`); `rightDers l F` is the iterated derivative along a list, the
head of the list applied last; `brk X Z = X Z - Z X`.

1. `linDer_linDer`, `linDer_comm_sub`: two derivatives along linear fields of directions, and
   their commutator. `rightDer_comm`: exchanging two right moves adds the derivative along
   `brk X Z`. `rightDer_leftDer`: A RIGHT MOVE AND A LEFT MOVE COMMUTE.
2. `hasDerivAt_rightMove`, `iteratedDeriv_rightMove`: the derivatives of every order of
   `r ↦ F (U exp (r X))` are the iterated derivatives along the right move of `X`.
3. `rightDers_rightDer_eq_leftDer`: if on a set that is stable under the right moves of the
   directions the derivative along the right move of `R` is the one along the left move of `L`,
   then so are all the iterated derivatives. `rightDers_append_sub_eq_brkDers`: THE IDENTITY AT
   EVERY ORDER: with `L U = U ψ`, the iterated derivative along a list with `R - ψ` applied first
   is the SUM OVER THE ENTRIES OF THE LIST of the iterated derivatives in which the entry `X` is
   replaced by `brk ψ X`. The orders two and three: `rightDer_rightDer_sub`,
   `rightDer_rightDer_rightDer_sub`.
4. `symCubic F U X Y Z`: the derivative along `X` of the symmetrised second derivative along `Y`
   and `Z`; on one direction it is the third derivative. `symCubic_sub`: with `R - ψ` in the
   second place it is `∂_{brk ψ X} ∂_Z F + ∂_X ∂_{brk ((ψ + R)/2) Z} F`.
5. For a smooth function of the link fields that does not change under the gauge changes
   (`GaugeInvariantOn`), AT EVERY LINK FIELD with values in the group:
   `rightDers_append_tgt_sub_eq_brkDers` (`R` the values of the site function `φ` at the targets
   of the links, `ψ` its values at the sources carried through the link); at the unit field
   `rightDers_append_latticeGrad4D`, `rightDer_latticeGrad4D`, `symCubic_latticeGrad4D`: with
   `H` the second derivative at the unit field,

       T (X, D φ, Z) = H ([φ (source), X], Z) + H (X, [(φ (source) + φ (target)) / 2, Z]);

   `rightDer_one_eq_zero`: the unit field is a point at rest when every direction is a
   combination of brackets.
6. `rightDers_move_eq`, `symCubic_move_eq`, `rightDers_gauge_eq`: the derivatives of every order
   at a gauge-moved field are those at the field, along the directions moved at the targets.

## The row

On file before this module, read on 2026-12-25. Root 1408 (sections 1 to 8): the first order,
at the gauge change of one site by a one-parameter subgroup. Roots 1048, 1050, 1059: the second
order at the unit field along ONE one-parameter subgroup (the kernel is null on gradients, at
every depth of the ladder). Root 1280 (with its proofs): iterated derivatives along lists of
constant directions in a normed space. Root 995: the derivatives of an integral along a right
move of the links. Root 2680: the derivatives up to the fourth order of minus the logarithm of
an integral along a lift. Here the directions are those of right moves, their order counts, the
identity holds at every order, at every link field, for a site function with any values in the
set of directions, and gives the bracket terms.

## The constants at the values the hypotheses force

The statements are identities; the only numbers are the `1/2` of the symmetrised form and of the
mean of the two end values. The order of the terms was read by hand on a second road: the third
derivative of `(r, w, z) ↦ F (exp (r L) exp (w W) exp (z Z) exp (- r R))`.

## The controls

`φ` a constant `c`: `D φ = 0`, and the third order reads `0 = H ([c, X], Z) + H (X, [c, Z])`, the
invariance of `H` under the global change. A commutative algebra: `brk = 0`, and every iterated
derivative with a gradient applied first is zero. An empty list: `∂_{R - ψ} F = 0`, the first
order. `g = 1` in 6: both sides are the same.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the text
(E2). The third derivative of minus the logarithm of the weight of a level, read on the lift of
a coarse direction through several levels, is bounded with the increments of the lift in the
place of its size: at each link the gradient of a site function is taken off the direction, and
the identity of this module carries the terms with that gradient to the second derivative. With
root 2680 it bounds the third derivative of the weight of the next level by a small multiple of
that of the level plus a multiple of the second, so that the bounds of the class of weights hold
at every level. For the chart modulus of the weight of every level (the ingredient (iii-a) of
root 845; parts (d1), (d2) of the rung theorem, the plan of the seven statements, section 3),
the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`linDer`; `rightField`; `leftField`; `brk`; `rightDer`; `leftDer`; `rightDers`; `brkDers`;
`RightStable`; `symCubic`; `srcField`; `tgtField`; `gaugeExp`; `GaugeInvariantOn`; `moveMap`;
`rightDer_comm`; `rightDer_leftDer`; `hasDerivAt_rightMove`; `iteratedDeriv_rightMove`;
`iteratedDeriv_linkMove`; `rightDers_rightDer_eq_leftDer`; `rightDers_cons_eq`;
`rightDers_append_sub_eq_brkDers`; `rightDer_rightDer_sub`; `rightDer_rightDer_rightDer_sub`;
`symCubic_sub`; `rightDer_tgtField_eq_leftDer_srcField`; `rightDers_append_tgt_sub_eq_brkDers`;
`rightDers_append_latticeGrad4D`; `rightDer_latticeGrad4D`; `symCubic_latticeGrad4D`;
`rightDer_one_eq_zero`; `rightDers_move_eq`; `symCubic_move_eq`; `rightDers_gauge_eq`.

## The domain of the statements

Sections 1 to 5, 7: every real normed algebra (complete where the exponential is used), every
function smooth on it, every set stable under the right moves of the directions. The link
fields: every four-dimensional torus with nonzero sides, every complete real normed algebra for
the values (the square matrices with a submultiplicative norm among them), every set `S₀` of
values and `T₀` of directions with `u exp (t a)` in `S₀` for `u` in `S₀` and `a` in `T₀`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D

noncomputable section

open Set
open scoped ContDiff
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)

/-! ## Section 1. The derivative along a linear field of directions -/

section LinearFields

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- **The derivative of a function along the linear field of directions `V ↦ M V`.** -/
def linDer (M : A →L[ℝ] A) (F : A → ℝ) (U : A) : ℝ := fderiv ℝ F U (M U)

theorem hasFDerivAt_of_smooth {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (U : A) :
    HasFDerivAt F (fderiv ℝ F U) U :=
  ((hF.differentiable (by simp)) U).hasFDerivAt

/-- The derivative of a smooth function along a linear field is smooth. -/
theorem contDiff_linDer {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (M : A →L[ℝ] A) :
    ContDiff ℝ ∞ (linDer M F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply M.contDiff

/-- **Two derivatives along linear fields**: the first derivative at the image of the field
    under the other one, plus the second derivative at the two fields. -/
theorem linDer_linDer {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (M K : A →L[ℝ] A) (U : A) :
    linDer M (linDer K F) U =
      fderiv ℝ F U (K (M U)) + fderiv ℝ (fderiv ℝ F) U (M U) (K U) := by
  have h1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) U) U :=
    (((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) U).hasFDerivAt
  have h2 : HasFDerivAt (fun V ↦ fderiv ℝ F V (K V))
      ((fderiv ℝ F U).comp K + (fderiv ℝ (fderiv ℝ F) U).flip (K U)) U :=
    h1.clm_apply K.hasFDerivAt
  change fderiv ℝ (fun V ↦ fderiv ℝ F V (K V)) U (M U) = _
  rw [h2.fderiv]
  rfl

/-- **The commutator of two derivatives along linear fields** is the derivative along the
    commutator of the fields. -/
theorem linDer_comm_sub {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (M K : A →L[ℝ] A) (U : A) :
    linDer M (linDer K F) U - linDer K (linDer M F) U =
      linDer (K.comp M - M.comp K) F U := by
  have hs : fderiv ℝ (fderiv ℝ F) U (M U) (K U) = fderiv ℝ (fderiv ℝ F) U (K U) (M U) :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (M U) (K U)
  rw [linDer_linDer hF, linDer_linDer hF, hs]
  change _ = fderiv ℝ F U (K (M U) - M (K U))
  rw [map_sub]
  ring

theorem linDer_add_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (M : A →L[ℝ] A) (U : A) :
    linDer M (fun V ↦ F V + H V) U = linDer M F U + linDer M H U := by
  have h : HasFDerivAt (fun V ↦ F V + H V) (fderiv ℝ F U + fderiv ℝ H U) U :=
    (hasFDerivAt_of_smooth hF U).add (hasFDerivAt_of_smooth hH U)
  change fderiv ℝ (fun V ↦ F V + H V) U (M U) = _
  rw [h.fderiv]
  rfl

theorem linDer_sub_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (M : A →L[ℝ] A) (U : A) :
    linDer M (fun V ↦ F V - H V) U = linDer M F U - linDer M H U := by
  have h : HasFDerivAt (fun V ↦ F V - H V) (fderiv ℝ F U - fderiv ℝ H U) U :=
    (hasFDerivAt_of_smooth hF U).sub (hasFDerivAt_of_smooth hH U)
  change fderiv ℝ (fun V ↦ F V - H V) U (M U) = _
  rw [h.fderiv]
  rfl

theorem linDer_const_mul_fun {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ) (M : A →L[ℝ] A)
    (U : A) : linDer M (fun V ↦ c * F V) U = c * linDer M F U := by
  have h : HasFDerivAt (fun V ↦ c * F V) (c • fderiv ℝ F U) U :=
    (hasFDerivAt_of_smooth hF U).const_mul c
  change fderiv ℝ (fun V ↦ c * F V) U (M U) = _
  rw [h.fderiv]
  rfl

theorem linDer_zero_fun (M : A →L[ℝ] A) (U : A) : linDer M (fun _ ↦ (0 : ℝ)) U = 0 := by
  have h : HasFDerivAt (fun _ : A ↦ (0 : ℝ)) (0 : A →L[ℝ] ℝ) U := hasFDerivAt_const (0 : ℝ) U
  change fderiv ℝ (fun _ : A ↦ (0 : ℝ)) U (M U) = 0
  rw [h.fderiv]
  rfl

end LinearFields

/-! ## Section 2. Right moves and left moves in a normed algebra -/

section Moves

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The linear field `V ↦ V X` of the right move of `X`. -/
def rightField (X : A) : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip X

/-- The linear field `V ↦ L V` of the left move of `L`. -/
def leftField (L : A) : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A L

/-- The bracket `X Z - Z X`. -/
def brk (X Z : A) : A := X * Z - Z * X

/-- **The derivative of a function along the right move of `X`**: at `U` the derivative in the
    direction `U X`. -/
def rightDer (X : A) (F : A → ℝ) : A → ℝ := linDer (rightField X) F

/-- **The derivative of a function along the left move of `L`**: at `U` the derivative in the
    direction `L U`. -/
def leftDer (L : A) (F : A → ℝ) : A → ℝ := linDer (leftField L) F

theorem rightDer_apply (X : A) (F : A → ℝ) (U : A) :
    rightDer X F U = fderiv ℝ F U (U * X) := rfl

theorem leftDer_apply (L : A) (F : A → ℝ) (U : A) :
    leftDer L F U = fderiv ℝ F U (L * U) := rfl

theorem contDiff_rightDer {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (X : A) :
    ContDiff ℝ ∞ (rightDer X F) := contDiff_linDer hF _

theorem contDiff_leftDer {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (L : A) :
    ContDiff ℝ ∞ (leftDer L F) := contDiff_linDer hF _

/-- **Two right moves**: exchanging two derivatives along right moves adds the derivative along
    the bracket. -/
theorem rightDer_comm {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (X Z U : A) :
    rightDer X (rightDer Z F) U = rightDer Z (rightDer X F) U + rightDer (brk X Z) F U := by
  have h := linDer_comm_sub hF (rightField X) (rightField Z) U
  have e : (rightField Z).comp (rightField X) - (rightField X).comp (rightField Z) =
      rightField (brk X Z) := by
    ext V
    change V * X * Z - V * Z * X = V * (X * Z - Z * X)
    rw [mul_sub, mul_assoc, mul_assoc]
  rw [e] at h
  change linDer _ (linDer _ F) U = linDer _ (linDer _ F) U + linDer _ F U
  linarith

/-- **A right move and a left move**: the two derivatives commute. -/
theorem rightDer_leftDer {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (X L U : A) :
    rightDer X (leftDer L F) U = leftDer L (rightDer X F) U := by
  have h := linDer_comm_sub hF (rightField X) (leftField L) U
  have e : (leftField L).comp (rightField X) - (rightField X).comp (leftField L) = 0 := by
    ext V
    change L * (V * X) - L * V * X = 0
    rw [mul_assoc, sub_self]
  have h0 : linDer (0 : A →L[ℝ] A) F U = 0 := map_zero (fderiv ℝ F U)
  rw [e, h0] at h
  exact sub_eq_zero.mp h

theorem rightDer_add_dir (X Z : A) (F : A → ℝ) (U : A) :
    rightDer (X + Z) F U = rightDer X F U + rightDer Z F U := by
  rw [rightDer_apply, mul_add, map_add]
  rfl

theorem rightDer_sub_dir (X Z : A) (F : A → ℝ) (U : A) :
    rightDer (X - Z) F U = rightDer X F U - rightDer Z F U := by
  rw [rightDer_apply, mul_sub, map_sub]
  rfl

theorem rightDer_smul_dir (c : ℝ) (X : A) (F : A → ℝ) (U : A) :
    rightDer (c • X) F U = c * rightDer X F U := by
  rw [rightDer_apply, mul_smul_comm, map_smul]
  rfl

theorem rightDer_zero_dir (F : A → ℝ) (U : A) : rightDer (0 : A) F U = 0 := by
  rw [rightDer_apply, mul_zero, map_zero]

theorem rightDer_sum_dir {ι : Type*} (s : Finset ι) (X : ι → A) (F : A → ℝ) (U : A) :
    rightDer (∑ i ∈ s, X i) F U = ∑ i ∈ s, rightDer (X i) F U := by
  rw [rightDer_apply, Finset.mul_sum, map_sum]
  rfl

/-- **The iterated derivative along the right moves of a list**, the head of the list applied
    last. -/
def rightDers (l : List A) (F : A → ℝ) : A → ℝ := l.foldr rightDer F

theorem rightDers_nil (F : A → ℝ) : rightDers ([] : List A) F = F := rfl

theorem rightDers_cons (X : A) (l : List A) (F : A → ℝ) :
    rightDers (X :: l) F = rightDer X (rightDers l F) := rfl

theorem rightDers_append (l₁ l₂ : List A) (F : A → ℝ) :
    rightDers (l₁ ++ l₂) F = rightDers l₁ (rightDers l₂ F) := by
  unfold rightDers
  rw [List.foldr_append]

theorem contDiff_rightDers {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (l : List A) :
    ContDiff ℝ ∞ (rightDers l F) := by
  induction l with
  | nil => exact hF
  | cons X l ih => exact contDiff_rightDer ih X

theorem rightDers_sub_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (l : List A) :
    rightDers l (fun V ↦ F V - H V) = fun V ↦ rightDers l F V - rightDers l H V := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext V
    rw [rightDers_cons, ih]
    exact linDer_sub_fun (contDiff_rightDers hF l) (contDiff_rightDers hH l) _ V

/-! ## Section 3. The derivatives along the exponentials of a direction -/

variable [CompleteSpace A]

theorem hasDerivAt_mul_exp (U X : A) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ U * NormedSpace.exp (r • X)) (U * NormedSpace.exp (t • X) * X)
      t := by
  have h := (hasDerivAt_exp_smul_const X t).const_mul U
  rwa [← mul_assoc] at h

/-- **The derivative of a smooth function along the curve `r ↦ U exp (r X)`** is its derivative
    along the right move of `X`, at every time. -/
theorem hasDerivAt_rightMove {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (U X : A) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ F (U * NormedSpace.exp (r • X)))
      (rightDer X F (U * NormedSpace.exp (t • X))) t :=
  (hasFDerivAt_of_smooth hF (U * NormedSpace.exp (t • X))).comp_hasDerivAt t
    (hasDerivAt_mul_exp U X t)

/-- **The derivatives of every order along the curve `r ↦ U exp (r X)`** are the iterated
    derivatives along the right move of `X`. -/
theorem iteratedDeriv_rightMove {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (U X : A) (k : ℕ) :
    iteratedDeriv k (fun r : ℝ ↦ F (U * NormedSpace.exp (r • X))) =
      fun t ↦ rightDers (List.replicate k X) F (U * NormedSpace.exp (t • X)) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [List.replicate_succ, rightDers_cons]
    exact (hasDerivAt_rightMove (contDiff_rightDers hF (List.replicate k X)) U X t).deriv

/-! ## Section 4. A function that does not change under a left and a right move together -/

/-- **The set `S` is stable under the right moves of the directions of `T`.** -/
def RightStable (S T : Set A) : Prop :=
  ∀ U ∈ S, ∀ X ∈ T, ∀ t : ℝ, U * NormedSpace.exp (t • X) ∈ S

/-- A smooth function that vanishes on a stable set has there the derivative zero along the
    right moves of the set of directions. -/
theorem rightDer_eq_zero_of_zero_on {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ U ∈ S, F U = 0) {X : A} (hX : X ∈ T) {U : A}
    (hU : U ∈ S) : rightDer X F U = 0 := by
  have h := hasDerivAt_rightMove hF U X 0
  have hc : (fun r : ℝ ↦ F (U * NormedSpace.exp (r • X))) = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ h0 _ (hS U hU X hX r)
  rw [hc, zero_smul, NormedSpace.exp_zero, mul_one] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- **THE IDENTITY AT EVERY ORDER, FIRST FORM.** FROM: on a stable set the derivative along the
    right move of `R` is the derivative along the left move of `L`. THEN for every list of
    directions of the set the iterated derivative with `R` applied first is the derivative along
    the left move of `L` of the iterated derivative. -/
theorem rightDers_rightDer_eq_leftDer {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {L R : A} (h1 : ∀ U ∈ S, rightDer R F U = leftDer L F U)
    (l : List A) (hl : ∀ X ∈ l, X ∈ T) :
    ∀ U ∈ S, rightDers l (rightDer R F) U = leftDer L (rightDers l F) U := by
  induction l with
  | nil => exact h1
  | cons X l ih =>
    intro U hU
    have ih' := ih fun Z hZ ↦ hl Z (List.mem_cons_of_mem X hZ)
    have hA : ContDiff ℝ ∞ (rightDers l (rightDer R F)) :=
      contDiff_rightDers (contDiff_rightDer hF R) l
    have hB : ContDiff ℝ ∞ (leftDer L (rightDers l F)) :=
      contDiff_leftDer (contDiff_rightDers hF l) L
    have h : rightDer X (fun V ↦ rightDers l (rightDer R F) V - leftDer L (rightDers l F) V)
        U = 0 :=
      rightDer_eq_zero_of_zero_on hS (hA.sub hB) (fun V hV ↦ sub_eq_zero.mpr (ih' V hV))
        (hl X List.mem_cons_self) hU
    have h2 : rightDer X (rightDers l (rightDer R F)) U -
        rightDer X (leftDer L (rightDers l F)) U = 0 :=
      (linDer_sub_fun hA hB _ U).symm.trans h
    rw [rightDers_cons, rightDers_cons, ← rightDer_leftDer (contDiff_rightDers hF l)]
    exact sub_eq_zero.mp h2

omit [CompleteSpace A] in
/-- At a point where `L U = U ψ` the left move of `L` is the right move of `ψ`. -/
theorem leftDer_eq_rightDer_of_mul_eq {L ψ U : A} (h : L * U = U * ψ) (F : A → ℝ) :
    leftDer L F U = rightDer ψ F U := by
  rw [leftDer_apply, rightDer_apply, h]

/-- **The sum over the entries of a list of the iterated derivatives in which the entry is
    replaced by its bracket with `ψ`.** -/
def brkDers (ψ : A) : List A → (A → ℝ) → A → ℝ
  | [], _ => fun _ ↦ 0
  | X :: l, F => fun U ↦ rightDers (brk ψ X :: l) F U + rightDer X (brkDers ψ l F) U

omit [CompleteSpace A] in
theorem brkDers_nil (ψ : A) (F : A → ℝ) : brkDers ψ [] F = fun _ ↦ (0 : ℝ) := rfl

omit [CompleteSpace A] in
theorem brkDers_cons (ψ X : A) (l : List A) (F : A → ℝ) :
    brkDers ψ (X :: l) F =
      fun U ↦ rightDers (brk ψ X :: l) F U + rightDer X (brkDers ψ l F) U := rfl

omit [CompleteSpace A] in
theorem brkDers_singleton (ψ X : A) (F : A → ℝ) :
    brkDers ψ [X] F = rightDer (brk ψ X) F := by
  funext U
  change rightDer (brk ψ X) F U + linDer (rightField X) (fun _ ↦ (0 : ℝ)) U = _
  rw [linDer_zero_fun, add_zero]

omit [CompleteSpace A] in
theorem contDiff_brkDers {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (ψ : A) (l : List A) :
    ContDiff ℝ ∞ (brkDers ψ l F) := by
  induction l with
  | nil => exact contDiff_const
  | cons X l ih => exact (contDiff_rightDers hF (brk ψ X :: l)).add (contDiff_rightDer ih X)

omit [CompleteSpace A] in
/-- **A derivative carried through a list**: applied last it is the same derivative applied
    first, plus the sum of the brackets. -/
theorem rightDers_cons_eq {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (ψ : A) (l : List A) :
    rightDers (ψ :: l) F = fun U ↦ rightDers (l ++ [ψ]) F U + brkDers ψ l F U := by
  induction l with
  | nil =>
    funext U
    rw [brkDers_nil]
    exact (add_zero _).symm
  | cons X l ih =>
    funext U
    have hG := contDiff_rightDers hF l
    have h1 := contDiff_rightDers hF (l ++ [ψ])
    have h2 := contDiff_brkDers hF ψ l
    have e : rightDer ψ (rightDers l F) =
        fun V ↦ rightDers (l ++ [ψ]) F V + brkDers ψ l F V := ih
    have e2 : rightDer X (fun V ↦ rightDers (l ++ [ψ]) F V + brkDers ψ l F V) U =
        rightDer X (rightDers (l ++ [ψ]) F) U + rightDer X (brkDers ψ l F) U :=
      linDer_add_fun h1 h2 _ U
    change rightDer ψ (rightDer X (rightDers l F)) U =
      rightDer X (rightDers (l ++ [ψ]) F) U +
        (rightDer (brk ψ X) (rightDers l F) U + rightDer X (brkDers ψ l F) U)
    rw [rightDer_comm hG ψ X U, e, e2]
    ring

/-- **THE IDENTITY AT EVERY ORDER.** FROM: on a stable set `S` the derivative of `F` along the
    right move of `R` is its derivative along the left move of `L`; `U` in `S` with
    `L U = U ψ`. THEN for every list of directions of the set the iterated derivative with
    `R - ψ` applied first is the sum over the entries of the list of the iterated derivatives
    in which the entry is replaced by its bracket with `ψ`. -/
theorem rightDers_append_sub_eq_brkDers {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {L R : A} (h1 : ∀ U ∈ S, rightDer R F U = leftDer L F U)
    {U ψ : A} (hU : U ∈ S) (hψ : L * U = U * ψ) (l : List A) (hl : ∀ X ∈ l, X ∈ T) :
    rightDers (l ++ [R - ψ]) F U = brkDers ψ l F U := by
  have hW : rightDers l (rightDer R F) U = rightDer ψ (rightDers l F) U :=
    (rightDers_rightDer_eq_leftDer hS hF h1 l hl U hU).trans
      (leftDer_eq_rightDer_of_mul_eq hψ _)
  have hc : rightDer ψ (rightDers l F) U =
      rightDers l (rightDer ψ F) U + brkDers ψ l F U := by
    have h := congrFun (rightDers_cons_eq hF ψ l) U
    rw [rightDers_append] at h
    exact h
  have hs : rightDer (R - ψ) F = fun V ↦ rightDer R F V - rightDer ψ F V :=
    funext fun V ↦ rightDer_sub_dir R ψ F V
  have hd : rightDers l (rightDer (R - ψ) F) U =
      rightDers l (rightDer R F) U - rightDers l (rightDer ψ F) U := by
    rw [hs]
    exact congrFun (rightDers_sub_fun (contDiff_rightDer hF R) (contDiff_rightDer hF ψ) l) U
  rw [rightDers_append]
  change rightDers l (rightDer (R - ψ) F) U = _
  linarith

/-! ## Section 5. The orders one, two and three, and the symmetrised cubic form -/

/-- **The second order.** -/
theorem rightDer_rightDer_sub {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {L R : A} (h1 : ∀ U ∈ S, rightDer R F U = leftDer L F U)
    {U ψ : A} (hU : U ∈ S) (hψ : L * U = U * ψ) {X : A} (hX : X ∈ T) :
    rightDer X (rightDer (R - ψ) F) U = rightDer (brk ψ X) F U := by
  have h := rightDers_append_sub_eq_brkDers hS hF h1 hU hψ [X] fun Z hZ ↦ by
    rw [List.mem_singleton.mp hZ]
    exact hX
  rw [brkDers_singleton] at h
  exact h

/-- **The third order.** -/
theorem rightDer_rightDer_rightDer_sub {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {L R : A} (h1 : ∀ U ∈ S, rightDer R F U = leftDer L F U)
    {U ψ : A} (hU : U ∈ S) (hψ : L * U = U * ψ) {X Z : A} (hX : X ∈ T) (hZ : Z ∈ T) :
    rightDer X (rightDer Z (rightDer (R - ψ) F)) U =
      rightDer (brk ψ X) (rightDer Z F) U + rightDer X (rightDer (brk ψ Z) F) U := by
  have h := rightDers_append_sub_eq_brkDers hS hF h1 hU hψ [X, Z] fun W hW ↦ by
    rcases List.mem_cons.mp hW with h | h
    · rw [h]
      exact hX
    · rw [List.mem_singleton.mp h]
      exact hZ
  rw [brkDers_cons, brkDers_singleton] at h
  exact h

/-- **The cubic form of a function at a point**: the derivative along `X` of the symmetrised
    second derivative along `Y` and `Z`. -/
def symCubic (F : A → ℝ) (U X Y Z : A) : ℝ :=
  1 / 2 * (rightDer X (rightDer Y (rightDer Z F)) U + rightDer X (rightDer Z (rightDer Y F)) U)

omit [CompleteSpace A] in
theorem symCubic_comm (F : A → ℝ) (U X Y Z : A) :
    symCubic F U X Y Z = symCubic F U X Z Y := by
  unfold symCubic
  rw [add_comm]

omit [CompleteSpace A] in
/-- On one direction the cubic form is the third derivative. -/
theorem symCubic_diag (F : A → ℝ) (U Y : A) :
    symCubic F U Y Y Y = rightDers [Y, Y, Y] F U := by
  change 1 / 2 * (rightDer Y (rightDer Y (rightDer Y F)) U +
    rightDer Y (rightDer Y (rightDer Y F)) U) = rightDer Y (rightDer Y (rightDer Y F)) U
  ring

/-- **THE CUBIC FORM AT THE DIRECTION `R - ψ`**: two second derivatives, one with the bracket of
    `ψ` with the outer direction, one with the bracket of the mean of `ψ` and `R` with the inner
    direction. -/
theorem symCubic_sub {S T : Set A} (hS : RightStable S T) {F : A → ℝ} (hF : ContDiff ℝ ∞ F)
    {L R : A} (h1 : ∀ U ∈ S, rightDer R F U = leftDer L F U) {U ψ : A} (hU : U ∈ S)
    (hψ : L * U = U * ψ) {X Z : A} (hX : X ∈ T) (hZ : Z ∈ T) :
    symCubic F U X (R - ψ) Z =
      rightDer (brk ψ X) (rightDer Z F) U +
        rightDer X (rightDer (brk ((1 / 2 : ℝ) • (ψ + R)) Z) F) U := by
  have h3 := rightDer_rightDer_rightDer_sub hS hF h1 hU hψ hX hZ
  have hC : ContDiff ℝ ∞ (rightDer Z (rightDer (R - ψ) F)) :=
    contDiff_rightDer (contDiff_rightDer hF _) _
  have hB : ContDiff ℝ ∞ (rightDer (brk (R - ψ) Z) F) := contDiff_rightDer hF _
  have hP : ContDiff ℝ ∞ (rightDer (brk ψ Z) F) := contDiff_rightDer hF _
  have e1 : rightDer (R - ψ) (rightDer Z F) =
      fun V ↦ rightDer Z (rightDer (R - ψ) F) V + rightDer (brk (R - ψ) Z) F V :=
    funext fun V ↦ rightDer_comm hF (R - ψ) Z V
  have e2 : rightDer X (rightDer (R - ψ) (rightDer Z F)) U =
      rightDer X (rightDer Z (rightDer (R - ψ) F)) U +
        rightDer X (rightDer (brk (R - ψ) Z) F) U := by
    rw [e1]
    exact linDer_add_fun hC hB _ U
  have hb : brk ((1 / 2 : ℝ) • (ψ + R)) Z = brk ψ Z + (1 / 2 : ℝ) • brk (R - ψ) Z := by
    unfold brk
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : ψ * Z - Z * ψ = (1 / 2 : ℝ) • ((ψ * Z - Z * ψ) + (ψ * Z - Z * ψ)) := by
      rw [← two_smul ℝ (ψ * Z - Z * ψ), smul_smul]
      norm_num
    rw [h2, ← smul_add]
    congr 1
    noncomm_ring
  have e3 : rightDer (brk ((1 / 2 : ℝ) • (ψ + R)) Z) F =
      fun V ↦ rightDer (brk ψ Z) F V + 1 / 2 * rightDer (brk (R - ψ) Z) F V := by
    funext V
    rw [hb, rightDer_add_dir, rightDer_smul_dir]
  have e4 : rightDer X (rightDer (brk ((1 / 2 : ℝ) • (ψ + R)) Z) F) U =
      rightDer X (rightDer (brk ψ Z) F) U +
        1 / 2 * rightDer X (rightDer (brk (R - ψ) Z) F) U := by
    rw [e3]
    have a1 : rightDer X (fun V ↦ rightDer (brk ψ Z) F V +
        1 / 2 * rightDer (brk (R - ψ) Z) F V) U =
        rightDer X (rightDer (brk ψ Z) F) U +
          rightDer X (fun V ↦ 1 / 2 * rightDer (brk (R - ψ) Z) F V) U :=
      linDer_add_fun hP (contDiff_const.mul hB) _ U
    have a2 : rightDer X (fun V ↦ 1 / 2 * rightDer (brk (R - ψ) Z) F V) U =
        1 / 2 * rightDer X (rightDer (brk (R - ψ) Z) F) U :=
      linDer_const_mul_fun hB (1 / 2) _ U
    rw [a1, a2]
  unfold symCubic
  rw [e2, e4]
  linarith

end Moves

/-! ## Section 6. Gauge-invariant functions of the link fields -/

section LinkFields

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- The values of a site function at the sources of the links. -/
def srcField (φ : Site4D N → M) : Link4D N → M := fun e ↦ φ e.1

/-- The values of a site function at the targets of the links. -/
def tgtField (φ : Site4D N → M) : Link4D N → M := fun e ↦ φ (shiftSite4D e.1 e.2)

omit [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] in
theorem tgtField_sub_srcField (φ : Site4D N → M) :
    tgtField φ - srcField φ = latticeGrad4D φ := rfl

/-- **The gauge transformation of a link field by the exponentials of `r φ`.** -/
def gaugeExp (φ : Site4D N → M) (r : ℝ) (U : Link4D N → M) : Link4D N → M :=
  fun e ↦ NormedSpace.exp (r • φ e.1) * U e *
    NormedSpace.exp (-(r • φ (shiftSite4D e.1 e.2)))

/-- **The function `F` does not change under the gauge transformations by the exponentials of the
    site functions with values in `T₀`**, at the link fields with values in `S₀`. -/
def GaugeInvariantOn (F : (Link4D N → M) → ℝ) (S₀ T₀ : Set M) : Prop :=
  ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ φ : Site4D N → M, (∀ x, φ x ∈ T₀) →
    ∀ r : ℝ, F (gaugeExp φ r U) = F U

variable [CompleteSpace M]

/-- The exponential of a link field is taken link by link. -/
theorem exp_link (X : Link4D N → M) (e : Link4D N) :
    NormedSpace.exp X e = NormedSpace.exp (X e) := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  exact Pi.coe_exp X e

/-- **The derivatives of every order of a smooth function of the link fields along
    `t ↦ (U e exp (t X e))`.** -/
theorem iteratedDeriv_linkMove {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (U X : Link4D N → M) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ F fun e ↦ U e * NormedSpace.exp (t • X e)) =
      fun t ↦ rightDers (List.replicate k X) F fun e ↦ U e * NormedSpace.exp (t • X e) := by
  have e1 : ∀ t : ℝ, U * NormedSpace.exp (t • X) =
      fun e ↦ U e * NormedSpace.exp (t • X e) := fun t ↦ funext fun e ↦ by
    change U e * NormedSpace.exp (t • X) e = _
    rw [exp_link]
    rfl
  have h := iteratedDeriv_rightMove hF U X k
  simp only [e1] at h
  exact h

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem gaugeExp_zero (φ : Site4D N → M) (U : Link4D N → M) : gaugeExp φ 0 U = U := by
  funext e
  unfold gaugeExp
  rw [zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one]

omit [∀ μ, NeZero (N μ)] in
/-- The derivative at `0` of the gauge transformation by the exponentials of `r φ`. -/
theorem hasDerivAt_gaugeExp (φ : Site4D N → M) (U : Link4D N → M) :
    HasDerivAt (fun r : ℝ ↦ gaugeExp φ r U) (srcField φ * U - U * tgtField φ) 0 := by
  refine hasDerivAt_pi.mpr fun e ↦ ?_
  have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • φ e.1)) (φ e.1) 0 := by
    have h := hasDerivAt_exp_smul_const (φ e.1) (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-(r • φ (shiftSite4D e.1 e.2))))
      (-φ (shiftSite4D e.1 e.2)) 0 := by
    have h := hasDerivAt_exp_smul_const (-φ (shiftSite4D e.1 e.2)) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    change NormedSpace.exp (-(r • φ (shiftSite4D e.1 e.2))) =
      NormedSpace.exp (r • -φ (shiftSite4D e.1 e.2))
    rw [smul_neg]
  refine ((h1.mul_const (U e)).mul h2).congr_deriv ?_
  change φ e.1 * U e * NormedSpace.exp (-((0 : ℝ) • φ (shiftSite4D e.1 e.2))) +
      NormedSpace.exp ((0 : ℝ) • φ e.1) * U e * -φ (shiftSite4D e.1 e.2) =
    φ e.1 * U e - U e * φ (shiftSite4D e.1 e.2)
  rw [zero_smul, zero_smul, neg_zero, NormedSpace.exp_zero, mul_one, one_mul, mul_neg,
    sub_eq_add_neg]

/-- **The first order at every link field**: for a gauge-invariant function the derivative along
    the values of `φ` at the targets, moved from the right, is the derivative along its values
    at the sources, moved from the left. -/
theorem rightDer_tgtField_eq_leftDer_srcField {F : (Link4D N → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) {S₀ T₀ : Set M} (hinv : GaugeInvariantOn F S₀ T₀)
    {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀) {U : Link4D N → M} (hU : ∀ e, U e ∈ S₀) :
    rightDer (tgtField φ) F U = leftDer (srcField φ) F U := by
  have h : HasDerivAt (F ∘ fun r : ℝ ↦ gaugeExp φ r U)
      (fderiv ℝ F U (srcField φ * U - U * tgtField φ)) 0 :=
    (hasFDerivAt_of_smooth hF U).comp_hasDerivAt_of_eq 0 (hasDerivAt_gaugeExp φ U)
      (gaugeExp_zero φ U).symm
  have hc : (F ∘ fun r : ℝ ↦ gaugeExp φ r U) = fun _ ↦ F U :=
    funext fun r ↦ hinv U hU φ hφ r
  rw [hc] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) (F U))
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

theorem rightStable_links {S₀ T₀ : Set M}
    (h : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀) :
    RightStable {U : Link4D N → M | ∀ e, U e ∈ S₀} {X : Link4D N → M | ∀ e, X e ∈ T₀} := by
  intro U hU X hX t e
  change U e * NormedSpace.exp (t • X) e ∈ S₀
  rw [exp_link]
  exact h (U e) (hU e) (X e) (hX e) t

/-- **THE IDENTITY OF THE GAUGE INVARIANCE AT EVERY ORDER AND AT EVERY LINK FIELD.** FROM: a
    smooth function of the link fields that does not change under the gauge transformations; a
    link field `U` with values in `S₀`, and `ψ` with `φ (source) U = U ψ` at every link. THEN
    for every list of directions the iterated derivative with `φ (target) - ψ` applied first is
    the sum over the entries of the list of the iterated derivatives in which the entry is
    replaced by its bracket with `ψ`. -/
theorem rightDers_append_tgt_sub_eq_brkDers {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {S₀ T₀ : Set M} (hS : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (hinv : GaugeInvariantOn F S₀ T₀) {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀)
    {U ψ : Link4D N → M} (hU : ∀ e, U e ∈ S₀) (hψ : srcField φ * U = U * ψ)
    (l : List (Link4D N → M)) (hl : ∀ X ∈ l, ∀ e, X e ∈ T₀) :
    rightDers (l ++ [tgtField φ - ψ]) F U = brkDers ψ l F U :=
  rightDers_append_sub_eq_brkDers (rightStable_links hS) hF
    (fun _ hV ↦ rightDer_tgtField_eq_leftDer_srcField hF hinv hφ hV) hU hψ l hl

/-- **THE IDENTITY AT THE UNIT FIELD, EVERY ORDER**: the iterated derivative with the gradient of
    `φ` applied first is the sum over the entries of the list of the iterated derivatives in
    which the entry is replaced by its bracket with `φ` at the source of the link. -/
theorem rightDers_append_latticeGrad4D {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {S₀ T₀ : Set M} (hS : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (h1 : (1 : M) ∈ S₀) (hinv : GaugeInvariantOn F S₀ T₀) {φ : Site4D N → M}
    (hφ : ∀ x, φ x ∈ T₀) (l : List (Link4D N → M)) (hl : ∀ X ∈ l, ∀ e, X e ∈ T₀) :
    rightDers (l ++ [latticeGrad4D φ]) F 1 = brkDers (srcField φ) l F 1 :=
  rightDers_append_tgt_sub_eq_brkDers hF hS hinv hφ (fun _ ↦ h1)
    ((mul_one (srcField φ)).trans (one_mul (srcField φ)).symm) l hl

/-- **THE SECOND ORDER AT THE UNIT FIELD.** -/
theorem rightDer_latticeGrad4D {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {S₀ T₀ : Set M} (hS : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (h1 : (1 : M) ∈ S₀) (hinv : GaugeInvariantOn F S₀ T₀) {φ : Site4D N → M}
    (hφ : ∀ x, φ x ∈ T₀) {X : Link4D N → M} (hX : ∀ e, X e ∈ T₀) :
    rightDer X (rightDer (latticeGrad4D φ) F) 1 = rightDer (brk (srcField φ) X) F 1 :=
  rightDer_rightDer_sub (rightStable_links hS) hF
    (fun _ hV ↦ rightDer_tgtField_eq_leftDer_srcField hF hinv hφ hV) (fun _ ↦ h1)
    ((mul_one (srcField φ)).trans (one_mul (srcField φ)).symm) hX

/-- **THE CUBIC FORM OF A GAUGE-INVARIANT FUNCTION AT THE UNIT FIELD AGAINST A GRADIENT**: with
    `H (X, Z)` the second derivative along `X` and `Z`,
    `T (X, D φ, Z) = H ([φ (source), X], Z) + H (X, [(φ (source) + φ (target)) / 2, Z])`. -/
theorem symCubic_latticeGrad4D {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {S₀ T₀ : Set M} (hS : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (h1 : (1 : M) ∈ S₀) (hinv : GaugeInvariantOn F S₀ T₀) {φ : Site4D N → M}
    (hφ : ∀ x, φ x ∈ T₀) {X Z : Link4D N → M} (hX : ∀ e, X e ∈ T₀) (hZ : ∀ e, Z e ∈ T₀) :
    symCubic F 1 X (latticeGrad4D φ) Z =
      rightDer (brk (srcField φ) X) (rightDer Z F) 1 +
        rightDer X (rightDer (brk ((1 / 2 : ℝ) • (srcField φ + tgtField φ)) Z) F) 1 :=
  symCubic_sub (rightStable_links hS) hF
    (fun _ hV ↦ rightDer_tgtField_eq_leftDer_srcField hF hinv hφ hV) (fun _ ↦ h1)
    ((mul_one (srcField φ)).trans (one_mul (srcField φ)).symm) hX hZ

/-- **THE UNIT FIELD IS A POINT AT REST**: FROM a set of directions in which every element is a
    combination of brackets of its elements, the first derivative of a gauge-invariant function
    at the unit field is zero along every direction. -/
theorem rightDer_one_eq_zero {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {S₀ T₀ : Set M} (hS : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (h1 : (1 : M) ∈ S₀) (h0 : (0 : M) ∈ T₀) (hinv : GaugeInvariantOn F S₀ T₀)
    (hperf : ∀ a ∈ T₀, a ∈ Submodule.span ℝ {b : M | ∃ c ∈ T₀, ∃ x ∈ T₀, b = brk c x})
    {X : Link4D N → M} (hX : ∀ e, X e ∈ T₀) : rightDer X F 1 = 0 := by
  classical
  have hone : ∀ (e : Link4D N) (c x : M), c ∈ T₀ → x ∈ T₀ →
      fderiv ℝ F 1 (Pi.single e (brk c x)) = 0 := by
    intro e c x hc hx
    have hs : ∀ e' : Link4D N, (Pi.single e x : Link4D N → M) e' ∈ T₀ := by
      intro e'
      by_cases he : e' = e
      · subst he
        rw [Pi.single_eq_same]
        exact hx
      · rw [Pi.single_eq_of_ne he]
        exact h0
    have h := rightDer_latticeGrad4D hF hS h1 hinv (φ := fun _ ↦ c) (fun _ ↦ hc) hs
    have hg : latticeGrad4D (fun _ : Site4D N ↦ c) = 0 := funext fun _ ↦ sub_self c
    have hz : rightDer (0 : Link4D N → M) F = fun _ ↦ (0 : ℝ) :=
      funext fun V ↦ rightDer_zero_dir F V
    have hb : brk (srcField fun _ : Site4D N ↦ c) (Pi.single e x) =
        Pi.single e (brk c x) := by
      funext e'
      change c * (Pi.single e x : Link4D N → M) e' - (Pi.single e x : Link4D N → M) e' * c =
        (Pi.single e (brk c x) : Link4D N → M) e'
      by_cases he : e' = e
      · subst he
        rw [Pi.single_eq_same, Pi.single_eq_same]
        rfl
      · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, mul_zero, zero_mul, sub_zero]
    rw [hg, hz, hb] at h
    have h2 : rightDer (Pi.single e x) (fun _ ↦ (0 : ℝ)) (1 : Link4D N → M) = 0 :=
      linDer_zero_fun _ _
    rw [h2, rightDer_apply, one_mul] at h
    exact h.symm
  have hlink : ∀ (e : Link4D N) (a : M), a ∈ T₀ → fderiv ℝ F 1 (Pi.single e a) = 0 := by
    intro e a ha
    set ℓ : M →ₗ[ℝ] ℝ := (fderiv ℝ F 1).toLinearMap ∘ₗ LinearMap.single ℝ (fun _ ↦ M) e
      with hℓ
    have hle : Submodule.span ℝ {b : M | ∃ c ∈ T₀, ∃ x ∈ T₀, b = brk c x} ≤
        LinearMap.ker ℓ := by
      refine Submodule.span_le.mpr ?_
      rintro b ⟨c, hc, x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (hone e c x hc hx)
    exact LinearMap.mem_ker.mp (hle (hperf a ha))
  rw [rightDer_apply, one_mul, ← Finset.univ_sum_single X, map_sum]
  exact Finset.sum_eq_zero fun e _ ↦ hlink e (X e) (hX e)

end LinkFields

/-! ## Section 7. The derivatives at a moved point -/

section MovedPoints

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The linear map `V ↦ a V b'`. -/
def moveMap (a b' : A) : A →L[ℝ] A := (rightField b').comp (leftField a)

theorem moveMap_apply (a b' V : A) : moveMap a b' V = a * V * b' := rfl

/-- The derivative along the right move of `X` of the function `V ↦ F (a V b')` is, at the moved
    point, the derivative of `F` along the right move of `b X b'`, `b' b = 1`. -/
theorem rightDer_comp_move {F : A → ℝ} (hF : ContDiff ℝ ∞ F) {a b b' : A} (hb : b' * b = 1)
    (X U : A) :
    rightDer X (fun V ↦ F (a * V * b')) U = rightDer (b * X * b') F (a * U * b') := by
  have h0 : HasFDerivAt F (fderiv ℝ F (a * U * b')) (moveMap a b' U) :=
    hasFDerivAt_of_smooth hF (a * U * b')
  have h : HasFDerivAt (fun V ↦ F (a * V * b'))
      ((fderiv ℝ F (a * U * b')).comp (moveMap a b')) U :=
    h0.comp U (moveMap a b').hasFDerivAt
  rw [rightDer_apply, h.fderiv, rightDer_apply]
  change fderiv ℝ F (a * U * b') (a * (U * X) * b') = _
  have e : a * U * b' * (b * X * b') = a * U * (b' * b) * X * b' := by noncomm_ring
  rw [e, hb, mul_one, ← mul_assoc a U X]

/-- The same at every order. -/
theorem rightDers_comp_move {F : A → ℝ} (hF : ContDiff ℝ ∞ F) {a b b' : A}
    (hb : b' * b = 1) (l : List A) :
    rightDers l (fun V ↦ F (a * V * b')) =
      fun U ↦ rightDers (l.map fun X ↦ b * X * b') F (a * U * b') := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext U
    rw [rightDers_cons, ih]
    exact rightDer_comp_move (contDiff_rightDers hF (l.map fun X ↦ b * X * b')) hb X U

variable [CompleteSpace A]

/-- Two smooth functions that agree on a stable set have there the same iterated derivatives
    along the right moves of the set of directions. -/
theorem rightDers_eq_of_eq_on {S T : Set A} (hS : RightStable S T) {F H : A → ℝ}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (h : ∀ U ∈ S, F U = H U) (l : List A)
    (hl : ∀ X ∈ l, X ∈ T) : ∀ U ∈ S, rightDers l F U = rightDers l H U := by
  induction l with
  | nil => exact h
  | cons X l ih =>
    intro U hU
    have ih' := ih fun Z hZ ↦ hl Z (List.mem_cons_of_mem X hZ)
    have hA := contDiff_rightDers hF l
    have hB := contDiff_rightDers hH l
    have h0 : rightDer X (fun V ↦ rightDers l F V - rightDers l H V) U = 0 :=
      rightDer_eq_zero_of_zero_on hS (hA.sub hB) (fun V hV ↦ sub_eq_zero.mpr (ih' V hV))
        (hl X List.mem_cons_self) hU
    exact sub_eq_zero.mp ((linDer_sub_fun hA hB _ U).symm.trans h0)

/-- **THE DERIVATIVES OF EVERY ORDER AT A MOVED POINT.** FROM: `F (a V b') = F V` on a stable
    set, `b' b = 1`. THEN the iterated derivative at `U` along the right moves of a list is the
    iterated derivative at `a U b'` along the right moves of the list moved by `X ↦ b X b'`. -/
theorem rightDers_move_eq {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {a b b' : A} (hb : b' * b = 1)
    (hinv : ∀ V ∈ S, F (a * V * b') = F V) (l : List A) (hl : ∀ X ∈ l, X ∈ T) {U : A}
    (hU : U ∈ S) :
    rightDers l F U = rightDers (l.map fun X ↦ b * X * b') F (a * U * b') := by
  have hG : ContDiff ℝ ∞ (fun V ↦ F (a * V * b')) := hF.comp (moveMap a b').contDiff
  have h := rightDers_eq_of_eq_on hS hF hG (fun V hV ↦ (hinv V hV).symm) l hl U hU
  rw [rightDers_comp_move hF hb l] at h
  exact h

/-- The cubic form at a moved point. -/
theorem symCubic_move_eq {S T : Set A} (hS : RightStable S T) {F : A → ℝ}
    (hF : ContDiff ℝ ∞ F) {a b b' : A} (hb : b' * b = 1)
    (hinv : ∀ V ∈ S, F (a * V * b') = F V) {X Y Z : A} (hX : X ∈ T) (hY : Y ∈ T) (hZ : Z ∈ T)
    {U : A} (hU : U ∈ S) :
    symCubic F U X Y Z =
      symCubic F (a * U * b') (b * X * b') (b * Y * b') (b * Z * b') := by
  have hm : ∀ P Q R : A, P ∈ T → Q ∈ T → R ∈ T → ∀ W ∈ [P, Q, R], W ∈ T := by
    intro P Q R hP hQ hR W hW
    rcases List.mem_cons.mp hW with h | hW
    · rw [h]
      exact hP
    · rcases List.mem_cons.mp hW with h | hW
      · rw [h]
        exact hQ
      · rw [List.mem_singleton.mp hW]
        exact hR
  have h1 := rightDers_move_eq hS hF hb hinv [X, Y, Z] (hm X Y Z hX hY hZ) hU
  have h2 := rightDers_move_eq hS hF hb hinv [X, Z, Y] (hm X Z Y hX hZ hY) hU
  change 1 / 2 * (rightDers [X, Y, Z] F U + rightDers [X, Z, Y] F U) = _
  rw [h1, h2]
  rfl

end MovedPoints

section MovedLinkFields

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [CompleteSpace M]

/-- **THE DERIVATIVES OF EVERY ORDER AT A GAUGE-MOVED LINK FIELD.** FROM: a smooth function `F`
    with `F (g (source) V g' (target)) = F V` at the link fields with values in `S₀`, `g' g = 1`.
    THEN the iterated derivative at `U` along a list of directions is the iterated derivative at
    the moved field along the directions moved by `g` at the target of the link. -/
theorem rightDers_gauge_eq {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) {S₀ T₀ : Set M}
    (hS : ∀ u ∈ S₀, ∀ a ∈ T₀, ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    {g g' : Site4D N → M} (hg : ∀ x, g' x * g x = 1)
    (hinv : ∀ V : Link4D N → M, (∀ e, V e ∈ S₀) →
      F (fun e ↦ g e.1 * V e * g' (shiftSite4D e.1 e.2)) = F V)
    (l : List (Link4D N → M)) (hl : ∀ X ∈ l, ∀ e, X e ∈ T₀) {U : Link4D N → M}
    (hU : ∀ e, U e ∈ S₀) :
    rightDers l F U =
      rightDers (l.map fun X e ↦ g (shiftSite4D e.1 e.2) * X e * g' (shiftSite4D e.1 e.2)) F
        (fun e ↦ g e.1 * U e * g' (shiftSite4D e.1 e.2)) :=
  rightDers_move_eq (rightStable_links hS) hF (a := srcField g) (b := tgtField g)
    (b' := tgtField g') (funext fun e ↦ hg (shiftSite4D e.1 e.2)) hinv l hl hU

end MovedLinkFields

end

end Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
