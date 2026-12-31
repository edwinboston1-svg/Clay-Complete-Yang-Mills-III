/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ObstructionsAAndBFrontier4D
import Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
import Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D

/-!
# Lifts of a few sets of links from a coercive second derivative at the unit field

Namespace `Aperanton.LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D`.

## What it binds

`combes_thomas_exp_decay` (root 1362): the inverse of a coercive symmetric matrix whose rows fall
in a distance falls exponentially; `rightDer`, `rightDers`, `rightDer_comm`, `brk` (root 2684);
`SetFrame`, `movedDir`, `moveOf`, `LinkChart`, `DirOn`, `FarPart`, `nearMoves_of_links` (the module
LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D): a few sets of links with lifts and
the potential read as two moves; `NearMoves` (the module
PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D).

## What it holds

1. THE SECOND DERIVATIVE AT THE UNIT FIELD (`unitBil`, `unitBil_apply`, `valAt`, `InAlg`, `atom`,
   `LinkFamily`, `UnitForm`): the unit field is critical along the directions with values in `T₀`,
   the second derivative is read through a symmetric kernel with exponentially weighted rows, and it
   is at least `c` on the fine directions that vanish on `S`. It is symmetric (`UnitForm.symm`),
   and at one link it is a row of the kernel (`UnitForm.abs_atom_le`, `UnitForm.abs_atom_atom_le`).
2. THE EXACT LIFT (`UnitForm.exists_lift`): for every set `F` of fine links off `S` and EVERY
   DIRECTION `X`, coarse or fine, there is a field `Y` of the links of `F` for which the second
   derivative between `X + Y` and every field of the links of `F` is zero, and

       |Y e| ≤ (2 b² R₀ / c) ∑ a, exp (- s α₀ d e a) |X a|.

   It is unique and linear in the direction (`IsLift`, `IsLift.unique`, `IsLift.sum`), and IT TURNS
   WITH THE DIRECTION under every map that keeps the second derivative (`turnDir`, `UnitTurn`,
   `UnitTurn.single`, `UnitTurn.atom`, `IsLift.turn`): the conjugation of all links with one element
   of the group, for a gauge invariant potential.

3. THE LIFTS OF A FEW SETS OF LINKS, CUT OFF NEAR THEM (`liftNum`, `UnitForm.exists_setLifts`): they
   are a `SetFrame` with every coarse field, itself without a lift, their values are at most
   `1 + liftNum`, they turn as the exact lifts do, and the mixed second derivative with the
   integrated links falls exponentially with the distance from the sets to the cut. What the cut
   leaves out (`LiftTail`) falls off from the sets, and gives the pairing of the cut lifts with
   every field of the free links off the sets, near or far.
4. `UnitForm.exists_nearMoves` (`sum_abs_co_le`, `cutNum`): ONE FAMILY OF LIFTS SERVES EVERY COARSE
   FIELD. Wherever the potential is local round the sets and its third derivative near the unit is
   bounded, the potential of the fields of the sets and of all other links is read as two moves from
   the unit field.

## From which hypotheses

A smooth potential of a coarse and a fine field of matrices with the seven clauses of `UnitForm`; a
finite family in the space of directions with coordinates at most the norm (`LinkFamily`: for a
compact connected simple Lie group an orthonormal basis of its Lie algebra); in 4 a logarithm near
the unit (`LinkChart`), the locality `FarPart` and a bound of the third derivative at fields near
the unit, both at the links round the sets alone.

## The constants at the values the hypotheses force

For the potential of a chain of `n` block steps with the exact tower at its finest level (root 2786)
`R₀` and `c` are numbers of `n` and of the sharpnesses times `κ`, so `liftNum` and the rate
`s α₀` are numbers of `n` alone, free of `κ`, of the box and of the depth. The cut leaves
`cutNum = n_c 2 ϑ₂ l R₀ liftNum exp (- s α₀ D)`: with `D` above `log κ` times a number of `n` it is
below every power of `κ⁻¹`. AGAINST WHAT IT CARRIES: the third order,
`K₃ r³` with `K₃` of the order `κ` and `r` of the order `(log κ / κ)^(1/2)`, is of the order `κ⁻¹ᐟ²`
up to a power of `log κ` and of the number of the links round the sets.

## The controls

`X = 0`: the lift is zero. `F` empty: no link moves. A kernel that is zero between different links:
the lifts of the coordinates of a set are zero and its links are independent of all others.

## The row

Root 2760 has the exact lifts of the coarse directions, and root 2798 those of one coarse link
through a chain, with the difference to the model. Here the source is any direction, the links of
the finest level included, and what is used is the second derivative at the unit field alone, no
model.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube fields: it supplies the hypotheses of
`abs_mean_sub_response_of_links` and `nearValues_of_links` for the potential of a chain of levels,
the step of the blocks of the cube fields from one level to a coarser one and the four blocks round
four places.

## The names it supplies

`unitBil`; `unitBil_apply`; `valAt`; `InAlg`; `atom`; `LinkFamily`; `UnitForm`;
`UnitForm.dist_nonneg`; `UnitForm.row_le`; `inAlg_add`; `inAlg_fine`; `inAlg_coarse`;
`inAlg_atom`; `valAt_atom_of_ne`; `norm_valAt_atom_le`; `UnitForm.symm`; `UnitForm.abs_atom_le`;
`UnitForm.abs_atom_atom_le`; `sum_on`; `sum_on_le`; `sum_smul_atom`; `exists_coords`;
`UnitForm.row_fine`; `UnitForm.conv_le`; `UnitForm.exists_lift`; `IsLift`; `IsLift.unique`;
`IsLift.sum`; `turnDir`; `UnitTurn`; `UnitTurn.single`; `UnitTurn.atom`; `IsLift.turn`; `liftNum`;
`sum_exp_atom_le`; `LiftTail`; `UnitForm.exists_setLifts`; `inAlg_of_dirOn`; `sum_abs_co_le`;
`cutNum`; `UnitForm.exists_nearMoves`.

## The domain of the statement

Every real normed algebra, complete in 4, every pair of finite sets of links with a distance, every
finite family of directions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D

open MeasureTheory
open scoped ContDiff
open Aperanton.ObstructionsAAndBFrontier4D (combes_thomas_exp_decay)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (exp_mul_sub_one_le)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D
open Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

/-! ## Section 1. The second derivative of a potential at the unit field -/

section Form

/-- **(1) `unitBil`.** The second derivative of a smooth function at the unit, a bilinear function
    of its two directions. -/
def unitBil {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P : A → ℝ} (hP : ContDiff ℝ ∞ P) :
    A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ rightDers [X, Y] P 1)
    (fun X X' Y ↦ rightDer_add_dir X X' (rightDer Y P) 1)
    (fun c X Y ↦ rightDer_smul_dir c X (rightDer Y P) 1)
    (fun X Y Y' ↦ rightDers_two_add hP X Y Y' 1)
    (fun c X Y ↦ by
      have e : rightDer (c • Y) P = fun V ↦ c * rightDer Y P V :=
        funext fun V ↦ rightDer_smul_dir c Y P V
      have h := (hasFDerivAt_of_smooth (contDiff_rightDer hP Y) (1 : A)).const_mul c
      change rightDer X (rightDer (c • Y) P) 1 = c * rightDer X (rightDer Y P) 1
      rw [e, rightDer_apply, h.fderiv]
      rfl)

theorem unitBil_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P : A → ℝ}
    (hP : ContDiff ℝ ∞ P) (X Y : A) : unitBil hP X Y = rightDers [X, Y] P 1 := rfl

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] {J₀ I B : Type*} [Fintype J₀] [Fintype I]
  [Fintype B] [DecidableEq I]

/-- **(1) `valAt`.** The value of a direction at a coarse or at a fine link. -/
def valAt (X : (J₀ → M) × (I → M)) : J₀ ⊕ I → M := Sum.elim X.1 X.2

/-- **(1) `InAlg`.** The directions with all values in `T₀`. -/
def InAlg (T₀ : Submodule ℝ M) (X : (J₀ → M) × (I → M)) : Prop := ∀ a, valAt X a ∈ T₀

/-- **(1) `atom`.** The direction of one element of the family at one fine link. -/
def atom (J₀ : Type*) (T : B → M) (p : I × B) : (J₀ → M) × (I → M) := (0, Pi.single p.1 (T p.2))

/-- **(1) `LinkFamily`.** A finite family of elements of `T₀` of a norm at most one, in which every
    element of `T₀` has coordinates at most its norm; `T₀` is closed under the bracket. -/
structure LinkFamily (T₀ : Submodule ℝ M) (T : B → M) : Prop where
  /-- the family lies in the subspace -/
  mem : ∀ β, T β ∈ T₀
  /-- the size of its elements -/
  norm_le : ∀ β, ‖T β‖ ≤ 1
  /-- coordinates -/
  coords : ∀ a ∈ T₀, ∃ z : B → ℝ, a = ∑ β, z β • T β ∧ ∀ β, |z β| ≤ ‖a‖
  /-- the bracket stays in the subspace -/
  bracket : ∀ a ∈ T₀, ∀ b ∈ T₀, brk a b ∈ T₀

/-- **(1) `UnitForm`.** THE SECOND DERIVATIVE OF A POTENTIAL AT THE UNIT FIELD: the slope there is
    zero along every direction with values in `T₀`; the second derivative is read through a
    symmetric kernel `A` on the coarse and the fine links whose rows, weighted with the exponential
    of `α₀` times a distance `d`, sum to at most `R₀`; and on the fine directions that vanish at the
    links of `S` it is at least `c` times the sum of the squares of the coordinates. -/
structure UnitForm (P : (J₀ → M) × (I → M) → ℝ) (T₀ : Submodule ℝ M) (T : B → M) (S : Finset I)
    (d A : J₀ ⊕ I → J₀ ⊕ I → ℝ) (α₀ R₀ c : ℝ) : Prop where
  /-- the potential is smooth -/
  smooth : ContDiff ℝ ∞ P
  /-- the unit field is critical -/
  slope : ∀ X, InAlg T₀ X → rightDer X P 1 = 0
  /-- the second derivative through the kernel -/
  rows : ∀ X Y, InAlg T₀ X → InAlg T₀ Y →
    |rightDers [X, Y] P 1| ≤ ∑ a, ∑ b, A a b * (‖valAt X a‖ * ‖valAt Y b‖)
  /-- the kernel is not negative -/
  nonneg : ∀ a b, 0 ≤ A a b
  /-- the kernel is symmetric -/
  symm_kernel : ∀ a b, A a b = A b a
  /-- the weighted rows -/
  row_sum : ∀ a, ∑ b, A a b * Real.exp (α₀ * d a b) ≤ R₀
  /-- a distance -/
  dist_self : ∀ a, d a a = 0
  /-- a distance -/
  dist_symm : ∀ a b, d a b = d b a
  /-- a distance -/
  dist_tri : ∀ a b e, d a e ≤ d a b + d b e
  /-- the rate of the weight -/
  rate_nonneg : 0 ≤ α₀
  /-- the floor is positive -/
  floor_pos : 0 < c
  /-- the second derivative from below -/
  coercive : ∀ v : I × B → ℝ, (∀ p, p.1 ∈ S → v p = 0) →
    c * ∑ p, v p ^ 2 ≤
      rightDers [∑ p, v p • atom J₀ T p, ∑ p, v p • atom J₀ T p] P 1

variable {P : (J₀ → M) × (I → M) → ℝ} {T₀ : Submodule ℝ M} {T : B → M} {S : Finset I}
  {d A : J₀ ⊕ I → J₀ ⊕ I → ℝ} {α₀ R₀ c : ℝ}

theorem UnitForm.dist_nonneg (H : UnitForm P T₀ T S d A α₀ R₀ c) (a b : J₀ ⊕ I) : 0 ≤ d a b := by
  have h := H.dist_tri a b a
  rw [H.dist_self, H.dist_symm b a] at h
  linarith

theorem UnitForm.row_le (H : UnitForm P T₀ T S d A α₀ R₀ c) (a : J₀ ⊕ I) : ∑ b, A a b ≤ R₀ :=
  (Finset.sum_le_sum fun b _ ↦ le_mul_of_one_le_right (H.nonneg a b)
    (Real.one_le_exp (mul_nonneg H.rate_nonneg (H.dist_nonneg a b)))).trans (H.row_sum a)

theorem inAlg_add {X Y : (J₀ → M) × (I → M)} (hX : InAlg T₀ X) (hY : InAlg T₀ Y) :
    InAlg T₀ (X + Y) := fun a ↦ by
  cases a with
  | inl ℓ => exact T₀.add_mem (hX (Sum.inl ℓ)) (hY (Sum.inl ℓ))
  | inr e => exact T₀.add_mem (hX (Sum.inr e)) (hY (Sum.inr e))

theorem inAlg_fine {x : I → M} (hx : ∀ e, x e ∈ T₀) : InAlg T₀ ((0 : J₀ → M), x) := fun a ↦ by
  cases a with
  | inl ℓ => exact T₀.zero_mem
  | inr e => exact hx e

theorem inAlg_coarse {v : J₀ → M} (hv : ∀ ℓ, v ℓ ∈ T₀) : InAlg T₀ (v, (0 : I → M)) := fun a ↦ by
  cases a with
  | inl ℓ => exact hv ℓ
  | inr e => exact T₀.zero_mem

theorem inAlg_atom (hT : LinkFamily T₀ T) (p : I × B) : InAlg T₀ (atom J₀ T p) :=
  inAlg_fine fun e ↦ by
    by_cases he : e = p.1
    · rw [he, Pi.single_eq_same]
      exact hT.mem p.2
    · rw [Pi.single_eq_of_ne he]
      exact T₀.zero_mem

theorem valAt_atom_of_ne (p : I × B) {a : J₀ ⊕ I} (ha : a ≠ Sum.inr p.1) :
    valAt (atom J₀ T p) a = 0 := by
  cases a with
  | inl ℓ => rfl
  | inr e => exact Pi.single_eq_of_ne (fun h ↦ ha (congrArg Sum.inr h)) _

theorem norm_valAt_atom_le (hT : LinkFamily T₀ T) (p : I × B) (a : J₀ ⊕ I) :
    ‖valAt (atom J₀ T p) a‖ ≤ 1 := by
  by_cases ha : a = Sum.inr p.1
  · rw [ha]
    change ‖(Pi.single p.1 (T p.2) : I → M) p.1‖ ≤ 1
    rw [Pi.single_eq_same]
    exact hT.norm_le p.2
  · rw [valAt_atom_of_ne p ha, norm_zero]
    exact zero_le_one

/-- **(1) `UnitForm.symm`.** The second derivative at a critical point is symmetric. -/
theorem UnitForm.symm (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    {X Y : (J₀ → M) × (I → M)} (hX : InAlg T₀ X) (hY : InAlg T₀ Y) :
    rightDers [X, Y] P 1 = rightDers [Y, X] P 1 := by
  have h := rightDer_comm H.smooth X Y 1
  have hb : InAlg T₀ (brk X Y) := fun a ↦ by
    cases a with
    | inl ℓ => exact hT.bracket _ (hX (Sum.inl ℓ)) _ (hY (Sum.inl ℓ))
    | inr e => exact hT.bracket _ (hX (Sum.inr e)) _ (hY (Sum.inr e))
  rw [H.slope _ hb, add_zero] at h
  exact h

/-- **(1) `UnitForm.abs_atom_le`.** The second derivative with one direction at one link. -/
theorem UnitForm.abs_atom_le (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    (p : I × B) {Y : (J₀ → M) × (I → M)} (hY : InAlg T₀ Y) :
    |rightDers [atom J₀ T p, Y] P 1| ≤ ∑ b, A (Sum.inr p.1) b * ‖valAt Y b‖ := by
  classical
  refine (H.rows _ _ (inAlg_atom hT p) hY).trans ?_
  rw [Finset.sum_eq_single (Sum.inr p.1 : J₀ ⊕ I) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
    rw [valAt_atom_of_ne p ha, norm_zero, zero_mul, mul_zero])
    fun h ↦ absurd (Finset.mem_univ _) h]
  exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (norm_valAt_atom_le hT p _)) (H.nonneg _ b)

theorem UnitForm.abs_atom_atom_le (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    (p q : I × B) :
    |rightDers [atom J₀ T p, atom J₀ T q] P 1| ≤ A (Sum.inr p.1) (Sum.inr q.1) := by
  classical
  refine (H.abs_atom_le hT p (inAlg_atom hT q)).trans ?_
  rw [Finset.sum_eq_single (Sum.inr q.1 : J₀ ⊕ I) (fun a _ ha ↦ by
    rw [valAt_atom_of_ne q ha, norm_zero, mul_zero]) fun h ↦ absurd (Finset.mem_univ _) h]
  exact mul_le_of_le_one_right (H.nonneg _ _) (norm_valAt_atom_le hT q _)

/-- A sum of a function that vanishes off a set is the sum over the set. -/
theorem sum_on {α N : Type*} [Fintype α] [AddCommMonoid N] (p : α → Prop) [DecidablePred p]
    {f : α → N} (hf : ∀ a, ¬p a → f a = 0) : ∑ a, f a = ∑ a : {a // p a}, f a.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a // ¬p a} ↦ f a.1)
      fun a _ ↦ hf a.1 a.2, add_zero]

theorem sum_on_le {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a : {a // p a}, f a.1 ≤ ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hf a.1)

/-- **(1) `sum_smul_atom`.** A combination of the atoms as a direction. -/
theorem sum_smul_atom (z : I × B → ℝ) :
    ∑ p, z p • atom J₀ T p = ((0 : J₀ → M), fun e ↦ ∑ β, z (e, β) • T β) := by
  rw [Fintype.sum_prod_type]
  refine Prod.ext ?_ (funext fun e ↦ ?_)
  · rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun β _ ↦ smul_zero _
  · rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single e]
    · rw [Prod.snd_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change z (e, β) • (Pi.single e (T β) : I → M) e = z (e, β) • T β
      rw [Pi.single_eq_same]
    · intro e' _ he
      rw [Prod.snd_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      change z (e', β) • (Pi.single e' (T β) : I → M) e = 0
      rw [Pi.single_eq_of_ne (Ne.symm he), smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ e) h

/-- A fine direction with values in `T₀` that vanishes off `F` as a combination of the atoms. -/
theorem exists_coords (hT : LinkFamily T₀ T) (F : Set I) [DecidablePred fun p : I × B ↦ p.1 ∈ F]
    {x : I → M} (hx : ∀ e, x e ∈ T₀) (hx0 : ∀ e, e ∉ F → x e = 0) :
    ∃ z : {p : I × B // p.1 ∈ F} → ℝ,
      ((0 : J₀ → M), x) = ∑ p, z p • atom J₀ T p.1 ∧ ∀ p, |z p| ≤ ‖x p.1.1‖ := by
  choose z hz hzle using fun e ↦ hT.coords (x e) (hx e)
  refine ⟨fun p ↦ z p.1.1 p.1.2, ?_, fun p ↦ hzle _ _⟩
  have e0 : ∑ p : {p : I × B // p.1 ∈ F}, z p.1.1 p.1.2 • atom J₀ T p.1 =
      ∑ p : I × B, z p.1 p.2 • atom J₀ T p := by
    refine (sum_on (fun p : I × B ↦ p.1 ∈ F) (f := fun p ↦ z p.1 p.2 • atom J₀ T p)
      fun p hp ↦ ?_).symm
    have h : ‖x p.1‖ = 0 := by rw [hx0 _ hp, norm_zero]
    have h1 : z p.1 p.2 = 0 := abs_nonpos_iff.mp ((hzle p.1 p.2).trans h.le)
    change z p.1 p.2 • atom J₀ T p = 0
    rw [h1, zero_smul]
  rw [e0, sum_smul_atom fun p : I × B ↦ z p.1 p.2]
  exact Prod.ext rfl (funext fun e ↦ hz e)

end Form

/-! ## Section 2. The exact lift of a direction to a set of fine links, and its decay -/

section Lift

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] {J₀ I B : Type*} [Fintype J₀] [Fintype I]
  [Fintype B] [DecidableEq I] {P : (J₀ → M) × (I → M) → ℝ} {T₀ : Submodule ℝ M} {T : B → M}
  {S : Finset I} {d A : J₀ ⊕ I → J₀ ⊕ I → ℝ} {α₀ R₀ c s : ℝ}

theorem UnitForm.row_fine (H : UnitForm P T₀ T S d A α₀ R₀ c) (a : J₀ ⊕ I) :
    ∑ e : I, A a (Sum.inr e) * Real.exp (α₀ * d a (Sum.inr e)) ≤ R₀ := by
  have h := H.row_sum a
  rw [Fintype.sum_sum_type] at h
  have h0 : 0 ≤ ∑ ℓ : J₀, A a (Sum.inl ℓ) * Real.exp (α₀ * d a (Sum.inl ℓ)) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (H.nonneg _ _) (Real.exp_pos _).le
  linarith

/-- **(2) `UnitForm.conv_le`.** An exponential of the distance through the kernel: the rate is kept
    when it is at most that of the weight. -/
theorem UnitForm.conv_le (H : UnitForm P T₀ T S d A α₀ R₀ c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (b a : J₀ ⊕ I) :
    ∑ e : I, Real.exp (-(s * α₀ * d b (Sum.inr e))) * A (Sum.inr e) a ≤
      R₀ * Real.exp (-(s * α₀ * d b a)) := by
  have k : ∀ e : I, Real.exp (-(s * α₀ * d b (Sum.inr e))) * A (Sum.inr e) a ≤
      Real.exp (-(s * α₀ * d b a)) *
        (A a (Sum.inr e) * Real.exp (α₀ * d a (Sum.inr e))) := fun e ↦ by
    have t := H.dist_tri b (Sum.inr e) a
    rw [H.dist_symm (Sum.inr e) a] at t
    have r := H.rate_nonneg
    have h2 := mul_le_mul_of_nonneg_left t (mul_nonneg hs0 r)
    have h3 : s * α₀ * d a (Sum.inr e) ≤ α₀ * d a (Sum.inr e) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left r hs1) (H.dist_nonneg _ _)
    have h1 : Real.exp (-(s * α₀ * d b (Sum.inr e))) ≤
        Real.exp (-(s * α₀ * d b a)) * Real.exp (α₀ * d a (Sum.inr e)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_add] at h2
      linarith
    rw [H.symm_kernel (Sum.inr e) a]
    refine (mul_le_mul_of_nonneg_right h1 (H.nonneg a (Sum.inr e))).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun e _ ↦ k e).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (H.row_fine a) (Real.exp_pos _).le

/-- **(2) `UnitForm.exists_lift`.** THE EXACT LIFT OF A DIRECTION. Let `F` be a set of fine links
    off `S`, `s ≤ 1` with `s |B| R₀ ≤ c / 2`. Every direction `X` with values in `T₀` has a field
    `Y` of the links of `F` for which the second derivative of the potential at the unit field
    between `X + Y` and every field of the links of `F` is zero; and `Y` falls off from the support
    of `X` with the exponential of `s α₀` times the distance. -/
theorem UnitForm.exists_lift (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    (F : Set I) (hF : ∀ e ∈ F, e ∉ S) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : s * (Fintype.card B * R₀) ≤ c / 2) {X : (J₀ → M) × (I → M)} (hX : InAlg T₀ X) :
    ∃ Y : I → M, (∀ e, Y e ∈ T₀) ∧ (∀ e, e ∉ F → Y e = 0) ∧
      (∀ x : I → M, (∀ e, x e ∈ T₀) → (∀ e, e ∉ F → x e = 0) →
        rightDers [((0 : J₀ → M), x), X + (0, Y)] P 1 = 0) ∧
      ∀ e, ‖Y e‖ ≤ 2 * (Fintype.card B : ℝ) ^ 2 * R₀ / c *
        ∑ a, Real.exp (-(s * α₀ * d (Sum.inr e) a)) * ‖valAt X a‖ := by
  classical
  have hc := H.floor_pos
  -- the matrix of the second derivative on the coordinates of the links of `F`
  obtain ⟨K, hK⟩ : ∃ K : Matrix {p : I × B // p.1 ∈ F} {p : I × B // p.1 ∈ F} ℝ,
      ∀ p q, K p q = rightDers [atom J₀ T p.1, atom J₀ T q.1] P 1 :=
    ⟨Matrix.of fun p q ↦ rightDers [atom J₀ T p.1, atom J₀ T q.1] P 1, fun _ _ ↦ rfl⟩
  have hsymm : K.IsSymm := Matrix.IsSymm.ext fun p q ↦ by
    rw [hK, hK]
    exact H.symm hT (inAlg_atom hT _) (inAlg_atom hT _)
  have hco : ∀ v : {p : I × B // p.1 ∈ F} → ℝ,
      c * dotProduct v v ≤ dotProduct v (K.mulVec v) := fun v ↦ by
    obtain ⟨w, hw⟩ : ∃ w : I × B → ℝ, w = fun p ↦ if h : p.1 ∈ F then v ⟨p, h⟩ else 0 :=
      ⟨_, rfl⟩
    have hw1 : ∀ p : {p : I × B // p.1 ∈ F}, w p.1 = v p := fun p ↦ by
      rw [hw]
      exact dite_eq_left p.2
    have hw0 : ∀ p : I × B, p.1 ∉ F → w p = 0 := fun p hp ↦ by
      rw [hw]
      exact dite_eq_right hp
    have k := H.coercive w fun p hp ↦ hw0 p fun h ↦ hF _ h hp
    rw [sum_on (fun p : I × B ↦ p.1 ∈ F) (f := fun p ↦ w p ^ 2) (fun p hp ↦ by
        change w p ^ 2 = 0
        rw [hw0 p hp, sq, zero_mul]),
      sum_on (fun p : I × B ↦ p.1 ∈ F) (f := fun p ↦ w p • atom J₀ T p) (fun p hp ↦ by
        change w p • atom J₀ T p = 0
        rw [hw0 p hp, zero_smul]),
      rightDers_sum_smul H.smooth (fun p : {p : I × B // p.1 ∈ F} ↦ atom J₀ T p.1)
        (fun p ↦ w p.1)] at k
    have e1 : dotProduct v v = ∑ p : {p : I × B // p.1 ∈ F}, w p.1 ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [hw1 p]
        ring
    have e2 : dotProduct v (K.mulVec v) = ∑ p : {p : I × B // p.1 ∈ F},
        ∑ q : {p : I × B // p.1 ∈ F},
          w p.1 * w q.1 * rightDers [atom J₀ T p.1, atom J₀ T q.1] P 1 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change v p * ∑ q, K p q * v q = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [hw1 p, hw1 q, hK]
        ring
    rw [e1, e2]
    exact k
  have hhop : ∀ p : {p : I × B // p.1 ∈ F}, ∑ q : {p : I × B // p.1 ∈ F},
      |K p q| * (Real.exp (s * α₀ * d (Sum.inr p.1.1) (Sum.inr q.1.1)) - 1) ≤ c / 2 := fun p ↦ by
    have t : ∀ q : I × B, 0 ≤ s * (A (Sum.inr p.1.1) (Sum.inr q.1) *
        Real.exp (α₀ * d (Sum.inr p.1.1) (Sum.inr q.1))) := fun q ↦
      mul_nonneg hs0 (mul_nonneg (H.nonneg _ _) (Real.exp_pos _).le)
    have k1 : ∀ q : {p : I × B // p.1 ∈ F},
        |K p q| * (Real.exp (s * α₀ * d (Sum.inr p.1.1) (Sum.inr q.1.1)) - 1) ≤
          s * (A (Sum.inr p.1.1) (Sum.inr q.1.1) *
            Real.exp (α₀ * d (Sum.inr p.1.1) (Sum.inr q.1.1))) := fun q ↦ by
      have a1 : |K p q| ≤ A (Sum.inr p.1.1) (Sum.inr q.1.1) := by
        rw [hK]
        exact H.abs_atom_atom_le hT _ _
      have a2 : Real.exp (s * α₀ * d (Sum.inr p.1.1) (Sum.inr q.1.1)) - 1 ≤
          s * Real.exp (α₀ * d (Sum.inr p.1.1) (Sum.inr q.1.1)) := by
        rw [mul_assoc]
        exact (exp_mul_sub_one_le hs0 hs1).trans (mul_le_mul_of_nonneg_left (by linarith) hs0)
      have a3 : 0 ≤ Real.exp (s * α₀ * d (Sum.inr p.1.1) (Sum.inr q.1.1)) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg (mul_nonneg hs0 H.rate_nonneg) (H.dist_nonneg _ _)))
      refine (mul_le_mul a1 a2 a3 (H.nonneg _ _)).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun q _ ↦ k1 q).trans ((sum_on_le (fun p : I × B ↦ p.1 ∈ F)
      (f := fun q ↦ s * (A (Sum.inr p.1.1) (Sum.inr q.1) *
        Real.exp (α₀ * d (Sum.inr p.1.1) (Sum.inr q.1)))) t).trans ?_)
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.row_fine _)
      (Nat.cast_nonneg _)) hs0).trans hs
  obtain ⟨hdet, hdec⟩ := combes_thomas_exp_decay hsymm hc hco
    (fun p q ↦ d (Sum.inr p.1.1) (Sum.inr q.1.1)) (fun p ↦ H.dist_self _)
    (fun p q ↦ H.dist_symm _ _) (fun p q r ↦ H.dist_tri _ _ _)
    (mul_nonneg hs0 H.rate_nonneg) hhop
  -- the solution
  obtain ⟨src, hsrc⟩ : ∃ src : {p : I × B // p.1 ∈ F} → ℝ,
      ∀ q, src q = rightDers [atom J₀ T q.1, X] P 1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : {p : I × B // p.1 ∈ F} → ℝ, ∀ p, y p = -∑ q, K⁻¹ p q * src q :=
    ⟨_, fun _ ↦ rfl⟩
  have hKy : ∀ p, ∑ q, K p q * y q = -src p := fun p ↦ by
    have h1 : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hdet)
    have h2 : ∀ r, ∑ q, K p q * K⁻¹ q r = if p = r then 1 else 0 := fun r ↦ by
      have h3 := congrFun (congrFun h1 p) r
      rwa [Matrix.mul_apply, Matrix.one_apply] at h3
    have h4 : ∑ q, K p q * y q = -∑ r, (∑ q, K p q * K⁻¹ q r) * src r := by
      simp only [hy, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [h4]
    simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  obtain ⟨u, hu⟩ : ∃ u : I × B → ℝ, u = fun p ↦ if h : p.1 ∈ F then y ⟨p, h⟩ else 0 := ⟨_, rfl⟩
  have hu1 : ∀ p : {p : I × B // p.1 ∈ F}, u p.1 = y p := fun p ↦ by
    rw [hu]
    exact dite_eq_left p.2
  have hu0 : ∀ p : I × B, p.1 ∉ F → u p = 0 := fun p hp ↦ by
    rw [hu]
    exact dite_eq_right hp
  have hYsum : ((0 : J₀ → M), fun e ↦ ∑ β, u (e, β) • T β) =
      ∑ p : {p : I × B // p.1 ∈ F}, y p • atom J₀ T p.1 := by
    rw [← sum_smul_atom (J₀ := J₀) u, sum_on (fun p : I × B ↦ p.1 ∈ F)
      (f := fun p ↦ u p • atom J₀ T p) (fun p hp ↦ by
        change u p • atom J₀ T p = 0
        rw [hu0 p hp, zero_smul])]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hu1 p]
  refine ⟨fun e ↦ ∑ β, u (e, β) • T β,
    fun e ↦ T₀.sum_mem fun β _ ↦ T₀.smul_mem _ (hT.mem β), fun e he ↦ ?_, fun x hx hx0 ↦ ?_,
    fun e ↦ ?_⟩
  · exact Finset.sum_eq_zero fun β _ ↦ by rw [hu0 (e, β) he, zero_smul]
  · obtain ⟨z, hz, -⟩ := exists_coords (J₀ := J₀) hT F hx hx0
    have e : rightDers [((0 : J₀ → M), x), X + (0, fun e ↦ ∑ β, u (e, β) • T β)] P 1 =
        ∑ p : {p : I × B // p.1 ∈ F}, z p * (rightDers [atom J₀ T p.1, X] P 1 +
          ∑ q, y q * rightDers [atom J₀ T p.1, atom J₀ T q.1] P 1) := by
      rw [← unitBil_apply H.smooth, hz, hYsum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_add, map_sum]
      simp only [map_smul, smul_eq_mul, unitBil_apply]
    rw [e]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have k := hKy p
    have e2 : ∑ q, y q * rightDers [atom J₀ T p.1, atom J₀ T q.1] P 1 = ∑ q, K p q * y q :=
      Finset.sum_congr rfl fun q _ ↦ by rw [hK, mul_comm]
    rw [e2, k, hsrc, add_neg_cancel, mul_zero]
  · obtain ⟨W, hW⟩ : ∃ W, W = ∑ a, Real.exp (-(s * α₀ * d (Sum.inr e) a)) * ‖valAt X a‖ :=
      ⟨_, rfl⟩
    have hW0 : 0 ≤ W := by
      rw [hW]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hA0 : 0 ≤ R₀ :=
      (Finset.sum_nonneg fun b _ ↦ H.nonneg (Sum.inr e) b).trans (H.row_le (Sum.inr e))
    have hyle : ∀ β, |u (e, β)| ≤ 2 / c * (Fintype.card B * (R₀ * W)) := fun β ↦ by
      by_cases he : e ∈ F
      · rw [hu1 ⟨(e, β), he⟩, hy, abs_neg]
        have g0 : ∀ q : I × B, 0 ≤ 2 / c * (Real.exp (-(s * α₀ * d (Sum.inr e) (Sum.inr q.1))) *
            ∑ a, A (Sum.inr q.1) a * ‖valAt X a‖) := fun q ↦
          mul_nonneg (div_nonneg zero_le_two hc.le) (mul_nonneg (Real.exp_pos _).le
            (Finset.sum_nonneg fun a _ ↦ mul_nonneg (H.nonneg _ _) (norm_nonneg _)))
        have g1 : ∀ q : {p : I × B // p.1 ∈ F}, |K⁻¹ ⟨(e, β), he⟩ q * src q| ≤
            2 / c * (Real.exp (-(s * α₀ * d (Sum.inr e) (Sum.inr q.1.1))) *
              ∑ a, A (Sum.inr q.1.1) a * ‖valAt X a‖) := fun q ↦ by
          rw [abs_mul, ← mul_assoc]
          refine mul_le_mul (hdec ⟨(e, β), he⟩ q) ?_ (abs_nonneg _)
            (mul_nonneg (div_nonneg zero_le_two hc.le) (Real.exp_pos _).le)
          rw [hsrc]
          exact H.abs_atom_le hT _ hX
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ ↦ g1 q).trans
          ((sum_on_le (fun p : I × B ↦ p.1 ∈ F) (f := fun q ↦ 2 / c *
            (Real.exp (-(s * α₀ * d (Sum.inr e) (Sum.inr q.1))) *
              ∑ a, A (Sum.inr q.1) a * ‖valAt X a‖)) g0).trans ?_))
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two hc.le)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, hW, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have g2 := mul_le_mul_of_nonneg_right (H.conv_le hs0 hs1 (Sum.inr e) a)
          (norm_nonneg (valAt X a))
        rw [Finset.sum_mul] at g2
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun e' _ ↦ ?_))
          (g2.trans (le_of_eq ?_))
        · ring
        · ring
      · rw [hu0 (e, β) he, abs_zero]
        positivity
    rw [← hW]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ ↦ ?_ :
      _ ≤ ∑ _ : B, 2 / c * (Fintype.card B * (R₀ * W))).trans (le_of_eq ?_))
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hT.norm_le β)).trans (hyle β)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- **(2) `IsLift`.** The exact lift `Y` of a direction `X` to the links of `F`: its values lie in
    `T₀`, it vanishes off `F`, and the second derivative between `X + Y` and every field of the
    links of `F` is zero. -/
structure IsLift (P : (J₀ → M) × (I → M) → ℝ) (T₀ : Submodule ℝ M) (F : Set I)
    (X : (J₀ → M) × (I → M)) (Y : I → M) : Prop where
  /-- the values -/
  mem : ∀ e, Y e ∈ T₀
  /-- the support -/
  off : ∀ e, e ∉ F → Y e = 0
  /-- the equation of the lift -/
  zero : ∀ x : I → M, (∀ e, x e ∈ T₀) → (∀ e, e ∉ F → x e = 0) →
    rightDers [((0 : J₀ → M), x), X + (0, Y)] P 1 = 0

/-- **(2) `IsLift.unique`.** The exact lift is unique: the second derivative is coercive on the
    links of `F`. -/
theorem IsLift.unique (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T) {F : Set I}
    (hF : ∀ e ∈ F, e ∉ S) {X : (J₀ → M) × (I → M)} {Y Y' : I → M} (h : IsLift P T₀ F X Y)
    (h' : IsLift P T₀ F X Y') : Y = Y' := by
  have hD : ∀ e, (Y - Y') e ∈ T₀ := fun e ↦ T₀.sub_mem (h.mem e) (h'.mem e)
  have hD0 : ∀ e, e ∉ F → (Y - Y') e = 0 := fun e he ↦ by
    rw [Pi.sub_apply, h.off e he, h'.off e he, sub_zero]
  have e1 : X + ((0 : J₀ → M), Y) = X + (0, Y') + (0, Y - Y') := by
    refine Prod.ext ?_ ?_
    · change X.1 + 0 = X.1 + 0 + 0
      rw [add_zero, add_zero]
    · change X.2 + Y = X.2 + Y' + (Y - Y')
      abel
  have k := h.zero (Y - Y') hD hD0
  rw [e1, rightDers_two_add H.smooth, h'.zero (Y - Y') hD hD0, zero_add] at k
  choose z hz hzle using fun e ↦ hT.coords ((Y - Y') e) (hD e)
  have hv : ∀ p : I × B, p.1 ∈ S → z p.1 p.2 = 0 := fun p hp ↦ by
    have h0 : ‖(Y - Y') p.1‖ = 0 := by rw [hD0 p.1 fun h1 ↦ hF p.1 h1 hp, norm_zero]
    exact abs_nonpos_iff.mp ((hzle p.1 p.2).trans h0.le)
  have e2 : ∑ p : I × B, z p.1 p.2 • atom J₀ T p = ((0 : J₀ → M), Y - Y') := by
    rw [sum_smul_atom fun p : I × B ↦ z p.1 p.2]
    exact Prod.ext rfl (funext fun e ↦ (hz e).symm)
  have k1 := H.coercive (fun p ↦ z p.1 p.2) hv
  rw [e2, k] at k1
  have h0 : ∀ p ∈ (Finset.univ : Finset (I × B)), 0 ≤ z p.1 p.2 ^ 2 := fun p _ ↦ sq_nonneg _
  have k2 : ∑ p : I × B, z p.1 p.2 ^ 2 = 0 := by
    by_contra hne
    have h1 := mul_pos H.floor_pos (lt_of_le_of_ne (Finset.sum_nonneg h0) (Ne.symm hne))
    linarith
  refine sub_eq_zero.mp (funext fun e ↦ ?_)
  change (Y - Y') e = 0
  rw [hz e]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have h2 : z e β ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg h0).mp k2 (e, β) (Finset.mem_univ _)
  rw [(pow_eq_zero_iff two_ne_zero).mp h2, zero_smul]

/-- **(2) `IsLift.sum`.** The exact lift of a combination of directions. -/
theorem IsLift.sum (hP : ContDiff ℝ ∞ P) {κ : Type*} [Fintype κ] {F : Set I} (w : κ → ℝ)
    {X : κ → (J₀ → M) × (I → M)} {Y : κ → I → M} (h : ∀ j, IsLift P T₀ F (X j) (Y j)) :
    IsLift P T₀ F (∑ j, w j • X j) fun e ↦ ∑ j, w j • Y j e where
  mem e := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ((h j).mem e)
  off e he := Finset.sum_eq_zero fun j _ ↦ by rw [(h j).off e he, smul_zero]
  zero x hx hx0 := by
    have e1 : ((0 : J₀ → M), fun e ↦ ∑ j, w j • Y j e) = ∑ j, w j • ((0 : J₀ → M), Y j) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (Finset.sum_eq_zero fun j _ ↦ smul_zero (w j)).symm
      · rw [Prod.snd_sum]
        funext e
        rw [Finset.sum_apply]
        rfl
    have e2 : ∑ j, w j • X j + ((0 : J₀ → M), fun e ↦ ∑ j, w j • Y j e) =
        ∑ j, w j • (X j + (0, Y j)) := by
      rw [e1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_add _ _ _).symm
    rw [e2, ← unitBil_apply hP, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, unitBil_apply, (h j).zero x hx hx0, smul_zero]

/-- **(2) `turnDir`.** A linear map of the ring applied to every value of a direction. -/
def turnDir (τ : M →ₗ[ℝ] M) (X : (J₀ → M) × (I → M)) : (J₀ → M) × (I → M) :=
  (fun ℓ ↦ τ (X.1 ℓ), fun e ↦ τ (X.2 e))

/-- **(2) `UnitTurn`.** A TURN OF THE DIRECTIONS THAT THE SECOND DERIVATIVE DOES NOT SEE: a linear
    map of `T₀` onto itself, with the matrix `R` on the family, that applied at all links at once
    keeps the second derivative at the unit field. For a gauge invariant potential the conjugation
    with one element of the group is one. -/
structure UnitTurn (P : (J₀ → M) × (I → M) → ℝ) (T₀ : Submodule ℝ M) (T : B → M)
    (τ : M →ₗ[ℝ] M) (R : B → B → ℝ) : Prop where
  /-- it keeps the subspace -/
  mem : ∀ X ∈ T₀, τ X ∈ T₀
  /-- it is onto -/
  onto : ∀ X ∈ T₀, ∃ Y ∈ T₀, τ Y = X
  /-- its matrix on the family -/
  matrix : ∀ β, τ (T β) = ∑ γ, R β γ • T γ
  /-- it keeps the second derivative at the unit field -/
  keep : ∀ X Y, InAlg T₀ X → InAlg T₀ Y →
    rightDers [turnDir τ X, turnDir τ Y] P 1 = rightDers [X, Y] P 1

theorem UnitTurn.single {τ : M →ₗ[ℝ] M} {R : B → B → ℝ} (hτ : UnitTurn P T₀ T τ R) (e₀ e : I)
    (β : B) : τ ((Pi.single e₀ (T β) : I → M) e) =
      ∑ γ, R β γ • (Pi.single e₀ (T γ) : I → M) e := by
  by_cases h : e = e₀
  · rw [h, Pi.single_eq_same, hτ.matrix]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, map_zero]
    exact (Finset.sum_eq_zero fun γ _ ↦ by rw [Pi.single_eq_of_ne h, smul_zero]).symm

theorem UnitTurn.atom {τ : M →ₗ[ℝ] M} {R : B → B → ℝ} (hτ : UnitTurn P T₀ T τ R) (e₀ : I)
    (β : B) : turnDir τ (atom J₀ T (e₀, β)) = ∑ γ, R β γ • atom J₀ T (e₀, γ) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine (funext fun ℓ ↦ map_zero τ : _ = (0 : J₀ → M)).trans ?_
    exact (Finset.sum_eq_zero fun γ _ ↦ smul_zero (R β γ)).symm
  · rw [Prod.snd_sum]
    funext e
    rw [Finset.sum_apply]
    exact hτ.single e₀ e β

/-- **(2) `IsLift.turn`.** THE EXACT LIFT TURNS WITH THE DIRECTION. -/
theorem IsLift.turn {F : Set I} {X : (J₀ → M) × (I → M)} {Y : I → M} (h : IsLift P T₀ F X Y)
    (hX : InAlg T₀ X) {τ : M →ₗ[ℝ] M} {R : B → B → ℝ} (hτ : UnitTurn P T₀ T τ R) :
    IsLift P T₀ F (turnDir τ X) fun e ↦ τ (Y e) where
  mem e := hτ.mem _ (h.mem e)
  off e he := by rw [h.off e he, map_zero]
  zero x hx hx0 := by
    classical
    choose w hw hwe using fun e ↦ hτ.onto (x e) (hx e)
    obtain ⟨x', hx'⟩ : ∃ x' : I → M, ∀ e, x' e = if e ∈ F then w e else 0 := ⟨_, fun _ ↦ rfl⟩
    have hm : ∀ e, x' e ∈ T₀ := fun e ↦ by
      rw [hx']
      by_cases he : e ∈ F
      · rw [ite_eq_left he]
        exact hw e
      · rw [ite_eq_right he]
        exact T₀.zero_mem
    have h0 : ∀ e, e ∉ F → x' e = 0 := fun e he ↦ by rw [hx', ite_eq_right he]
    have e1 : ((0 : J₀ → M), x) = turnDir τ ((0 : J₀ → M), x') := by
      refine Prod.ext (funext fun ℓ ↦ (map_zero τ).symm) (funext fun e ↦ ?_)
      change x e = τ (x' e)
      by_cases he : e ∈ F
      · rw [hx', ite_eq_left he, hwe]
      · rw [h0 e he, hx0 e he, map_zero]
    have e2 : turnDir τ X + ((0 : J₀ → M), fun e ↦ τ (Y e)) = turnDir τ (X + (0, Y)) := by
      refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
      · change τ (X.1 ℓ) + 0 = τ (X.1 ℓ + 0)
        rw [add_zero, add_zero]
      · exact (map_add τ (X.2 e) (Y e)).symm
    rw [e1, e2, hτ.keep _ _ (inAlg_fine hm) (inAlg_add hX (inAlg_fine h.mem))]
    exact h.zero x' hm h0

end Lift

/-! ## Section 3. The lifts of a few sets of links, cut off near them -/

section Frame

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] {A₀ C B I J₀ : Type*} [Fintype A₀]
  [Fintype C] [Fintype B] [Fintype I] [Fintype J₀] [DecidableEq A₀] [DecidableEq C]
  [DecidableEq I] {P : (J₀ → M) × (I → M) → ℝ} {T₀ : Submodule ℝ M} {T : B → M} {S : Finset I}
  {d A : J₀ ⊕ I → J₀ ⊕ I → ℝ} {α₀ R₀ c s : ℝ}

/-- **(3) `liftNum`.** The number of an exact lift: `2 b² R₀ / c`. -/
def liftNum (b : ℕ) (R₀ c : ℝ) : ℝ := 2 * (b : ℝ) ^ 2 * R₀ / c

theorem sum_exp_atom_le (hT : LinkFamily T₀ T) (w : J₀ ⊕ I → ℝ) (hw : ∀ a, 0 ≤ w a) (p : I × B) :
    ∑ a, w a * ‖valAt (atom J₀ T p) a‖ ≤ w (Sum.inr p.1) := by
  classical
  rw [Finset.sum_eq_single (Sum.inr p.1 : J₀ ⊕ I) (fun a _ ha ↦ by
    rw [valAt_atom_of_ne p ha, norm_zero, mul_zero]) fun h ↦ absurd (Finset.mem_univ _) h]
  exact mul_le_of_le_one_right (hw _) (norm_valAt_atom_le hT p _)

/-- **(3) `LiftTail`.** WHAT THE CUT OF THE LIFTS LEAVES OUT: for every coordinate a field `t` of
    the free links off the sets and off `Λ'` that falls off from its set with the rate `t₀`. Its
    pairing with ANY field `x` of the free links off the sets, near or far, is minus the pairing of
    the cut lift with `x`: for the exact lift the two add to zero. -/
structure LiftTail (P : (J₀ → M) × (I → M) → ℝ) (T₀ : Submodule ℝ M) (S Λ' : Finset I)
    (ι : A₀ × C → I) (d : J₀ ⊕ I → J₀ ⊕ I → ℝ) (l t₀ : ℝ)
    (E : A₀ × (C × B) → (J₀ → M) × (I → M)) (t : A₀ × (C × B) → I → M) : Prop where
  /-- the values -/
  mem : ∀ i e, t i e ∈ T₀
  /-- the support -/
  off : ∀ i e, (e ∈ S ∨ e ∈ Λ' ∨ ∃ p, ι p = e) → t i e = 0
  /-- the decay -/
  le : ∀ i e, ‖t i e‖ ≤ l * Real.exp (-(t₀ * d (Sum.inr e) (Sum.inr (ι (i.1, i.2.1)))))
  /-- the pairing -/
  pair : ∀ i (x : I → M), (∀ e, x e ∈ T₀) → (∀ e, (e ∈ S ∨ ∃ p, ι p = e) → x e = 0) →
    rightDers [((0 : J₀ → M), x), E i] P 1 =
      -rightDers [((0 : J₀ → M), x), ((0 : J₀ → M), t i)] P 1

/-- **(3) `UnitForm.exists_setLifts`.** THE LIFTS OF A FEW SETS OF LINKS, CUT OFF NEAR THEM. For
    every coordinate of the links `ι p` a direction `E`: the element of the family at its link, and
    at the links of `Λ'` its exact lift. The directions do not read the coarse field: they are a
    `SetFrame` with every coarse field `v`, itself without a lift. Their values are at most
    `1 + liftNum`, they turn with every `UnitTurn` of the potential, what the cut leaves out is a
    `LiftTail`, and the mixed second derivative of a combination of them with a direction at the
    links of `Λ` is small with the distance `D` from the sets to the end of `Λ'`. -/
theorem UnitForm.exists_setLifts (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    {ι : A₀ × C → I} (hι : Function.Injective ι) (hown : ∀ p, ι p ∉ S) {Λ Λ' : Finset I}
    (hΛS : ∀ e ∈ Λ, e ∉ S) (hΛι : ∀ p, ι p ∉ Λ) (hsub : Λ' ⊆ Λ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : s * (Fintype.card B * R₀) ≤ c / 2) {D : ℝ}
    (hD : ∀ e, e ∉ S → e ∉ Λ' → (∀ p, ι p ≠ e) → ∀ p, D ≤ d (Sum.inr e) (Sum.inr (ι p))) :
    ∃ E : A₀ × (C × B) → (J₀ → M) × (I → M),
      (∀ (Λ₀ : Finset J₀) (v : J₀ → M), (∀ ℓ, v ℓ ∈ T₀) → (∀ ℓ, ℓ ∉ Λ₀ → v ℓ = 0) →
        SetFrame T₀ T ι S Λ Λ' Λ₀ E (v, 0)) ∧
      (∀ i e, ‖(E i).2 e‖ ≤ 1 + liftNum (Fintype.card B) R₀ c) ∧
      (∀ (τ : M →ₗ[ℝ] M) (R : B → B → ℝ), UnitTurn P T₀ T τ R → ∀ a k β e,
        τ ((E (a, k, β)).2 e) = ∑ γ, R β γ • (E (a, k, γ)).2 e) ∧
      (∃ t, LiftTail P T₀ S Λ' ι d (liftNum (Fintype.card B) R₀ c) (s * α₀) E t) ∧
      ∀ X, DirOn T₀ (∅ : Set J₀) (Λ : Set I) X → ∀ z : A₀ × (C × B) → ℝ,
        |rightDers [X, ∑ i, z i • E i] P 1| ≤ (∑ i, |z i|) * (Λ.card * (R₀ *
          (liftNum (Fintype.card B) R₀ c * Real.exp (-(s * α₀ * D)))) * ‖X‖) := by
  classical
  have hc := H.floor_pos
  have hr := mul_nonneg hs0 H.rate_nonneg
  choose Y hYm hY0 hYx hYb using fun i : A₀ × (C × B) ↦
    H.exists_lift hT {e | e ∉ S ∧ ∀ p, ι p ≠ e} (fun e he ↦ he.1) hs0 hs1 hs
      (inAlg_atom (J₀ := J₀) hT (ι (i.1, i.2.1), i.2.2))
  have hR : ∀ e : I, 0 ≤ R₀ := fun e ↦
    (Finset.sum_nonneg fun b _ ↦ H.nonneg (Sum.inr e) b).trans (H.row_le (Sum.inr e))
  have hln : ∀ e : I, 0 ≤ liftNum (Fintype.card B) R₀ c := fun e ↦ by
    have := hR e
    unfold liftNum
    positivity
  have hYe : ∀ i e, ‖Y i e‖ ≤ liftNum (Fintype.card B) R₀ c *
      Real.exp (-(s * α₀ * d (Sum.inr e) (Sum.inr (ι (i.1, i.2.1))))) := fun i e ↦
    (hYb i e).trans (mul_le_mul_of_nonneg_left (sum_exp_atom_le hT
      (fun a ↦ Real.exp (-(s * α₀ * d (Sum.inr e) a))) (fun a ↦ (Real.exp_pos _).le) _) (hln e))
  obtain ⟨E, hE⟩ : ∃ E : A₀ × (C × B) → (J₀ → M) × (I → M), ∀ i, E i = ((0 : J₀ → M),
      fun e ↦ if e ∈ Λ' then Y i e else (Pi.single (ι (i.1, i.2.1)) (T i.2.2) : I → M) e) :=
    ⟨_, fun _ ↦ rfl⟩
  have hE2 : ∀ i e, (E i).2 e = if e ∈ Λ' then Y i e else
      (Pi.single (ι (i.1, i.2.1)) (T i.2.2) : I → M) e := fun i e ↦ by rw [hE]
  have hιΛ' : ∀ p, ι p ∉ Λ' := fun p h ↦ hΛι p (hsub h)
  have hlift : ∀ i : A₀ × (C × B), IsLift P T₀ {e | e ∉ S ∧ ∀ p, ι p ≠ e}
      (atom J₀ T (ι (i.1, i.2.1), i.2.2)) (Y i) := fun i ↦ ⟨hYm i, hY0 i, hYx i⟩
  obtain ⟨t, ht⟩ : ∃ t : A₀ × (C × B) → I → M, ∀ i e, t i e = if e ∈ Λ' then 0 else Y i e :=
    ⟨_, fun _ _ ↦ rfl⟩
  have htm : ∀ i e, t i e ∈ T₀ := fun i e ↦ by
    rw [ht]
    by_cases he : e ∈ Λ'
    · rw [ite_eq_left he]
      exact T₀.zero_mem
    · rw [ite_eq_right he]
      exact hYm i e
  have hsplit : ∀ i, atom J₀ T (ι (i.1, i.2.1), i.2.2) + ((0 : J₀ → M), Y i) =
      E i + ((0 : J₀ → M), t i) := fun i ↦ by
    rw [hE]
    refine Prod.ext rfl (funext fun e ↦ ?_)
    change (Pi.single (ι (i.1, i.2.1)) (T i.2.2) : I → M) e + Y i e =
      (if e ∈ Λ' then Y i e else (Pi.single (ι (i.1, i.2.1)) (T i.2.2) : I → M) e) + t i e
    rw [ht]
    by_cases he : e ∈ Λ'
    · rw [ite_eq_left he, ite_eq_left he, add_zero, Pi.single_eq_of_ne fun h ↦
        hιΛ' (i.1, i.2.1) (by rwa [h] at he), zero_add]
    · rw [ite_eq_right he, ite_eq_right he]
  have hpair : ∀ i (x : I → M), (∀ e, x e ∈ T₀) → (∀ e, (e ∈ S ∨ ∃ p, ι p = e) → x e = 0) →
      rightDers [((0 : J₀ → M), x), E i] P 1 =
        -rightDers [((0 : J₀ → M), x), ((0 : J₀ → M), t i)] P 1 := fun i x hx hx0 ↦ by
    have k := hYx i x hx fun e he ↦ hx0 e (by
      by_contra h
      push Not at h
      exact he ⟨h.1, h.2⟩)
    rw [hsplit, rightDers_two_add H.smooth] at k
    linarith
  refine ⟨E, fun Λ₀ v hv hv0 ↦ ?_, fun i e ↦ ?_, fun τ R hτ a k β e ↦ ?_, ?_, fun X hX z ↦ ?_⟩
  · refine ⟨hι, hown, hΛS, hΛι, hsub, fun i ↦ by rw [hE], fun a k β p ↦ ?_, fun i e he hp ↦ ?_,
      fun i e ↦ ?_, fun p ↦ rfl, fun e _ _ ↦ rfl, fun e ↦ T₀.zero_mem, hv, hv0⟩
    · rw [hE2, ite_eq_right (hιΛ' p)]
      by_cases h : p = (a, k)
      · rw [ite_eq_left h, h]
        exact Pi.single_eq_same _ _
      · rw [ite_eq_right h]
        exact Pi.single_eq_of_ne (fun h' ↦ h (hι h')) _
    · rw [hE2, ite_eq_right he]
      exact Pi.single_eq_of_ne (fun h' ↦ hp (i.1, i.2.1) h'.symm) _
    · rw [hE2]
      by_cases he : e ∈ Λ'
      · rw [ite_eq_left he]
        exact hYm i e
      · rw [ite_eq_right he]
        by_cases h : e = ι (i.1, i.2.1)
        · rw [h, Pi.single_eq_same]
          exact hT.mem _
        · rw [Pi.single_eq_of_ne h]
          exact T₀.zero_mem
  · rw [hE2]
    by_cases he : e ∈ Λ'
    · rw [ite_eq_left he]
      have k1 : Real.exp (-(s * α₀ * d (Sum.inr e) (Sum.inr (ι (i.1, i.2.1))))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (H.dist_nonneg _ _)))
      have k2 := (hYe i e).trans (mul_le_of_le_one_right (hln e) k1)
      linarith
    · rw [ite_eq_right he]
      have k := norm_valAt_atom_le (J₀ := J₀) hT (ι (i.1, i.2.1), i.2.2) (Sum.inr e)
      have k3 := hln e
      change ‖(Pi.single (ι (i.1, i.2.1)) (T i.2.2) : I → M) e‖ ≤ 1 at k
      linarith
  · have h1 := (hlift (a, k, β)).turn (inAlg_atom hT _) hτ
    rw [hτ.atom] at h1
    have h2 := h1.unique H hT (fun e he ↦ he.1)
      (IsLift.sum H.smooth (R β) fun γ ↦ hlift (a, k, γ))
    rw [hE2]
    by_cases he : e ∈ Λ'
    · rw [ite_eq_left he]
      refine (congrFun h2 e).trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
      rw [hE2, ite_eq_left he]
    · rw [ite_eq_right he]
      refine (hτ.single (ι (a, k)) e β).trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
      rw [hE2, ite_eq_right he]
  · refine ⟨t, htm, fun i e he ↦ ?_, fun i e ↦ ?_, hpair⟩
    · rw [ht]
      by_cases hΛ : e ∈ Λ'
      · rw [ite_eq_left hΛ]
      · rw [ite_eq_right hΛ]
        exact hY0 i e fun h ↦ he.elim (fun h' ↦ h.1 h') fun h' ↦ h'.elim hΛ fun ⟨p, hp⟩ ↦ h.2 p hp
    · rw [ht]
      by_cases hΛ : e ∈ Λ'
      · rw [ite_eq_left hΛ, norm_zero]
        exact mul_nonneg (hln e) (Real.exp_pos _).le
      · rw [ite_eq_right hΛ]
        exact hYe i e
  · have hX1 : X = ((0 : J₀ → M), X.2) := Prod.ext (funext fun ℓ ↦
      hX.coarse_off ℓ (Set.notMem_empty ℓ)) rfl
    have hzero : ∀ i, rightDers [X, E i] P 1 = -rightDers [X, ((0 : J₀ → M), t i)] P 1 :=
      fun i ↦ by
        have k := hpair i X.2 hX.fine fun e he ↦ hX.fine_off e fun h ↦ he.elim (hΛS e h)
          fun ⟨p, hp⟩ ↦ hΛι p (by rwa [hp])
        rwa [← hX1] at k
    have htn : ∀ i e, ‖t i e‖ ≤ liftNum (Fintype.card B) R₀ c * Real.exp (-(s * α₀ * D)) :=
      fun i e ↦ by
        have k0 := mul_nonneg (hln e) (Real.exp_pos (-(s * α₀ * D))).le
        rw [ht]
        by_cases he : e ∈ Λ'
        · rw [ite_eq_left he, norm_zero]
          exact k0
        · rw [ite_eq_right he]
          by_cases hF : e ∉ S ∧ ∀ p, ι p ≠ e
          · refine (hYe i e).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (neg_le_neg (mul_le_mul_of_nonneg_left (hD e hF.1 he hF.2 _) hr))) (hln e))
          · rw [hY0 i e hF, norm_zero]
            exact k0
    have hXa : InAlg T₀ X := by
      rw [hX1]
      exact inAlg_fine hX.fine
    have hb : ∀ i, |rightDers [X, E i] P 1| ≤ Λ.card * (R₀ *
        (liftNum (Fintype.card B) R₀ c * Real.exp (-(s * α₀ * D)))) * ‖X‖ := fun i ↦ by
      rw [hzero, abs_neg]
      refine (H.rows _ _ hXa (inAlg_fine (htm i))).trans ?_
      rw [Fintype.sum_sum_type]
      have z1 : ∑ ℓ : J₀, ∑ b, A (Sum.inl ℓ) b * (‖valAt X (Sum.inl ℓ)‖ *
          ‖valAt ((0 : J₀ → M), t i) b‖) = 0 := Finset.sum_eq_zero fun ℓ _ ↦
        Finset.sum_eq_zero fun b _ ↦ by
          have e0 : valAt X (Sum.inl ℓ) = 0 := hX.coarse_off ℓ (Set.notMem_empty ℓ)
          rw [e0, norm_zero, zero_mul, mul_zero]
      have z2 : ∑ e : I, ∑ b, A (Sum.inr e) b * (‖valAt X (Sum.inr e)‖ *
          ‖valAt ((0 : J₀ → M), t i) b‖) = ∑ e ∈ Λ, ∑ b, A (Sum.inr e) b *
            (‖valAt X (Sum.inr e)‖ * ‖valAt ((0 : J₀ → M), t i) b‖) :=
        (Finset.sum_subset (Finset.subset_univ Λ) fun e _ he ↦ Finset.sum_eq_zero fun b _ ↦ by
          have e0 : valAt X (Sum.inr e) = 0 := hX.fine_off e he
          rw [e0, norm_zero, zero_mul, mul_zero]).symm
      rw [z1, z2, zero_add]
      have z3 : ∀ e ∈ Λ, ∑ b, A (Sum.inr e) b * (‖valAt X (Sum.inr e)‖ *
          ‖valAt ((0 : J₀ → M), t i) b‖) ≤ R₀ * (liftNum (Fintype.card B) R₀ c *
            Real.exp (-(s * α₀ * D))) * ‖X‖ := fun e _ ↦ by
        have k0 := mul_nonneg (hln e) (Real.exp_pos (-(s * α₀ * D))).le
        have k1 : ‖valAt X (Sum.inr e)‖ ≤ ‖X‖ := (norm_le_pi_norm X.2 e).trans (norm_snd_le X)
        have k2 : ∀ b, ‖valAt ((0 : J₀ → M), t i) b‖ ≤
            liftNum (Fintype.card B) R₀ c * Real.exp (-(s * α₀ * D)) := fun b ↦ by
          cases b with
          | inl ℓ =>
            change ‖(0 : M)‖ ≤ _
            rw [norm_zero]
            exact k0
          | inr e' => exact htn i e'
        refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul k1 (k2 b) (norm_nonneg _) (norm_nonneg _)) (H.nonneg _ b)).trans ?_
        rw [← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right (H.row_le _)
          (mul_nonneg (norm_nonneg _) k0)).trans (le_of_eq ?_)
        ring
      refine (Finset.sum_le_sum z3).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have e : rightDers [X, ∑ i, z i • E i] P 1 = ∑ i, z i * rightDers [X, E i] P 1 := by
      rw [← unitBil_apply H.smooth, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, unitBil_apply]
    rw [e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

end Frame

/-! ## Section 4. The potential of a few sets of links as two moves from the unit field -/

section Read

variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] [CompleteSpace M] {A₀ C B I J₀ : Type*} [Fintype A₀] [Fintype C]
  [Fintype B] [Fintype I] [Fintype J₀] [DecidableEq A₀] [DecidableEq C] [DecidableEq I]
  {ρ : G →* M} {T₀ : Submodule ℝ M} {T : B → M} {co : B → G → ℝ} {ex : M → G} {ϑ₀ : ℝ}
  {P : (J₀ → M) × (I → M) → ℝ} {S : Finset I} {d A : J₀ ⊕ I → J₀ ⊕ I → ℝ} {α₀ R₀ c s : ℝ}

theorem inAlg_of_dirOn {Λ₀ : Set J₀} {Λ : Set I} {X : (J₀ → M) × (I → M)}
    (h : DirOn T₀ Λ₀ Λ X) : InAlg T₀ X := fun a ↦ by
  cases a with
  | inl ℓ => exact h.coarse ℓ
  | inr e => exact h.fine e

/-- **(4) `sum_abs_co_le`.** The sum of the coordinates of near fields of the sets. -/
theorem sum_abs_co_le (hL : LinkChart ρ T₀ T co ex ϑ₀) {ϑ₂ : ℝ} (hϑ₂ : ϑ₂ ≤ ϑ₀)
    {x : A₀ → C → G} (hx : ∀ a k, ‖ρ (x a k) - 1‖ ≤ ϑ₂) :
    ∑ i : A₀ × (C × B), |co i.2.2 (x i.1 i.2.1)| ≤
      (Fintype.card (A₀ × (C × B)) : ℝ) * (2 * ϑ₂) := by
  refine (Finset.sum_le_sum fun i _ ↦ (?_ : _ ≤ 2 * ϑ₂)).trans (le_of_eq ?_)
  · exact (hL.co_le _ _ ((hx _ _).trans hϑ₂)).trans
      (mul_le_mul_of_nonneg_left (hx _ _) zero_le_two)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **(4) `cutNum`.** What the cut of the lifts at the distance `D` leaves of the mixed second
    derivative with the integrated links: `n` coordinates of the size `2 ϑ₂`, `l` links. -/
def cutNum (n l b : ℕ) (R₀ c t ϑ₂ D : ℝ) : ℝ :=
  (n : ℝ) * (2 * ϑ₂) * ((l : ℝ) * (R₀ * (liftNum b R₀ c * Real.exp (-(t * D)))))

/-- **(4) `UnitForm.exists_nearMoves`.** THE POTENTIAL OF THE FIELDS OF A FEW SETS OF LINKS, READ AS
    TWO MOVES, FROM ITS SECOND DERIVATIVE AT THE UNIT FIELD. A potential with a `UnitForm` has, for
    every few sets of links with their neighbourhoods `Λ' ⊆ Λ`, ONE family of cut lifts `E` that
    serves every coarse field `V`: wherever the potential is local at `Λ` and its third derivative
    near the unit is at most `K₃`, it is read as two moves from the unit field with the background
    `v`, a field of the coarse links `Λ₀` near the sets. -/
theorem UnitForm.exists_nearMoves (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    (hL : LinkChart ρ T₀ T co ex ϑ₀) {ι : A₀ × C → I} (hι : Function.Injective ι)
    (hown : ∀ p, ι p ∉ S) {Λ Λ' : Finset I} (hΛS : ∀ e ∈ Λ, e ∉ S) (hΛι : ∀ p, ι p ∉ Λ)
    (hsub : Λ' ⊆ Λ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : s * (Fintype.card B * R₀) ≤ c / 2) {D : ℝ}
    (hD : ∀ e, e ∉ S → e ∉ Λ' → (∀ p, ι p ≠ e) → ∀ p, D ≤ d (Sum.inr e) (Sum.inr (ι p)))
    {ϑ ϑ₁ ϑ₂ r : ℝ} (hϑ₁0 : 0 ≤ ϑ₁) (hϑ₁ : ϑ₁ ≤ ϑ₀) (hϑ₂0 : 0 ≤ ϑ₂) (hϑ₂ : ϑ₂ ≤ ϑ₀)
    (hϑ₁' : ϑ₁ ≤ 1 / 20) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10) (hϑ : 8 * ϑ₁ + 2 * r ≤ ϑ)
    (hϑ₂' : ϑ₂ ≤ ϑ) (hR₀ : 0 ≤ R₀) (hr1 : (Fintype.card (A₀ × (C × B)) : ℝ) * (2 * ϑ₂) *
      (1 + liftNum (Fintype.card B) R₀ c) ≤ r) :
    ∃ E : A₀ × (C × B) → (J₀ → M) × (I → M),
      (∀ i e, ‖(E i).2 e‖ ≤ 1 + liftNum (Fintype.card B) R₀ c) ∧
      (∀ (τ : M →ₗ[ℝ] M) (R : B → B → ℝ), UnitTurn P T₀ T τ R → ∀ a k β e,
        τ ((E (a, k, β)).2 e) = ∑ γ, R β γ • (E (a, k, γ)).2 e) ∧
      (∃ t, LiftTail P T₀ S Λ' ι d (liftNum (Fintype.card B) R₀ c) (s * α₀) E t) ∧
      ∀ (Λ₀ : Finset J₀) (v V : J₀ → M) {τ₀ K₃ : ℝ}, (∀ ℓ, v ℓ ∈ T₀) →
        (∀ ℓ, ℓ ∉ Λ₀ → v ℓ = 0) → (∀ ℓ, ‖v ℓ‖ ≤ r) → 0 ≤ K₃ →
        (∀ (V' : J₀ → G) (U : I → G), (∀ ℓ, ‖ρ (V' ℓ) - 1‖ ≤ ϑ) → (∀ e, ‖ρ (U e) - 1‖ ≤ ϑ) →
          ∀ X Y Z, DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} X →
            DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Y →
            DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Z →
            |rightDers [X, Y, Z] P (pointOf ρ V' U)| ≤ K₃ * (‖X‖ * ‖Y‖ * ‖Z‖)) →
        FarPart P V (fun ℓ ↦ NormedSpace.exp (v ℓ)) S ρ Λ Λ' ι ϑ τ₀ →
        SetFrame T₀ T ι S Λ Λ' Λ₀ E (v, 0) ∧
          (∀ x : A₀ → C → G, (∀ a k, ‖ρ (x a k) - 1‖ ≤ ϑ₂) → ‖movedDir co E (v, 0) x‖ ≤ r) ∧
          NearMoves P 1 (moveOf T co Λ) E (v, 0)
            (farPot P V (fun ℓ ↦ NormedSpace.exp (v ℓ)) S ρ Λ ι)
            (fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1))
            (fun p ↦ P (V, unitOn S ρ
              (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E (v, 0) x).2) p)))
            (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ (Λ : Set I))
            (τ₀ + 0 + cutNum (Fintype.card (A₀ × (C × B))) Λ.card (Fintype.card B) R₀ c (s * α₀)
                ϑ₂ D * (2 * ϑ₁) + (K₃ * ((2 * ϑ₁) * (2 * ϑ₁) * r) +
              K₃ * ((2 * ϑ₁) * r * r) + K₃ * (r * r * r)) / 2) := by
  obtain ⟨E, hE1, hE2, hE4, hE5, hE3⟩ := H.exists_setLifts hT hι hown hΛS hΛι hsub hs0 hs1 hs hD
  refine ⟨E, hE2, hE4, hE5, fun Λ₀ v V {τ₀ K₃} hv hv0 hvr hK₃ hthree hfar ↦ ?_⟩
  have F := hE1 Λ₀ v hv hv0
  have hc := H.floor_pos
  have hln : 0 ≤ liftNum (Fintype.card B) R₀ c := by
    unfold liftNum
    positivity
  have hsize : ∀ x : A₀ → C → G, (∀ a k, ‖ρ (x a k) - 1‖ ≤ ϑ₂) →
      ‖movedDir co E (v, 0) x‖ ≤ r := fun x hx ↦ by
    refine norm_prod_le_iff.mpr ⟨?_, (pi_norm_le_iff_of_nonneg hr0).mpr fun e ↦ ?_⟩
    · rw [movedDir_fst F]
      exact (pi_norm_le_iff_of_nonneg hr0).mpr hvr
    · rw [movedDir_snd]
      change ‖∑ i : A₀ × (C × B), co i.2.2 (x i.1 i.2.1) • (E i).2 e + (0 : M)‖ ≤ r
      rw [add_zero]
      refine (norm_sum_le _ _).trans (le_trans ?_ hr1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_co_le hL hϑ₂ hx)
        (add_nonneg zero_le_one hln))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hE2 i e) (abs_nonneg _)
  refine ⟨F, hsize, ?_⟩
  refine nearMoves_of_links hL F H.smooth hϑ₁0 hϑ₁ hϑ₂ hϑ₁' hr0 hr hϑ hϑ₂' hsize (fun x _ ↦ ?_)
    (fun X hX x hx ↦ ?_) (by unfold cutNum; positivity) hK₃ hthree hfar
  · rw [H.slope _ (inAlg_of_dirOn (dirOn_movedDir F x)), abs_zero]
  · refine (hE3 X hX _).trans ?_
    have k := mul_le_mul_of_nonneg_right (sum_abs_co_le (T := T) hL hϑ₂ hx)
      (by positivity : 0 ≤ (Λ.card : ℝ) * (R₀ * (liftNum (Fintype.card B) R₀ c *
        Real.exp (-(s * α₀ * D)))) * ‖X‖)
    refine k.trans (le_of_eq ?_)
    unfold cutNum
    ring

end Read

end

end Aperanton.LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D
