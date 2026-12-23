/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VarianceOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# The centre flip of the slice, and the characters of the winding lines against the squares

Namespace `Aperanton.CentreFlipOfTheSlice4D`.

## The statement it supplies
* `integral_flipAt`, `integral_flipOn`: the Haar integral over the fields of the slice does not
  change when the value of every link of a finite set is multiplied on the right by a fixed
  group element.
* `walkVal_mul_central`, `hol_mul_central`: for a field `z` of central elements, the value of a
  walk at the field `V z` is its value at `V` times its value at `z`; the holonomy of a square
  whose two pairs of parallel links carry equal values of `z` does not change.
* `integral_odd_mul_even_eq_zero`: THE CENTRE FLIP. For a field `z` of central elements with
  equal values on the two pairs of parallel links of every square, a continuous function `A`
  that changes its sign under `V ↦ V z` and a continuous function `F` that does not: the integral
  of `A F` against the weight of the slice is `0`, at every coupling.
* `cutSign`, `cutSign_square`: the field `-1` at the links of one direction that start at one
  plane, `1` elsewhere; it has equal values on the two pairs of parallel links of every square.
* `lineWalk`, `cutCount`, `walkVal_lineWalk_cutSign`, `walkVal_lineWalk_cutSign_of_ne`: a straight
  walk in the direction of the cut takes the value `(-1)^(number of its steps that start at the
  plane)` at `cutSign`; a straight walk in another direction takes the value `1`.
* `integral_line_mul_even_eq_zero`, `integral_line_eq_zero`, `integral_line_mul_square_eq_zero`,
  `cov_line_square_eq_zero`, `integral_line_mul_line_eq_zero`: for a straight walk with exactly
  one step at the plane (a line that winds once around the slice): its character has mean `0`
  under the weight of the slice, mean `0` against the character of every square, covariance `0`
  with the character of every square, and mean `0` against the character of every straight walk
  in another direction.
* `cutCount_side_four`: on the side four a straight walk of four steps has exactly one step at
  every plane.

## From which hypotheses
None on the coupling. The slice has any sides.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: in the sum over the pairs of the 240 closed
walks of four links of the squares of the covariances of their characters, every pair of a line
and a square and every pair of two lines in different directions is `0`.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CentreFlipOfTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareOfTheSlice4D (integral_slice_resample_real)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal walkVal_cons dirVal continuous_walkVal)
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.ClayYangMillsDefs (su2NegOne)
open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_mem_center charPlaq_negOne_mul)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Fields multiplied by central elements -/

section Algebra

variable {M : Fin 3 → ℕ}

/-- The field with the value `V e * z` at the link `e`. -/
def flipAt (e : Link3D M) (z : SU2Group) (V : Link3D M → SU2Group) : Link3D M → SU2Group :=
  Function.update V e (V e * z)

theorem continuous_flipAt (e : Link3D M) (z : SU2Group) : Continuous (flipAt e z) := by
  unfold flipAt
  exact Continuous.update continuous_id e ((continuous_apply e).mul continuous_const)

/-- The field multiplied on the right by `z e` at the links of a finite set. -/
def flipOn (S : Finset (Link3D M)) (z : Link3D M → SU2Group) (V : Link3D M → SU2Group) :
    Link3D M → SU2Group := fun e ↦ if e ∈ S then V e * z e else V e

theorem continuous_flipOn (S : Finset (Link3D M)) (z : Link3D M → SU2Group) :
    Continuous (flipOn S z) := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : e ∈ S
  · have h : (fun V : Link3D M → SU2Group ↦ flipOn S z V e) = fun V ↦ V e * z e :=
      funext fun V ↦ by simp [flipOn, he]
    rw [h]
    exact (continuous_apply e).mul continuous_const
  · have h : (fun V : Link3D M → SU2Group ↦ flipOn S z V e) = fun V ↦ V e :=
      funext fun V ↦ by simp [flipOn, he]
    rw [h]
    exact continuous_apply e

theorem flipOn_empty (z : Link3D M → SU2Group) (V : Link3D M → SU2Group) :
    flipOn ∅ z V = V := by
  funext e
  simp [flipOn]

theorem flipOn_insert {a : Link3D M} {S : Finset (Link3D M)} (ha : a ∉ S)
    (z : Link3D M → SU2Group) (V : Link3D M → SU2Group) :
    flipOn (insert a S) z V = flipAt a (z a) (flipOn S z V) := by
  funext e
  by_cases hea : e = a
  · subst hea
    simp [flipOn, flipAt, ha]
  · by_cases heS : e ∈ S
    · simp [flipOn, flipAt, hea, heS]
    · simp [flipOn, flipAt, hea, heS]

/-- A central element in the form of a conjugation. -/
theorem conj_of_mem_center {z : SU2Group} (hz : z ∈ Subgroup.center SU2Group) (g : SU2Group) :
    z * g * z⁻¹ = g := by
  rw [← Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

/-- **The value of a walk at a field multiplied by central elements** is its value at the field
times its value at the central elements. -/
theorem walkVal_mul_central (z : Link3D M → SU2Group)
    (hz : ∀ e, z e ∈ Subgroup.center SU2Group) (V : Link3D M → SU2Group)
    (g : List (Link3D M × Bool)) :
    walkVal g (fun e ↦ V e * z e) = walkVal g V * walkVal g z := by
  induction g with
  | nil => simp [walkVal]
  | cons x g ih =>
    obtain ⟨e, b⟩ := x
    rw [walkVal_cons, walkVal_cons, walkVal_cons, ih]
    cases b
    · have h := conj_of_mem_center (hz e) (walkVal g V)
      change V e * z e * (walkVal g V * walkVal g z) = V e * walkVal g V * (z e * walkVal g z)
      calc V e * z e * (walkVal g V * walkVal g z)
          = V e * (z e * walkVal g V * (z e)⁻¹) * (z e * walkVal g z) := by group
        _ = V e * walkVal g V * (z e * walkVal g z) := by rw [h]
    · have h := conj_of_mem_center ((Subgroup.center SU2Group).inv_mem (hz e))
        ((V e)⁻¹ * walkVal g V)
      change (V e * z e)⁻¹ * (walkVal g V * walkVal g z) =
        (V e)⁻¹ * walkVal g V * ((z e)⁻¹ * walkVal g z)
      calc (V e * z e)⁻¹ * (walkVal g V * walkVal g z)
          = (z e)⁻¹ * ((V e)⁻¹ * walkVal g V) * ((z e)⁻¹)⁻¹ * ((z e)⁻¹ * walkVal g z) := by
            group
        _ = (V e)⁻¹ * walkVal g V * ((z e)⁻¹ * walkVal g z) := by rw [h]

/-- **The holonomy of a square at a field multiplied by central elements**, equal on the two
pairs of parallel links of the square, is the holonomy at the field. -/
theorem hol_mul_central (z : Link3D M → SU2Group) (hz : ∀ e, z e ∈ Subgroup.center SU2Group)
    (p : Plaquette3D M)
    (h02 : z (p.1, p.2.1.1) = z (shiftSite3D p.1 p.2.1.2, p.2.1.1))
    (h13 : z (shiftSite3D p.1 p.2.1.1, p.2.1.2) = z (p.1, p.2.1.2))
    (V : Link3D M → SU2Group) :
    plaquetteHolonomy3D (fun e ↦ V e * z e) p = plaquetteHolonomy3D V p := by
  have c0 := conj_of_mem_center (hz (p.1, p.2.1.1))
  have c1 := conj_of_mem_center (hz (p.1, p.2.1.2))
  change V (p.1, p.2.1.1) * z (p.1, p.2.1.1) *
        (V (shiftSite3D p.1 p.2.1.1, p.2.1.2) * z (shiftSite3D p.1 p.2.1.1, p.2.1.2)) *
        (V (shiftSite3D p.1 p.2.1.2, p.2.1.1) * z (shiftSite3D p.1 p.2.1.2, p.2.1.1))⁻¹ *
        (V (p.1, p.2.1.2) * z (p.1, p.2.1.2))⁻¹ =
      V (p.1, p.2.1.1) * V (shiftSite3D p.1 p.2.1.1, p.2.1.2) *
        (V (shiftSite3D p.1 p.2.1.2, p.2.1.1))⁻¹ * (V (p.1, p.2.1.2))⁻¹
  rw [← h02, h13]
  calc V (p.1, p.2.1.1) * z (p.1, p.2.1.1) *
        (V (shiftSite3D p.1 p.2.1.1, p.2.1.2) * z (p.1, p.2.1.2)) *
        (V (shiftSite3D p.1 p.2.1.2, p.2.1.1) * z (p.1, p.2.1.1))⁻¹ *
        (V (p.1, p.2.1.2) * z (p.1, p.2.1.2))⁻¹
      = V (p.1, p.2.1.1) * z (p.1, p.2.1.1) * V (shiftSite3D p.1 p.2.1.1, p.2.1.2) *
          (z (p.1, p.2.1.2) *
            ((z (p.1, p.2.1.1))⁻¹ * (V (shiftSite3D p.1 p.2.1.2, p.2.1.1))⁻¹) *
            (z (p.1, p.2.1.2))⁻¹) * (V (p.1, p.2.1.2))⁻¹ := by group
    _ = V (p.1, p.2.1.1) * z (p.1, p.2.1.1) * V (shiftSite3D p.1 p.2.1.1, p.2.1.2) *
          ((z (p.1, p.2.1.1))⁻¹ * (V (shiftSite3D p.1 p.2.1.2, p.2.1.1))⁻¹) *
          (V (p.1, p.2.1.2))⁻¹ := by rw [c1]
    _ = V (p.1, p.2.1.1) *
          (z (p.1, p.2.1.1) * V (shiftSite3D p.1 p.2.1.1, p.2.1.2) * (z (p.1, p.2.1.1))⁻¹) *
          (V (shiftSite3D p.1 p.2.1.2, p.2.1.1))⁻¹ * (V (p.1, p.2.1.2))⁻¹ := by group
    _ = V (p.1, p.2.1.1) * V (shiftSite3D p.1 p.2.1.1, p.2.1.2) *
          (V (shiftSite3D p.1 p.2.1.2, p.2.1.1))⁻¹ * (V (p.1, p.2.1.2))⁻¹ := by rw [c0]

/-! ### The cut through one plane -/

/-- The sign of the cut through the plane `x_a = c`: `-1` at the links of the direction `a`
that start at the plane, `1` at the other links. -/
def cutSign (a : Fin 3) (c : ZMod (M a)) (e : Link3D M) : SU2Group :=
  if e.2 = a ∧ e.1 a = c then su2NegOne else 1

theorem cutSign_mem_center (a : Fin 3) (c : ZMod (M a)) (e : Link3D M) :
    cutSign a c e ∈ Subgroup.center SU2Group := by
  unfold cutSign
  split_ifs
  · exact su2NegOne_mem_center
  · exact Subgroup.one_mem _

/-- The sign of a cut is equal on the two pairs of parallel links of every square. -/
theorem cutSign_square (a : Fin 3) (c : ZMod (M a)) (p : Plaquette3D M) :
    cutSign a c (p.1, p.2.1.1) = cutSign a c (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∧
      cutSign a c (shiftSite3D p.1 p.2.1.1, p.2.1.2) = cutSign a c (p.1, p.2.1.2) := by
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have e1 : shiftSite3D p.1 p.2.1.2 p.2.1.1 = p.1 p.2.1.1 := by
    unfold shiftSite3D
    exact Function.update_of_ne hne _ _
  have e2 : shiftSite3D p.1 p.2.1.1 p.2.1.2 = p.1 p.2.1.2 := by
    unfold shiftSite3D
    exact Function.update_of_ne hne.symm _ _
  constructor
  · unfold cutSign
    by_cases h : p.2.1.1 = a
    · subst h
      simp [e1]
    · simp [h]
  · unfold cutSign
    by_cases h : p.2.1.2 = a
    · subst h
      simp [e2]
    · simp [h]

/-- The straight walk of `n` steps from the site `s` in the direction `a`. -/
def lineWalk (s : Site3D M) (a : Fin 3) : ℕ → List (Link3D M × Bool)
  | 0 => []
  | n + 1 => ((s, a), false) :: lineWalk (shiftSite3D s a) a n

/-- The number of the `n` points `x`, `x + 1`, … that are the point `c`. -/
def cutCount {m : ℕ} (c x : ZMod m) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if x = c then 1 else 0) + cutCount c (x + 1) n

/-- **A straight walk in the direction of the cut** takes at the sign of the cut the value
`(-1)^(number of its steps that start at the plane)`. -/
theorem walkVal_lineWalk_cutSign (a : Fin 3) (c : ZMod (M a)) (n : ℕ) (s : Site3D M) :
    walkVal (lineWalk s a n) (cutSign a c) = su2NegOne ^ cutCount c (s a) n := by
  induction n generalizing s with
  | zero => simp [lineWalk, cutCount, walkVal]
  | succ n ih =>
    have hs : shiftSite3D s a a = s a + 1 := by
      unfold shiftSite3D
      exact Function.update_self _ _ _
    have hc : cutSign a c (s, a) = su2NegOne ^ (if s a = c then 1 else 0) := by
      unfold cutSign
      by_cases h : s a = c
      · simp [h]
      · simp [h]
    change walkVal (((s, a), false) :: lineWalk (shiftSite3D s a) a n) (cutSign a c) =
      su2NegOne ^ ((if s a = c then 1 else 0) + cutCount c (s a + 1) n)
    rw [walkVal_cons, ih (shiftSite3D s a), hs, pow_add, ← hc]
    rfl

/-- **A straight walk in another direction** takes the value `1` at the sign of the cut. -/
theorem walkVal_lineWalk_cutSign_of_ne {a a' : Fin 3} (h : a' ≠ a) (c : ZMod (M a)) (n : ℕ)
    (s : Site3D M) : walkVal (lineWalk s a' n) (cutSign a c) = 1 := by
  induction n generalizing s with
  | zero => simp [lineWalk, walkVal]
  | succ n ih =>
    have hc : cutSign a c (s, a') = 1 := by
      unfold cutSign
      simp [h]
    change walkVal (((s, a'), false) :: lineWalk (shiftSite3D s a') a' n) (cutSign a c) = 1
    rw [walkVal_cons, ih (shiftSite3D s a')]
    change cutSign a c (s, a') * 1 = 1
    rw [hc, mul_one]

/-- On the side four a straight walk of four steps has exactly one step at every plane. -/
theorem cutCount_side_four : ∀ c x : ZMod (2 * 2), cutCount c x 4 = 1 := by decide

end Algebra

/-! ## Section 2. The integral over the slice -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The Haar integral over the slice does not see a right multiplication at one link.** -/
theorem integral_flipAt (e : Link3D M) (z : SU2Group) {F : (Link3D M → SU2Group) → ℝ}
    (hF : Continuous F) :
    ∫ V, F (flipAt e z V) ∂(sliceHaar3D SU2Group M) = ∫ V, F V ∂(sliceHaar3D SU2Group M) := by
  have h1 : ∫ V, F (flipAt e z V) ∂(sliceHaar3D SU2Group M) =
      ∫ V, ∫ x, F (flipAt e z (Function.update V e x)) ∂(probHaar SU2Group)
        ∂(sliceHaar3D SU2Group M) :=
    integral_slice_resample_real SU2Group e (F := fun V ↦ F (flipAt e z V))
      (hF.comp (continuous_flipAt e z))
  have h2 := integral_slice_resample_real SU2Group e hF
  have h : ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      flipAt e z (Function.update V e x) = Function.update V e (x * z) := by
    intro V x
    unfold flipAt
    rw [Function.update_self, Function.update_idem]
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [h]
  exact integral_mul_right_eq_self (fun x ↦ F (Function.update V e x)) z

/-- **The Haar integral over the slice does not see a right multiplication at the links of a
finite set.** -/
theorem integral_flipOn (S : Finset (Link3D M)) (z : Link3D M → SU2Group) :
    ∀ F : (Link3D M → SU2Group) → ℝ, Continuous F →
      ∫ V, F (flipOn S z V) ∂(sliceHaar3D SU2Group M) =
        ∫ V, F V ∂(sliceHaar3D SU2Group M) := by
  refine Finset.induction_on S ?_ ?_
  · intro F _
    simp only [flipOn_empty]
  · intro a S ha ih F hF
    simp only [flipOn_insert ha]
    rw [ih (fun V ↦ F (flipAt a (z a) V)) (hF.comp (continuous_flipAt a (z a)))]
    exact integral_flipAt a (z a) hF

/-- **The centre flip.** For a field `z` of central elements with equal values on the two pairs
of parallel links of every square, a continuous function `A` that changes its sign under
`V ↦ V z` and a continuous function `F` that does not: the integral of `A F` against the weight
of the slice is `0`. -/
theorem integral_odd_mul_even_eq_zero (z : Link3D M → SU2Group)
    (hz : ∀ e, z e ∈ Subgroup.center SU2Group)
    (hsq : ∀ p : Plaquette3D M, z (p.1, p.2.1.1) = z (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∧
      z (shiftSite3D p.1 p.2.1.1, p.2.1.2) = z (p.1, p.2.1.2))
    {A F : (Link3D M → SU2Group) → ℝ} (hAc : Continuous A) (hFc : Continuous F)
    (hA : ∀ V : Link3D M → SU2Group, A (fun e ↦ V e * z e) = -A V)
    (hF : ∀ V : Link3D M → SU2Group, F (fun e ↦ V e * z e) = F V) (β : ℝ) :
    ∫ V, A V * F V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) = 0 := by
  have hflip : ∀ V : Link3D M → SU2Group, flipOn Finset.univ z V = fun e ↦ V e * z e :=
    fun V ↦ by
      funext e
      simp [flipOn]
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hI : Continuous fun V : Link3D M → SU2Group ↦
      A V * F V * spatW SU2Group (wilsonP χ β) V :=
    (hAc.mul hFc).mul (continuous_spatW SU2Group hw)
  have h1 := integral_flipOn Finset.univ z _ hI
  have hpt : ∀ V : Link3D M → SU2Group,
      A (fun e ↦ V e * z e) * F (fun e ↦ V e * z e) *
          spatW SU2Group (wilsonP χ β) (fun e ↦ V e * z e) =
        -(A V * F V * spatW SU2Group (wilsonP χ β) V) := fun V ↦ by
    have hW : spatW SU2Group (wilsonP χ β) (fun e ↦ V e * z e) =
        spatW SU2Group (wilsonP χ β) V := by
      unfold spatW
      exact Finset.prod_congr rfl fun p _ ↦ by
        rw [hol_mul_central z hz p (hsq p).1 (hsq p).2 V]
    rw [hA V, hF V, hW]
    ring
  simp only [hflip, hpt] at h1
  rw [integral_neg] at h1
  linarith

/-- **The character of a straight walk with one step at a plane against a function that does
not see the cut**: the integral against the weight of the slice is `0`. -/
theorem integral_line_mul_even_eq_zero (a : Fin 3) (c : ZMod (M a)) (n : ℕ) (s : Site3D M)
    (hone : cutCount c (s a) n = 1) {F : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F)
    (hF : ∀ V : Link3D M → SU2Group, F (fun e ↦ V e * cutSign a c e) = F V) (β : ℝ) :
    ∫ V, χ (walkVal (lineWalk s a n) V) * F V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) = 0 := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  refine integral_odd_mul_even_eq_zero (cutSign a c) (cutSign_mem_center a c)
    (cutSign_square a c) (hχc.comp (continuous_walkVal (lineWalk s a n))) hFc
    (fun V ↦ ?_) hF β
  change χ (walkVal (lineWalk s a n) (fun e ↦ V e * cutSign a c e)) =
    -χ (walkVal (lineWalk s a n) V)
  rw [walkVal_mul_central (cutSign a c) (cutSign_mem_center a c) V,
    walkVal_lineWalk_cutSign a c n s, hone, pow_one,
    Subgroup.mem_center_iff.mp su2NegOne_mem_center (walkVal (lineWalk s a n) V),
    charPlaq_negOne_mul]

/-- The character of a straight walk with one step at a plane has mean `0` under the weight of
the slice. -/
theorem integral_line_eq_zero (a : Fin 3) (c : ZMod (M a)) (n : ℕ) (s : Site3D M)
    (hone : cutCount c (s a) n = 1) (β : ℝ) :
    ∫ V, χ (walkVal (lineWalk s a n) V) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) = 0 := by
  have h := integral_line_mul_even_eq_zero a c n s hone (F := fun _ ↦ 1) continuous_const
    (fun _ ↦ rfl) β
  simpa only [mul_one] using h

/-- The character of a straight walk with one step at a plane has mean `0` against the
character of every square. -/
theorem integral_line_mul_square_eq_zero (a : Fin 3) (c : ZMod (M a)) (n : ℕ) (s : Site3D M)
    (hone : cutCount c (s a) n = 1) (p : Plaquette3D M) (β : ℝ) :
    ∫ V, χ (walkVal (lineWalk s a n) V) * χ (plaquetteHolonomy3D V p) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) = 0 := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  exact integral_line_mul_even_eq_zero a c n s hone
    (hχc.comp (continuous_plaquetteHolonomy3D SU2Group p))
    (fun V ↦ by
      change χ (plaquetteHolonomy3D (fun e ↦ V e * cutSign a c e) p) =
        χ (plaquetteHolonomy3D V p)
      rw [hol_mul_central (cutSign a c) (cutSign_mem_center a c) p (cutSign_square a c p).1
        (cutSign_square a c p).2 V]) β

/-- **The covariance of the character of a line that winds once with the character of a square
is `0`.** -/
theorem cov_line_square_eq_zero (a : Fin 3) (c : ZMod (M a)) (n : ℕ) (s : Site3D M)
    (hone : cutCount c (s a) n = 1) (p : Plaquette3D M) (β : ℝ) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal (lineWalk s a n) V) * χ (plaquetteHolonomy3D V p) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (walkVal (lineWalk s a n) V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) = 0 := by
  rw [integral_line_mul_square_eq_zero a c n s hone p β, integral_line_eq_zero a c n s hone β]
  ring

/-- The character of a straight walk with one step at a plane has mean `0` against the
character of every straight walk in another direction. -/
theorem integral_line_mul_line_eq_zero {a a' : Fin 3} (haa : a' ≠ a) (c : ZMod (M a)) (n : ℕ)
    (s : Site3D M) (hone : cutCount c (s a) n = 1) (n' : ℕ) (s' : Site3D M) (β : ℝ) :
    ∫ V, χ (walkVal (lineWalk s a n) V) * χ (walkVal (lineWalk s' a' n') V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) = 0 := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  exact integral_line_mul_even_eq_zero a c n s hone
    (hχc.comp (continuous_walkVal (lineWalk s' a' n')))
    (fun V ↦ by
      change χ (walkVal (lineWalk s' a' n') (fun e ↦ V e * cutSign a c e)) =
        χ (walkVal (lineWalk s' a' n') V)
      rw [walkVal_mul_central (cutSign a c) (cutSign_mem_center a c) V,
        walkVal_lineWalk_cutSign_of_ne haa c n' s', mul_one]) β

end

end Aperanton.CentreFlipOfTheSlice4D
