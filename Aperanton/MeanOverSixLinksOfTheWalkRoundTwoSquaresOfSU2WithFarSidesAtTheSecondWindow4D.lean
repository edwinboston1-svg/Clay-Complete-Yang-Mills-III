/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheWordOfThreeSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D
import Aperanton.SharpCovarianceOfTwoSquaresFromTheRangesOfTheirMeansOverSomeOfTheirLinks4D
import Aperanton.EveryClosedTrailOfFourStepsOnTheTorusOfSideFourIsASquareOrALine4D

/-!
# The mean over six links of the walk round two squares of SU(2) with far sides

Namespace `Aperanton.SixLinksRoundTwoSquares4D`.

## What it binds
`su2_three_links_mean_eq_level_mul_member`, `sideMember`, `chi_hol_update` of the module
`MeanOfTheWordOfThreeSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D`; `sidesPair`,
`sidesWeight`, `condList_updPairing_eq`, `listInt_congr_on` of root 2470; `FarFromSome`,
`someE_update_of_far` of root 2303; `listInt_update_of_free` of the module
`CovarianceOfTwoFarSquaresOfTheSliceFromTheRangesOfTheirConditionalMeans4D`; `listInt`,
`condList`, `listInt_const_mul`, `listInt_pos`, `continuous_listInt`, `plaqLinks3D_ne` of root
1997; `someLinks`, `tupOf`, `someE`, `someOuter`, `someRest`, `spatW_eq_some_form`,
`listInt_some_weight` of root 2011; `walkVal`, `walkVal_cons`, `continuous_walkVal` of the
module `BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D`; `revWalk`,
`walkVal_append_lists`, `walkVal_revWalk` of the modules on the closed trails.

## The statement it supplies
For two squares `p`, `p'` of the slice, a place `i0` of `p` and a place `i0'` of `p'`, let the
three other links of `p'` be far from the three other sides of `p` (`FarFromSome`: none is a
link of `p`, and no other square round one of the three sides of `p` holds one). On the window
of the second rung the mean over the six links, all other links given, of the character of

  `sideMember (tupOf p U) i0 * (sideMember (tupOf p' U) i0')⁻¹`

(the member along the three sides of `p` times the inverse of the member along the three sides
of `p'`: for two squares with the common link at the places `i0`, `i0'` the closed walk of six
links round both) is `lev * (lev' * χ (v' * v⁻¹))` with two levels in `[0, 0.38]` and two
members, so its size is at most `0.2888`, at every outside field. The mean is over ANY list
with no repetition that holds exactly the six links (`listInt_perm`, `condList_perm`: the
integral and the mean over a list of links do not depend on its order).

## What it proves
* `listInt_append`, `listInt_swap`, `listInt_perm`, `condList_perm`: the integral over a list of
  links is the iterated integral over its two parts; it does not depend on the order of the
  list; the mean over a list does not depend on its order.
* `eq_of_free_of_eqOff`: a function of the field that no link of a list moves has the same
  value at two fields that agree off the list.
* `hol_update_of_not_link`, `someOuter_update_of_far`, `sidesWeight_update_of_far`,
  `sidesPair_update_of_far`, `condList_updPairing_update_of_far`: the holonomy, the outer
  factors, the weight of the sides, the pairing and the mean of the updated character of a
  square do not read a far link.
* `sidesRatio`, `sidesRatio_pos`, `sidesRatio_update_of_far`, `listInt_spatW_eq_ratio`,
  `spatW_pos`: the integral of the weight of the slice over some links of a square is the
  weight times a positive ratio that does not read a far link.
* `sideMember_congr`, `sideWalk`, `walkVal_sideWalk`, `sixWalk`, `walkVal_sixWalk`: the walk
  through the three other links of a square, from the end of the link at a place to its start,
  and the walk of six links of two squares.
* `nodup_someLinks`, `perm_six_of_nodup`: a list with no repetition that holds exactly the six
  links is a rearrangement of the two lists of three.
* `su2_six_links_mean_eq`: the mean over the six links is `lev * (lev' * χ (v' * v⁻¹))`.
* `su2_six_links_mean_abs_le`, `su2_six_links_mean_abs_le_of_perm`,
  `su2_six_links_walk_abs_le`, `su2_six_links_sixWalk_abs_le`: the size at most `2888/10000`:
  for the two lists one after the other, for a rearrangement, for a walk with the character of
  the two members over a list with no repetition, and for `sixWalk`.

## From which hypotheses
The sides of the slice are even and at least three; `48890/100000 ≤ β ≤ 48892/100000`; the
lists `is`, `is'` of three different places, `i0 ∉ is`, `i0' ∉ is'`; every link of `p'` at a
place other than `i0'` is `FarFromSome p is`. For two squares in one plane with a common side
the hypothesis is the statement that no square of the slice holds a side of each; the classes
`farSomeC`, `apartP` of root 2405 decide it on the slice of side four. For two squares in two
planes it fails (the two links at a common corner lie on one square).

## The controls
With the level of one of the two squares zero the mean is zero. The sign of `χ (v' * v⁻¹)` is
not fixed by the hypotheses (the two members read different outside links), so the statement is
two-sided: the mean lies in `[-0.2888, 0.2888]`.

## The field it works towards
The hypothesis `hrest` of root 2405: the second rung of SU(2) in the first premise
`ColdSchedule` of the end theorem (root 1594). In the sum (mean) of the step of roots 2430 and
2436 a simple closed walk of six links enters with the variance of its conditional mean over
its own links; for the rectangles (two squares in one plane) this module bounds that
conditional mean by `0.2888` at every outside field.

## The domain of the theorems
SU(2) on the slice at Wilson's weight; the statements on lists at every coupling; the bounds on
the window of the second rung.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.SixLinksRoundTwoSquares4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SomeLinksOfASquare4D
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome someE_update_of_far)
open Aperanton.CovarianceOfTwoFarSquares4D (listInt_update_of_free)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal dirVal walkVal_cons continuous_walkVal)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.ClosedTrailsOfFourSteps4D (walkVal_append_lists walkVal_revWalk)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D
open Aperanton.LevelOfTheThreeSidesOfASquare4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The integral over a list of links and the order of the list -/

section Lists

/-- **The integral over two lists one after the other** is the integral over the first of the
integral over the second. -/
theorem listInt_append {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (l₁ l₂ : List (Link3D M))
    (F : (Link3D M → SU2Group) → ℝ) :
    ∀ V : Link3D M → SU2Group,
      listInt SU2Group (l₁ ++ l₂) F V = listInt SU2Group l₁ (listInt SU2Group l₂ F) V := by
  induction l₁ with
  | nil =>
      intro V
      rfl
  | cons e l ih =>
      intro V
      change ∫ x, listInt SU2Group (l ++ l₂) F (Function.update V e x) ∂(probHaar SU2Group) =
        ∫ x, listInt SU2Group l (listInt SU2Group l₂ F) (Function.update V e x)
          ∂(probHaar SU2Group)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact ih (Function.update V e x)

/-- **Two links at the head of a list change places.** -/
theorem listInt_swap {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (a b : Link3D M)
    (l : List (Link3D M)) {F : (Link3D M → SU2Group) → ℝ} (hF : Continuous F)
    (V : Link3D M → SU2Group) :
    listInt SU2Group (a :: b :: l) F V = listInt SU2Group (b :: a :: l) F V := by
  change ∫ x, ∫ y, listInt SU2Group l F (Function.update (Function.update V a x) b y)
      ∂(probHaar SU2Group) ∂(probHaar SU2Group) =
    ∫ y, ∫ x, listInt SU2Group l F (Function.update (Function.update V b y) a x)
      ∂(probHaar SU2Group) ∂(probHaar SU2Group)
  by_cases hab : a = b
  · subst hab
    simp only [Function.update_idem]
  · have hu : Continuous fun q : SU2Group × SU2Group ↦
        Function.update (Function.update V a q.1) b q.2 := by
      refine continuous_pi fun e ↦ ?_
      by_cases heb : e = b
      · rw [heb]
        simp only [Function.update_self]
        exact continuous_snd
      · by_cases hea : e = a
        · rw [hea]
          simp only [Function.update_of_ne hab, Function.update_self]
          exact continuous_fst
        · simp only [Function.update_of_ne heb, Function.update_of_ne hea]
          exact continuous_const
    have hc : Continuous fun q : SU2Group × SU2Group ↦
        listInt SU2Group l F (Function.update (Function.update V a q.1) b q.2) :=
      (continuous_listInt SU2Group l hF).comp hu
    have hint : Integrable (Function.uncurry fun x y : SU2Group ↦
        listInt SU2Group l F (Function.update (Function.update V a x) b y))
        ((probHaar SU2Group).prod (probHaar SU2Group)) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_integral_swap hint).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change ∫ x, listInt SU2Group l F (Function.update (Function.update V a x) b y)
        ∂(probHaar SU2Group) =
      ∫ x, listInt SU2Group l F (Function.update (Function.update V b y) a x)
        ∂(probHaar SU2Group)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change listInt SU2Group l F (Function.update (Function.update V a x) b y) =
      listInt SU2Group l F (Function.update (Function.update V b y) a x)
    rw [Function.update_comm hab x y V]

/-- **The integral over a list of links does not depend on the order of the list.** -/
theorem listInt_perm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {l₁ l₂ : List (Link3D M)}
    (h : l₁.Perm l₂) {F : (Link3D M → SU2Group) → ℝ} (hF : Continuous F) :
    ∀ V : Link3D M → SU2Group, listInt SU2Group l₁ F V = listInt SU2Group l₂ F V := by
  induction h with
  | nil =>
      intro V
      rfl
  | @cons e la lb _ ih =>
      intro V
      change ∫ x, listInt SU2Group la F (Function.update V e x) ∂(probHaar SU2Group) =
        ∫ x, listInt SU2Group lb F (Function.update V e x) ∂(probHaar SU2Group)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact ih (Function.update V e x)
  | swap a b l =>
      intro V
      exact listInt_swap b a l hF V
  | trans _ _ ih₁ ih₂ =>
      intro V
      exact (ih₁ V).trans (ih₂ V)

/-- **The mean over a list of links, all other links given, does not depend on the order of the
list.** -/
theorem condList_perm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) {l₁ l₂ : List (Link3D M)} (h : l₁.Perm l₂)
    {X : (Link3D M → SU2Group) → ℝ} (hX : Continuous X) (V : Link3D M → SU2Group) :
    condList SU2Group w l₁ X V = condList SU2Group w l₂ X V := by
  have hW : Continuous fun U : Link3D M → SU2Group ↦ spatW SU2Group w U :=
    continuous_spatW SU2Group hw
  have hXW : Continuous fun U : Link3D M → SU2Group ↦ X U * spatW SU2Group w U := hX.mul hW
  unfold condList
  rw [listInt_perm h hXW V, listInt_perm h hW V]

/-- **A function of the field that no link of a list moves** has the same value at two fields
that agree off the list. -/
theorem eq_of_free_of_eqOff {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {α : Type*}
    (l : List (Link3D M)) {c : (Link3D M → SU2Group) → α} :
    (∀ e ∈ l, ∀ (V : Link3D M → SU2Group) (x : SU2Group), c (Function.update V e x) = c V) →
      ∀ U V : Link3D M → SU2Group, (∀ e, e ∉ l → U e = V e) → c U = c V := by
  induction l with
  | nil =>
      intro _ U V h
      have hUV : U = V := funext fun e ↦ h e (by simp)
      rw [hUV]
  | cons a l ih =>
      intro hc U V h
      have h1 : c (Function.update U a (V a)) = c U :=
        hc a (List.mem_cons.mpr (Or.inl rfl)) U (V a)
      rw [← h1]
      refine ih (fun e he V' x ↦ hc e (List.mem_cons.mpr (Or.inr he)) V' x) _ V fun e he ↦ ?_
      by_cases hea : e = a
      · rw [hea, Function.update_self]
      · rw [Function.update_of_ne hea]
        exact h e fun hmem ↦ by
          rcases List.mem_cons.mp hmem with h' | h'
          · exact hea h'
          · exact he h'

end Lists

/-! ## Section 2. What the mean over three sides of a square does not read -/

section Far

/-- The holonomy of a square does not read a link that is not one of its four. -/
theorem hol_update_of_not_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (p : Plaquette3D M)
    {a : Link3D M} (ha : ∀ k, plaqLinks3D p k ≠ a) (U : Link3D M → SU2Group) (x : SU2Group) :
    plaquetteHolonomy3D (Function.update U a x) p = plaquetteHolonomy3D U p := by
  rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
    Function.update_of_ne (ha 0), Function.update_of_ne (ha 1),
    Function.update_of_ne (ha 2), Function.update_of_ne (ha 3)]

/-- The outer factors at a list of places do not read a link that is far from those places. -/
theorem someOuter_update_of_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (w : Plane4 → SU2Group → ℝ) (p : Plaquette3D M) (is : List (Fin 4)) {a : Link3D M}
    (ha : FarFromSome p is a) (U : Link3D M → SU2Group) (x : SU2Group) :
    someOuter SU2Group w p is (Function.update U a x) = someOuter SU2Group w p is U := by
  unfold someOuter
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  unfold outerW
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [hol_update_of_not_link q (ha.2 i (List.mem_toFinset.mp hi) q hq)]

/-- The weight of the sides of a square does not read a far link. -/
theorem sidesWeight_update_of_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (p : Plaquette3D M) (is : List (Fin 4)) {a : Link3D M} (ha : FarFromSome p is a)
    (U : Link3D M → SU2Group) (x : SU2Group) :
    sidesWeight β p is (Function.update U a x) = sidesWeight β p is U := by
  unfold sidesWeight
  rw [hol_update_of_not_link p ha.1, someOuter_update_of_far (wilsonP χ β) p is ha]

/-- The pairing of the sides of a square with a member does not read a far link. -/
theorem sidesPair_update_of_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (p : Plaquette3D M) (is : List (Fin 4)) (i0 : Fin 4) {a : Link3D M}
    (ha : FarFromSome p is a) (U : Link3D M → SU2Group) (x y : SU2Group) :
    sidesPair β p is i0 (Function.update U a x) y = sidesPair β p is i0 U y := by
  have hne : a ≠ plaqLinks3D p i0 := (ha.1 i0).symm
  unfold sidesPair
  refine listInt_update_of_free (someLinks p is) (fun V' x' ↦ ?_) U x
  change χ (plaquetteHolonomy3D
        (Function.update (Function.update V' a x') (plaqLinks3D p i0) y) p) *
      sidesWeight β p is (Function.update V' a x') =
    χ (plaquetteHolonomy3D (Function.update V' (plaqLinks3D p i0) y) p) *
      sidesWeight β p is V'
  rw [Function.update_comm hne x' y V', hol_update_of_not_link p ha.1,
    sidesWeight_update_of_far β p is ha]

/-- **The mean over some sides of a square of its character with a member at another place
does not read a far link.** -/
theorem condList_updPairing_update_of_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM3 : ∀ a, 3 ≤ M a) (β : ℝ) (p : Plaquette3D M) (is : List (Fin 4)) (i0 : Fin 4)
    {a : Link3D M} (ha : FarFromSome p is a) (U : Link3D M → SU2Group) (x y : SU2Group) :
    condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p))
        (Function.update U a x) =
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) U := by
  rw [condList_updPairing_eq hM3 β p is i0 (Function.update U a x) y,
    condList_updPairing_eq hM3 β p is i0 U y, sidesPair_update_of_far β p is i0 ha,
    someE_update_of_far (wilsonP χ β) p is _ ha]

/-- The weight of the slice is positive. -/
theorem spatW_pos {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (U : Link3D M → SU2Group) :
    0 < spatW SU2Group (wilsonP χ β) U := by
  have hposw : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  unfold spatW
  exact Finset.prod_pos fun q _ ↦ hposw _ _

/-- The ratio of the integral of the weight of the slice over the links of a square at a list
of places to the weight of the slice. -/
def sidesRatio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (U : Link3D M → SU2Group) : ℝ :=
  someE SU2Group (wilsonP χ β) p is (fun g ↦ wilsonP χ β (spatPlane p.2) g) U /
    (wilsonP χ β (spatPlane p.2) (plaquetteHolonomy3D U p) *
      someOuter SU2Group (wilsonP χ β) p is U)

/-- The ratio is positive. -/
theorem sidesRatio_pos {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (U : Link3D M → SU2Group) : 0 < sidesRatio β p is U := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hposw : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hφc : Continuous fun g : SU2Group ↦ wilsonP χ β (spatPlane p.2) g := hw _
  have hE : 0 < someE SU2Group (wilsonP χ β) p is
      (fun g ↦ wilsonP χ β (spatPlane p.2) g) U :=
    listInt_pos SU2Group (someLinks p is)
      (continuous_someIntegrand SU2Group hw p is
        (φ := fun g ↦ wilsonP χ β (spatPlane p.2) g) hφc)
      (fun U' ↦ mul_pos (hposw _ _) (someOuter_pos SU2Group hposw p is U')) U
  unfold sidesRatio
  exact div_pos hE (mul_pos (hposw _ _) (someOuter_pos SU2Group hposw p is U))

/-- The ratio does not read a far link. -/
theorem sidesRatio_update_of_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (p : Plaquette3D M) (is : List (Fin 4)) {a : Link3D M} (ha : FarFromSome p is a)
    (U : Link3D M → SU2Group) (x : SU2Group) :
    sidesRatio β p is (Function.update U a x) = sidesRatio β p is U := by
  unfold sidesRatio
  rw [someE_update_of_far (wilsonP χ β) p is _ ha, hol_update_of_not_link p ha.1,
    someOuter_update_of_far (wilsonP χ β) p is ha]

/-- **The integral of the weight of the slice over the links of a square at a list of places**
is the ratio times the weight. -/
theorem listInt_spatW_eq_ratio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM3 : ∀ a, 3 ≤ M a)
    (β : ℝ) (p : Plaquette3D M) (is : List (Fin 4)) (U : Link3D M → SU2Group) :
    listInt SU2Group (someLinks p is) (fun U' ↦ spatW SU2Group (wilsonP χ β) U') U =
      sidesRatio β p is U * spatW SU2Group (wilsonP χ β) U := by
  have hposw : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hD : listInt SU2Group (someLinks p is) (fun U' ↦ spatW SU2Group (wilsonP χ β) U') U =
      someRest SU2Group (wilsonP χ β) p is U *
        someE SU2Group (wilsonP χ β) p is (fun g ↦ wilsonP χ β (spatPlane p.2) g) U := by
    have h := listInt_some_weight SU2Group hM3 (wilsonP χ β) p is (fun _ ↦ 1) U
    simp only [one_mul] at h
    exact h
  have hpos : 0 < wilsonP χ β (spatPlane p.2) (plaquetteHolonomy3D U p) *
      someOuter SU2Group (wilsonP χ β) p is U :=
    mul_pos (hposw _ _) (someOuter_pos SU2Group hposw p is U)
  have hκ : sidesRatio β p is U *
      (wilsonP χ β (spatPlane p.2) (plaquetteHolonomy3D U p) *
        someOuter SU2Group (wilsonP χ β) p is U) =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ wilsonP χ β (spatPlane p.2) g) U := by
    unfold sidesRatio
    exact div_mul_cancel₀ _ hpos.ne'
  rw [hD, spatW_eq_some_form SU2Group hM3 (wilsonP χ β) p is U, ← hκ]
  ring

end Far

/-! ## Section 3. The walk through three sides of a square and the walk of six links -/

section Walks

/-- The member of the three other values of a square reads only those three values. -/
theorem sideMember_congr {x x' : Fin 4 → SU2Group} :
    ∀ i : Fin 4, (∀ j, j ≠ i → x j = x' j) → sideMember x i = sideMember x' i := by
  have h0 : (∀ j : Fin 4, j ≠ 0 → x j = x' j) → sideMember x 0 = sideMember x' 0 := fun h ↦ by
    change x 1 * (x 2)⁻¹ * (x 3)⁻¹ = x' 1 * (x' 2)⁻¹ * (x' 3)⁻¹
    rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  have h1 : (∀ j : Fin 4, j ≠ 1 → x j = x' j) → sideMember x 1 = sideMember x' 1 := fun h ↦ by
    change (x 2)⁻¹ * (x 3)⁻¹ * x 0 = (x' 2)⁻¹ * (x' 3)⁻¹ * x' 0
    rw [h 2 (by decide), h 3 (by decide), h 0 (by decide)]
  have h2 : (∀ j : Fin 4, j ≠ 2 → x j = x' j) → sideMember x 2 = sideMember x' 2 := fun h ↦ by
    change (x 0 * x 1)⁻¹ * x 3 = (x' 0 * x' 1)⁻¹ * x' 3
    rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  have h3 : (∀ j : Fin 4, j ≠ 3 → x j = x' j) → sideMember x 3 = sideMember x' 3 := fun h ↦ by
    change (x 0 * x 1 * (x 2)⁻¹)⁻¹ = (x' 0 * x' 1 * (x' 2)⁻¹)⁻¹
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The walk through the three other links of a square, from the end of its link at a place to
the start of that link. -/
def sideWalk {M : Fin 3 → ℕ} (p : Plaquette3D M) : Fin 4 → List (Link3D M × Bool) :=
  ![[(plaqLinks3D p 1, false), (plaqLinks3D p 2, true), (plaqLinks3D p 3, true)],
    [(plaqLinks3D p 2, true), (plaqLinks3D p 3, true), (plaqLinks3D p 0, false)],
    [(plaqLinks3D p 1, true), (plaqLinks3D p 0, true), (plaqLinks3D p 3, false)],
    [(plaqLinks3D p 2, false), (plaqLinks3D p 1, true), (plaqLinks3D p 0, true)]]

/-- **The member along the walk through the three other links of a square** is the member of
the three other values. -/
theorem walkVal_sideWalk {M : Fin 3 → ℕ} (p : Plaquette3D M) (U : Link3D M → SU2Group) :
    ∀ i : Fin 4, walkVal (sideWalk p i) U = sideMember (tupOf p U) i := by
  have h0 : walkVal (sideWalk p 0) U = sideMember (tupOf p U) 0 := by
    change walkVal [(plaqLinks3D p 1, false), (plaqLinks3D p 2, true),
        (plaqLinks3D p 3, true)] U =
      U (plaqLinks3D p 1) * (U (plaqLinks3D p 2))⁻¹ * (U (plaqLinks3D p 3))⁻¹
    rw [walkVal_cons, walkVal_cons, walkVal_cons]
    change U (plaqLinks3D p 1) * ((U (plaqLinks3D p 2))⁻¹ * ((U (plaqLinks3D p 3))⁻¹ * 1)) =
      U (plaqLinks3D p 1) * (U (plaqLinks3D p 2))⁻¹ * (U (plaqLinks3D p 3))⁻¹
    group
  have h1 : walkVal (sideWalk p 1) U = sideMember (tupOf p U) 1 := by
    change walkVal [(plaqLinks3D p 2, true), (plaqLinks3D p 3, true),
        (plaqLinks3D p 0, false)] U =
      (U (plaqLinks3D p 2))⁻¹ * (U (plaqLinks3D p 3))⁻¹ * U (plaqLinks3D p 0)
    rw [walkVal_cons, walkVal_cons, walkVal_cons]
    change (U (plaqLinks3D p 2))⁻¹ * ((U (plaqLinks3D p 3))⁻¹ * (U (plaqLinks3D p 0) * 1)) =
      (U (plaqLinks3D p 2))⁻¹ * (U (plaqLinks3D p 3))⁻¹ * U (plaqLinks3D p 0)
    group
  have h2 : walkVal (sideWalk p 2) U = sideMember (tupOf p U) 2 := by
    change walkVal [(plaqLinks3D p 1, true), (plaqLinks3D p 0, true),
        (plaqLinks3D p 3, false)] U =
      (U (plaqLinks3D p 0) * U (plaqLinks3D p 1))⁻¹ * U (plaqLinks3D p 3)
    rw [walkVal_cons, walkVal_cons, walkVal_cons]
    change (U (plaqLinks3D p 1))⁻¹ * ((U (plaqLinks3D p 0))⁻¹ * (U (plaqLinks3D p 3) * 1)) =
      (U (plaqLinks3D p 0) * U (plaqLinks3D p 1))⁻¹ * U (plaqLinks3D p 3)
    group
  have h3 : walkVal (sideWalk p 3) U = sideMember (tupOf p U) 3 := by
    change walkVal [(plaqLinks3D p 2, false), (plaqLinks3D p 1, true),
        (plaqLinks3D p 0, true)] U =
      (U (plaqLinks3D p 0) * U (plaqLinks3D p 1) * (U (plaqLinks3D p 2))⁻¹)⁻¹
    rw [walkVal_cons, walkVal_cons, walkVal_cons]
    change U (plaqLinks3D p 2) * ((U (plaqLinks3D p 1))⁻¹ * ((U (plaqLinks3D p 0))⁻¹ * 1)) =
      (U (plaqLinks3D p 0) * U (plaqLinks3D p 1) * (U (plaqLinks3D p 2))⁻¹)⁻¹
    group
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The walk of six links of two squares: through the three other links of the first, then
back through the three other links of the second. For two squares with a common link at the
two places it is the closed walk round both. -/
def sixWalk {M : Fin 3 → ℕ} (p : Plaquette3D M) (i : Fin 4) (p' : Plaquette3D M) (i' : Fin 4) :
    List (Link3D M × Bool) :=
  sideWalk p i ++ revWalk (sideWalk p' i')

/-- **The member along the walk of six links** is the member of the three sides of the first
square times the inverse of the member of the three sides of the second. -/
theorem walkVal_sixWalk {M : Fin 3 → ℕ} (p : Plaquette3D M) (i : Fin 4) (p' : Plaquette3D M)
    (i' : Fin 4) (U : Link3D M → SU2Group) :
    walkVal (sixWalk p i p' i') U =
      sideMember (tupOf p U) i * (sideMember (tupOf p' U) i')⁻¹ := by
  unfold sixWalk
  rw [walkVal_append_lists, walkVal_revWalk, walkVal_sideWalk p U i, walkVal_sideWalk p' U i']

/-- The links of a square at a list of different places are different. -/
theorem nodup_someLinks {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (p : Plaquette3D M) {is : List (Fin 4)} (hnd : is.Nodup) : (someLinks p is).Nodup :=
  List.Nodup.map
    (fun _ _ h ↦ Classical.byContradiction fun hij ↦ plaqLinks3D_ne hM p hij h) hnd

/-- **A list with no repetition that holds exactly the six links** is a rearrangement of the
two lists of three. -/
theorem perm_six_of_nodup {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (p p' : Plaquette3D M) {is is' : List (Fin 4)} (hnd : is.Nodup) (hnd' : is'.Nodup)
    {i0' : Fin 4} (hi0' : i0' ∉ is')
    (hfar : ∀ j : Fin 4, j ≠ i0' → FarFromSome p is (plaqLinks3D p' j))
    {l : List (Link3D M)} (hl : l.Nodup)
    (hmem : ∀ a, a ∈ l ↔ a ∈ someLinks p is ∨ a ∈ someLinks p' is') :
    l.Perm (someLinks p' is' ++ someLinks p is) := by
  have hdisj : List.Disjoint (someLinks p' is') (someLinks p is) :=
    List.disjoint_left.mpr fun a ha' ha ↦ by
      obtain ⟨j, hj, hja⟩ := mem_someLinks.mp ha'
      obtain ⟨i, _, hi⟩ := mem_someLinks.mp ha
      exact (hfar j fun h ↦ hi0' (h ▸ hj)).1 i (hi.trans hja.symm)
  refine (List.perm_ext_iff_of_nodup hl
    (List.Nodup.append (nodup_someLinks hM p' hnd') (nodup_someLinks hM p hnd) hdisj)).mpr
    fun a ↦ ?_
  rw [hmem a, List.mem_append, or_comm]

end Walks

/-! ## Section 4. The mean over the six links -/

section Six

/-- **The mean over the six links of the character of the two members is a product of two
levels and a character.** For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice
of even sides at least three, two squares `p`, `p'`, lists `is`, `is'` of three different
places, places `i0 ∉ is`, `i0' ∉ is'`, every link of `p'` at a place other than `i0'` far from
the sides `is` of `p`, and a function `X` with
`X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf p' U) i0')⁻¹)`: there are levels
`0 ≤ lev, lev' ≤ 38/100` and members `v`, `v'` with the mean of `X` over the links of `p'` at
`is'` and of `p` at `is`, all other links given, equal to `lev * (lev' * χ (v' * v⁻¹))`. -/
theorem su2_six_links_mean_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M) (V : Link3D M → SU2Group)
    {is is' : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (hnd' : is'.Nodup) (hlen' : is'.length = 3) {i0' : Fin 4} (hi0' : i0' ∉ is')
    (hfar : ∀ j : Fin 4, j ≠ i0' → FarFromSome p is (plaqLinks3D p' j))
    {X : (Link3D M → SU2Group) → ℝ}
    (hX : ∀ U, X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf p' U) i0')⁻¹)) :
    ∃ (lev lev' : ℝ) (v v' : SU2Group), 0 ≤ lev ∧ lev ≤ 38 / 100 ∧ 0 ≤ lev' ∧
      lev' ≤ 38 / 100 ∧
      condList SU2Group (wilsonP χ β) (someLinks p' is' ++ someLinks p is) X V =
        lev * (lev' * χ (v' * v⁻¹)) := by
  obtain ⟨lev, v, hlev0, hlev, hmean⟩ :=
    su2_three_links_mean_eq_level_mul_member hM hM3 hβ1 hβ2 p V hnd hlen hi0
  obtain ⟨lev', v', hlev0', hlev', hmean'⟩ :=
    su2_three_links_mean_eq_level_mul_member hM hM3 hβ1 hβ2 p' V hnd' hlen' hi0'
  refine ⟨lev, lev', v, v', hlev0, hlev, hlev0', hlev', ?_⟩
  -- the links of the second list are far from the sides of the first square
  have hfarl : ∀ a ∈ someLinks p' is', FarFromSome p is a := fun a ha ↦ by
    obtain ⟨j, hj, hja⟩ := mem_someLinks.mp ha
    rw [← hja]
    exact hfar j fun h ↦ hi0' (h ▸ hj)
  -- a link of the second square off its place `i0'` is not in the first list
  have hnotin : ∀ j : Fin 4, j ≠ i0' → plaqLinks3D p' j ∉ someLinks p is := fun j hj hmem ↦ by
    obtain ⟨i, _, hi⟩ := mem_someLinks.mp hmem
    exact (hfar j hj).1 i hi
  -- the integral of the weight over the first list is positive
  have hDpos : ∀ U : Link3D M → SU2Group,
      0 < listInt SU2Group (someLinks p is) (fun U' ↦ spatW SU2Group (wilsonP χ β) U') U :=
    fun U ↦ by
      rw [listInt_spatW_eq_ratio hM3 β p is U]
      exact mul_pos (sidesRatio_pos β p is U) (spatW_pos β U)
  -- the ratio at a field that agrees with `V` off the second list
  have hratioU : ∀ U : Link3D M → SU2Group, (∀ e, e ∉ someLinks p' is' → U e = V e) →
      sidesRatio β p is U = sidesRatio β p is V := fun U hU ↦
    eq_of_free_of_eqOff (someLinks p' is') (c := fun W ↦ sidesRatio β p is W)
      (fun a ha U'' x ↦ sidesRatio_update_of_far β p is (hfarl a ha) U'' x) U V hU
  -- the integral over the first list at a field that agrees with `V` off the second list
  have hinner : ∀ U : Link3D M → SU2Group, (∀ e, e ∉ someLinks p' is' → U e = V e) →
      listInt SU2Group (someLinks p is) (fun U' ↦ X U' * spatW SU2Group (wilsonP χ β) U') U =
        lev * sidesRatio β p is V *
          (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p' i0') v⁻¹) p') *
            spatW SU2Group (wilsonP χ β) U) := by
    intro U hU
    obtain ⟨y, hy⟩ : ∃ y : SU2Group, y = (sideMember (tupOf p' U) i0')⁻¹ := ⟨_, rfl⟩
    have hXU : listInt SU2Group (someLinks p is)
          (fun U' ↦ X U' * spatW SU2Group (wilsonP χ β) U') U =
        listInt SU2Group (someLinks p is)
          (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p) *
            spatW SU2Group (wilsonP χ β) U') U := by
      refine listInt_congr_on (someLinks p is) U fun U' hU' ↦ ?_
      have hk : sideMember (tupOf p' U') i0' = sideMember (tupOf p' U) i0' :=
        sideMember_congr i0' fun j hj ↦ hU' (plaqLinks3D p' j) (hnotin j hj)
      rw [hX U', hk, ← hy, chi_hol_update hM]
    have hcond : listInt SU2Group (someLinks p is)
          (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p) *
            spatW SU2Group (wilsonP χ β) U') U =
        condList SU2Group (wilsonP χ β) (someLinks p is)
            (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) U *
          listInt SU2Group (someLinks p is) (fun U' ↦ spatW SU2Group (wilsonP χ β) U') U := by
      unfold condList
      exact (div_mul_cancel₀ _ (hDpos U).ne').symm
    have hfree : condList SU2Group (wilsonP χ β) (someLinks p is)
          (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) U =
        condList SU2Group (wilsonP χ β) (someLinks p is)
          (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) V :=
      eq_of_free_of_eqOff (someLinks p' is')
        (c := fun W ↦ condList SU2Group (wilsonP χ β) (someLinks p is)
          (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) W)
        (fun a ha U'' x ↦
          condList_updPairing_update_of_far hM3 β p is i0 (hfarl a ha) U'' x y) U V hU
    have hchi : χ (v * y) =
        χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p' i0') v⁻¹) p') := by
      have e : v * (sideMember (tupOf p' U) i0')⁻¹ =
          (sideMember (tupOf p' U) i0' * v⁻¹)⁻¹ := by group
      rw [chi_hol_update hM, hy, e]
      exact charPlaq_inv SU2Group su2FundRep _
    rw [hXU, hcond, hfree, hmean y, listInt_spatW_eq_ratio hM3 β p is U, hratioU U hU, hchi]
    ring
  -- the two integrals over the six links
  have hN : listInt SU2Group (someLinks p' is' ++ someLinks p is)
        (fun U ↦ X U * spatW SU2Group (wilsonP χ β) U) V =
      lev * sidesRatio β p is V *
        listInt SU2Group (someLinks p' is')
          (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p' i0') v⁻¹) p') *
            spatW SU2Group (wilsonP χ β) U) V := by
    rw [listInt_append, ← listInt_const_mul]
    exact listInt_congr_on (someLinks p' is') V fun U hU ↦ hinner U hU
  have hDn : listInt SU2Group (someLinks p' is' ++ someLinks p is)
        (fun U ↦ spatW SU2Group (wilsonP χ β) U) V =
      sidesRatio β p is V *
        listInt SU2Group (someLinks p' is') (fun U ↦ spatW SU2Group (wilsonP χ β) U) V := by
    rw [listInt_append, ← listInt_const_mul]
    refine listInt_congr_on (someLinks p' is') V fun U hU ↦ ?_
    rw [listInt_spatW_eq_ratio hM3 β p is U, hratioU U hU]
  have hκ : 0 < sidesRatio β p is V := sidesRatio_pos β p is V
  have e : ∀ a k n d : ℝ, k ≠ 0 → a * k * n / (k * d) = a * (n / d) := fun a k n d hk ↦ by
    rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hk]
  have hfin : condList SU2Group (wilsonP χ β) (someLinks p' is' ++ someLinks p is) X V =
      lev * condList SU2Group (wilsonP χ β) (someLinks p' is')
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p' i0') v⁻¹) p')) V := by
    unfold condList
    rw [hN, hDn]
    exact e _ _ _ _ hκ.ne'
  rw [hfin, hmean' v⁻¹]

/-- **The size of the mean over the six links is at most `0.2888`**, for the two lists one after
the other. -/
theorem su2_six_links_mean_abs_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M) (V : Link3D M → SU2Group)
    {is is' : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (hnd' : is'.Nodup) (hlen' : is'.length = 3) {i0' : Fin 4} (hi0' : i0' ∉ is')
    (hfar : ∀ j : Fin 4, j ≠ i0' → FarFromSome p is (plaqLinks3D p' j))
    {X : (Link3D M → SU2Group) → ℝ}
    (hX : ∀ U, X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf p' U) i0')⁻¹)) :
    |condList SU2Group (wilsonP χ β) (someLinks p' is' ++ someLinks p is) X V| ≤
      2888 / 10000 := by
  obtain ⟨lev, lev', v, v', h0, h1, h0', h1', he⟩ :=
    su2_six_links_mean_eq hM hM3 hβ1 hβ2 p p' V hnd hlen hi0 hnd' hlen' hi0' hfar hX
  have hc : |χ (v' * v⁻¹)| ≤ 2 := su2_abs_charPlaq_le_two (v' * v⁻¹)
  have h2 : lev' * |χ (v' * v⁻¹)| ≤ 38 / 100 * 2 :=
    mul_le_mul h1' hc (abs_nonneg _) (by norm_num)
  rw [he, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h0']
  calc lev * (lev' * |χ (v' * v⁻¹)|) ≤ 38 / 100 * (38 / 100 * 2) :=
        mul_le_mul h1 h2 (mul_nonneg h0' (abs_nonneg _)) (by norm_num)
    _ = 2888 / 10000 := by norm_num

/-- **The size of the mean over the six links is at most `0.2888`**, for any rearrangement of
the two lists. -/
theorem su2_six_links_mean_abs_le_of_perm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M) (V : Link3D M → SU2Group)
    {is is' : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (hnd' : is'.Nodup) (hlen' : is'.length = 3) {i0' : Fin 4} (hi0' : i0' ∉ is')
    (hfar : ∀ j : Fin 4, j ≠ i0' → FarFromSome p is (plaqLinks3D p' j))
    {X : (Link3D M → SU2Group) → ℝ} (hXc : Continuous X)
    (hX : ∀ U, X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf p' U) i0')⁻¹))
    {l : List (Link3D M)} (hl : l.Perm (someLinks p' is' ++ someLinks p is)) :
    |condList SU2Group (wilsonP χ β) l X V| ≤ 2888 / 10000 := by
  rw [condList_perm (fun q ↦ continuous_wilsonP β q) hl hXc V]
  exact su2_six_links_mean_abs_le hM hM3 hβ1 hβ2 p p' V hnd hlen hi0 hnd' hlen' hi0' hfar hX

/-- **The mean of the character of a walk with the character of the two members, over any list
with no repetition that holds exactly the six links, has a size at most `0.2888`.** -/
theorem su2_six_links_walk_abs_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M) (V : Link3D M → SU2Group)
    {is is' : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (hnd' : is'.Nodup) (hlen' : is'.length = 3) {i0' : Fin 4} (hi0' : i0' ∉ is')
    (hfar : ∀ j : Fin 4, j ≠ i0' → FarFromSome p is (plaqLinks3D p' j))
    (g : List (Link3D M × Bool))
    (hg : ∀ U : Link3D M → SU2Group, χ (walkVal g U) =
      χ (sideMember (tupOf p U) i0 * (sideMember (tupOf p' U) i0')⁻¹))
    {l : List (Link3D M)} (hl : l.Nodup)
    (hmem : ∀ a, a ∈ l ↔ a ∈ someLinks p is ∨ a ∈ someLinks p' is') :
    |condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal g U)) V| ≤ 2888 / 10000 := by
  have hXc : Continuous fun U : Link3D M → SU2Group ↦ χ (walkVal g U) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  exact su2_six_links_mean_abs_le_of_perm hM hM3 hβ1 hβ2 p p' V hnd hlen hi0 hnd' hlen' hi0'
    hfar hXc hg (perm_six_of_nodup hM p p' hnd hnd' hi0' hfar hl hmem)

/-- **The walk of six links of two squares**: the mean of its character over any list with no
repetition that holds exactly its six links has a size at most `0.2888`. -/
theorem su2_six_links_sixWalk_abs_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M) (V : Link3D M → SU2Group)
    {is is' : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (hnd' : is'.Nodup) (hlen' : is'.length = 3) {i0' : Fin 4} (hi0' : i0' ∉ is')
    (hfar : ∀ j : Fin 4, j ≠ i0' → FarFromSome p is (plaqLinks3D p' j))
    {l : List (Link3D M)} (hl : l.Nodup)
    (hmem : ∀ a, a ∈ l ↔ a ∈ someLinks p is ∨ a ∈ someLinks p' is') :
    |condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal (sixWalk p i0 p' i0') U)) V| ≤
      2888 / 10000 :=
  su2_six_links_walk_abs_le hM hM3 hβ1 hβ2 p p' V hnd hlen hi0 hnd' hlen' hi0' hfar
    (sixWalk p i0 p' i0') (fun U ↦ by rw [walkVal_sixWalk]) hl hmem

end Six

end

end Aperanton.SixLinksRoundTwoSquares4D
