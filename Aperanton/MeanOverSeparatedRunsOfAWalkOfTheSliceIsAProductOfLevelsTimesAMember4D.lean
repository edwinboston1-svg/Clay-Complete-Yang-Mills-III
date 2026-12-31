/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOverSixLinksOfTheWalkRoundTwoSquaresOfSU2WithFarSidesAtTheSecondWindow4D
import Aperanton.PartOfAClosedWalkInTheSumOfTheVariancesOfTheConditionalMeansOfTheLayerOfSU24D

/-!
# The mean over separated runs of a walk of the slice is a product of levels times a member

Namespace `Aperanton.RunsOfAWalk4D`.

## What it binds
`Link3D`, `Plaquette3D`, `plaquetteHolonomy3D`, `sliceHaar3D` of `Aperanton.LatticeGaugeModel4D`;
`spatW` of `Aperanton.BondMoveDecimation4D`; `plaqLinks3D` of root 1972; `listInt`, `condList`,
`listInt_mul_of_free`, `abs_listInt_le`, `integral_condList` of root 1997; `listInt_append`,
`condList_perm`, `eq_of_free_of_eqOff`, `hol_update_of_not_link` of root 2481;
`listInt_congr_on` of root 2470; `walkVal`, `dirVal` of
`Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D`; `su2_exists_link_tilt` of root 1981;
`spinChar_tilted`, `spinChar_tilted_inv` of root 2000; `level_four_second_le` of root 2283;
`abs_cov_peel` of root 2018; `condList_const_mul` of root 2633.

## The statement it supplies
A walk of the slice is cut into pieces, and some of the pieces, the runs, are integrated.
Two lists of links are apart when they have no common link and no square of the slice holds a
link of the one and a link of the other. `MeanIsLevel β l s r` says: at every field `V` there
are a number `0 ≤ lev ≤ r` and a member `v`, the same for every `y`, with

  the mean over the links of `l` of `χ (walkVal s U * y)`, the other links given, `= lev χ (v y)`.

`MeanIsLevel.append` is the product rule: for two runs whose links are apart, and whose steps do
not use a link of the other list, the two together are again a level times a member, at the
product of the two levels. `meanIsLevel_runs` is the rule for a list of runs in the order of the
walk. The special case of the three sides of two far squares is root 2481.

## What it proves
* `Apart`, `nearW`, `offW`, `spatW_eq_off_mul_near`, `offW_update_of_mem`,
  `nearW_update_of_apart`: the weight of the squares that touch a list and of the others.
* `condList_eq_near`, `condList_update_of_apart`: a mean over a list reads the squares that touch
  the list only.
* `nearRatio`, `listInt_spatW_eq_ratio`, `condList_append_of_apart`: the mean over two lists that
  are apart is the mean over the one of the mean over the other.
* `condList_congr_on`, `abs_condList_append_le`, `abs_condList_le_of_subset`: a ceiling of a mean
  over a list is a ceiling of the mean over every longer list.
* `MeanIsLevel`, `meanIsLevel_nil`, `MeanIsLevel.mono`, `MeanIsLevel.perm`, `MeanIsLevel.rev`,
  `MeanIsLevel.append`, `MeanIsLevel.abs_le`: a run, and the product rule.
* `Run`, `runLinks`, `runSteps`, `Separate`, `meanIsLevel_runs`, `abs_condList_runs_le`: a list of
  runs, and the ceiling `2 ∏ levels` of the mean of the character of the walk over any list that
  holds the links of the runs.
* `MeanIsLevel.abs_integral_le`, `MeanIsLevel.abs_cov_le`: the integral of the character of a run
  against a function free of its links, and the covariance of a product with it.
* `meanIsLevel_link`, `meanIsLevel_link_second`: one link is a run; on the window of the second
  rung its level is at most `0.6526`.

## From which hypotheses
SU(2) at Wilson's weight on a slice of any sides; even sides for one link. No condition on the
coupling in the product rule: each run brings its own level.

## The constants at the values the hypotheses force
On the window of the second rung a run of one link has the level `0.6526`, two consecutive sides
of a square `0.485`, three `0.38`. A walk with one run of two sides and one of three, apart, has
the ceiling `2 (0.485) (0.38) = 0.3686`, where two single links give `2 (0.6526)^2 = 0.8518`.

## The controls
The empty list of links is a run of level one, with the member `walkVal s V`: the rule leaves a
piece that is not integrated as it is. Two links of one square are not apart, and the product of
their levels is not a level of the pair: at the unit field two consecutive sides have `0.4769`,
above `(0.6526)^2 = 0.4259`.

## The field it works towards
The hypotheses `hnear` and `hrest` of root 2877, the second rung of SU(2) in the first premise
`ColdSchedule` of the end theorem (root 2769): `choicePart_walkChoice_le` asks a ceiling of the
mean of the character of a closed walk over its own links, and a pair of walks with a common link
asks the covariance of one with the other, peeled at links off the common ones.

## The domain of the theorems
The sections 1 and 2 hold for every positive continuous weight of the planes; the others for SU(2)
at Wilson's weight.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.RunsOfAWalk4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2 (spinLevel_zero)
open Aperanton.SpinCharactersOfASquare4D (spinChar_tilted spinChar_tilted_inv
  continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.CovarianceOfTwoFarSquares4D (listInt_update_of_free)
open Aperanton.CovarianceWithASquarePeeled4D (abs_cov_peel)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal dirVal walkVal_cons continuous_walkVal)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.ClosedTrailsOfFourSteps4D (walkVal_append_lists walkVal_revWalk)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two su2_charPlaq_comm)
open Aperanton.LinkOfSU2OnTheSlice4D (su2_exists_link_tilt)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D (listInt_congr_on)
open Aperanton.SixLinksRoundTwoSquares4D (listInt_append condList_perm eq_of_free_of_eqOff
  hol_update_of_not_link spatW_pos)
open Aperanton.ChoiceWithASectorOfRankOne4D (condList_const_mul)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The squares that touch a list of links -/

section Near

/-- Two lists of links are apart: they have no common link, and no square of the slice holds a
link of the one and a link of the other. -/
def Apart {M : Fin 3 → ℕ} (l l' : List (Link3D M)) : Prop :=
  (∀ e ∈ l, e ∉ l') ∧
    ∀ (q : Plaquette3D M) (k k' : Fin 4), plaqLinks3D q k ∈ l → plaqLinks3D q k' ∉ l'

theorem Apart.symm {M : Fin 3 → ℕ} {l l' : List (Link3D M)} (h : Apart l l') : Apart l' l :=
  ⟨fun e he he' ↦ h.1 e he' he, fun q k k' hk hk' ↦ h.2 q k' k hk' hk⟩

open Classical in
/-- The product of the weights of the squares that hold a link of the list. -/
def nearW {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) (U : Link3D M → SU2Group) : ℝ :=
  ∏ q ∈ Finset.univ.filter (fun q : Plaquette3D M ↦ ∃ k, plaqLinks3D q k ∈ l),
    w (spatPlane q.2) (plaquetteHolonomy3D U q)

open Classical in
/-- The product of the weights of the squares that hold no link of the list. -/
def offW {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) (U : Link3D M → SU2Group) : ℝ :=
  ∏ q ∈ Finset.univ.filter (fun q : Plaquette3D M ↦ ¬ ∃ k, plaqLinks3D q k ∈ l),
    w (spatPlane q.2) (plaquetteHolonomy3D U q)

/-- The weight of the slice is the weight off a list times the weight near it. -/
theorem spatW_eq_off_mul_near {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) (U : Link3D M → SU2Group) :
    spatW SU2Group w U = offW w l U * nearW w l U := by
  classical
  unfold spatW offW nearW
  rw [mul_comm]
  exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun q : Plaquette3D M ↦ ∃ k, plaqLinks3D q k ∈ l) _).symm

theorem nearW_pos {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M)) (U : Link3D M → SU2Group) :
    0 < nearW w l U := by
  unfold nearW
  exact Finset.prod_pos fun _ _ ↦ hpos _ _

theorem offW_pos {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M)) (U : Link3D M → SU2Group) :
    0 < offW w l U := by
  unfold offW
  exact Finset.prod_pos fun _ _ ↦ hpos _ _

theorem continuous_nearW {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (l : List (Link3D M)) :
    Continuous fun U : Link3D M → SU2Group ↦ nearW w l U := by
  unfold nearW
  exact continuous_finsetProd _ fun q _ ↦
    (hw _).comp (continuous_plaquetteHolonomy3D SU2Group q)

/-- The weight off a list does not read a link of the list. -/
theorem offW_update_of_mem {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    {l : List (Link3D M)} {e : Link3D M} (he : e ∈ l) (U : Link3D M → SU2Group)
    (x : SU2Group) : offW w l (Function.update U e x) = offW w l U := by
  unfold offW
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hn : ∀ k, plaqLinks3D q k ≠ e := fun k hk ↦
    (Finset.mem_filter.mp hq).2 ⟨k, by rw [hk]; exact he⟩
  rw [hol_update_of_not_link q hn]

/-- The weight near a list does not read a link of a list that is apart from it. -/
theorem nearW_update_of_apart {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    {l l' : List (Link3D M)} (h : Apart l l') {e : Link3D M} (he : e ∈ l')
    (U : Link3D M → SU2Group) (x : SU2Group) :
    nearW w l (Function.update U e x) = nearW w l U := by
  unfold nearW
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
  have hn : ∀ k', plaqLinks3D q k' ≠ e := fun k' hk' ↦
    h.2 q k k' hk (by rw [hk']; exact he)
  rw [hol_update_of_not_link q hn]

/-- The integral over a list against the weight of the slice: the weight off the list leaves. -/
theorem listInt_mul_spatW {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) (F : (Link3D M → SU2Group) → ℝ) (U : Link3D M → SU2Group) :
    listInt SU2Group l (fun U' ↦ F U' * spatW SU2Group w U') U =
      offW w l U * listInt SU2Group l (fun U' ↦ F U' * nearW w l U') U := by
  have e : (fun U' : Link3D M → SU2Group ↦ F U' * spatW SU2Group w U') =
      fun U' ↦ offW w l U' * (F U' * nearW w l U') := by
    funext U'
    rw [spatW_eq_off_mul_near w l U']
    ring
  rw [e]
  exact listInt_mul_of_free SU2Group l (c := offW w l)
    (fun a ha V x ↦ offW_update_of_mem w ha V x) (fun U' ↦ F U' * nearW w l U') U

theorem listInt_spatW_eq_near {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) (U : Link3D M → SU2Group) :
    listInt SU2Group l (fun U' ↦ spatW SU2Group w U') U =
      offW w l U * listInt SU2Group l (fun U' ↦ nearW w l U') U := by
  have e : (fun U' : Link3D M → SU2Group ↦ spatW SU2Group w U') =
      fun U' ↦ offW w l U' * nearW w l U' :=
    funext fun U' ↦ spatW_eq_off_mul_near w l U'
  rw [e]
  exact listInt_mul_of_free SU2Group l (c := offW w l)
    (fun a ha V x ↦ offW_update_of_mem w ha V x) (fun U' ↦ nearW w l U') U

/-- **A mean over a list of links reads the squares that touch the list only.** -/
theorem condList_eq_near {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M)) (F : (Link3D M → SU2Group) → ℝ)
    (U : Link3D M → SU2Group) :
    condList SU2Group w l F U =
      listInt SU2Group l (fun U' ↦ F U' * nearW w l U') U /
        listInt SU2Group l (fun U' ↦ nearW w l U') U := by
  unfold condList
  rw [listInt_mul_spatW, listInt_spatW_eq_near, mul_div_mul_left _ _ (offW_pos hpos l U).ne']

/-- **A mean over a list does not read a link of a list that is apart from it**, when its function
does not. -/
theorem condList_update_of_apart {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} (hpos : ∀ q g, 0 < w q g) {l l' : List (Link3D M)}
    (h : Apart l l') (F : (Link3D M → SU2Group) → ℝ) {e : Link3D M} (he : e ∈ l')
    (hF : ∀ (V : Link3D M → SU2Group) (x : SU2Group), F (Function.update V e x) = F V)
    (U : Link3D M → SU2Group) (x : SU2Group) :
    condList SU2Group w l F (Function.update U e x) = condList SU2Group w l F U := by
  have h1 : listInt SU2Group l (fun U' ↦ F U' * nearW w l U') (Function.update U e x) =
      listInt SU2Group l (fun U' ↦ F U' * nearW w l U') U :=
    listInt_update_of_free l (F := fun U' ↦ F U' * nearW w l U')
      (fun V y ↦ by
        rw [hF, nearW_update_of_apart w h he]) U x
  have h2 : listInt SU2Group l (fun U' ↦ nearW w l U') (Function.update U e x) =
      listInt SU2Group l (fun U' ↦ nearW w l U') U :=
    listInt_update_of_free l (F := fun U' ↦ nearW w l U')
      (fun V y ↦ nearW_update_of_apart w h he V y) U x
  rw [condList_eq_near hpos l F (Function.update U e x), condList_eq_near hpos l F U, h1, h2]

end Near

/-! ## Section 2. The mean over two lists that are apart -/

section Tower

/-- The integral of the weight near a list over its links, in units of that weight. -/
def nearRatio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) (U : Link3D M → SU2Group) : ℝ :=
  listInt SU2Group l (fun U' ↦ nearW w l U') U / nearW w l U

theorem nearRatio_pos {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M))
    (U : Link3D M → SU2Group) : 0 < nearRatio w l U := by
  unfold nearRatio
  exact div_pos (listInt_pos SU2Group l (continuous_nearW hw l)
    (fun U' ↦ nearW_pos hpos l U') U) (nearW_pos hpos l U)

theorem nearRatio_update_of_apart {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (w : Plane4 → SU2Group → ℝ) {l l' : List (Link3D M)} (h : Apart l l') {e : Link3D M}
    (he : e ∈ l') (U : Link3D M → SU2Group) (x : SU2Group) :
    nearRatio w l (Function.update U e x) = nearRatio w l U := by
  have h2 : listInt SU2Group l (fun U' ↦ nearW w l U') (Function.update U e x) =
      listInt SU2Group l (fun U' ↦ nearW w l U') U :=
    listInt_update_of_free l (F := fun U' ↦ nearW w l U')
      (fun V y ↦ nearW_update_of_apart w h he V y) U x
  unfold nearRatio
  rw [h2, nearW_update_of_apart w h he U x]

/-- The integral of the weight of the slice over a list is the ratio of the list times the
weight. -/
theorem listInt_spatW_eq_ratio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M)) (U : Link3D M → SU2Group) :
    listInt SU2Group l (fun U' ↦ spatW SU2Group w U') U =
      nearRatio w l U * spatW SU2Group w U := by
  have hn : nearW w l U ≠ 0 := (nearW_pos hpos l U).ne'
  have ha : ∀ a N n : ℝ, n ≠ 0 → a * N = N / n * (a * n) := fun a N n h ↦ by
    rw [div_mul_eq_mul_div, eq_div_iff h]
    ring
  rw [listInt_spatW_eq_near, spatW_eq_off_mul_near w l U]
  unfold nearRatio
  exact ha _ _ _ hn

/-- **The mean over two lists that are apart is the mean over the one of the mean over the
other.** -/
theorem condList_append_of_apart {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hpos : ∀ q g, 0 < w q g)
    {l₁ l₂ : List (Link3D M)} (h : Apart l₂ l₁) (F : (Link3D M → SU2Group) → ℝ)
    (V : Link3D M → SU2Group) :
    condList SU2Group w (l₁ ++ l₂) F V =
      condList SU2Group w l₁ (fun U ↦ condList SU2Group w l₂ F U) V := by
  have hρ : ∀ U : Link3D M → SU2Group, 0 < spatW SU2Group w U := fun U ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ hpos _ _
  have hfree : ∀ e ∈ l₁, ∀ (U : Link3D M → SU2Group) (x : SU2Group),
      nearRatio w l₂ (Function.update U e x) = nearRatio w l₂ U := fun e he U x ↦
    nearRatio_update_of_apart w h he U x
  have hA : ∀ U : Link3D M → SU2Group,
      listInt SU2Group l₂ (fun U' ↦ F U' * spatW SU2Group w U') U =
        nearRatio w l₂ U * (condList SU2Group w l₂ F U * spatW SU2Group w U) := fun U ↦ by
    have hz : listInt SU2Group l₂ (fun U' ↦ spatW SU2Group w U') U ≠ 0 := by
      rw [listInt_spatW_eq_ratio hpos l₂ U]
      exact (mul_pos (nearRatio_pos hw hpos l₂ U) (hρ U)).ne'
    have hc : condList SU2Group w l₂ F U *
          listInt SU2Group l₂ (fun U' ↦ spatW SU2Group w U') U =
        listInt SU2Group l₂ (fun U' ↦ F U' * spatW SU2Group w U') U := by
      unfold condList
      exact div_mul_cancel₀ _ hz
    rw [← hc, listInt_spatW_eq_ratio hpos l₂ U]
    ring
  have hnum : listInt SU2Group (l₁ ++ l₂) (fun U ↦ F U * spatW SU2Group w U) V =
      nearRatio w l₂ V *
        listInt SU2Group l₁ (fun U ↦ condList SU2Group w l₂ F U * spatW SU2Group w U) V := by
    have e : listInt SU2Group l₂ (fun U ↦ F U * spatW SU2Group w U) =
        fun U ↦ nearRatio w l₂ U * (condList SU2Group w l₂ F U * spatW SU2Group w U) :=
      funext hA
    rw [listInt_append, e]
    exact listInt_mul_of_free SU2Group l₁ (c := nearRatio w l₂) hfree
      (fun U ↦ condList SU2Group w l₂ F U * spatW SU2Group w U) V
  have hden : listInt SU2Group (l₁ ++ l₂) (fun U ↦ spatW SU2Group w U) V =
      nearRatio w l₂ V * listInt SU2Group l₁ (fun U ↦ spatW SU2Group w U) V := by
    have e : listInt SU2Group l₂ (fun U ↦ spatW SU2Group w U) =
        fun U ↦ nearRatio w l₂ U * spatW SU2Group w U :=
      funext fun U ↦ listInt_spatW_eq_ratio hpos l₂ U
    rw [listInt_append, e]
    exact listInt_mul_of_free SU2Group l₁ (c := nearRatio w l₂) hfree
      (fun U ↦ spatW SU2Group w U) V
  have hk : nearRatio w l₂ V ≠ 0 := (nearRatio_pos hw hpos l₂ V).ne'
  change listInt SU2Group (l₁ ++ l₂) (fun U ↦ F U * spatW SU2Group w U) V /
      listInt SU2Group (l₁ ++ l₂) (fun U ↦ spatW SU2Group w U) V =
    listInt SU2Group l₁ (fun U ↦ condList SU2Group w l₂ F U * spatW SU2Group w U) V /
      listInt SU2Group l₁ (fun U ↦ spatW SU2Group w U) V
  rw [hnum, hden, mul_div_mul_left _ _ hk]

/-- **Two functions that agree on the fields equal to `V` off a list** have the same mean over
the list at `V`. -/
theorem condList_congr_on {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (l : List (Link3D M)) {F F' : (Link3D M → SU2Group) → ℝ} (V : Link3D M → SU2Group)
    (h : ∀ U : Link3D M → SU2Group, (∀ e, e ∉ l → U e = V e) → F U = F' U) :
    condList SU2Group w l F V = condList SU2Group w l F' V := by
  have hN : listInt SU2Group l (fun U ↦ F U * spatW SU2Group w U) V =
      listInt SU2Group l (fun U ↦ F' U * spatW SU2Group w U) V :=
    listInt_congr_on l V fun U hU ↦ by
      rw [h U hU]
  unfold condList
  rw [hN]

/-- **A ceiling of the mean over a list at every field is a ceiling of the mean over a longer
list**, the added links in any position to the squares of the list. -/
theorem abs_condList_append_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hpos : ∀ q g, 0 < w q g) (l₀ : List (Link3D M))
    {l : List (Link3D M)} {F : (Link3D M → SU2Group) → ℝ} (hF : Continuous F) {c : ℝ}
    (h : ∀ U, |condList SU2Group w l F U| ≤ c) (V : Link3D M → SU2Group) :
    |condList SU2Group w (l₀ ++ l) F V| ≤ c := by
  have hW : Continuous fun U : Link3D M → SU2Group ↦ spatW SU2Group w U :=
    continuous_spatW SU2Group hw
  have hWpos : ∀ U : Link3D M → SU2Group, 0 < spatW SU2Group w U := fun U ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ hpos _ _
  have hFW : Continuous fun U : Link3D M → SU2Group ↦ F U * spatW SU2Group w U := hF.mul hW
  have hin : ∀ U : Link3D M → SU2Group,
      |listInt SU2Group l (fun U' ↦ F U' * spatW SU2Group w U') U| ≤
        c * listInt SU2Group l (fun U' ↦ spatW SU2Group w U') U := fun U ↦ by
    have hD : 0 < listInt SU2Group l (fun U' ↦ spatW SU2Group w U') U :=
      listInt_pos SU2Group l hW hWpos U
    have h1 := h U
    unfold condList at h1
    rwa [abs_div, abs_of_pos hD, div_le_iff₀ hD] at h1
  have hout := abs_listInt_le SU2Group l₀ (continuous_listInt SU2Group l hFW)
    (continuous_listInt SU2Group l hW) hin V
  have hD' : 0 < listInt SU2Group (l₀ ++ l) (fun U' ↦ spatW SU2Group w U') V :=
    listInt_pos SU2Group (l₀ ++ l) hW hWpos V
  unfold condList
  rw [abs_div, abs_of_pos hD', div_le_iff₀ hD', listInt_append, listInt_append]
  exact hout

/-- **A ceiling of the mean over a list at every field is a ceiling of the mean over every list
of different links that holds it.** -/
theorem abs_condList_le_of_subset {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hpos : ∀ q g, 0 < w q g)
    {l L : List (Link3D M)} (hl : l.Nodup) (hL : L.Nodup) (hsub : ∀ e ∈ l, e ∈ L)
    {F : (Link3D M → SU2Group) → ℝ} (hF : Continuous F) {c : ℝ}
    (h : ∀ U, |condList SU2Group w l F U| ≤ c) (V : Link3D M → SU2Group) :
    |condList SU2Group w L F V| ≤ c := by
  classical
  have h1 : (L.filter fun e ↦ decide (e ∈ l)).Perm l := by
    refine (List.perm_ext_iff_of_nodup (hL.filter _) hl).mpr fun e ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hsub e h', h'⟩⟩
  have h2 : L.Perm ((L.filter fun e ↦ !decide (e ∈ l)) ++ l) :=
    ((List.filter_append_perm (fun e ↦ decide (e ∈ l)) L).symm.trans
      List.perm_append_comm).trans (List.Perm.append_left _ h1)
  rw [condList_perm hw h2 hF V]
  exact abs_condList_append_le hw hpos _ hF h V

end Tower

/-! ## Section 3. A run of a walk, and the product rule -/

section Product

/-- **A run.** The links of the list `l` are integrated, all others are given; `s` is the word of
the run. At every field the mean of the character of the word with a member `y` after it is a
level, at most `r`, times the character of a member with `y` after it; the level and the member do
not depend on `y`. -/
def MeanIsLevel {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (l : List (Link3D M))
    (s : List (Link3D M × Bool)) (r : ℝ) : Prop :=
  ∀ V : Link3D M → SU2Group, ∃ (lev : ℝ) (v : SU2Group), 0 ≤ lev ∧ lev ≤ r ∧
    ∀ y : SU2Group, condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U * y)) V =
      lev * χ (v * y)

/-- A piece of a walk that is not integrated is a run with no links, of level one. -/
theorem meanIsLevel_nil {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (s : List (Link3D M × Bool)) : MeanIsLevel β [] s 1 := by
  intro V
  refine ⟨1, walkVal s V, zero_le_one, le_refl _, fun y ↦ ?_⟩
  have hρ : spatW SU2Group (wilsonP χ β) V ≠ 0 := (spatW_pos β V).ne'
  change χ (walkVal s V * y) * spatW SU2Group (wilsonP χ β) V /
    spatW SU2Group (wilsonP χ β) V = 1 * χ (walkVal s V * y)
  rw [mul_div_cancel_right₀ _ hρ, one_mul]

theorem MeanIsLevel.mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ} {l : List (Link3D M)}
    {s : List (Link3D M × Bool)} {r r' : ℝ} (h : MeanIsLevel β l s r) (hr : r ≤ r') :
    MeanIsLevel β l s r' := by
  intro V
  obtain ⟨lev, v, h0, h1, hv⟩ := h V
  exact ⟨lev, v, h0, h1.trans hr, hv⟩

/-- The order of the links of a run does not matter. -/
theorem MeanIsLevel.perm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ} {l l' : List (Link3D M)}
    {s : List (Link3D M × Bool)} {r : ℝ} (h : MeanIsLevel β l s r) (hp : l'.Perm l) :
    MeanIsLevel β l' s r := by
  intro V
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  obtain ⟨lev, v, h0, h1, hv⟩ := h V
  refine ⟨lev, v, h0, h1, fun y ↦ ?_⟩
  have hX : Continuous fun U : Link3D M → SU2Group ↦ χ (walkVal s U * y) :=
    (continuous_charPlaq SU2Group su2FundRep).comp ((continuous_walkVal s).mul continuous_const)
  rw [condList_perm hw hp hX V, hv y]

/-- **A run in the other direction** is a run of the same level. -/
theorem MeanIsLevel.rev {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ} {l : List (Link3D M)}
    {s : List (Link3D M × Bool)} {r : ℝ} (h : MeanIsLevel β l s r) :
    MeanIsLevel β l (revWalk s) r := by
  intro V
  obtain ⟨lev, v, h0, h1, hv⟩ := h V
  refine ⟨lev, v⁻¹, h0, h1, fun y ↦ ?_⟩
  have e : (fun U : Link3D M → SU2Group ↦ χ (walkVal (revWalk s) U * y)) =
      fun U ↦ χ (walkVal s U * y⁻¹) := by
    funext U
    rw [walkVal_revWalk, ← charPlaq_inv SU2Group su2FundRep ((walkVal s U)⁻¹ * y), mul_inv_rev,
      inv_inv, su2_charPlaq_comm y⁻¹ (walkVal s U)]
  have e2 : χ (v * y⁻¹) = χ (v⁻¹ * y) := by
    rw [← charPlaq_inv SU2Group su2FundRep (v * y⁻¹), mul_inv_rev, inv_inv,
      su2_charPlaq_comm y v⁻¹]
  rw [e, hv y⁻¹, e2]

/-- **The product rule.** For two runs whose links are apart and whose steps do not use a link of
the other list, the two words one after the other are a run on the links of both, at the product
of the two levels. -/
theorem MeanIsLevel.append {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ}
    {l₁ l₂ : List (Link3D M)} {s₁ s₂ : List (Link3D M × Bool)} {r₁ r₂ : ℝ}
    (h₁ : MeanIsLevel β l₁ s₁ r₁) (h₂ : MeanIsLevel β l₂ s₂ r₂) (hap : Apart l₁ l₂)
    (h12 : ∀ e ∈ l₁, e ∉ s₂.map Prod.fst) (h21 : ∀ e ∈ l₂, e ∉ s₁.map Prod.fst) :
    MeanIsLevel β (l₂ ++ l₁) (s₁ ++ s₂) (r₁ * r₂) := by
  intro V
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  obtain ⟨lev₁, v₁, h10, h1r, h1⟩ := h₁ V
  obtain ⟨lev₂, v₂, h20, h2r, h2⟩ := h₂ V
  refine ⟨lev₁ * lev₂, v₁ * v₂, mul_nonneg h10 h20, mul_le_mul h1r h2r h20 (h10.trans h1r),
    fun y ↦ ?_⟩
  -- the mean over the first list at a field that agrees with `V` off the second list
  have hin : ∀ U : Link3D M → SU2Group, (∀ e, e ∉ l₂ → U e = V e) →
      condList SU2Group (wilsonP χ β) l₁ (fun U' ↦ χ (walkVal (s₁ ++ s₂) U' * y)) U =
        lev₁ * χ (walkVal s₂ U * (y * v₁)) := by
    intro U hU
    have e1 : condList SU2Group (wilsonP χ β) l₁
          (fun U' ↦ χ (walkVal (s₁ ++ s₂) U' * y)) U =
        condList SU2Group (wilsonP χ β) l₁
          (fun U' ↦ χ (walkVal s₁ U' * (walkVal s₂ U * y))) U := by
      refine condList_congr_on (wilsonP χ β) l₁ U fun U' hU' ↦ ?_
      have hk : walkVal s₂ U' = walkVal s₂ U :=
        eq_of_free_of_eqOff l₁ (c := fun W : Link3D M → SU2Group ↦ walkVal s₂ W)
          (fun e he W x ↦ walkVal_update_of_not_mem (h12 e he) W x) U' U hU'
      change χ (walkVal (s₁ ++ s₂) U' * y) = χ (walkVal s₁ U' * (walkVal s₂ U * y))
      rw [walkVal_append_lists, hk, mul_assoc]
    have hF : ∀ e ∈ l₂, ∀ (W : Link3D M → SU2Group) (x : SU2Group),
        χ (walkVal s₁ (Function.update W e x) * (walkVal s₂ U * y)) =
          χ (walkVal s₁ W * (walkVal s₂ U * y)) := fun e he W x ↦ by
      rw [walkVal_update_of_not_mem (h21 e he)]
    have e2 : condList SU2Group (wilsonP χ β) l₁
          (fun U' ↦ χ (walkVal s₁ U' * (walkVal s₂ U * y))) U =
        condList SU2Group (wilsonP χ β) l₁
          (fun U' ↦ χ (walkVal s₁ U' * (walkVal s₂ U * y))) V :=
      eq_of_free_of_eqOff l₂
        (c := fun W : Link3D M → SU2Group ↦ condList SU2Group (wilsonP χ β) l₁
          (fun U' ↦ χ (walkVal s₁ U' * (walkVal s₂ U * y))) W)
        (fun e he W x ↦ condList_update_of_apart hpos hap
          (fun U' ↦ χ (walkVal s₁ U' * (walkVal s₂ U * y))) he (hF e he) W x) U V hU
    rw [e1, e2, h1 (walkVal s₂ U * y), su2_charPlaq_comm v₁ (walkVal s₂ U * y), mul_assoc]
  have hout : condList SU2Group (wilsonP χ β) (l₂ ++ l₁)
        (fun U ↦ χ (walkVal (s₁ ++ s₂) U * y)) V =
      condList SU2Group (wilsonP χ β) l₂ (fun U ↦ lev₁ * χ (walkVal s₂ U * (y * v₁))) V := by
    rw [condList_append_of_apart hw hpos hap]
    exact condList_congr_on (wilsonP χ β) l₂ V hin
  have e3 : χ (v₂ * (y * v₁)) = χ (v₁ * v₂ * y) := by
    rw [← mul_assoc v₂ y v₁, su2_charPlaq_comm (v₂ * y) v₁, mul_assoc v₁ v₂ y]
  have hc : condList SU2Group (wilsonP χ β) l₂ (fun U ↦ lev₁ * χ (walkVal s₂ U * (y * v₁))) V =
      lev₁ * condList SU2Group (wilsonP χ β) l₂ (fun U ↦ χ (walkVal s₂ U * (y * v₁))) V :=
    condList_const_mul (wilsonP χ β) l₂ lev₁ (fun U ↦ χ (walkVal s₂ U * (y * v₁))) V
  rw [hout, hc, h2 (y * v₁), e3]
  ring

/-- **The ceiling of a run**: the mean of the character of its word, with any member after it, is
at most twice its level. -/
theorem MeanIsLevel.abs_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ} {l : List (Link3D M)}
    {s : List (Link3D M × Bool)} {r : ℝ} (h : MeanIsLevel β l s r) (y : SU2Group)
    (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U * y)) V| ≤ 2 * r := by
  obtain ⟨lev, v, h0, h1, hv⟩ := h V
  have h2 : |χ (v * y)| ≤ 2 := su2_abs_charPlaq_le_two (v * y)
  rw [hv y, abs_mul, abs_of_nonneg h0]
  calc lev * |χ (v * y)| ≤ r * 2 := mul_le_mul h1 h2 (abs_nonneg _) (h0.trans h1)
    _ = 2 * r := mul_comm _ _

/-- The ceiling of a run with no member after it. -/
theorem MeanIsLevel.abs_le_one {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ}
    {l : List (Link3D M)} {s : List (Link3D M × Bool)} {r : ℝ} (h : MeanIsLevel β l s r)
    (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U)) V| ≤ 2 * r := by
  have h1 := h.abs_le 1 V
  simp only [mul_one] at h1
  exact h1

end Product

/-! ## Section 4. A list of runs -/

section Runs

/-- A run in a list: the links that are integrated, the steps of its word and its level. -/
structure Run (M : Fin 3 → ℕ) where
  /-- The links that are integrated. -/
  links : List (Link3D M)
  /-- The steps of the word. -/
  steps : List (Link3D M × Bool)
  /-- The ceiling of the level. -/
  level : ℝ

/-- The links of a list of runs, the links of the first run integrated first. -/
def runLinks {M : Fin 3 → ℕ} : List (Run M) → List (Link3D M)
  | [] => []
  | x :: rs => runLinks rs ++ x.links

/-- The walk of a list of runs, in its order. -/
def runSteps {M : Fin 3 → ℕ} : List (Run M) → List (Link3D M × Bool)
  | [] => []
  | x :: rs => x.steps ++ runSteps rs

/-- Two runs are separate: their links are apart, and neither word uses a link that the other
integrates. -/
def Separate {M : Fin 3 → ℕ} (x y : Run M) : Prop :=
  Apart x.links y.links ∧ (∀ e ∈ x.links, e ∉ y.steps.map Prod.fst) ∧
    ∀ e ∈ y.links, e ∉ x.steps.map Prod.fst

theorem mem_runLinks {M : Fin 3 → ℕ} (e : Link3D M) :
    ∀ rs : List (Run M), e ∈ runLinks rs ↔ ∃ x ∈ rs, e ∈ x.links
  | [] => by simp [runLinks]
  | x :: rs => by
      change e ∈ runLinks rs ++ x.links ↔ _
      rw [List.mem_append, mem_runLinks e rs]
      constructor
      · rintro (⟨y, hy, he⟩ | he)
        · exact ⟨y, List.mem_cons.mpr (Or.inr hy), he⟩
        · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with h | h
        · rw [h] at he
          exact Or.inr he
        · exact Or.inl ⟨y, h, he⟩

theorem mem_runSteps {M : Fin 3 → ℕ} (e : Link3D M) :
    ∀ rs : List (Run M), e ∈ (runSteps rs).map Prod.fst ↔ ∃ x ∈ rs, e ∈ x.steps.map Prod.fst
  | [] => by simp [runSteps]
  | x :: rs => by
      change e ∈ (x.steps ++ runSteps rs).map Prod.fst ↔ _
      rw [List.map_append, List.mem_append, mem_runSteps e rs]
      constructor
      · rintro (he | ⟨y, hy, he⟩)
        · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), he⟩
        · exact ⟨y, List.mem_cons.mpr (Or.inr hy), he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with h | h
        · rw [h] at he
          exact Or.inl he
        · exact Or.inr ⟨y, h, he⟩

/-- **The product rule for a list of runs.** Runs that are pairwise separate make one run: its
word is the walk of the list and its level the product of the levels. -/
theorem meanIsLevel_runs {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ} :
    ∀ rs : List (Run M), (∀ x ∈ rs, MeanIsLevel β x.links x.steps x.level) →
      rs.Pairwise Separate →
        MeanIsLevel β (runLinks rs) (runSteps rs) (rs.map Run.level).prod
  | [], _, _ => by
      rw [List.map_nil, List.prod_nil]
      exact meanIsLevel_nil β []
  | x :: rs, h, hp => by
      have hp' := List.pairwise_cons.mp hp
      have hx : MeanIsLevel β x.links x.steps x.level := h x (List.mem_cons.mpr (Or.inl rfl))
      have hrs : MeanIsLevel β (runLinks rs) (runSteps rs) (rs.map Run.level).prod :=
        meanIsLevel_runs rs (fun y hy ↦ h y (List.mem_cons.mpr (Or.inr hy))) hp'.2
      have hap : Apart x.links (runLinks rs) := by
        refine ⟨fun e he hm ↦ ?_, fun q k k' hk hm ↦ ?_⟩
        · obtain ⟨y, hy, hey⟩ := (mem_runLinks e rs).mp hm
          exact (hp'.1 y hy).1.1 e he hey
        · obtain ⟨y, hy, hey⟩ := (mem_runLinks _ rs).mp hm
          exact (hp'.1 y hy).1.2 q k k' hk hey
      have h12 : ∀ e ∈ x.links, e ∉ (runSteps rs).map Prod.fst := fun e he hm ↦ by
        obtain ⟨y, hy, hey⟩ := (mem_runSteps e rs).mp hm
        exact (hp'.1 y hy).2.1 e he hey
      have h21 : ∀ e ∈ runLinks rs, e ∉ x.steps.map Prod.fst := fun e hm he ↦ by
        obtain ⟨y, hy, hey⟩ := (mem_runLinks e rs).mp hm
        exact (hp'.1 y hy).2.2 e hey he
      rw [List.map_cons, List.prod_cons]
      exact hx.append hrs hap h12 h21

/-- **The mean of the character of a walk over any list of different links that holds the links of
separate runs of the walk** is at most twice the product of the levels of the runs, at every
field. -/
theorem abs_condList_runs_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ} {rs : List (Run M)}
    (h : ∀ x ∈ rs, MeanIsLevel β x.links x.steps x.level) (hp : rs.Pairwise Separate)
    (hl : (runLinks rs).Nodup) {L : List (Link3D M)} (hL : L.Nodup)
    (hsub : ∀ e ∈ runLinks rs, e ∈ L) (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) L (fun U ↦ χ (walkVal (runSteps rs) U)) V| ≤
      2 * (rs.map Run.level).prod :=
  abs_condList_le_of_subset (fun q ↦ continuous_wilsonP β q) (fun _ _ ↦ Real.exp_pos _) hl hL
    hsub ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal (runSteps rs)))
    (fun U ↦ (meanIsLevel_runs rs h hp).abs_le_one U) V

/-- The character of a closed walk does not depend on the site where the walk starts. -/
theorem chi_walkVal_append_comm {M : Fin 3 → ℕ} (s s' : List (Link3D M × Bool))
    (U : Link3D M → SU2Group) : χ (walkVal (s ++ s') U) = χ (walkVal (s' ++ s) U) := by
  rw [walkVal_append_lists, walkVal_append_lists, su2_charPlaq_comm]

end Runs

/-! ## Section 5. Integrals and covariances under the law of the slice -/

section Integrals

/-- **The integral of the character of a run against a function free of its links.** -/
theorem MeanIsLevel.abs_integral_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ}
    {l : List (Link3D M)} {s : List (Link3D M × Bool)} {r : ℝ} (h : MeanIsLevel β l s r)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ l, ∀ (V : Link3D M → SU2Group) (x : SU2Group), Φ (Function.update V e x) = Φ V) :
    |∫ V, χ (walkVal s V) * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      2 * r * ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal s V) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal s)
  have hρc : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hC : Continuous fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U)) V :=
    continuous_condList SU2Group hw hpos l hX
  have h0 : ∫ V, χ (walkVal s V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) =
      ∫ V, condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U)) V * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_condList SU2Group hw hpos l hX hΦc hΦ
  have hi1 : Integrable (fun V : Link3D M → SU2Group ↦
      |condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U)) V * Φ V *
        spatW SU2Group (wilsonP χ β) V|) (sliceHaar3D SU2Group M) :=
    ((hC.mul hΦc).mul hρc).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link3D M → SU2Group ↦
      2 * r * (|Φ V| * spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hΦc.abs.mul hρc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [h0, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hi1 hi2 fun V ↦ ?_)
  change |condList SU2Group (wilsonP χ β) l (fun U ↦ χ (walkVal s U)) V * Φ V *
      spatW SU2Group (wilsonP χ β) V| ≤ 2 * r * (|Φ V| * spatW SU2Group (wilsonP χ β) V)
  have hρ : 0 ≤ spatW SU2Group (wilsonP χ β) V := (spatW_pos β V).le
  rw [abs_mul, abs_mul, abs_of_nonneg hρ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.abs_le_one V) (abs_nonneg _)) hρ

/-- **The covariance of a product with the character of a run**: with `q` the integral of the
weight of the slice, `⟨f⟩` the integral of `f` against it and `F`, `H` free of the links of the
run, `|q ⟨χ_s F H⟩ − ⟨χ_s F⟩ ⟨H⟩| ≤ 2 r ⟨|F (q H − ⟨H⟩)|⟩`. -/
theorem MeanIsLevel.abs_cov_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ}
    {l : List (Link3D M)} {s : List (Link3D M × Bool)} {r : ℝ} (h : MeanIsLevel β l s r)
    {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ e ∈ l, ∀ (V : Link3D M → SU2Group) (x : SU2Group), F (Function.update V e x) = F V)
    (hH : ∀ e ∈ l, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal s V) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (walkVal s V) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      2 * r *
        ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
            ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal s V) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal s)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have hb := h.abs_integral_le hΨc fun e he V x ↦ by
    simp only [hF e he V x, hH e he V x]
  have h1 := abs_cov_peel SU2Group hw hX hFc hHc (c := 0) (ω := 2 * r)
    (by simpa only [sub_zero] using hb)
  rw [abs_zero, zero_mul, add_zero] at h1
  exact h1

end Integrals

/-! ## Section 6. One link -/

section OneLink

/-- **One link is a run.** On a slice of even sides, with a ceiling `r` of the level of the spin
one half on `[0, 4 β]`: a step of a walk along one link, in either direction, all other links
given, has a mean that is a level at most `r` times a member. -/
theorem meanIsLevel_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ : 0 ≤ β) {r : ℝ} (hr : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel 1 κ| ≤ r)
    (s : Link3D M × Bool) : MeanIsLevel β [s.1] [s] r := by
  obtain ⟨e, b⟩ := s
  intro V
  obtain ⟨t, u, ht0, ht4, ht⟩ := su2_exists_link_tilt hM β e V
  have ht4' : t ≤ 4 := ht4.trans (by exact_mod_cast card_starSet_le e)
  have hκ0 : 0 ≤ β * t := mul_nonneg hβ ht0
  have hκ4 : β * t ≤ 4 * β := by
    have h := mul_le_mul_of_nonneg_left ht4' hβ
    linarith
  have hZ : 0 < tiltZ χ (β * t) := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) _
  have hR : 0 < restW (wilsonP χ β) {e} V := by
    unfold restW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hρ : ∀ x : SU2Group, spatW SU2Group (wilsonP χ β) (Function.update V e x) =
      restW (wilsonP χ β) {e} V * Real.exp (β * t * χ (x * u)) := fun x ↦ by
    rw [spatW_update_eq SU2Group hM, ht x]
  have hden : listInt SU2Group [e] (fun U ↦ spatW SU2Group (wilsonP χ β) U) V =
      restW (wilsonP χ β) {e} V * tiltZ χ (β * t) := by
    have h0 := spinChar_tilted 0 (β * t) u 1 1
    simp only [spinChar_zero, mul_one, spinLevel_zero, one_mul] at h0
    change ∫ x, spatW SU2Group (wilsonP χ β) (Function.update V e x) ∂(probHaar SU2Group) = _
    simp only [hρ]
    rw [integral_const_mul, h0]
  have hnum : ∃ z : SU2Group, ∀ y : SU2Group,
      listInt SU2Group [e]
          (fun U ↦ χ (walkVal [(e, b)] U * y) * spatW SU2Group (wilsonP χ β) U) V =
        restW (wilsonP χ β) {e} V *
          (spinLevel 1 (β * t) * tiltZ χ (β * t) * χ (z * y)) := by
    cases b
    · refine ⟨u⁻¹, fun y ↦ ?_⟩
      have h1 := spinChar_tilted 1 (β * t) u 1 y
      simp only [spinChar_one, one_mul] at h1
      have hwv : ∀ x : SU2Group, walkVal [(e, false)] (Function.update V e x) = x := fun x ↦ by
        rw [walkVal_cons]
        change Function.update V e x e * 1 = x
        rw [Function.update_self, mul_one]
      have hpt : ∀ x : SU2Group,
          χ (walkVal [(e, false)] (Function.update V e x) * y) *
              spatW SU2Group (wilsonP χ β) (Function.update V e x) =
            restW (wilsonP χ β) {e} V * (Real.exp (β * t * χ (x * u)) * χ (x * y)) := fun x ↦ by
        rw [hwv x, hρ x]
        ring
      change ∫ x, χ (walkVal [(e, false)] (Function.update V e x) * y) *
        spatW SU2Group (wilsonP χ β) (Function.update V e x) ∂(probHaar SU2Group) = _
      simp only [hpt]
      rw [integral_const_mul, h1]
    · refine ⟨u, fun y ↦ ?_⟩
      have h1 := spinChar_tilted_inv 1 (β * t) u 1 y
      simp only [spinChar_one, one_mul] at h1
      have hwv : ∀ x : SU2Group, walkVal [(e, true)] (Function.update V e x) = x⁻¹ := fun x ↦ by
        rw [walkVal_cons]
        change (Function.update V e x e)⁻¹ * 1 = x⁻¹
        rw [Function.update_self, mul_one]
      have hpt : ∀ x : SU2Group,
          χ (walkVal [(e, true)] (Function.update V e x) * y) *
              spatW SU2Group (wilsonP χ β) (Function.update V e x) =
            restW (wilsonP χ β) {e} V *
              (Real.exp (β * t * χ (x * u)) * χ (x⁻¹ * y)) := fun x ↦ by
        rw [hwv x, hρ x]
        ring
      change ∫ x, χ (walkVal [(e, true)] (Function.update V e x) * y) *
        spatW SU2Group (wilsonP χ β) (Function.update V e x) ∂(probHaar SU2Group) = _
      simp only [hpt]
      rw [integral_const_mul, h1]
  obtain ⟨z, hz⟩ := hnum
  refine ⟨spinLevel 1 (β * t), z, spinLevel_nonneg 1 hκ0,
    (le_abs_self _).trans (hr _ hκ0 hκ4), fun y ↦ ?_⟩
  change listInt SU2Group [e]
      (fun U ↦ χ (walkVal [(e, b)] U * y) * spatW SU2Group (wilsonP χ β) U) V /
    listInt SU2Group [e] (fun U ↦ spatW SU2Group (wilsonP χ β) U) V =
      spinLevel 1 (β * t) * χ (z * y)
  rw [hz y, hden, mul_div_mul_left _ _ hR.ne', mul_right_comm, mul_div_cancel_right₀ _ hZ.ne']

/-- **One link on the window of the second rung**: the level is at most `0.6526`. -/
theorem meanIsLevel_link_second {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (s : Link3D M × Bool) :
    MeanIsLevel β [s.1] [s] (6526 / 10000) :=
  meanIsLevel_link hM (by linarith) (fun _ h0 h4 ↦ (level_four_second_le h0 (by linarith)).1) s

end OneLink

end

end Aperanton.RunsOfAWalk4D
