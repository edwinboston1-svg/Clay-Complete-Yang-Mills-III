/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PairsOfSquaresOfOnePlaneWithACommonLinkOnTheSliceOfSideFourAndTheirPartOfTheMeans4D
import Aperanton.LevelOfTheSpinOneHalfOfSU2IsAtMostHalfTheTiltAndTheWalksThroughFreeLinks4D

/-!
# The pairs of squares of two planes with a common link on the slice of side four, and their
# part of the sum of the conditional means

WHAT IT BINDS. `condLink`, `integral_condLink`, the mean over one link of the slice (root 1978);
`linkLev`, `stapleSize`, the level of a link at the field, `su2_linkMean_eq_linkLev`,
`integral_stars_eq`, `integral_sq_le_of_abs_le` (root 2456);
`su2_three_links_mean_eq_level_mul_member`, the mean of the word of three sides of a square is a
level at most `0.38` times a member, and `sixWalk`, the walk of six links round two squares
(root 2481 and the module it imports); `spinLevel_one_le_half_mul`, the level of the spin one half
is at most half the tilt, and `integral_square_le_second`, the mean of a square at the window of
the second rung (root 2659); `choicePart`, the part of a choice of spins in the sum of the
conditional means of the second rung (root 2641); `fwd`, `rectChoice`, the pairs of one plane
(root 2651).

WHAT IT PROVES.
* `condLink_char`, `norm_condLink_le_of_char`: the mean over a link of `c χ (k x)` in the value
  `x` of the link has a size at most `2 |c|` times the level of the link at the field.
* `mean_of_three_sides_at_a_free_side`: for two squares `p`, `s` with a common link, with the
  outside field fixed: the mean over the three other sides of `p` of the character of the walk
  round both squares is, as a function of the value `x` of a side of `s` that is far from those
  three sides, `lev χ (k x)` with ONE level `lev ≤ 0.38` and ONE member `k` for every `x`.
* `abs_integral_six_le`: so the integral of the character of that walk against a function `Φ`
  that sees neither the three sides nor the far side is at most the integral of
  `2 (0.38 linkLev) |Φ|`.
* `integral_condList_sq_le`: THE MEAN SQUARE. The integral of the square of the mean of the
  character of the walk over any list of links that holds those four is at most
  `4 ∫ (0.38 linkLev)²`.
* `integral_linkLev_sq_le`: for every coupling `β ≥ 0` and every link the integral of the square of
  its level is at most `β π` times the integral of the weight, where the mean of every square is at
  most `π`.
* `choicePart_sixWalk_le_of_one_far`: at the window of the second rung the part of the walk round
  two squares with a common link, ONE far side and six different starts is at most
  `t ^ 6 · 4 (0.38)² (β · 0.6353) q²`.
* `cornerP`, `cornerS`: at every link of the slice of side four the four pairs of a square of one
  plane and a square of another plane that hold the link; `cornerChoice_le`: the bound of the part
  of each, WITH NO HYPOTHESIS ON THE PAIR; `card_corners`: the pairs number `768`;
  `sum_choicePart_corner_le`: the sum of their parts.
* `sum_means_le_rect_add_corner_add_rest`: the sum of the conditional means of root 2476 is at
  most the two numbers of the pairs of one plane and of the pairs of two planes plus the sum of the
  parts of the choices that are of no pair.

THE PROOF. A square of the third plane holds a side of each of the two squares at each end of the
common link, so the two words of three sides are not independent; the side of `s` across from the
common link lies on no square with a side of `p`. With the outside fixed the law of the three sides
of `p` does not see that side, which gives the one level and the one member; its mean multiplies by
its own level at the field. The mean `y` over the six links sees none of them, so
`∫ y² W = ∫ χ (walk) y W ≤ ∫ 2 (0.38 linkLev) |y| W`, and the square is completed. The geometry at
the origin (a common link, no other common link, the far side, six different starts) is decided by
the kernel for the twelve pairs and carried to every link by a move.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. `4 (0.38)² β 0.6353 = 0.1794` at
`β = 0.48892`, in the place of `0.5314` of the bound through two free links (root 2659); with
`t = 0.235263` the number of the 768 pairs is `768 t ^ 6 0.1794 = 0.02336`, of the `0.078` that root
2476 admits for the whole sum. The pairs of one plane take `0.00543`.

THE CONTROLS. At `β = 0` the level of a link is zero and `integral_linkLev_sq_le` reads `0 ≤ 0`.
The six links of a corner are different and the common link is none of them; `192 · 4 = 768` is
the count of the pairs at the links (four squares hold a link, which makes six pairs, two of them
in one plane).

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`
(`su2_second_rung_from_tenth_of_near_and_means`, root 2476): its hypothesis on the sum of the
conditional means; the pairs of two planes are paid here with no hypothesis.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairsOfTwoPlanes4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.FourSquaresOfALink4D (candSquare card_starSet_le)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_cont wilsonP_pos)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.SquareOfTheSlice4D (condList condList_update_of_mem continuous_condList
  integral_condList plaqLinks3D_ne)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks tupOf word4)
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.LevelOfSU2Rises4D (su2_char_eq)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.ThreeAndTwoLinksOfASquare4D (mem_othersOf)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D (listInt_congr_on)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (sideMember chi_word4_update chi_hol_update
  su2_three_links_mean_eq_level_mul_member)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
open Aperanton.LevelAtMostHalfTheTilt4D (spinLevel_one_le_half_mul integral_square_le_second)
open Aperanton.SixLinksRoundTwoSquares4D (sixWalk walkVal_sixWalk sideMember_congr
  condList_updPairing_update_of_far)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.ClosedWalksOnTheTorus4D (card_site_four)
open Aperanton.SixtyOneSquaresNotFar4D (trP trL candSquare_trL plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (farSomeC farSomeC_trP farFromSome_of_farSomeC
  trL_injective)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (wint)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef)
open Aperanton.SecondRungFromNearPairsAndMeans4D (suppList)
open Aperanton.ChoiceWithASectorOfRankOne4D (suppOf walkChoice mem_suppOf_walkChoice)
open Aperanton.PartOfAWalkInTheMean4D (choicePart choicePart_nonneg
  choicePart_walkChoice_le_second_moment sum_restCoef_wcov_eq_sum_choicePart)
open Aperanton.WalkRoundTwoSquares4D (sideOrder sideOrder_props chained_sixWalk length_sixWalk
  mem_map_fst_sixWalk nodup_map_fst_sixWalk)
open Aperanton.PairsOfOnePlane4D (map_stepSrc_sixWalk_trP rectChoice sum_choicePart_rect_le)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The mean over one link of a character in the value of the link -/

section OneLink

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean over a link of the character of `k` times the value of the link**, the other links
given, is the level of the link at the field times the character of `k` times one member. -/
theorem condLink_char (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    ∃ u : SU2Group, ∀ k : SU2Group,
      condLink SU2Group (wilsonP χ β) e (fun U ↦ ((χ (k * U e) : ℝ) : ℂ)) V =
        ((linkLev β e V * χ (k * u⁻¹) : ℝ) : ℂ) := by
  obtain ⟨u, hu⟩ := su2_linkMean_eq_linkLev hM β e V
  refine ⟨u, fun k ↦ ?_⟩
  have hw : ∀ q, Continuous (wilsonP χ β q) := wilsonP_cont β
  have htr : ∀ g : SU2Group, ((χ (k * g) : ℝ) : ℂ) =
      ∑ i, ∑ j, su2FundRep.ρ k i j * su2FundRep.ρ g j i := by
    intro g
    have h1 : (su2FundRep.ρ (k * g)).trace = ((χ (k * g) : ℝ) : ℂ) := su2_char_eq (k * g)
    rw [← h1, su2FundRep.ρ_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hfun : (fun U : Link3D M → SU2Group ↦ ((χ (k * U e) : ℝ) : ℂ)) =
      fun U ↦ ∑ i, ∑ j, su2FundRep.ρ k i j * su2FundRep.ρ (U e) j i :=
    funext fun U ↦ htr (U e)
  have hent : ∀ i j, Continuous fun U : Link3D M → SU2Group ↦
      su2FundRep.ρ k i j * su2FundRep.ρ (U e) j i := fun i j ↦
    continuous_const.mul ((su2FundRep.ρ_cont j i).comp (continuous_apply e))
  have h1 : condLink SU2Group (wilsonP χ β) e
        (fun U : Link3D M → SU2Group ↦ ∑ i, ∑ j, su2FundRep.ρ k i j * su2FundRep.ρ (U e) j i) V =
      ∑ i, ∑ j, su2FundRep.ρ k i j *
        linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V j i := by
    rw [condLink_sum SU2Group hw e Finset.univ
      (X := fun i U ↦ ∑ j, su2FundRep.ρ k i j * su2FundRep.ρ (U e) j i)
      (fun i ↦ continuous_finsetSum _ fun j _ ↦ hent i j) V]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condLink_sum SU2Group hw e Finset.univ
      (X := fun j U ↦ su2FundRep.ρ k i j * su2FundRep.ρ (U e) j i) (fun j ↦ hent i j) V]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact condLink_indep_mul SU2Group (wilsonP χ β) e (c := fun _ ↦ su2FundRep.ρ k i j)
      (fun _ _ ↦ rfl) (fun U ↦ su2FundRep.ρ (U e) j i) V
  have h2 : ∑ i, ∑ j, su2FundRep.ρ k i j *
        linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V j i =
      ((linkLev β e V : ℝ) : ℂ) * ((χ (k * u⁻¹) : ℝ) : ℂ) := by
    rw [htr u⁻¹, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfun, h1, h2, Complex.ofReal_mul]

/-- If at a field a function reads `c χ (k x)` in the value `x` of a link, its mean over the link
has a size at most `2 |c|` times the level of the link at the field. -/
theorem norm_condLink_le_of_char (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M)
    (V : Link3D M → SU2Group) {Y : (Link3D M → SU2Group) → ℝ} {c : ℝ} {k : SU2Group}
    (hY : ∀ x : SU2Group, Y (Function.update V e x) = c * χ (k * x)) :
    ‖condLink SU2Group (wilsonP χ β) e (fun U ↦ ((Y U : ℝ) : ℂ)) V‖ ≤
      2 * (|c| * linkLev β e V) := by
  obtain ⟨u, hu⟩ := condLink_char hM β e V
  have h0 : condLink SU2Group (wilsonP χ β) e
        (fun U ↦ (c : ℂ) * ((χ (k * U e) : ℝ) : ℂ)) V =
      (c : ℂ) * condLink SU2Group (wilsonP χ β) e (fun U ↦ ((χ (k * U e) : ℝ) : ℂ)) V :=
    condLink_indep_mul SU2Group (wilsonP χ β) e (c := fun _ ↦ (c : ℂ)) (fun _ _ ↦ rfl)
      (fun U ↦ ((χ (k * U e) : ℝ) : ℂ)) V
  have h1 : condLink SU2Group (wilsonP χ β) e (fun U ↦ ((Y U : ℝ) : ℂ)) V =
      condLink SU2Group (wilsonP χ β) e (fun U ↦ (c : ℂ) * ((χ (k * U e) : ℝ) : ℂ)) V := by
    unfold condLink
    simp only [hY, Function.update_self, Complex.ofReal_mul]
  have h2 := su2_abs_charPlaq_le_two (k * u⁻¹)
  have h3 : 0 ≤ |c| * linkLev β e V := mul_nonneg (abs_nonneg c) (linkLev_nonneg hβ e V)
  rw [h1, h0, hu k, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (linkLev_nonneg hβ e V)]
  calc |c| * (linkLev β e V * |χ (k * u⁻¹)|) = |c| * linkLev β e V * |χ (k * u⁻¹)| := by ring
    _ ≤ |c| * linkLev β e V * 2 := mul_le_mul_of_nonneg_left h2 h3
    _ = 2 * (|c| * linkLev β e V) := by ring

end OneLink

/-! ## Section 2. Two squares with a common link and one far side -/

section OneFar

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [∀ a, NeZero (M a)] in
/-- The four values of a square at a field with a new value at one of its links. -/
theorem tupOf_update_link (hM : ∀ a, 2 ∣ M a) (s : Plaquette3D M) (V : Link3D M → SU2Group)
    (j : Fin 4) (x : SU2Group) :
    tupOf s (Function.update V (plaqLinks3D s j) x) = Function.update (tupOf s V) j x := by
  funext i
  by_cases h : i = j
  · rw [h, Function.update_self]
    exact Function.update_self _ _ _
  · rw [Function.update_of_ne h]
    exact Function.update_of_ne (plaqLinks3D_ne hM s h) _ _

/-- **The mean over three sides of a square, as a function of a far side of the other square.**
Two squares `p`, `s`; `X` the character of the member along the three sides of `p` off the place
`i0` times the inverse of the member along the three sides of `s` off the place `i0'`; the side of
`s` at `j0 ≠ i0'` is far from the sides `is` of `p`, and no side of `s` off `i0'` is a link of `p`.
On the window of the second rung, at every outside field there are ONE level `0 ≤ lev ≤ 0.38` and
ONE member `k` such that the mean of `X` over the sides `is` of `p` is `lev χ (k x)` when the far
side has the value `x`, for every `x`. -/
theorem mean_of_three_sides_at_a_free_side (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p s : Plaquette3D M)
    (V : Link3D M → SU2Group) {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {i0 : Fin 4} (hi0 : i0 ∉ is) {i0' j0 : Fin 4} (hj0 : j0 ≠ i0')
    (hdis : ∀ j : Fin 4, j ≠ i0' → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D s j)
    (hfar : FarFromSome p is (plaqLinks3D s j0)) {X : (Link3D M → SU2Group) → ℝ}
    (hX : ∀ U, X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf s U) i0')⁻¹)) :
    ∃ (lev : ℝ) (k : SU2Group), 0 ≤ lev ∧ lev ≤ 38 / 100 ∧ ∀ x : SU2Group,
      condList SU2Group (wilsonP χ β) (someLinks p is) X
        (Function.update V (plaqLinks3D s j0) x) = lev * χ (k * x) := by
  obtain ⟨lev, v, hlev0, hlev, hmean⟩ :=
    su2_three_links_mean_eq_level_mul_member hM hM3 hβ1 hβ2 p V hnd hlen hi0
  refine ⟨lev, sideMember (Function.update (tupOf s V) i0' v⁻¹) j0, hlev0, hlev, fun x ↦ ?_⟩
  -- a link of the second square off its place `i0'` is not a side of the first
  have hnotin : ∀ j : Fin 4, j ≠ i0' → plaqLinks3D s j ∉ someLinks p is := fun j hj hmem ↦ by
    obtain ⟨i, _, hi⟩ := mem_someLinks.mp hmem
    exact hdis j hj i hi
  obtain ⟨U, hU⟩ : ∃ U : Link3D M → SU2Group, U = Function.update V (plaqLinks3D s j0) x :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : SU2Group, y = (sideMember (tupOf s U) i0')⁻¹ := ⟨_, rfl⟩
  have h1 : condList SU2Group (wilsonP χ β) (someLinks p is) X U =
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) U := by
    unfold condList
    congr 1
    refine listInt_congr_on (someLinks p is) U fun U' hU' ↦ ?_
    have hk : sideMember (tupOf s U') i0' = sideMember (tupOf s U) i0' :=
      sideMember_congr i0' fun j hj ↦ hU' (plaqLinks3D s j) (hnotin j hj)
    change X U' * _ =
      χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p) * _
    rw [hX U', hk, ← hy, chi_hol_update hM]
  have h2 : condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U' ↦ χ (plaquetteHolonomy3D (Function.update U' (plaqLinks3D p i0) y) p)) U =
      lev * χ (v * y) := by
    rw [hU, condList_updPairing_update_of_far hM3 β p is i0 hfar V x y]
    exact hmean y
  have h3 : χ (v * y) = χ (sideMember (Function.update (tupOf s V) i0' v⁻¹) j0 * x) := by
    have e : v * (sideMember (tupOf s U) i0')⁻¹ = (sideMember (tupOf s U) i0' * v⁻¹)⁻¹ := by
      group
    rw [hy, e, charPlaq_inv SU2Group su2FundRep, ← chi_word4_update (tupOf s U) i0' v⁻¹, hU,
      tupOf_update_link hM, Function.update_comm hj0, chi_word4_update]
  rw [← hU, h1, h2, h3]

/-- **The integral of the character of the walk round both squares against a function that sees
neither the three sides of the first nor the far side of the second.** -/
theorem abs_integral_six_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p s : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {i0 : Fin 4} (hi0 : i0 ∉ is) {i0' j0 : Fin 4} (hj0 : j0 ≠ i0')
    (hdis : ∀ j : Fin 4, j ≠ i0' → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D s j)
    (hfar : FarFromSome p is (plaqLinks3D s j0)) {X : (Link3D M → SU2Group) → ℝ}
    (hXc : Continuous X)
    (hX : ∀ U, X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf s U) i0')⁻¹))
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ1 : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V)
    (hΦ2 : ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V (plaqLinks3D s j0) x) = Φ V) :
    |∫ V, X V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      ∫ V, 2 * (38 / 100 * linkLev β (plaqLinks3D s j0) V) * |Φ V| *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have hw : ∀ q, Continuous (wilsonP χ β q) := wilsonP_cont β
  have hpos : ∀ q g, 0 < wilsonP χ β q g := wilsonP_pos β
  obtain ⟨f, hf⟩ : ∃ f : Link3D M, f = plaqLinks3D s j0 := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : (Link3D M → SU2Group) → ℝ,
      Y = condList SU2Group (wilsonP χ β) (someLinks p is) X := ⟨_, rfl⟩
  have hYc : Continuous Y := by
    rw [hYdef]
    exact continuous_condList SU2Group hw hpos (someLinks p is) hXc
  -- the mean over the three sides under the integral
  have h1 : ∫ V, X V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, Y V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [hYdef]
    exact integral_condList SU2Group hw hpos (someLinks p is) hXc hΦc hΦ1
  -- the mean over the far side under the integral
  have h2 : ∫ V, ((Y V : ℝ) : ℂ) * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) =
      ∫ V, condLink SU2Group (wilsonP χ β) f (fun U ↦ ((Y U : ℝ) : ℂ)) V * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) :=
    integral_condLink SU2Group hM hw hpos f (X := fun U ↦ ((Y U : ℝ) : ℂ))
      (Φ := fun V ↦ ((Φ V : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hYc)
      (Complex.continuous_ofReal.comp hΦc) (fun V x ↦ by simp only [hf, hΦ2 V x])
  have h3 : ∫ V, ((Y V : ℝ) : ℂ) * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) =
      ((∫ V, Y V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change ((Y V : ℝ) : ℂ) * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) =
      ((Y V * Φ V * spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
  -- the size of the mean over the far side at every field
  have h4 : ∀ V : Link3D M → SU2Group,
      ‖condLink SU2Group (wilsonP χ β) f (fun U ↦ ((Y U : ℝ) : ℂ)) V‖ ≤
        2 * (38 / 100 * linkLev β f V) := by
    intro V
    obtain ⟨lev, k, h0, hle, hform⟩ := mean_of_three_sides_at_a_free_side hM hM3 hβ1 hβ2 p s V
      hnd hlen hi0 hj0 hdis hfar hX
    have hn := norm_condLink_le_of_char hM hβ f V (Y := Y) (c := lev) (k := k)
      fun x ↦ by
        rw [hYdef, hf]
        exact hform x
    rw [abs_of_nonneg h0] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (linkLev_nonneg hβ f V)) (by norm_num))
  have h5 : |∫ V, Y V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| =
      ‖∫ V, condLink SU2Group (wilsonP χ β) f (fun U ↦ ((Y U : ℝ) : ℂ)) V * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ := by
    rw [← h2, h3, Complex.norm_real, Real.norm_eq_abs]
  have hcR : Continuous fun V : Link3D M → SU2Group ↦
      2 * (38 / 100 * linkLev β f V) * |Φ V| * spatW SU2Group (wilsonP χ β) V :=
    ((continuous_const.mul (continuous_const.mul (continuous_linkLev hM hβ f))).mul
      hΦc.abs).mul (continuous_spatW SU2Group hw)
  rw [← hf, h1, h5]
  calc ‖∫ V, condLink SU2Group (wilsonP χ β) f (fun U ↦ ((Y U : ℝ) : ℂ)) V * ((Φ V : ℝ) : ℂ) *
          ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖
      ≤ ∫ V, ‖condLink SU2Group (wilsonP χ β) f (fun U ↦ ((Y U : ℝ) : ℂ)) V *
          ((Φ V : ℝ) : ℂ) * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)‖
          ∂(sliceHaar3D SU2Group M) := norm_integral_le_integral_norm _
    _ ≤ ∫ V, 2 * (38 / 100 * linkLev β f V) * |Φ V| * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V ↦ norm_nonneg _)
          (hcR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun V ↦ ?_)
        change ‖condLink SU2Group (wilsonP χ β) f (fun U ↦ ((Y U : ℝ) : ℂ)) V *
            ((Φ V : ℝ) : ℂ) * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)‖ ≤
          2 * (38 / 100 * linkLev β f V) * |Φ V| * spatW SU2Group (wilsonP χ β) V
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (spatW_wilsonP_nonneg β V)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (h4 V) (abs_nonneg _)) (spatW_wilsonP_nonneg β V)

/-- **THE MEAN SQUARE of the mean of the walk round two squares with one far side**, over any list
of links that holds the three sides of the first square and the far side of the second. -/
theorem integral_condList_sq_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p s : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {i0 : Fin 4} (hi0 : i0 ∉ is) {i0' j0 : Fin 4} (hj0 : j0 ≠ i0')
    (hdis : ∀ j : Fin 4, j ≠ i0' → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D s j)
    (hfar : FarFromSome p is (plaqLinks3D s j0)) {X : (Link3D M → SU2Group) → ℝ}
    (hXc : Continuous X)
    (hX : ∀ U, X U = χ (sideMember (tupOf p U) i0 * (sideMember (tupOf s U) i0')⁻¹))
    {l : List (Link3D M)} (hl1 : ∀ e ∈ someLinks p is, e ∈ l) (hl2 : plaqLinks3D s j0 ∈ l) :
    ∫ V, condList SU2Group (wilsonP χ β) l X V ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      4 * ∫ V, (38 / 100 * linkLev β (plaqLinks3D s j0) V) ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have hw : ∀ q, Continuous (wilsonP χ β q) := wilsonP_cont β
  have hpos : ∀ q g, 0 < wilsonP χ β q g := wilsonP_pos β
  have hy : Continuous fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) l X V := continuous_condList SU2Group hw hpos l hXc
  have hyfree : ∀ e ∈ l, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      condList SU2Group (wilsonP χ β) l X (Function.update V e x) =
        condList SU2Group (wilsonP χ β) l X V :=
    fun e he V x ↦ condList_update_of_mem SU2Group (wilsonP χ β) l _ he V x
  have h1 : ∫ V, X V * condList SU2Group (wilsonP χ β) l X V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, condList SU2Group (wilsonP χ β) l X V * condList SU2Group (wilsonP χ β) l X V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_condList SU2Group hw hpos l hXc hy hyfree
  have h2 : |∫ V, X V * condList SU2Group (wilsonP χ β) l X V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      ∫ V, 2 * (38 / 100 * linkLev β (plaqLinks3D s j0) V) *
        |condList SU2Group (wilsonP χ β) l X V| *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    abs_integral_six_le hM hM3 hβ1 hβ2 p s hnd hlen hi0 hj0 hdis hfar hXc hX hy
      (fun e he V x ↦ hyfree e (hl1 e he) V x) fun V x ↦ hyfree _ hl2 V x
  have hkey : ∫ V, condList SU2Group (wilsonP χ β) l X V *
        condList SU2Group (wilsonP χ β) l X V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, 2 * (38 / 100 * linkLev β (plaqLinks3D s j0) V) *
        |condList SU2Group (wilsonP χ β) l X V| *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [← h1]
    exact (le_abs_self _).trans h2
  exact integral_sq_le_of_abs_le (sliceHaar3D SU2Group M)
    (P := fun V ↦ 38 / 100 * linkLev β (plaqLinks3D s j0) V)
    (continuous_spatW SU2Group hw) (spatW_wilsonP_nonneg β) hy
    (continuous_const.mul (continuous_linkLev hM hβ _)) hkey

/-- **The mean square of the level of a link** is at most the coupling times a ceiling of the mean
of a square, at every coupling `β ≥ 0`. -/
theorem integral_linkLev_sq_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M) {π : ℝ}
    (hπ0 : 0 ≤ π)
    (hπ : ∀ p : Plaquette3D M,
      ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :
    ∫ V, linkLev β e V ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      β * π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hZ0 : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg fun V ↦ spatW_wilsonP_nonneg β V
  have hLc : Continuous fun V : Link3D M → SU2Group ↦ linkLev β e V := continuous_linkLev hM hβ e
  have hRc : Continuous fun V : Link3D M → SU2Group ↦ 2 * (stapleSize e V * linkLev β e V) :=
    continuous_const.mul ((continuous_stapleSize e).mul hLc)
  have hpt : ∀ V : Link3D M → SU2Group,
      linkLev β e V ^ 2 ≤ β / 4 * (2 * (stapleSize e V * linkLev β e V)) := by
    intro V
    have h1 : linkLev β e V ≤ β * stapleSize e V / 2 :=
      spinLevel_one_le_half_mul (mul_nonneg hβ (stapleSize_nonneg e V))
    calc linkLev β e V ^ 2 = linkLev β e V * linkLev β e V := sq _
      _ ≤ β * stapleSize e V / 2 * linkLev β e V :=
          mul_le_mul_of_nonneg_right h1 (linkLev_nonneg hβ e V)
      _ = β / 4 * (2 * (stapleSize e V * linkLev β e V)) := by ring
  have h2 : ∫ V, linkLev β e V ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, β / 4 * (2 * (stapleSize e V * linkLev β e V)) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) :=
    integral_mono (integrable_mul_spatW β (hLc.pow 2))
      (integrable_mul_spatW β (continuous_const.mul hRc)) fun V ↦
      mul_le_mul_of_nonneg_right (hpt V) (spatW_wilsonP_nonneg β V)
  have h3 : ∫ V, β / 4 * (2 * (stapleSize e V * linkLev β e V)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      β / 4 * ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [integral_stars_eq hM β e, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_assoc _ _ _)
  -- the squares at the link
  have hχp : ∀ p : Plaquette3D M, Continuous fun V : Link3D M → SU2Group ↦
      χ (plaquetteHolonomy3D V p) := fun p ↦
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hsq : ∫ V, (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
    have e1 : (fun V : Link3D M → SU2Group ↦ (∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p)) *
        spatW SU2Group (wilsonP χ β) V) = fun V ↦
        ∑ p ∈ starSet e, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V :=
      funext fun V ↦ Finset.sum_mul _ _ _
    have hI : ∀ p ∈ starSet e, Integrable (fun V : Link3D M → SU2Group ↦
        χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V)
        (sliceHaar3D SU2Group M) := fun p _ ↦ integrable_mul_spatW β (hχp p)
    have hc : ((starSet e).card : ℝ) ≤ 4 := by exact_mod_cast card_starSet_le e
    rw [e1, integral_finsetSum (starSet e) hI]
    calc ∑ p ∈ starSet e, ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)
        ≤ ∑ _p ∈ starSet e,
            π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
          Finset.sum_le_sum fun p _ ↦ hπ p
      _ = (starSet e).card *
            (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (π * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hπ0 hZ0)
  rw [h3] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left hsq (by linarith)).trans (le_of_eq ?_))
  ring

end OneFar

/-! ## Section 3. The part of the walk round two squares with one far side -/

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- The places of `sideOrder i` are the places other than `i`. -/
theorem mem_sideOrder : ∀ i j : Fin 4, j ≠ i → j ∈ sideOrder i := by
  decide

/-- **The part of the walk round two squares with a common link and one far side, at the window of
the second rung.** -/
theorem choicePart_sixWalk_le_of_one_far {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (N : ℕ) {p s : Plaquette3D M4} {i i' j0 : Fin 4} (hj0 : j0 ≠ i')
    (hcommon : plaqLinks3D p i = plaqLinks3D s i')
    (hdis : ∀ j : Fin 4, j ≠ i' → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D s j)
    (hfar : FarFromSome p (sideOrder i) (plaqLinks3D s j0))
    (hsites : ((sixWalk p i s i').map stepSrc).Nodup) :
    choicePart β N (walkChoice N (sixWalk p i s i')) ≤
      spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have hM : ∀ _a : Fin 3, 2 ∣ (2 * 2 : ℕ) := fun _ ↦ ⟨2, rfl⟩
  have hM3 : ∀ _a : Fin 3, 3 ≤ (2 * 2 : ℕ) := fun _ ↦ by norm_num
  have hlen := length_sixWalk p s i i'
  have hne : sixWalk p i s i' ≠ [] := fun h0 ↦ by
    rw [h0] at hlen
    exact absurd hlen (by decide)
  have hl : ((sixWalk p i s i').map Prod.fst).Nodup := nodup_map_fst_sixWalk hM hdis
  have hq0 : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_wilsonP_nonneg β V
  have ht : 0 ≤ spinLevel 1 β ^ 6 := pow_nonneg (spinLevel_nonneg 1 hβ) _
  have hXc : Continuous fun U : Link3D M4 → SU2Group ↦ χ (walkVal (sixWalk p i s i') U) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal _)
  have h1 := choicePart_walkChoice_le_second_moment hβ N hne (chained_sixWalk hcommon) hsites hl
  rw [hlen] at h1
  -- the mean square of the mean over the six links
  have h2 := integral_condList_sq_le (M := M4) hM hM3 hβ1 hβ2 p s (sideOrder_props i).1
    (sideOrder_props i).2.1 (sideOrder_props i).2.2 hj0 hdis hfar hXc
    (fun U ↦ by rw [walkVal_sixWalk]) (l := suppOf (walkChoice N (sixWalk p i s i')))
    (fun e he ↦ mem_suppOf_walkChoice.mpr ((mem_map_fst_sixWalk p s i i' e).mpr (Or.inl he)))
    (mem_suppOf_walkChoice.mpr ((mem_map_fst_sixWalk p s i i' _).mpr
      (Or.inr (mem_someLinks.mpr ⟨j0, mem_sideOrder i' j0 hj0, rfl⟩))))
  have h3 := integral_linkLev_sq_le (M := M4) hM hβ (plaqLinks3D s j0)
    (π := 6353 / 10000) (by norm_num) fun q ↦ integral_square_le_second hM hM3 hβ1 hβ2 q
  have h4 : ∫ V, (38 / 100 * linkLev β (plaqLinks3D s j0) V) ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
      (38 / 100) ^ 2 * ∫ V, linkLev β (plaqLinks3D s j0) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    beta_reduce
    ring
  have h5 : wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
      (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N (sixWalk p i s i')))
          (fun U ↦ χ (walkVal (sixWalk p i s i') U)) V *
        condList SU2Group (wilsonP χ β) (suppOf (walkChoice N (sixWalk p i s i')))
          (fun U ↦ χ (walkVal (sixWalk p i s i') U)) V) ≤
      4 * (38 / 100) ^ 2 * (β * (6353 / 10000)) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
    have h6 : wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N (sixWalk p i s i')))
            (fun U ↦ χ (walkVal (sixWalk p i s i') U)) V *
          condList SU2Group (wilsonP χ β) (suppOf (walkChoice N (sixWalk p i s i')))
            (fun U ↦ χ (walkVal (sixWalk p i s i') U)) V) =
        ∫ V, condList SU2Group (wilsonP χ β) (suppOf (walkChoice N (sixWalk p i s i')))
            (fun U ↦ χ (walkVal (sixWalk p i s i') U)) V ^ 2 *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
      unfold wint
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      beta_reduce
      ring
    rw [h4] at h2
    rw [h6]
    refine h2.trans ?_
    calc 4 * ((38 / 100) ^ 2 * ∫ V, linkLev β (plaqLinks3D s j0) V ^ 2 *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
        ≤ 4 * ((38 / 100) ^ 2 * (β * (6353 / 10000) *
            ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by norm_num)
      _ = 4 * (38 / 100) ^ 2 * (β * (6353 / 10000)) *
            ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by ring
  refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hq0) ht).trans
    (le_of_eq ?_))
  ring

/-! ## Section 4. The four pairs of two planes at a link of the slice of side four -/

/-- The first of the two directions other than a direction. -/
def dirOne : Fin 3 → Fin 3 := ![1, 0, 0]

/-- The second of the two directions other than a direction. -/
def dirTwo : Fin 3 → Fin 3 := ![2, 2, 1]

/-- The place of a link of the direction `a` in the square of the plane of `a` and `o` that lies
forward of it (`t = false`) or behind it (`t = true`). -/
def placeAt (a o : Fin 3) (t : Bool) : Fin 4 :=
  if a < o then (if t then 2 else 0) else (if t then 1 else 3)

/-- The place across from a place of a square. -/
def across (i : Fin 4) : Fin 4 := i + 2

theorem across_ne : ∀ i : Fin 4, across i ≠ i := by
  decide

/-- A pair of a square of one plane and a square of another plane with a common link: the link and
the two sides of it on which the squares lie. -/
abbrev Corner : Type := Link3D M4 × Bool × Bool

/-- The first square of a corner. -/
def cornerP (x : Corner) : Plaquette3D M4 := candSquare x.1 (dirOne x.1.2, x.2.1)

/-- The second square of a corner. -/
def cornerS (x : Corner) : Plaquette3D M4 := candSquare x.1 (dirTwo x.1.2, x.2.2)

/-- The place of the common link in the first square. -/
def cornerI (x : Corner) : Fin 4 := placeAt x.1.2 (dirOne x.1.2) x.2.1

/-- The place of the common link in the second square. -/
def cornerI' (x : Corner) : Fin 4 := placeAt x.1.2 (dirTwo x.1.2) x.2.2

/-- The corners at the origin. -/
def cornerAt (a : Fin 3) (t t' : Bool) : Corner := (((0 : Site3D M4), a), t, t')

set_option maxRecDepth 1000000 in
/-- At the origin: the two squares have the link in common, at the two places. -/
theorem common_base : ∀ (a : Fin 3) (t t' : Bool),
    plaqLinks3D (cornerP (cornerAt a t t')) (cornerI (cornerAt a t t')) =
      plaqLinks3D (cornerS (cornerAt a t t')) (cornerI' (cornerAt a t t')) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- At the origin: the common place holds the link itself. -/
theorem link_base : ∀ (a : Fin 3) (t t' : Bool),
    plaqLinks3D (cornerP (cornerAt a t t')) (cornerI (cornerAt a t t')) = ((0 : Site3D M4), a) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- At the origin: the two squares have no other link in common. -/
theorem disjoint_base : ∀ (a : Fin 3) (t t' : Bool) (j : Fin 4), j ≠ cornerI' (cornerAt a t t') →
    ∀ k : Fin 4, plaqLinks3D (cornerP (cornerAt a t t')) k ≠
      plaqLinks3D (cornerS (cornerAt a t t')) j := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- At the origin: the side of the second square across from the common link is far from the three
other sides of the first. -/
theorem far_base : ∀ (a : Fin 3) (t t' : Bool),
    farSomeC (cornerP (cornerAt a t t')) (cornerI (cornerAt a t t'))
      (plaqLinks3D (cornerS (cornerAt a t t')) (across (cornerI' (cornerAt a t t')))) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- At the origin: the starts of the six steps of the walk round the two squares are different
sites. -/
theorem sites_base : ∀ (a : Fin 3) (t t' : Bool),
    ((sixWalk (cornerP (cornerAt a t t')) (cornerI (cornerAt a t t'))
      (cornerS (cornerAt a t t')) (cornerI' (cornerAt a t t'))).map stepSrc).Nodup := by
  decide +kernel

/-- Every link is the link of its direction at the origin, moved. -/
theorem trL_origin (e : Link3D M4) : trL e.1 ((0 : Site3D M4), e.2) = e := by
  simp [trL]

/-- The first square of a corner is that of the corner at the origin, moved. -/
theorem cornerP_eq (x : Corner) :
    cornerP x = trP x.1.1 (cornerP (cornerAt x.1.2 x.2.1 x.2.2)) := by
  have h := candSquare_trL x.1.1 ((0 : Site3D M4), x.1.2) (dirOne x.1.2, x.2.1)
  rw [trL_origin x.1] at h
  exact h

/-- The second square of a corner is that of the corner at the origin, moved. -/
theorem cornerS_eq (x : Corner) :
    cornerS x = trP x.1.1 (cornerS (cornerAt x.1.2 x.2.1 x.2.2)) := by
  have h := candSquare_trL x.1.1 ((0 : Site3D M4), x.1.2) (dirTwo x.1.2, x.2.2)
  rw [trL_origin x.1] at h
  exact h

/-- **The two squares of a corner have its link in common**, at the two places. -/
theorem corner_common (x : Corner) :
    plaqLinks3D (cornerP x) (cornerI x) = plaqLinks3D (cornerS x) (cornerI' x) := by
  rw [cornerP_eq, cornerS_eq, plaqLinks3D_trP, plaqLinks3D_trP]
  exact congrArg (trL x.1.1) (common_base x.1.2 x.2.1 x.2.2)

theorem corner_link (x : Corner) : plaqLinks3D (cornerP x) (cornerI x) = x.1 := by
  rw [cornerP_eq, plaqLinks3D_trP]
  exact (congrArg (trL x.1.1) (link_base x.1.2 x.2.1 x.2.2)).trans (trL_origin x.1)

/-- **The two squares of a corner have no other link in common.** -/
theorem corner_disjoint (x : Corner) (j : Fin 4) (hj : j ≠ cornerI' x) (k : Fin 4) :
    plaqLinks3D (cornerP x) k ≠ plaqLinks3D (cornerS x) j := by
  rw [cornerP_eq, cornerS_eq, plaqLinks3D_trP, plaqLinks3D_trP]
  exact fun h ↦ disjoint_base x.1.2 x.2.1 x.2.2 j hj k (trL_injective x.1.1 h)

/-- **The side of the second square across from the common link is far from the three other sides
of the first.** -/
theorem corner_far (x : Corner) :
    FarFromSome (cornerP x) (sideOrder (cornerI x))
      (plaqLinks3D (cornerS x) (across (cornerI' x))) := by
  have h1 : farSomeC (cornerP x) (cornerI x)
      (plaqLinks3D (cornerS x) (across (cornerI' x))) := by
    rw [cornerP_eq, cornerS_eq, plaqLinks3D_trP]
    exact (farSomeC_trP x.1.1 _ _ _).mpr (far_base x.1.2 x.2.1 x.2.2)
  have h3 := farFromSome_of_farSomeC h1
  exact ⟨h3.1, fun i hi ↦ h3.2 i ((mem_othersOf i (cornerI x)).mpr
    fun h ↦ (sideOrder_props (cornerI x)).2.2 (h ▸ hi))⟩

/-- **The starts of the six steps of the walk round the two squares are different sites.** -/
theorem corner_sites (x : Corner) :
    ((sixWalk (cornerP x) (cornerI x) (cornerS x) (cornerI' x)).map stepSrc).Nodup := by
  rw [cornerP_eq, cornerS_eq, map_stepSrc_sixWalk_trP]
  exact (sites_base x.1.2 x.2.1 x.2.2).map (add_left_injective x.1.1)

/-- The choice of spins of the walk round the two squares of a corner. -/
def cornerChoice (N : ℕ) (x : Corner) : Link3D M4 → Fin (N + 1 + 1) :=
  walkChoice N (sixWalk (cornerP x) (cornerI x) (cornerS x) (cornerI' x))

/-- **The part of the walk round two squares of two planes with a common link, at the window of the
second rung, with no hypothesis on the pair.** -/
theorem cornerChoice_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ)
    (x : Corner) :
    choicePart β N (cornerChoice N x) ≤
      spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
  choicePart_sixWalk_le_of_one_far hβ1 hβ2 N (across_ne _) (corner_common x) (corner_disjoint x)
    (corner_far x) (corner_sites x)

/-- The corners of the slice of side four number `768`. -/
theorem card_corners : Fintype.card Corner = 768 := by
  have e : Fintype.card Corner = 64 * 3 * (2 * 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_site_four,
      Fintype.card_bool, Fintype.card_fin]
  exact e.trans (by norm_num)

/-- **The sum of the parts over the choices of the pairs of squares of two planes with a common
link.** -/
theorem sum_choicePart_corner_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (N : ℕ) :
    ∑ J ∈ (Finset.univ : Finset Corner).image (cornerChoice N), choicePart β N J ≤
      768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have h1 : ∑ J ∈ (Finset.univ : Finset Corner).image (cornerChoice N), choicePart β N J ≤
      ∑ x : Corner, choicePart β N (cornerChoice N x) :=
    Finset.sum_image_le_of_nonneg fun J _ ↦ choicePart_nonneg hβ N J
  have h2 : ∑ x : Corner, choicePart β N (cornerChoice N x) ≤
      ∑ _x : Corner, spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
    Finset.sum_le_sum fun x _ ↦ cornerChoice_le hβ1 hβ2 N x
  have h3 : ∑ _x : Corner, spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 =
      768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, card_corners, nsmul_eq_mul]
    norm_num
  exact (h1.trans h2).trans (le_of_eq h3)

/-- **The sum of the conditional means of the second rung is at most the parts of the pairs of one
plane and of the pairs of two planes plus the sum of the parts of the other choices.** -/
theorem sum_means_le_rect_add_corner_add_rest {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ i : Idx M4 (N + 1), restCoef β N i *
        wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i)) ≤
      384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) +
      768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) +
      ∑ J ∈ ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N) ∪
          (Finset.univ : Finset Corner).image (cornerChoice N))ᶜ, choicePart β N J := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  rw [sum_restCoef_wcov_eq_sum_choicePart,
    ← Finset.sum_add_sum_compl ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image
      (rectChoice N) ∪ (Finset.univ : Finset Corner).image (cornerChoice N))]
  refine add_le_add ?_ le_rfl
  have h1 := Finset.sum_union_inter
    (s₁ := (Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N))
    (s₂ := (Finset.univ : Finset Corner).image (cornerChoice N)) (f := fun J ↦ choicePart β N J)
  have h2 : 0 ≤ ∑ J ∈ (Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N) ∩
      (Finset.univ : Finset Corner).image (cornerChoice N), choicePart β N J :=
    Finset.sum_nonneg fun J _ ↦ choicePart_nonneg hβ N J
  have h3 := sum_choicePart_rect_le hβ1 hβ2 N
  have h4 := sum_choicePart_corner_le hβ1 hβ2 N
  linarith

end

end Aperanton.PairsOfTwoPlanes4D
