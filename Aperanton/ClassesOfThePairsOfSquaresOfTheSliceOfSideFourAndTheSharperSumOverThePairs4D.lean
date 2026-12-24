/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SquaresNotFarFromASquareOfTheSliceOfSideFourAreSixtyOneAndTheSharperPairSum4D
import Aperanton.VarianceOfTheMeanOfASquareOfSU2OverOneOfItsLinksOnTheWindowOfTheSecondRung4D

/-!
# The classes of the pairs of squares of the slice of side four, and the sharper sum over the
# pairs

Namespace `Aperanton.ClassesOfPairsOfSquares4D`.

## The statement it supplies
* `farC`, `noCommon`, `bridgeP`, `farSomeC`, `apartP`, `oneFreeP`: the hypotheses of the rules
  of roots 2303 and 2322 for a pair of squares, written through the four candidate squares of a
  link; `farLink_of_farC`, `farFromSome_of_farSomeC`: they give `FarLink` and `FarFromSome`.
* `farC_trP`, `noCommon_trP`, `bridgeP_trP`, `farSomeC_trP`, `apartP_trP`, `oneFreeP_trP`,
  `wgt_trP`: the classes move with the squares.
* `wgt p p'`: the square of the bound of the class of the pair, as a natural number over
  `10²⁰`: the square itself (`0.95067`), no common link and one bridge (`0.18185 · 0.34145`),
  no common link (`0.18185 · 0.9751`), a common link with the other links apart (`0.34145²`),
  a common link with one free link (`0.34145 · 0.8129`), a common link (`0.34145 · 0.9751`).
* `covW_sq_le_wgt`: for `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least three, the
  square of the covariance of the characters of two squares is at most `wgt p p' / 10²⁰ · q⁴`.
* `sum_wgt_base`, `sum_wgt_side_four`: ON THE SLICE OF SIDE FOUR THE SUM OF `wgt p ·` OVER THE
  61 SQUARES NOT FAR FROM `p` IS `242164759162465897500` (the kernel evaluates it at the squares
  of the three planes at the origin): 4 squares with a common link and the other links apart,
  8 with a common link and one free link, 24 with one bridge, 24 with no common link.
* `sum_covW_square_row_le_classes`: the row of a square is at most
  `(242164759162465897500 / 10²⁰ + 131 (0.18185²)²) q⁴`, below `2.5650 q⁴`.
* `sum_pairs_four_link_walks_le_classes`: the sum over the pairs of the 240 closed walks of four
  links with the coefficients `t⁴` is at most `61/10000 q⁴`.
* `su2_second_rung_from_tenth_of_rest_classes`,
  `su2_second_rung_from_tenth_of_rest_classes_at`: the second rung of SU(2) from the start
  `1/10` from the centred form of the rest of the layer at most `C (vac q²)²` with
  `(√(61/10000) + √C)² < 49/2000`; `C = 61/10000` is admitted.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the slice of side four in the count and in the sum.

## The field it works towards
The first premise of the end theorem, `ColdSchedule F M b e`, at the second point of SU(2) from
the start `1/10`: the hypothesis `hrest` of `su2_second_rung_from_tenth_of_walks_and_rest`, the
one statement the rung takes, with the larger constant `61/10000`.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.ClassesOfPairsOfSquares4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane3 Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.FourSquaresOfALink4D (candSquare starSet_subset_image backSite3D)
open Aperanton.SquareOfTheSlice4D (outerSet mem_outerSet)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.CovarianceOfTwoFarSquares4D (FarLink)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome su2_abs_cov_far_squares_sharp_second
  su2_abs_cov_squares_sharing_a_link_apart_second su2_abs_cov_squares_one_bridge_second)
open Aperanton.VarianceOfASquareAtTheSecondWindow4D
  (su2_abs_cov_squares_sharing_a_link_sharp_second su2_abs_cov_squares_no_common_link_second)
open Aperanton.OneLinkMeanOfASquareAtTheSecondWindow4D
  (su2_abs_cov_squares_one_free_link_second)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.SecondRungFromFourLinkWalksAndTheRest4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
open Aperanton.SixtyOneSquaresNotFar4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

-- The constant of the row of a square on the slice of side four with the classes.
local notation "Kcl" => (((242164759162465897500 : ℕ) : ℝ) / 10 ^ 20 +
  131 * (18185 / 100000 * (18185 / 100000)) ^ 2)

-- The constant of the row of a line on the slice of side four.
local notation "Kln" => (((10376 : ℝ) / 10000) ^ 2 + 15 * (36955 / 100000) ^ 2)

/-! ## Section 1. The classes of a pair of squares -/

section Classes

variable {M : Fin 3 → ℕ}

theorem trL_neg_trL (v : Site3D M) (e : Link3D M) : trL (-v) (trL v e) = e := by
  simp [trL]

theorem trL_injective (v : Site3D M) : Function.Injective (trL v) :=
  Function.LeftInverse.injective (trL_neg_trL v)

theorem trL_snd (v : Site3D M) (e : Link3D M) : (trL v e).2 = e.2 := rfl

/-- The link `e` lies on no candidate square round a link of `p`. -/
def farC (p : Plaquette3D M) (e : Link3D M) : Prop :=
  ∀ (i : Fin 4) (c : Fin 3 × Bool), c.1 ≠ (plaqLinks3D p i).2 →
    ∀ k : Fin 4, plaqLinks3D (candSquare (plaqLinks3D p i) c) k ≠ e

instance (p : Plaquette3D M) (e : Link3D M) : Decidable (farC p e) :=
  inferInstanceAs (Decidable (∀ (i : Fin 4) (c : Fin 3 × Bool), c.1 ≠ (plaqLinks3D p i).2 →
    ∀ k : Fin 4, plaqLinks3D (candSquare (plaqLinks3D p i) c) k ≠ e))

theorem farC_trP (v : Site3D M) (p : Plaquette3D M) (e : Link3D M) :
    farC (trP v p) (trL v e) ↔ farC p e := by
  unfold farC
  simp only [plaqLinks3D_trP, candSquare_trL, trL_snd, (trL_injective v).ne_iff]

/-- The squares `p` and `p'` have no common link. -/
def noCommon (p p' : Plaquette3D M) : Prop :=
  ∀ i k : Fin 4, plaqLinks3D p' k ≠ plaqLinks3D p i

instance (p p' : Plaquette3D M) : Decidable (noCommon p p') :=
  inferInstanceAs (Decidable (∀ i k : Fin 4, plaqLinks3D p' k ≠ plaqLinks3D p i))

theorem noCommon_trP (v : Site3D M) (p p' : Plaquette3D M) :
    noCommon (trP v p) (trP v p') ↔ noCommon p p' := by
  unfold noCommon
  simp only [plaqLinks3D_trP, (trL_injective v).ne_iff]

/-- All the links of `p'` but one lie on no candidate square round a link of `p`. -/
def bridgeP (p p' : Plaquette3D M) : Prop :=
  ∃ j' : Fin 4, ∀ i' : Fin 4, i' ≠ j' → farC p (plaqLinks3D p' i')

instance (p p' : Plaquette3D M) : Decidable (bridgeP p p') :=
  inferInstanceAs (Decidable (∃ j' : Fin 4, ∀ i' : Fin 4, i' ≠ j' →
    farC p (plaqLinks3D p' i')))

theorem bridgeP_trP (v : Site3D M) (p p' : Plaquette3D M) :
    bridgeP (trP v p) (trP v p') ↔ bridgeP p p' := by
  unfold bridgeP
  simp only [plaqLinks3D_trP, farC_trP]

/-- The link `e` is not a link of `p` and lies on no other candidate square round a link of
`p` other than the link number `j`. -/
def farSomeC (p : Plaquette3D M) (j : Fin 4) (e : Link3D M) : Prop :=
  (∀ k : Fin 4, plaqLinks3D p k ≠ e) ∧
    ∀ i : Fin 4, i ≠ j → ∀ c : Fin 3 × Bool, c.1 ≠ (plaqLinks3D p i).2 →
      candSquare (plaqLinks3D p i) c ≠ p →
        ∀ k : Fin 4, plaqLinks3D (candSquare (plaqLinks3D p i) c) k ≠ e

instance (p : Plaquette3D M) (j : Fin 4) (e : Link3D M) : Decidable (farSomeC p j e) :=
  inferInstanceAs (Decidable ((∀ k : Fin 4, plaqLinks3D p k ≠ e) ∧
    ∀ i : Fin 4, i ≠ j → ∀ c : Fin 3 × Bool, c.1 ≠ (plaqLinks3D p i).2 →
      candSquare (plaqLinks3D p i) c ≠ p →
        ∀ k : Fin 4, plaqLinks3D (candSquare (plaqLinks3D p i) c) k ≠ e))

theorem farSomeC_trP (v : Site3D M) (p : Plaquette3D M) (j : Fin 4) (e : Link3D M) :
    farSomeC (trP v p) j (trL v e) ↔ farSomeC p j e := by
  unfold farSomeC
  simp only [plaqLinks3D_trP, candSquare_trL, trL_snd, (trL_injective v).ne_iff,
    (trP_injective v).ne_iff]

/-- The squares have a common link, the link number `j` of `p`, and all the links of `p'` but
one are apart from the three other links of `p`. -/
def apartP (p p' : Plaquette3D M) : Prop :=
  ∃ j : Fin 4, (∃ i : Fin 4, plaqLinks3D p' i = plaqLinks3D p j) ∧
    ∃ j' : Fin 4, ∀ i' : Fin 4, i' ≠ j' → farSomeC p j (plaqLinks3D p' i')

instance (p p' : Plaquette3D M) : Decidable (apartP p p') :=
  inferInstanceAs (Decidable (∃ j : Fin 4, (∃ i : Fin 4, plaqLinks3D p' i = plaqLinks3D p j) ∧
    ∃ j' : Fin 4, ∀ i' : Fin 4, i' ≠ j' → farSomeC p j (plaqLinks3D p' i')))

theorem apartP_trP (v : Site3D M) (p p' : Plaquette3D M) :
    apartP (trP v p) (trP v p') ↔ apartP p p' := by
  unfold apartP
  simp only [plaqLinks3D_trP, farSomeC_trP, (trL_injective v).eq_iff]

/-- One link of `p'` is not a link of `p`, and no candidate square round it holds a link of
`p` other than the link number `j`. -/
def oneFreeP (p p' : Plaquette3D M) : Prop :=
  ∃ j i' : Fin 4, (∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D p' i') ∧
    ∀ i : Fin 4, i ≠ j → ∀ c : Fin 3 × Bool, c.1 ≠ (plaqLinks3D p' i').2 →
      ∀ k : Fin 4, plaqLinks3D (candSquare (plaqLinks3D p' i') c) k ≠ plaqLinks3D p i

instance (p p' : Plaquette3D M) : Decidable (oneFreeP p p') :=
  inferInstanceAs (Decidable (∃ j i' : Fin 4,
    (∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D p' i') ∧
    ∀ i : Fin 4, i ≠ j → ∀ c : Fin 3 × Bool, c.1 ≠ (plaqLinks3D p' i').2 →
      ∀ k : Fin 4, plaqLinks3D (candSquare (plaqLinks3D p' i') c) k ≠ plaqLinks3D p i))

theorem oneFreeP_trP (v : Site3D M) (p p' : Plaquette3D M) :
    oneFreeP (trP v p) (trP v p') ↔ oneFreeP p p' := by
  unfold oneFreeP
  simp only [plaqLinks3D_trP, candSquare_trL, trL_snd, (trL_injective v).ne_iff]

/-- The square of the bound of the class of the pair `p`, `p'`, as a natural number over
`10²⁰`. -/
def wgt (p p' : Plaquette3D M) : ℕ :=
  if p' = p then 90377344890000000000
  else if noCommon p p' then (if bridgeP p p' then 385550122004580625 else 3144306863214422500)
  else if apartP p p' then 1359278564455050625
  else if oneFreeP p p' then 7704216546173702500
  else 11085430078493102500

/-- The class of a pair moves with the squares. -/
theorem wgt_trP (v : Site3D M) (p p' : Plaquette3D M) :
    wgt (trP v p) (trP v p') = wgt p p' := by
  unfold wgt
  simp only [(trP_injective v).eq_iff, noCommon_trP, bridgeP_trP, apartP_trP, oneFreeP_trP]

/-- The sum of the classes over the second candidate set is the same at a moved square. -/
theorem sum_wgt_trP (v : Site3D M) (b : Plaquette3D M) :
    ∑ x ∈ cand2 (trP v b), wgt (trP v b) x = ∑ x ∈ cand2 b, wgt b x := by
  rw [cand2_trP, Finset.sum_image fun x _ y _ h ↦ trP_injective v h]
  exact Finset.sum_congr rfl fun x _ ↦ wgt_trP v b x

end Classes

/-! ## Section 2. The classes give the hypotheses of the rules -/

section Rules

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem farLink_of_farC {p : Plaquette3D M} {e : Link3D M} (h : farC p e) : FarLink p e := by
  unfold FarLink
  intro q i hq k
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (starSet_subset_image _ hq)
  exact h i c (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1 k

theorem farFromSome_of_farSomeC {p : Plaquette3D M} {j : Fin 4} {e : Link3D M}
    (h : farSomeC p j e) : FarFromSome p (othersOf j) e := by
  obtain ⟨ha, hb⟩ := h
  unfold FarFromSome
  refine ⟨ha, fun i hi q hq k ↦ ?_⟩
  obtain ⟨hqp, hqs⟩ := mem_outerSet.mp hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (starSet_subset_image _ hqs)
  exact hb i ((mem_othersOf i j).mp hi) c
    (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1 hqp k

/-- From a bound of the absolute value by `b q²` to a bound of the square by `b² q⁴`. -/
theorem sq_le_of_abs_le {x b q : ℝ} (h : |x| ≤ b * q ^ 2) : x ^ 2 ≤ b ^ 2 * q ^ 4 := by
  calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ (b * q ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
    _ = b ^ 2 * q ^ 4 := by ring

/-- **The square of the covariance of two squares from the class of the pair.** -/
theorem covW_sq_le_wgt (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M) :
    covW β (sqChar p) (sqChar p') ^ 2 ≤
      (wgt p p' : ℝ) / 10 ^ 20 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
  by_cases h0 : p' = p
  · rw [h0]
    have hw : wgt p p = 90377344890000000000 := by
      unfold wgt
      rw [ite_eq_left rfl]
    have hb : |covW β (sqChar p) (sqChar p)| ≤
        95067 / 100000 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
      rw [abs_of_nonneg (covW_self_nonneg β (continuous_sqChar p))]
      exact covW_sqChar_self_le hM hM3 hβ1 hβ2 p
    refine (sq_le_of_abs_le hb).trans (le_of_eq ?_)
    rw [hw]
    congr 1
    norm_num
  by_cases h1 : noCommon p p'
  · by_cases h2 : bridgeP p p'
    · have hw : wgt p p' = 385550122004580625 := by
        unfold wgt
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h2]
      obtain ⟨j', hj'⟩ := h2
      have hb : |covW β (sqChar p) (sqChar p')| ≤
          18185 / 100000 * (34145 / 100000) *
            (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
        su2_abs_cov_squares_one_bridge_second hM hM3 hβ1 hβ2 p p' j' h1
          fun i' hi' ↦ farLink_of_farC (hj' i' hi')
      refine (sq_le_of_abs_le hb).trans (le_of_eq ?_)
      rw [hw]
      congr 1
      norm_num
    · have hw : wgt p p' = 3144306863214422500 := by
        unfold wgt
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2]
      have hb : |covW β (sqChar p) (sqChar p')| ≤
          18185 / 100000 * (9751 / 10000) *
            (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
        su2_abs_cov_squares_no_common_link_second hM hM3 hβ1 hβ2 p p' h1
      refine (sq_le_of_abs_le hb).trans (le_of_eq ?_)
      rw [hw]
      congr 1
      norm_num
  by_cases h3 : apartP p p'
  · have hw : wgt p p' = 1359278564455050625 := by
      unfold wgt
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h3]
    obtain ⟨j, ⟨i, hi⟩, j', hj'⟩ := h3
    have hb : |covW β (sqChar p) (sqChar p')| ≤
        34145 / 100000 * (34145 / 100000) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
      su2_abs_cov_squares_sharing_a_link_apart_second hM hM3 hβ1 hβ2 h0
        (mem_starSet.mpr ⟨i, hi⟩) j' fun i' hi' ↦ farFromSome_of_farSomeC (hj' i' hi')
    refine (sq_le_of_abs_le hb).trans (le_of_eq ?_)
    rw [hw]
    congr 1
    norm_num
  by_cases h4 : oneFreeP p p'
  · have hw : wgt p p' = 7704216546173702500 := by
      unfold wgt
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h3, ite_eq_left h4]
    obtain ⟨j, i', hk, hfree⟩ := h4
    have hb : |covW β (sqChar p) (sqChar p')| ≤
        34145 / 100000 * (8129 / 10000) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
      su2_abs_cov_squares_one_free_link_second hM hM3 hβ1 hβ2 p p' j i' hk
        fun i hi q hq k ↦ by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (starSet_subset_image _ hq)
          exact hfree i hi c (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1 k
    refine (sq_le_of_abs_le hb).trans (le_of_eq ?_)
    rw [hw]
    congr 1
    norm_num
  · have hw : wgt p p' = 11085430078493102500 := by
      unfold wgt
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h3, ite_eq_right h4]
    have hex : ∃ i k : Fin 4, plaqLinks3D p' k = plaqLinks3D p i := by
      by_contra hne
      exact h1 (show ∀ i k : Fin 4, plaqLinks3D p' k ≠ plaqLinks3D p i from
        fun i k hik ↦ hne ⟨i, k, hik⟩)
    obtain ⟨i, k, hik⟩ := hex
    have hb : |covW β (sqChar p) (sqChar p')| ≤
        34145 / 100000 * (9751 / 10000) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
      su2_abs_cov_squares_sharing_a_link_sharp_second hM hM3 hβ1 hβ2 h0
        (mem_starSet.mpr ⟨k, hik⟩)
    refine (sq_le_of_abs_le hb).trans (le_of_eq ?_)
    rw [hw]
    congr 1
    norm_num

end Rules

/-! ## Section 3. The count on the slice of side four -/

set_option maxRecDepth 1000000 in
/-- On the slice of side four the sum of the classes over the second candidate set of a square
at the origin, in each of the three planes. -/
theorem sum_wgt_base : ∀ pl : Plane3,
    ∑ x ∈ cand2 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), pl),
      wgt ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), pl) x = 242164759162465897500 := by
  decide +kernel

/-- **On the slice of side four the sum of the classes over the second candidate set of every
square.** -/
theorem sum_wgt_side_four (p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) :
    ∑ x ∈ cand2 p, wgt p x = 242164759162465897500 := by
  have hp : trP p.1 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2) = p := by
    simp [trP]
  have h := sum_wgt_trP p.1 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2)
  rw [hp] at h
  rw [h]
  exact sum_wgt_base p.2

/-- On the slice of side four the second candidate set of every square has 61 members. -/
theorem card_cand2_side_four (p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) :
    (cand2 p).card = 61 := by
  have hp : trP p.1 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2) = p := by
    simp [trP]
  have h := card_cand2_trP p.1 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2)
  rw [hp] at h
  rw [h]
  exact card_cand2_base p.2

/-! ## Section 4. The row of a square and the sum over the pairs -/

section Row

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The row of a square from the sum of the classes over its second candidate set and the
number of the members of that set.** -/
theorem sum_covW_square_row_le_of_sums (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) {N n : ℕ}
    (hN : ∑ x ∈ cand2 p, wgt p x = N) (hn : (cand2 p).card = n) :
    ∑ p' : Plaquette3D M, covW β (sqChar p) (sqChar p') ^ 2 ≤
      ((Fintype.card (Plaquette3D M) : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 +
        ((N : ℝ) / 10 ^ 20 - (n : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2)) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
  have hpt : ∀ p' : Plaquette3D M,
      covW β (sqChar p) (sqChar p') ^ 2 ≤
        ((18185 / 100000 * (18185 / 100000)) ^ 2 +
          if p' ∈ cand2 p then (wgt p p' : ℝ) / 10 ^ 20 -
            (18185 / 100000 * (18185 / 100000)) ^ 2 else 0) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
    intro p'
    by_cases hmem : p' ∈ cand2 p
    · have e : ((18185 : ℝ) / 100000 * (18185 / 100000)) ^ 2 +
          ((wgt p p' : ℝ) / 10 ^ 20 - (18185 / 100000 * (18185 / 100000)) ^ 2) =
          (wgt p p' : ℝ) / 10 ^ 20 := by ring
      rw [ite_eq_left hmem, e]
      exact covW_sq_le_wgt hM hM3 hβ1 hβ2 p p'
    · rw [ite_eq_right hmem, add_zero]
      have hsub : secondSet p ⊆ cand2 p := secondSet_subset_cand2 p
      have hnot : p' ∉ secondSet p := fun h ↦ hmem (hsub h)
      have hfl : ∀ i' : Fin 4, FarLink p (plaqLinks3D p' i') :=
        farLink_of_not_mem_secondSet hnot
      have hfar : |covW β (sqChar p) (sqChar p')| ≤
          18185 / 100000 * (18185 / 100000) *
            (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
        su2_abs_cov_far_squares_sharp_second hM hM3 hβ1 hβ2 p p' hfl
      exact sq_le_of_abs_le hfar
  have hsum : ∑ p' ∈ cand2 p, (wgt p p' : ℝ) = (N : ℝ) := by
    rw [← Nat.cast_sum, hN]
  have hcard : ((cand2 p).card : ℝ) = (n : ℝ) := by
    rw [hn]
  have hite : ∑ p' : Plaquette3D M,
      (if p' ∈ cand2 p then (wgt p p' : ℝ) / 10 ^ 20 -
        (18185 / 100000 * (18185 / 100000)) ^ 2 else 0) =
      (N : ℝ) / 10 ^ 20 - (n : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.sum_div, hsum, nsmul_eq_mul, hcard]
  calc ∑ p' : Plaquette3D M, covW β (sqChar p) (sqChar p') ^ 2
      ≤ ∑ p' : Plaquette3D M,
          ((18185 / 100000 * (18185 / 100000)) ^ 2 +
            if p' ∈ cand2 p then (wgt p p' : ℝ) / 10 ^ 20 -
              (18185 / 100000 * (18185 / 100000)) ^ 2 else 0) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 :=
        Finset.sum_le_sum fun p' _ ↦ hpt p'
    _ = ((Fintype.card (Plaquette3D M) : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 +
          ((N : ℝ) / 10 ^ 20 - (n : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2)) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          hite, nsmul_eq_mul]

end Row

/-- **The row of a square on the slice of side four with the classes of the pairs.** -/
theorem sum_covW_square_row_le_classes {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) :
    ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2), covW β (sqChar p) (sqChar p') ^ 2 ≤
      Kcl * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have h := sum_covW_square_row_le_of_sums (M := fun _ : Fin 3 ↦ 2 * 2)
    (fun _ ↦ dvd_mul_right 2 2) (fun _ ↦ by norm_num) hβ1 hβ2 p
    (sum_wgt_side_four p) (card_cand2_side_four p)
  rw [card_plaquettes_side_four] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

/-- **The sum over the pairs of the four-link walks with the classes of the pairs**: on the
slice of side four, on the window of the second rung, at most `61/10000 q⁴`. -/
theorem sum_pairs_four_link_walks_le_classes {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) :
    ∑ i : WalkIdx, ∑ j : WalkIdx, walkCoef β i * walkCoef β j *
        ((∫ V, spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (fun V ↦ walkFam i V * walkFam j V) -
          wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (walkFam i) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (walkFam j)) ^ 2 ≤
      61 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have hrow : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2), covW β (sqChar p) (sqChar p') ^ 2 ≤
        Kcl * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 :=
    fun p ↦ sum_covW_square_row_le_classes hβ1 hβ2 p
  have hS : ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 ≤
      (192 * Kcl + 48 * Kln) *
        (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 :=
    sum_covW_walkFam_le_of_rows hβ1 hβ2 hrow
  exact sum_pairs_le_of_sum hβ1 hβ2 hS (by norm_num)

/-! ## Section 5. The second rung from the rest of the layer with the larger constant -/

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer alone, with
the classes of the pairs.** -/
theorem su2_second_rung_from_tenth_of_rest_classes {C : ℝ} (hC : 0 ≤ C)
    (hnum : (Real.sqrt (61 / 10000) + Real.sqrt C) ^ 2 < 49 / 2000)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        C * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_walks_and_rest walkCoef walkFam continuous_walkFam
    (by norm_num) hC hnum (fun _ h1 h2 ↦ sum_pairs_four_link_walks_le_classes h1 h2) hrest

/-- The numbers `61/10000` and `61/10000` meet the bar `49/2000`. -/
theorem sqrt_add_sqrt_sq_lt_classes :
    (Real.sqrt (61 / 10000) + Real.sqrt (61 / 10000)) ^ 2 < 49 / 2000 := by
  have h1 : Real.sqrt (61 / 10000) ≤ 7811 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : Real.sqrt (61 / 10000) + Real.sqrt (61 / 10000) ≤ 15622 / 100000 := by linarith
  have h0 : 0 ≤ Real.sqrt (61 / 10000) + Real.sqrt (61 / 10000) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (Real.sqrt (61 / 10000) + Real.sqrt (61 / 10000)) ^ 2
      ≤ (15622 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ < 49 / 2000 := by norm_num

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer at most
`61/10000`.** -/
theorem su2_second_rung_from_tenth_of_rest_classes_at
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        61 / 10000 * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_rest_classes (by norm_num) sqrt_add_sqrt_sq_lt_classes hrest

end

end Aperanton.ClassesOfPairsOfSquares4D
