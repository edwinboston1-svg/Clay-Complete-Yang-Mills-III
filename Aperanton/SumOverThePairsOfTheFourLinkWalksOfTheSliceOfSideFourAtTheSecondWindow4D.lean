/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpCovarianceOfTwoSquaresFromTheRangesOfTheirMeansOverSomeOfTheirLinks4D
import Aperanton.VarianceOfTheCharacterOfAWindingLineOfSU2AndPairsOfParallelLinesAtTheSecondWindow4D
import Aperanton.SecondRungOfSU2FromTheSumOverTheFourLinkWalksAndTheRestOfTheLayer4D

/-!
# The sum over the pairs of the four-link walks of the slice of side four, on the window of the
# second rung

Namespace `Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D`.

## The statement it supplies
* `nearSet`, `secondSet`, `card_nearSet_le`, `card_secondSet_le`: on every slice, the squares
  round the links of a square `p` (`p` among them) are at most 13, and the squares round the
  links of those are at most 121; a square outside the second set has four links far from `p`
  (`farLink_of_not_mem_secondSet`), and a square outside the first set has no common link with
  `p` (`no_common_link_of_not_mem_nearSet`).
* `sum_sq_le_of_classes`: a sum of squares of numbers in four nested classes.
* `covW`, `covW_self_nonneg`, `covW_comm`, `wint_cov_eq`: the covariance form
  `q ∫ f g W − ∫ f W ∫ g W` of two functions under the weight of the slice.
* `sum_covW_square_row_le`: for `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least
  three, for every square `p`: the sum over the squares `p'` of the squares of the covariances
  of the characters of `p`, `p'` is at most
  `(n · 0.03307² + 121 (0.17732² − 0.03307²) + 13 (0.33295² − 0.17732²)
  + (0.95067² − 0.33295²)) q⁴`, `n` the number of the squares.
* `sum_covW_line_row_le`: on the slice of side four, for every line: the sum over the 48 lines
  is at most `(1.0376² + 15 · 0.36955²) q⁴`.
* `level_one_le_window`: the level of the spin one half is at most `0.23527` on the window.
* `sum_pairs_four_link_walks_le`: THE SUM OVER THE PAIRS: on the slice of side four, with the
  192 characters of the squares and the 48 characters of the lines that wind once, each with
  the coefficient `t⁴`, `t` the level of the spin one half: the sum over the pairs of the
  products of the coefficients times the squares of the covariances is at most
  `117/10000 q⁴`.
* `su2_second_rung_from_tenth_of_rest`, `su2_second_rung_from_tenth_of_rest_at`: THE SECOND
  RUNG FROM THE REST OF THE LAYER ALONE: if on the window the centred form of the layer less
  the vacuum level times `t⁴` times the sum over the 240 walks of `χ(V) χ(W)` is at most
  `C (vac q²)²` with `(√(117/10000) + √C)² < 49/2000`, then the coupling two steps after
  `1/10` is cold; `C = 23/10000` is admitted.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three in the
rows of the squares; the slice of side four in the lines and in the sum.

## The field it works towards
The first premise of the end theorem, `ColdSchedule F M b e`, at the second point of SU(2) from
the start `1/10`: the hypothesis `hfin` of `su2_second_rung_from_tenth_of_walks_and_rest` is
proved here, and the hypothesis `hrest` is the one statement the rung still takes.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D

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
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.TwoLinksOfASquare4D (mem_starSet_self)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.CovarianceOfTwoFarSquares4D (FarLink)
open Aperanton.SharpCovarianceOfTwoSquares4D (su2_abs_cov_far_squares_sharp_second)
open Aperanton.VarianceOfASquareAtTheSecondWindow4D (su2_square_variance_le_sharp_second
  su2_abs_cov_squares_sharing_a_link_sharp_second su2_abs_cov_squares_no_common_link_second)
open Aperanton.WindingLinesAtTheSecondWindow4D (su2_line_variance_side_four_second
  su2_abs_cov_parallel_lines_side_four_second)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk cutCount cutCount_side_four
  integral_line_eq_zero integral_line_mul_line_eq_zero cov_line_square_eq_zero)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP ballot_tab)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (level_le_at ballot_tab_high)
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.SecondRungFromFourLinkWalksAndTheRest4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

-- The constant of the row of a square on the slice of side four.
local notation "Ksq" => ((192 : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 +
  121 * ((18185 / 100000 * (9751 / 10000)) ^ 2 - (18185 / 100000 * (18185 / 100000)) ^ 2) +
  13 * ((34145 / 100000 * (9751 / 10000)) ^ 2 - (18185 / 100000 * (9751 / 10000)) ^ 2) +
  ((95067 / 100000) ^ 2 - (34145 / 100000 * (9751 / 10000)) ^ 2))

-- The constant of the row of a line on the slice of side four.
local notation "Kln" => (((10376 : ℝ) / 10000) ^ 2 + 15 * (36955 / 100000) ^ 2)

/-! ## Section 1. The squares round a square -/

section Count

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- The squares round the links of a square (the square itself among them). -/
def nearSet (p : Plaquette3D M) : Finset (Plaquette3D M) :=
  Finset.univ.biUnion fun i : Fin 4 ↦ starSet (plaqLinks3D p i)

theorem mem_nearSet {p x : Plaquette3D M} :
    x ∈ nearSet p ↔ ∃ i, x ∈ starSet (plaqLinks3D p i) := by
  unfold nearSet
  simp

theorem self_mem_nearSet (p : Plaquette3D M) : p ∈ nearSet p :=
  mem_nearSet.mpr ⟨0, mem_starSet_self p 0⟩

/-- **At most thirteen squares lie round the links of a square.** -/
theorem card_nearSet_le (p : Plaquette3D M) : (nearSet p).card ≤ 13 := by
  classical
  have hsub : nearSet p ⊆
      insert p (Finset.univ.biUnion fun i : Fin 4 ↦ (starSet (plaqLinks3D p i)).erase p) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_nearSet.mp hx
    by_cases hxp : x = p
    · rw [hxp]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_erase.mpr ⟨hxp, hi⟩⟩)
  have h3 : ∀ i : Fin 4, ((starSet (plaqLinks3D p i)).erase p).card ≤ 3 := fun i ↦ by
    rw [Finset.card_erase_of_mem (mem_starSet_self p i)]
    have := card_starSet_le (plaqLinks3D p i)
    omega
  calc (nearSet p).card
      ≤ (insert p (Finset.univ.biUnion fun i : Fin 4 ↦
          (starSet (plaqLinks3D p i)).erase p)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion fun i : Fin 4 ↦ (starSet (plaqLinks3D p i)).erase p).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (∑ i : Fin 4, ((starSet (plaqLinks3D p i)).erase p).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _i : Fin 4, 3) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ h3 i) 1
    _ = 13 := by simp

open Classical in
/-- The squares round the links of the squares round the links of a square. -/
def secondSet (p : Plaquette3D M) : Finset (Plaquette3D M) :=
  (nearSet p).biUnion nearSet

theorem mem_secondSet {p x : Plaquette3D M} :
    x ∈ secondSet p ↔ ∃ q ∈ nearSet p, x ∈ nearSet q := by
  unfold secondSet
  exact Finset.mem_biUnion

theorem nearSet_subset_secondSet (p : Plaquette3D M) : nearSet p ⊆ secondSet p :=
  fun _ hx ↦ mem_secondSet.mpr ⟨p, self_mem_nearSet p, hx⟩

/-- **At most 121 squares lie in the second set of a square.** -/
theorem card_secondSet_le (p : Plaquette3D M) : (secondSet p).card ≤ 121 := by
  classical
  have hnew : ∀ q ∈ (nearSet p).erase p, (nearSet q \ nearSet p).card ≤ 9 := by
    intro q hq
    obtain ⟨hqp, hqn⟩ := Finset.mem_erase.mp hq
    obtain ⟨i, hi⟩ := mem_nearSet.mp hqn
    obtain ⟨k₀, hk₀⟩ := mem_starSet.mp hi
    have hsub : nearSet q \ nearSet p ⊆
        (Finset.univ.erase k₀).biUnion fun k : Fin 4 ↦ (starSet (plaqLinks3D q k)).erase q := by
      intro x hx
      obtain ⟨hxq, hxp⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨k, hk⟩ := mem_nearSet.mp hxq
      have hkk : k ≠ k₀ := by
        intro hkk
        rw [hkk, hk₀] at hk
        exact hxp (mem_nearSet.mpr ⟨i, hk⟩)
      have hxne : x ≠ q := by
        intro hxe
        rw [hxe] at hxp
        exact hxp hqn
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hkk, Finset.mem_univ k⟩,
        Finset.mem_erase.mpr ⟨hxne, hk⟩⟩
    have h3 : ∀ k : Fin 4, ((starSet (plaqLinks3D q k)).erase q).card ≤ 3 := fun k ↦ by
      rw [Finset.card_erase_of_mem (mem_starSet_self q k)]
      have := card_starSet_le (plaqLinks3D q k)
      omega
    calc (nearSet q \ nearSet p).card
        ≤ ((Finset.univ.erase k₀).biUnion fun k : Fin 4 ↦
            (starSet (plaqLinks3D q k)).erase q).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.univ.erase k₀, ((starSet (plaqLinks3D q k)).erase q).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.univ.erase k₀, 3 := Finset.sum_le_sum fun k _ ↦ h3 k
      _ = 9 := by
          have hc : (Finset.univ.erase k₀).card = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀)]
            simp
          simp [hc]
  have hsub2 : secondSet p ⊆ nearSet p ∪
      ((nearSet p).erase p).biUnion fun q ↦ nearSet q \ nearSet p := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_secondSet.mp hx
    by_cases hxp : x ∈ nearSet p
    · exact Finset.mem_union_left _ hxp
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, Finset.mem_sdiff.mpr ⟨hxq, hxp⟩⟩)
      intro hqe
      rw [hqe] at hxq
      exact hxp hxq
  calc (secondSet p).card
      ≤ (nearSet p ∪ ((nearSet p).erase p).biUnion fun q ↦ nearSet q \ nearSet p).card :=
        Finset.card_le_card hsub2
    _ ≤ (nearSet p).card +
          (((nearSet p).erase p).biUnion fun q ↦ nearSet q \ nearSet p).card :=
        Finset.card_union_le _ _
    _ ≤ (nearSet p).card + ∑ q ∈ (nearSet p).erase p, (nearSet q \ nearSet p).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (nearSet p).card + ∑ _q ∈ (nearSet p).erase p, 9 :=
        Nat.add_le_add_left (Finset.sum_le_sum hnew) _
    _ = (nearSet p).card + ((nearSet p).card - 1) * 9 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (self_mem_nearSet p), smul_eq_mul]
    _ ≤ 121 := by
        have := card_nearSet_le p
        omega

/-- A square outside the second set of `p` has its four links far from `p`. -/
theorem farLink_of_not_mem_secondSet {p p' : Plaquette3D M} (h : p' ∉ secondSet p)
    (i' : Fin 4) : FarLink p (plaqLinks3D p' i') := by
  unfold FarLink
  intro q i hq k hk
  exact h (mem_secondSet.mpr ⟨q, mem_nearSet.mpr ⟨i, hq⟩,
    mem_nearSet.mpr ⟨k, mem_starSet.mpr ⟨i', hk.symm⟩⟩⟩)

/-- A square outside the first set of `p` has no common link with `p`. -/
theorem no_common_link_of_not_mem_nearSet {p p' : Plaquette3D M} (h : p' ∉ nearSet p)
    (i k : Fin 4) : plaqLinks3D p' k ≠ plaqLinks3D p i :=
  fun hk ↦ h (mem_nearSet.mpr ⟨i, mem_starSet.mpr ⟨k, hk⟩⟩)

end Count

/-! ## Section 2. A sum of squares by four nested classes -/

/-- **A sum of squares of numbers in four nested classes**: the numbers outside `N₂` are within
`cF`, those outside `N₁` within `cN`, those of `N₁` other than `p` within `cC`, and the number
at `p` within `cD`. -/
theorem sum_sq_le_of_classes {α : Type*} [Fintype α] (x : α → ℝ) (p : α)
    (N₁ N₂ : Finset α) (hp : p ∈ N₁) (h12 : N₁ ⊆ N₂) {cF cN cC cD : ℝ}
    (hF : ∀ y, y ∉ N₂ → |x y| ≤ cF) (hN : ∀ y, y ∉ N₁ → |x y| ≤ cN)
    (hC : ∀ y ∈ N₁, y ≠ p → |x y| ≤ cC) (hD : |x p| ≤ cD) :
    ∑ y, x y ^ 2 ≤ (Fintype.card α : ℝ) * cF ^ 2 + (N₂.card : ℝ) * (cN ^ 2 - cF ^ 2) +
      (N₁.card : ℝ) * (cC ^ 2 - cN ^ 2) + (cD ^ 2 - cC ^ 2) := by
  classical
  have hsq : ∀ {u c : ℝ}, |u| ≤ c → u ^ 2 ≤ c ^ 2 := fun {u c} h ↦ by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) h 2
  have hpt : ∀ y, x y ^ 2 ≤ cF ^ 2 + (if y ∈ N₂ then cN ^ 2 - cF ^ 2 else 0) +
      (if y ∈ N₁ then cC ^ 2 - cN ^ 2 else 0) + (if y = p then cD ^ 2 - cC ^ 2 else 0) := by
    intro y
    by_cases hyp : y = p
    · rw [hyp, ite_eq_left (h12 hp), ite_eq_left hp, ite_eq_left rfl]
      linarith [hsq hD]
    · rw [ite_eq_right hyp]
      by_cases h1 : y ∈ N₁
      · rw [ite_eq_left (h12 h1), ite_eq_left h1]
        linarith [hsq (hC y h1 hyp)]
      · rw [ite_eq_right h1]
        by_cases h2 : y ∈ N₂
        · rw [ite_eq_left h2]
          linarith [hsq (hN y h1)]
        · rw [ite_eq_right h2]
          linarith [hsq (hF y h2)]
  calc ∑ y, x y ^ 2
      ≤ ∑ y, (cF ^ 2 + (if y ∈ N₂ then cN ^ 2 - cF ^ 2 else 0) +
          (if y ∈ N₁ then cC ^ 2 - cN ^ 2 else 0) + (if y = p then cD ^ 2 - cC ^ 2 else 0)) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = (Fintype.card α : ℝ) * cF ^ 2 + (N₂.card : ℝ) * (cN ^ 2 - cF ^ 2) +
          (N₁.card : ℝ) * (cC ^ 2 - cN ^ 2) + (cD ^ 2 - cC ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.card_univ,
          nsmul_eq_mul]

/-! ## Section 3. The covariance form under the weight of the slice -/

section Cov

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The covariance form of two functions under the weight of the slice:
`q ∫ f g W − ∫ f W ∫ g W`. -/
def covW (β : ℝ) (f g : (Link3D M → SU2Group) → ℝ) : ℝ :=
  (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
      ∫ V, f V * g V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
    (∫ V, f V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
      ∫ V, g V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)

theorem wint_eq_integral (β : ℝ) (h : (Link3D M → SU2Group) → ℝ) :
    wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) h =
      ∫ V, h V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  unfold wint
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)

/-- The term of the sum of squares of the centred form is the covariance form. -/
theorem wint_cov_eq (β : ℝ) (f g : (Link3D M → SU2Group) → ℝ) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) (fun V ↦ f V * g V) -
        wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) f *
          wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) g =
      covW β f g := by
  rw [wint_eq_integral β fun V ↦ f V * g V, wint_eq_integral β f, wint_eq_integral β g]
  rfl

theorem covW_comm (β : ℝ) (f g : (Link3D M → SU2Group) → ℝ) : covW β f g = covW β g f := by
  have e : (∫ V, f V * g V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) =
      ∫ V, g V * f V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
  unfold covW
  rw [e]
  ring

theorem covW_eq_zero_of {β : ℝ} {f g : (Link3D M → SU2Group) → ℝ}
    (h1 : ∫ V, f V * g V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) = 0)
    (h2 : ∫ V, f V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) = 0) :
    covW β f g = 0 := by
  unfold covW
  rw [h1, h2]
  ring

/-- The covariance form of a continuous function with itself is not negative. -/
theorem covW_self_nonneg (β : ℝ) {f : (Link3D M → SU2Group) → ℝ} (hf : Continuous f) :
    0 ≤ covW β f f := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hρ0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have h := wint_sq_le (sliceHaar3D SU2Group M) hρ hρ0 hf
  rw [pow_two] at h
  rw [← wint_cov_eq]
  linarith

/-- The character of a square. -/
def sqChar (p : Plaquette3D M) : (Link3D M → SU2Group) → ℝ :=
  fun V ↦ χ (plaquetteHolonomy3D V p)

omit [∀ a, NeZero (M a)] in
theorem continuous_sqChar (p : Plaquette3D M) : Continuous (sqChar p) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)

theorem covW_sqChar_self_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) :
    covW β (sqChar p) (sqChar p) ≤
      95067 / 100000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have h := su2_square_variance_le_sharp_second hM hM3 hβ1 hβ2 p
  simp only [pow_two] at h ⊢
  exact h

/-- **The row of a square**: the sum over the squares of the squares of the covariances with
one square, on the window of the second rung. -/
theorem sum_covW_square_row_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) :
    ∑ p' : Plaquette3D M, covW β (sqChar p) (sqChar p') ^ 2 ≤
      ((Fintype.card (Plaquette3D M) : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 +
        121 * ((18185 / 100000 * (9751 / 10000)) ^ 2 -
          (18185 / 100000 * (18185 / 100000)) ^ 2) +
        13 * ((34145 / 100000 * (9751 / 10000)) ^ 2 - (18185 / 100000 * (9751 / 10000)) ^ 2) +
        ((95067 / 100000) ^ 2 - (34145 / 100000 * (9751 / 10000)) ^ 2)) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
  have hI2 : (0 : ℝ) ≤
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := sq_nonneg _
  have hI4 : (0 : ℝ) ≤
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by positivity
  have hF : ∀ p' : Plaquette3D M, p' ∉ secondSet p → |covW β (sqChar p) (sqChar p')| ≤
      18185 / 100000 * (18185 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := fun p' hp' ↦
    su2_abs_cov_far_squares_sharp_second hM hM3 hβ1 hβ2 p p'
      (farLink_of_not_mem_secondSet hp')
  have hN : ∀ p' : Plaquette3D M, p' ∉ nearSet p → |covW β (sqChar p) (sqChar p')| ≤
      18185 / 100000 * (9751 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := fun p' hp' ↦
    su2_abs_cov_squares_no_common_link_second hM hM3 hβ1 hβ2 p p'
      (no_common_link_of_not_mem_nearSet hp')
  have hC : ∀ p' ∈ nearSet p, p' ≠ p → |covW β (sqChar p) (sqChar p')| ≤
      34145 / 100000 * (9751 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
    intro p' hp' hne
    obtain ⟨j, hj⟩ := mem_nearSet.mp hp'
    exact su2_abs_cov_squares_sharing_a_link_sharp_second hM hM3 hβ1 hβ2 hne hj
  have hD : |covW β (sqChar p) (sqChar p)| ≤
      95067 / 100000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
    rw [abs_of_nonneg (covW_self_nonneg β (continuous_sqChar p))]
    exact covW_sqChar_self_le hM hM3 hβ1 hβ2 p
  have h := sum_sq_le_of_classes (fun p' : Plaquette3D M ↦ covW β (sqChar p) (sqChar p')) p
    (nearSet p) (secondSet p) (self_mem_nearSet p) (nearSet_subset_secondSet p) hF hN hC hD
  have h2 : ((secondSet p).card : ℝ) ≤ 121 := by exact_mod_cast card_secondSet_le p
  have h1 : ((nearSet p).card : ℝ) ≤ 13 := by exact_mod_cast card_nearSet_le p
  have b2 := mul_le_mul_of_nonneg_right h2 hI4
  have b1 := mul_le_mul_of_nonneg_right h1 hI4
  refine h.trans ?_
  linarith

end Cov

/-! ## Section 4. The lines of the slice of side four -/

/-- The point of the plane across the direction `a` with the coordinates `u`, `v`. -/
def lineSite (a : Fin 3) (u v : ZMod (2 * 2)) : Site3D (fun _ : Fin 3 ↦ 2 * 2) :=
  fun b ↦ if b = a then (0 : ZMod (2 * 2)) else if b = a + 1 then u else v

/-- Two points of the plane across `a` with different coordinates differ at a direction other
than `a`. -/
theorem lineSite_separate {a : Fin 3} {u v u' v' : ZMod (2 * 2)} (h : (u, v) ≠ (u', v')) :
    ∃ b : Fin 3, b ≠ a ∧ lineSite a u v b ≠ lineSite a u' v' b := by
  have h1 : a + 1 ≠ a := by revert a; decide
  have h2 : a + 2 ≠ a := by revert a; decide
  have h3 : a + 2 ≠ a + 1 := by revert a; decide
  by_cases hu : u = u'
  · have hv : v ≠ v' := fun hv ↦ h (by rw [hu, hv])
    refine ⟨a + 2, h2, ?_⟩
    simp only [lineSite, ite_eq_right h2, ite_eq_right h3]
    exact hv
  · refine ⟨a + 1, h1, ?_⟩
    simp only [lineSite, ite_eq_right h1, ite_true]
    exact hu

/-- The character of the line of four steps in the direction `ℓ.1` through the point of the
coordinates `ℓ.2`. -/
def lineChar (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    (Link3D (fun _ : Fin 3 ↦ 2 * 2) → SU2Group) → ℝ :=
  fun V ↦ χ (walkVal (lineWalk (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1 4) V)

theorem continuous_lineChar (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    Continuous (lineChar ℓ) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal _)

/-- The covariance of a line and a square is zero. -/
theorem covW_line_square (β : ℝ) (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))
    (p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) : covW β (lineChar ℓ) (sqChar p) = 0 :=
  cov_line_square_eq_zero (M := fun _ : Fin 3 ↦ 2 * 2) ℓ.1 0 4 (lineSite ℓ.1 ℓ.2.1 ℓ.2.2)
    (cutCount_side_four 0 _) p β

/-- The covariance of two lines of different directions is zero. -/
theorem covW_lines_of_ne (β : ℝ) {ℓ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)}
    (h : ℓ'.1 ≠ ℓ.1) : covW β (lineChar ℓ) (lineChar ℓ') = 0 :=
  covW_eq_zero_of
    (integral_line_mul_line_eq_zero (M := fun _ : Fin 3 ↦ 2 * 2) h 0 4
      (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) (cutCount_side_four 0 _) 4 (lineSite ℓ'.1 ℓ'.2.1 ℓ'.2.2) β)
    (integral_line_eq_zero (M := fun _ : Fin 3 ↦ 2 * 2) ℓ.1 0 4 (lineSite ℓ.1 ℓ.2.1 ℓ.2.2)
      (cutCount_side_four 0 _) β)

/-- The covariance of two different lines of one direction, on the window of the second rung. -/
theorem abs_covW_parallel_lines {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (a : Fin 3) {u v u' v' : ZMod (2 * 2)} (h : (u, v) ≠ (u', v')) :
    |covW β (lineChar (a, u, v)) (lineChar (a, u', v'))| ≤
      36955 / 100000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
  obtain ⟨b, hb, hs⟩ := lineSite_separate (a := a) h
  exact su2_abs_cov_parallel_lines_side_four_second hβ1 hβ2 (lineSite a u v)
    (lineSite a u' v') hb hs

theorem covW_lineChar_self_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    covW β (lineChar ℓ) (lineChar ℓ) ≤
      10376 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
  have h := su2_line_variance_side_four_second hβ1 hβ2 (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1
  simp only [pow_two] at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- Sixteen lines have a given direction. -/
theorem card_same_direction (a : Fin 3) :
    (Finset.univ.filter fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a).card = 16 := by
  revert a
  decide

/-- **The row of a line**: the sum over the lines of the squares of the covariances with one
line, on the window of the second rung. -/
theorem sum_covW_line_row_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    ∑ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2), covW β (lineChar ℓ) (lineChar ℓ') ^ 2 ≤
      Kln * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  obtain ⟨a, u, v⟩ := ℓ
  have hI2 : (0 : ℝ) ≤ (∫ V, spatW SU2Group (wilsonP χ β) V
      ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := sq_nonneg _
  have hI4 : (0 : ℝ) ≤ (∫ V, spatW SU2Group (wilsonP χ β) V
      ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by positivity
  have hF : ∀ y : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      y ∉ (Finset.univ.filter fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a) →
      |covW β (lineChar (a, u, v)) (lineChar y)| ≤ 0 * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
    intro y hy
    have hd : y.1 ≠ a := fun hd ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hd⟩)
    rw [covW_lines_of_ne β (ℓ := (a, u, v)) (ℓ' := y) hd, abs_zero]
    exact le_of_eq (zero_mul _).symm
  have hN : ∀ y : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      y ∉ ({(a, u, v)} : Finset (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))) →
      |covW β (lineChar (a, u, v)) (lineChar y)| ≤
        36955 / 100000 * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
    intro y hy
    have hne : y ≠ (a, u, v) := fun hne ↦ hy (Finset.mem_singleton.mpr hne)
    by_cases hd : y.1 = a
    · obtain ⟨a', u', v'⟩ := y
      have hd' : a' = a := hd
      rw [hd'] at hne ⊢
      have huv : (u, v) ≠ (u', v') := fun huv ↦
        hne (by rw [(Prod.mk.inj huv).1, (Prod.mk.inj huv).2])
      exact abs_covW_parallel_lines hβ1 hβ2 a huv
    · rw [covW_lines_of_ne β (ℓ := (a, u, v)) (ℓ' := y) hd, abs_zero]
      exact mul_nonneg (by norm_num) hI2
  have hC : ∀ y ∈ ({(a, u, v)} : Finset (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))),
      y ≠ (a, u, v) → |covW β (lineChar (a, u, v)) (lineChar y)| ≤
        36955 / 100000 * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 :=
    fun y hy hne ↦ absurd (Finset.mem_singleton.mp hy) hne
  have hD : |covW β (lineChar (a, u, v)) (lineChar (a, u, v))| ≤
      10376 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
    rw [abs_of_nonneg (covW_self_nonneg β (continuous_lineChar (a, u, v)))]
    exact covW_lineChar_self_le hβ1 hβ2 (a, u, v)
  have h := sum_sq_le_of_classes
    (fun y : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ covW β (lineChar (a, u, v)) (lineChar y))
    (a, u, v) {(a, u, v)}
    (Finset.univ.filter fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a)
    (Finset.mem_singleton_self _)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    hF hN hC hD
  have h2 : (((Finset.univ.filter
      fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a).card : ℕ) : ℝ) = 16 := by
    rw [card_same_direction a]
    norm_num
  rw [h2, Finset.card_singleton, Nat.cast_one] at h
  refine h.trans ?_
  linarith

/-! ## Section 5. The sum over the pairs of the four-link walks -/

/-- The level of the spin one half on the window: at most `0.23527`. -/
theorem level_one_le_window {β : ℝ} (h0 : 0 ≤ β) (h : β ≤ 48892 / 100000) :
    spinLevel 1 β ≤ 23527 / 100000 := by
  have hK : 2 * (48892 / 100000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have h1 : |spinLevel 1 β| ≤ 23527 / 100000 :=
    level_le_at 1 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  exact (le_abs_self _).trans h1

/-- The index of the closed walks of four links of the slice of side four: the 192 squares and
the 48 lines. -/
abbrev WalkIdx : Type :=
  Plaquette3D (fun _ : Fin 3 ↦ 2 * 2) ⊕ (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))

/-- The characters of the closed walks of four links. -/
def walkFam : WalkIdx → (Link3D (fun _ : Fin 3 ↦ 2 * 2) → SU2Group) → ℝ :=
  Sum.elim sqChar lineChar

/-- The coefficient of a closed walk of four links in the layer: the fourth power of the level
of the spin one half. -/
def walkCoef (β : ℝ) (_ : WalkIdx) : ℝ := spinLevel 1 β ^ 4

theorem continuous_walkFam (i : WalkIdx) : Continuous (walkFam i) := by
  cases i with
  | inl p => exact continuous_sqChar p
  | inr ℓ => exact continuous_lineChar ℓ

theorem card_plaquettes_side_four :
    Fintype.card (Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) = 192 := by
  have h1 : Fintype.card (Site3D (fun _ : Fin 3 ↦ 2 * 2)) = 64 := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  have h2 : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
  have h3 : Fintype.card (Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) =
      Fintype.card (Site3D (fun _ : Fin 3 ↦ 2 * 2)) *
        Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } := Fintype.card_prod _ _
  rw [h1, h2] at h3
  omega

theorem card_lines_side_four :
    Fintype.card (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) = 48 := by
  simp [ZMod.card]

/-- **The sum over the pairs of the closed walks of four links of the squares of their
covariances**, on the window of the second rung. -/
theorem sum_covW_walkFam_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) :
    ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 ≤
      (192 * Ksq + 48 * Kln) *
      (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have hsq : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ j : WalkIdx, covW β (walkFam (Sum.inl p)) (walkFam j) ^ 2 ≤
        Ksq * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro p
    rw [Fintype.sum_sum_type]
    have h0 : ∑ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
        covW β (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ' _ ↦ by
        have e : covW β (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) = 0 := by
          rw [covW_comm]
          exact covW_line_square β ℓ' p
        rw [e]
        norm_num
    rw [h0, add_zero]
    have h := sum_covW_square_row_le (M := fun _ : Fin 3 ↦ 2 * 2)
      (fun _ ↦ dvd_mul_right 2 2) (fun _ ↦ by norm_num) hβ1 hβ2 p
    rw [card_plaquettes_side_four] at h
    exact_mod_cast h
  have hln : ∀ ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      ∑ j : WalkIdx, covW β (walkFam (Sum.inr ℓ)) (walkFam j) ^ 2 ≤
        Kln * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro ℓ
    rw [Fintype.sum_sum_type]
    have h0 : ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
        covW β (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p' _ ↦ by
        have e : covW β (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) = 0 :=
          covW_line_square β ℓ p'
        rw [e]
        norm_num
    rw [h0, zero_add]
    exact sum_covW_line_row_le hβ1 hβ2 ℓ
  rw [Fintype.sum_sum_type]
  refine (add_le_add (Finset.sum_le_sum fun p _ ↦ hsq p)
    (Finset.sum_le_sum fun ℓ _ ↦ hln ℓ)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    card_plaquettes_side_four, card_lines_side_four]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **The sum over the pairs of the four-link walks, in the form of the hypothesis of the
rung.** On the slice of side four, on the window of the second rung, with the coefficient `t⁴`
at each of the 240 closed walks of four links: the sum over the pairs is at most
`117/10000 q⁴`. -/
theorem sum_pairs_four_link_walks_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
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
      117 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have hβ0 : (0 : ℝ) ≤ β := le_trans (by norm_num) hβ1
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_nonneg 1 hβ0
  have ht : spinLevel 1 β ≤ 23527 / 100000 := level_one_le_window hβ0 hβ2
  have ht8 : spinLevel 1 β ^ 8 ≤ (23527 / 100000 : ℝ) ^ 8 := pow_le_pow_left₀ ht0 ht 8
  have hI4 : (0 : ℝ) ≤ (∫ V, spatW SU2Group (wilsonP χ β) V
      ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by positivity
  have hS := sum_covW_walkFam_le hβ1 hβ2
  have hK : (23527 / 100000 : ℝ) ^ 8 * (192 * Ksq + 48 * Kln) ≤ 117 / 10000 := by norm_num
  have hS0 : 0 ≤ ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have e : ∑ i : WalkIdx, ∑ j : WalkIdx, walkCoef β i * walkCoef β j *
        ((∫ V, spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (fun V ↦ walkFam i V * walkFam j V) -
          wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (walkFam i) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (walkFam j)) ^ 2 =
      spinLevel 1 β ^ 8 *
        ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wint_cov_eq β (walkFam i) (walkFam j)]
    unfold walkCoef
    ring
  rw [e]
  calc spinLevel 1 β ^ 8 *
        ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2
      ≤ (23527 / 100000 : ℝ) ^ 8 *
        ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 :=
        mul_le_mul_of_nonneg_right ht8 hS0
    _ ≤ (23527 / 100000 : ℝ) ^ 8 * ((192 * Ksq + 48 * Kln) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (23527 / 100000 : ℝ) ^ 8 * (192 * Ksq + 48 * Kln) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by ring
    _ ≤ 117 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 :=
        mul_le_mul_of_nonneg_right hK hI4

/-! ## Section 6. The second rung from the rest of the layer alone -/

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer alone.** If on
the window the centred form of the layer less the vacuum level times `t⁴` times the sum over
the 240 closed walks of four links of `χ(V) χ(W)` is at most `C (vac q²)²`, with
`(√(117/10000) + √C)² < 49/2000`, then the coupling two steps after `1/10` is cold. -/
theorem su2_second_rung_from_tenth_of_rest {C : ℝ} (hC : 0 ≤ C)
    (hnum : (Real.sqrt (117 / 10000) + Real.sqrt C) ^ 2 < 49 / 2000)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        C * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_walks_and_rest walkCoef walkFam continuous_walkFam
    (by norm_num) hC hnum (fun _ h1 h2 ↦ sum_pairs_four_link_walks_le h1 h2) hrest

/-- The numbers `117/10000` and `23/10000` meet the bar `49/2000`. -/
theorem sqrt_add_sqrt_sq_lt :
    (Real.sqrt (117 / 10000) + Real.sqrt (23 / 10000)) ^ 2 < 49 / 2000 := by
  have h1 : Real.sqrt (117 / 10000) ≤ 10817 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (23 / 10000) ≤ 4796 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : Real.sqrt (117 / 10000) + Real.sqrt (23 / 10000) ≤ 15613 / 100000 := by linarith
  have h0 : 0 ≤ Real.sqrt (117 / 10000) + Real.sqrt (23 / 10000) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (Real.sqrt (117 / 10000) + Real.sqrt (23 / 10000)) ^ 2
      ≤ (15613 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ < 49 / 2000 := by norm_num

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer at most
`23/10000`.** -/
theorem su2_second_rung_from_tenth_of_rest_at
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        23 / 10000 * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_rest (by norm_num) sqrt_add_sqrt_sq_lt hrest

end

end Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
