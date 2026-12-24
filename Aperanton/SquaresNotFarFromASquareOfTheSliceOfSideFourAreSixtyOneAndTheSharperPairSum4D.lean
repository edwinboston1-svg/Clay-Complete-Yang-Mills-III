/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D

/-!
# The squares not far from a square of the slice of side four are sixty-one, and the sharper sum
# over the pairs

Namespace `Aperanton.SixtyOneSquaresNotFar4D`.

## The statement it supplies
* `trP`, `trL`, `shiftSite3D_add`, `backSite3D_add`, `plaqLinks3D_trP`, `candSquare_trL`: the
  links of a square and the candidate squares of a link move with the square.
* `cand1`, `cand2`, `nearSet_subset_cand1`, `secondSet_subset_cand2`, `cand2_trP`,
  `card_cand2_trP`: the candidate squares round the links of a square, and of those; the second
  set of a square lies in the second candidate set, whose number of members is the same at a
  moved square.
* `card_cand2_base`, `card_secondSet_side_four_le`: ON THE SLICE OF SIDE FOUR THE SECOND SET OF
  A SQUARE HAS AT MOST 61 MEMBERS (the kernel evaluates the candidate set at the squares of the
  three planes at the origin).
* `sum_covW_square_row_le_of_card`: the row of a square with a ceiling `n₂` of the number of
  the members of its second set in the place of `121`.
* `sum_covW_walkFam_le_of_rows`, `sum_pairs_le_of_sum`: the sum over the pairs of the 240
  closed walks of four links from a bound of the row of a square, and the hypothesis of the
  rung from a bound of that sum.
* `sum_pairs_four_link_walks_le_sharp`: for `0.48890 ≤ β ≤ 0.48892` on the slice of side four,
  the sum over the pairs with the coefficients `t⁴` is at most `85/10000 q⁴`.
* `su2_second_rung_from_tenth_of_rest_sharp`, `su2_second_rung_from_tenth_of_rest_sharp_at`: the
  second rung of SU(2) from the start `1/10` from the centred form of the rest of the layer at
  most `C (vac q²)²` with `(√(85/10000) + √C)² < 49/2000`; `C = 41/10000` is admitted.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the slice of side four in the count and in the sum.

## The field it works towards
The first premise of the end theorem, `ColdSchedule F M b e`, at the second point of SU(2) from
the start `1/10`: the hypothesis `hrest` of `su2_second_rung_from_tenth_of_walks_and_rest`, the
one statement the rung takes, with the larger constant `41/10000`.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.SixtyOneSquaresNotFar4D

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
open Aperanton.SharpCovarianceOfTwoSquares4D (su2_abs_cov_far_squares_sharp_second)
open Aperanton.VarianceOfASquareAtTheSecondWindow4D
  (su2_abs_cov_squares_sharing_a_link_sharp_second su2_abs_cov_squares_no_common_link_second)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.SecondRungFromFourLinkWalksAndTheRest4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

-- The constant of the row of a square on the slice of side four with the count 61.
local notation "Ksh" => ((192 : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 +
  61 * ((18185 / 100000 * (9751 / 10000)) ^ 2 - (18185 / 100000 * (18185 / 100000)) ^ 2) +
  13 * ((34145 / 100000 * (9751 / 10000)) ^ 2 - (18185 / 100000 * (9751 / 10000)) ^ 2) +
  ((95067 / 100000) ^ 2 - (34145 / 100000 * (9751 / 10000)) ^ 2))

-- The constant of the row of a line on the slice of side four.
local notation "Kln" => (((10376 : ℝ) / 10000) ^ 2 + 15 * (36955 / 100000) ^ 2)

/-! ## Section 1. Squares and links moved by a site -/

section Shift

variable {M : Fin 3 → ℕ}

/-- A square moved by the site `v`. -/
def trP (v : Site3D M) (p : Plaquette3D M) : Plaquette3D M := (p.1 + v, p.2)

/-- A link moved by the site `v`. -/
def trL (v : Site3D M) (e : Link3D M) : Link3D M := (e.1 + v, e.2)

theorem shiftSite3D_add (x v : Site3D M) (a : Fin 3) :
    shiftSite3D (x + v) a = shiftSite3D x a + v := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp only [shiftSite3D, Function.update_self, Pi.add_apply]
    ring
  · simp only [shiftSite3D, Function.update_of_ne hj, Pi.add_apply]

theorem backSite3D_add (x v : Site3D M) (b : Fin 3) :
    backSite3D (x + v) b = backSite3D x b + v := by
  funext j
  by_cases hj : j = b
  · subst hj
    simp only [backSite3D, Function.update_self, Pi.add_apply]
    ring
  · simp only [backSite3D, Function.update_of_ne hj, Pi.add_apply]

/-- The links of a moved square are the moved links of the square. -/
theorem plaqLinks3D_trP (v : Site3D M) (p : Plaquette3D M) (i : Fin 4) :
    plaqLinks3D (trP v p) i = trL v (plaqLinks3D p i) := by
  fin_cases i <;> simp [plaqLinks3D, trP, trL, shiftSite3D_add]

/-- The candidate squares of a moved link are the moved candidate squares of the link. -/
theorem candSquare_trL (v : Site3D M) (e : Link3D M) (c : Fin 3 × Bool) :
    candSquare (trL v e) c = trP v (candSquare e c) := by
  obtain ⟨o, b⟩ := c
  cases b
  · simp [candSquare, trL, trP]
  · simp [candSquare, trL, trP, backSite3D_add]

theorem trP_neg_trP (v : Site3D M) (p : Plaquette3D M) : trP (-v) (trP v p) = p := by
  simp [trP]

theorem trP_trP_neg (v : Site3D M) (p : Plaquette3D M) : trP v (trP (-v) p) = p := by
  simp [trP]

theorem trP_injective (v : Site3D M) : Function.Injective (trP v) :=
  Function.LeftInverse.injective (trP_neg_trP v)

/-- The candidate squares round the links of a square. -/
def cand1 (p : Plaquette3D M) : Finset (Plaquette3D M) :=
  (Finset.univ : Finset (Fin 4)).biUnion fun i ↦
    (((Finset.univ : Finset (Fin 3)).erase (plaqLinks3D p i).2) ×ˢ
      (Finset.univ : Finset Bool)).image (candSquare (plaqLinks3D p i))

/-- The candidate squares round the links of the candidate squares round the links of a
square. -/
def cand2 (p : Plaquette3D M) : Finset (Plaquette3D M) :=
  (cand1 p).biUnion cand1

theorem mem_cand1 {p x : Plaquette3D M} :
    x ∈ cand1 p ↔ ∃ (i : Fin 4) (c : Fin 3 × Bool),
      c.1 ≠ (plaqLinks3D p i).2 ∧ candSquare (plaqLinks3D p i) c = x := by
  unfold cand1
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨c, hc, hx⟩ := Finset.mem_image.mp hi
    exact ⟨i, c, (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1, hx⟩
  · rintro ⟨i, c, hc, hx⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
      ⟨c, Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, Finset.mem_univ _⟩, hx⟩⟩

theorem trP_mem_cand1 (v : Site3D M) {p x : Plaquette3D M} (h : x ∈ cand1 p) :
    trP v x ∈ cand1 (trP v p) := by
  obtain ⟨i, c, hc, hx⟩ := mem_cand1.mp h
  refine mem_cand1.mpr ⟨i, c, ?_, ?_⟩
  · rw [plaqLinks3D_trP]
    exact hc
  · rw [plaqLinks3D_trP, candSquare_trL, hx]

/-- The candidate squares of a moved square are the moved candidate squares. -/
theorem cand1_trP (v : Site3D M) (p : Plaquette3D M) :
    cand1 (trP v p) = (cand1 p).image (trP v) := by
  ext y
  rw [Finset.mem_image]
  constructor
  · intro hy
    refine ⟨trP (-v) y, ?_, trP_trP_neg v y⟩
    have h := trP_mem_cand1 (-v) hy
    rwa [trP_neg_trP] at h
  · rintro ⟨x, hx, rfl⟩
    exact trP_mem_cand1 v hx

theorem cand2_trP (v : Site3D M) (p : Plaquette3D M) :
    cand2 (trP v p) = (cand2 p).image (trP v) := by
  unfold cand2
  rw [cand1_trP, Finset.image_biUnion, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun q _ ↦ cand1_trP v q

/-- The second candidate set has as many members at a moved square. -/
theorem card_cand2_trP (v : Site3D M) (p : Plaquette3D M) :
    (cand2 (trP v p)).card = (cand2 p).card := by
  rw [cand2_trP, Finset.card_image_of_injective _ (trP_injective v)]

end Shift

/-! ## Section 2. The second set of a square lies in the second candidate set -/

section Sets

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem nearSet_subset_cand1 (p : Plaquette3D M) : nearSet p ⊆ cand1 p := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_nearSet.mp hx
  unfold cand1
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, starSet_subset_image _ hi⟩

theorem secondSet_subset_cand2 (p : Plaquette3D M) : secondSet p ⊆ cand2 p := by
  intro x hx
  obtain ⟨q, hq, hxq⟩ := mem_secondSet.mp hx
  unfold cand2
  exact Finset.mem_biUnion.mpr ⟨q, nearSet_subset_cand1 p hq, nearSet_subset_cand1 q hxq⟩

end Sets

/-! ## Section 3. The count on the slice of side four -/

set_option maxRecDepth 1000000 in
/-- On the slice of side four the second candidate set of a square at the origin has 61
members, in each of the three planes. -/
theorem card_cand2_base : ∀ pl : Plane3,
    (cand2 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), pl)).card = 61 := by
  decide +kernel

/-- **On the slice of side four the second set of a square has at most 61 members.** -/
theorem card_secondSet_side_four_le (p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2)) :
    (secondSet p).card ≤ 61 := by
  have hp : trP p.1 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2) = p := by
    simp [trP]
  calc (secondSet p).card ≤ (cand2 p).card := Finset.card_le_card (secondSet_subset_cand2 p)
    _ = (cand2 (trP p.1 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2))).card := by rw [hp]
    _ = (cand2 ((0 : Site3D (fun _ : Fin 3 ↦ 2 * 2)), p.2)).card := card_cand2_trP _ _
    _ = 61 := card_cand2_base p.2

/-! ## Section 4. The row of a square with a ceiling of its second set -/

section Row

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The row of a square with a ceiling `n₂` of the number of the members of its second
set.** -/
theorem sum_covW_square_row_le_of_card (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) {n₂ : ℕ}
    (hn : (secondSet p).card ≤ n₂) :
    ∑ p' : Plaquette3D M, covW β (sqChar p) (sqChar p') ^ 2 ≤
      ((Fintype.card (Plaquette3D M) : ℝ) * (18185 / 100000 * (18185 / 100000)) ^ 2 +
        (n₂ : ℝ) * ((18185 / 100000 * (9751 / 10000)) ^ 2 -
          (18185 / 100000 * (18185 / 100000)) ^ 2) +
        13 * ((34145 / 100000 * (9751 / 10000)) ^ 2 - (18185 / 100000 * (9751 / 10000)) ^ 2) +
        ((95067 / 100000) ^ 2 - (34145 / 100000 * (9751 / 10000)) ^ 2)) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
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
  have h2 : ((secondSet p).card : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn
  have h1 : ((nearSet p).card : ℝ) ≤ 13 := by exact_mod_cast card_nearSet_le p
  have b2 := mul_le_mul_of_nonneg_right h2 hI4
  have b1 := mul_le_mul_of_nonneg_right h1 hI4
  refine h.trans ?_
  linarith

end Row

/-! ## Section 5. The sum over the pairs from the rows -/

/-- **The sum over the pairs of the closed walks of four links from a bound of the row of a
square.** -/
theorem sum_covW_walkFam_le_of_rows {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) {Ks : ℝ}
    (hrow : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2), covW β (sqChar p) (sqChar p') ^ 2 ≤
        Ks * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4) :
    ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 ≤
      (192 * Ks + 48 * Kln) *
      (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have hsq : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ j : WalkIdx, covW β (walkFam (Sum.inl p)) (walkFam j) ^ 2 ≤
        Ks * (∫ V, spatW SU2Group (wilsonP χ β) V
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
    exact hrow p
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

/-- **The hypothesis of the rung from a bound of the sum over the pairs.** With the coefficient
`t⁴` at each closed walk of four links, `t ≤ 0.23527` on the window. -/
theorem sum_pairs_le_of_sum {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    {S₀ A : ℝ}
    (hS : ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 ≤
      S₀ * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4)
    (hA : (23527 / 100000 : ℝ) ^ 8 * S₀ ≤ A) :
    ∑ i : WalkIdx, ∑ j : WalkIdx, walkCoef β i * walkCoef β j *
        ((∫ V, spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (fun V ↦ walkFam i V * walkFam j V) -
          wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (walkFam i) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (walkFam j)) ^ 2 ≤
      A * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have hβ0 : (0 : ℝ) ≤ β := le_trans (by norm_num) hβ1
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_nonneg 1 hβ0
  have ht : spinLevel 1 β ≤ 23527 / 100000 := level_one_le_window hβ0 hβ2
  have ht8 : spinLevel 1 β ^ 8 ≤ (23527 / 100000 : ℝ) ^ 8 := pow_le_pow_left₀ ht0 ht 8
  have hI4 : (0 : ℝ) ≤ (∫ V, spatW SU2Group (wilsonP χ β) V
      ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by positivity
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
    _ ≤ (23527 / 100000 : ℝ) ^ 8 * (S₀ *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (23527 / 100000 : ℝ) ^ 8 * S₀ *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by ring
    _ ≤ A * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 :=
        mul_le_mul_of_nonneg_right hA hI4

/-- **The sum over the pairs of the four-link walks with the count 61**: on the slice of side
four, on the window of the second rung, at most `85/10000 q⁴`. -/
theorem sum_pairs_four_link_walks_le_sharp {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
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
      85 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
  have hrow : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2), covW β (sqChar p) (sqChar p') ^ 2 ≤
        Ksh * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro p
    have h := sum_covW_square_row_le_of_card (M := fun _ : Fin 3 ↦ 2 * 2)
      (fun _ ↦ dvd_mul_right 2 2) (fun _ ↦ by norm_num) hβ1 hβ2 p
      (card_secondSet_side_four_le p)
    rw [card_plaquettes_side_four] at h
    exact_mod_cast h
  exact sum_pairs_le_of_sum hβ1 hβ2 (sum_covW_walkFam_le_of_rows hβ1 hβ2 hrow) (by norm_num)

/-! ## Section 6. The second rung from the rest of the layer with the larger constant -/

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer alone, with
the count 61.** -/
theorem su2_second_rung_from_tenth_of_rest_sharp {C : ℝ} (hC : 0 ≤ C)
    (hnum : (Real.sqrt (85 / 10000) + Real.sqrt C) ^ 2 < 49 / 2000)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        C * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_walks_and_rest walkCoef walkFam continuous_walkFam
    (by norm_num) hC hnum (fun _ h1 h2 ↦ sum_pairs_four_link_walks_le_sharp h1 h2) hrest

/-- The numbers `85/10000` and `41/10000` meet the bar `49/2000`. -/
theorem sqrt_add_sqrt_sq_lt_sharp :
    (Real.sqrt (85 / 10000) + Real.sqrt (41 / 10000)) ^ 2 < 49 / 2000 := by
  have h1 : Real.sqrt (85 / 10000) ≤ 9220 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (41 / 10000) ≤ 6404 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : Real.sqrt (85 / 10000) + Real.sqrt (41 / 10000) ≤ 15624 / 100000 := by linarith
  have h0 : 0 ≤ Real.sqrt (85 / 10000) + Real.sqrt (41 / 10000) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (Real.sqrt (85 / 10000) + Real.sqrt (41 / 10000)) ^ 2
      ≤ (15624 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ < 49 / 2000 := by norm_num

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer at most
`41/10000`.** -/
theorem su2_second_rung_from_tenth_of_rest_sharp_at
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        41 / 10000 * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_from_tenth_of_rest_sharp (by norm_num) sqrt_add_sqrt_sq_lt_sharp hrest

end

end Aperanton.SixtyOneSquaresNotFar4D
