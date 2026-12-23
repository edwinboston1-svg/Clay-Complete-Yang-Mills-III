/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondRungOfSU2FromTheCentredQuantityAtARaisedTimeCouplingOnTheSliceOfSideFour4D
import Aperanton.VarianceOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D

/-!
# The second rung of SU(2) from the sum over the four-link walks and the rest of the layer

Namespace `Aperanton.SecondRungFromFourLinkWalksAndTheRest4D`.

## The statement it supplies
* `restKernel β a F`: the layer of the slice at the coupling `β` less the vacuum level times a
  finite sum `∑ i, a i F i(V) F i(W)` of products of functions of one slice.
* `centred_lt_of_finite_part_and_rest`: on a slice of any sides, at any coupling, for any finite
  family: if the sum over the pairs of `a i a j` times the squares of the covariances of
  `F i`, `F j` under the weight of the slice is at most `A q⁴`, and the centred form of the rest
  is at most `C (vac q²)²`, with `(√A + √C)² < ε`, then the centred quantity of the layer is
  below `ε (vac q²)²`.
* `su2_second_rung_from_tenth_of_walks_and_rest`: THE SECOND RUNG of SU(2) from the start
  `1/10` FROM those two bounds on the slice of side four for every `β` of the window
  `0.48890 … 0.48892`, with `(√A + √C)² < 49/2000`. No coupling other than `β` enters.

## From which hypotheses
The two bounds, for every coupling of the window: `hfin` (the finite family) and `hrest` (the
rest of the layer).

## The field it works towards
The cold schedule of the first premise of the end theorem, at the second point of the orbit of
`1/10`: the field `h` of `su2_second_rung_from_tenth_of_centred`.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.SecondRungFromFourLinkWalksAndTheRest4D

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
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (layerOf_wilsonP_comm)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The layer of the slice less the vacuum level times a finite sum of products of functions of
one slice. -/
def restKernel (β : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (F : ι → (Link3D M → SU2Group) → ℝ) (V W : Link3D M → SU2Group) : ℝ :=
  layerOf SU2Group M (wilsonP χ β) V W -
    vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W)

/-- **The centred quantity of the layer from a finite family and the rest.** If the sum over the
pairs of `a i a j` times the squares of the covariances of `F i`, `F j` is at most `A q⁴` and
the centred form of the rest is at most `C (vac q²)²`, with `(√A + √C)² < ε`, then the centred
quantity of the layer is below `ε (vac q²)²`. -/
theorem centred_lt_of_finite_part_and_rest (β : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (F : ι → (Link3D M → SU2Group) → ℝ) (hF : ∀ i, Continuous (F i)) {A C ε : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfin : ∑ i, ∑ j, a i * a j *
        ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
            wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ F i V * F j V) -
          wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) (F i) *
            wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) (F j)) ^ 2 ≤
      A * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4)
    (hrest : cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
        (restKernel β a F) (restKernel β a F) ≤
      C * (vacLevel SU2Group M (wilsonP χ β) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) ^ 2)
    (hnum : (Real.sqrt A + Real.sqrt C) ^ 2 < ε) :
    kernelSq SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2 -
        2 * (halfImageSq SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β)) +
        kernelForm SU2Group M (wilsonP χ β) (halfOf SU2Group (wilsonP χ β)) ^ 2 <
      ε * (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2 := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hw0 : ∀ p g, 0 ≤ wilsonP χ β p g := fun p g ↦ (hpos p g).le
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hρ0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (hpos _ _).le
  have hq : halfTotal SU2Group M (wilsonP χ β) =
      ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    halfTotal_eq_integral_spatW SU2Group hw0
  have hqpos : 0 < ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [← hq]
    exact halfTotal_pos SU2Group hw hpos
  have hvac : 0 < vacLevel SU2Group M (wilsonP χ β) := vacLevel_pos SU2Group hw hpos
  have hu : 0 < vacLevel SU2Group M (wilsonP χ β) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
    mul_pos hvac (pow_pos hqpos 2)
  have hKc : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i p.1 * F i p.2) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (((hF i).comp continuous_fst).mul ((hF i).comp continuous_snd)))
  have hRc : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      restKernel β a F p.1 p.2 := by
    unfold restKernel
    exact (continuous_layerOf SU2Group hw).sub hKc
  have hKs : ∀ V W : Link3D M → SU2Group,
      vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W) =
        vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i W * F i V) := fun V W ↦ by
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hRs : ∀ V W : Link3D M → SU2Group,
      restKernel β a F V W = restKernel β a F W V := fun V W ↦ by
    unfold restKernel
    rw [layerOf_wilsonP_comm β V W, hKs V W]
  have hsplit : (layerOf SU2Group M (wilsonP χ β) :
      (Link3D M → SU2Group) → (Link3D M → SU2Group) → ℝ) =
      fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W) +
        restKernel β a F V W := by
    funext V W
    unfold restKernel
    ring
  have h3 := cenForm_add_self_le (sliceHaar3D SU2Group M) hρ hρ0
    (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W))
    (restKernel β a F) hKc hRc hKs hRs
  have hKK : cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
      (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W))
      (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W)) ≤
      A * (vacLevel SU2Group M (wilsonP χ β) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) ^ 2 := by
    rw [cenForm_const_mul_self, cenForm_rankOne_sum (sliceHaar3D SU2Group M) hρ a F hF]
    calc vacLevel SU2Group M (wilsonP χ β) ^ 2 *
          ∑ i, ∑ j, a i * a j *
            ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
                wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
                  (fun V ↦ F i V * F j V) -
              wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) (F i) *
                wint (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β)) (F j)) ^ 2
        ≤ vacLevel SU2Group M (wilsonP χ β) ^ 2 *
            (A * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4) :=
          mul_le_mul_of_nonneg_left hfin (sq_nonneg _)
      _ = A * (vacLevel SU2Group M (wilsonP χ β) *
            (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) ^ 2 := by
          ring
  have s1 : Real.sqrt (cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
      (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W))
      (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W))) ≤
      Real.sqrt A * (vacLevel SU2Group M (wilsonP χ β) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) := by
    refine (Real.sqrt_le_sqrt hKK).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hA, Real.sqrt_sq hu.le]
  have s2 : Real.sqrt (cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
      (restKernel β a F) (restKernel β a F)) ≤
      Real.sqrt C * (vacLevel SU2Group M (wilsonP χ β) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) := by
    refine (Real.sqrt_le_sqrt hrest).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hC, Real.sqrt_sq hu.le]
  rw [centred_eq_cenForm SU2Group hw0, hq, hsplit]
  calc cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
        (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W) +
          restKernel β a F V W)
        (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W) +
          restKernel β a F V W)
      ≤ (Real.sqrt (cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
            (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W))
            (fun V W ↦ vacLevel SU2Group M (wilsonP χ β) * ∑ i, a i * (F i V * F i W))) +
          Real.sqrt (cenForm (sliceHaar3D SU2Group M) (spatW SU2Group (wilsonP χ β))
            (restKernel β a F) (restKernel β a F))) ^ 2 := h3
    _ ≤ (Real.sqrt A * (vacLevel SU2Group M (wilsonP χ β) *
            (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) +
          Real.sqrt C * (vacLevel SU2Group M (wilsonP χ β) *
            (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (add_le_add s1 s2) 2
    _ = (Real.sqrt A + Real.sqrt C) ^ 2 * (vacLevel SU2Group M (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) ^ 2 := by
        ring
    _ < ε * (vacLevel SU2Group M (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) ^ 2 :=
        mul_lt_mul_of_pos_right hnum (pow_pos hu 2)

/-- **The second rung of SU(2) from the start `1/10` from a finite family and the rest of the
layer on the slice of side four.** For every `β` of the window: the sum over the pairs of
`a β i a β j` times the squares of the covariances of `F i`, `F j` is at most `A q⁴`, and the
centred form of the rest of the layer is at most `C (vac q²)²`; `(√A + √C)² < 49/2000`. -/
theorem su2_second_rung_from_tenth_of_walks_and_rest {ι : Type*} [Fintype ι]
    (a : ℝ → ι → ℝ) (F : ι → (Link3D (fun _ : Fin 3 ↦ 2 * 2) → SU2Group) → ℝ)
    (hF : ∀ i, Continuous (F i)) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hnum : (Real.sqrt A + Real.sqrt C) ^ 2 < 49 / 2000)
    (hfin : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      ∑ i, ∑ j, a β i * a β j *
        ((∫ V, spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (fun V ↦ F i V * F j V) -
          wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (F i) *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β)) (F j)) ^ 2 ≤
        A * (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (a β) F) (restKernel β (a β) F) ≤
        C * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_from_tenth_of_centred (ε := 49 / 2000) (by norm_num) le_rfl
    fun β h1 h2 w hw ↦ ?_
  have hrep : (su2Car).rep = su2FundRep := rfl
  rw [hrep] at hw
  subst hw
  exact centred_lt_of_finite_part_and_rest β (a β) F hF hA hC (hfin β h1 h2) (hrest β h1 h2)
    hnum

end

end Aperanton.SecondRungFromFourLinkWalksAndTheRest4D
