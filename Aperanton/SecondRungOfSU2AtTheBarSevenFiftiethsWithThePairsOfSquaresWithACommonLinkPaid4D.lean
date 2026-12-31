/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EveryLevelOfAnOddClassStandsTwiceAndTheBarSevenFiftieths4D
import Aperanton.PairsOfSquaresOfTwoPlanesWithACommonLinkOnTheSliceOfSideFourAndTheirPartOfTheMeans4D
import Aperanton.SecondRungOfSU2FromTheNearPairsOfTheOtherChoicesAndTheirConditionalMeans4D

/-!
# The second rung of SU(2) at the bar seven fiftieths, with every pair of squares with a common
# link paid

WHAT IT BINDS. `cold_of_lt_seven_fiftieths`, a box under `7/50` is cold (the module on the levels
that stand twice); `swapDefect4D_le_of_eventually_normTrace_le_exp`,
`projectedTotals_lt_of_centred`, `eventually_excited_le_of_wilson`,
`centred_lt_of_finite_part_and_rest`, `sum_pairs_four_link_walks_le_classes`,
`cenForm_restKernel_le_of_other_choices`, `other_choices_le_near_add_means`, the way from the layer
of the slice of side four to the box of the side two (roots 2405, 2475, 2476, 2808);
`sum_means_le_rect_add_corner_add_rest`, the sum of the conditional means with the `384` pairs of
squares of one plane and the `768` pairs of two planes taken out (root 2809); `level_one_le_window`,
the level of the spin one half at the window is at most `0.23527`.

WHAT IT PROVES.
* `coldCoupling_of_box_lt_seven_fiftieths`, `coldCoupling_of_eventually_excited_le`: for every
  compact group, every representation and every `β ≥ 0`, A BOX THAT READS UNDER `7/50`, or an
  excited trace of the slice `4³` at the time two of at most `719/10000` at every large truncation,
  makes `β` a cold coupling.
* `su2_coldCoupling_of_centred_seven_fiftieths`: for SU(2) at every coupling, the doubly centred
  inequality of the slice `4³` at every bar up to `719/10000`, in the place of `512/10000`.
* `su2_second_rung_of_centred_seven_fiftieths`, `su2_second_rung_of_rest_seven_fiftieths`,
  `su2_second_rung_of_other_choices_seven_fiftieths`: THE SECOND RUNG OF SU(2) FROM THE START
  `1/10` with the ceiling `361/10000` for the rest of the layer, and for the sum over the pairs of
  the other choices of spins, in the place of `219/10000`.
* `su2_second_rung_of_near_and_means_seven_fiftieths`: THE SAME RUNG FROM TWO SUMS: the pairs that
  are not far at most `m q⁴`, the conditional means at most `s q²`, with `0 ≤ s ≤ 19/100` and
  `m + 19/100 · s ≤ (19/100)²`, in the place of `1479/10000`.
* `parts_of_pairs_le`: the parts of the `1152` pairs of squares with a common link take at most
  `288/10000` of the sum of the conditional means.
* `su2_second_rung_of_near_and_rest_of_means`: THE SAME RUNG WITH THE PAIRS OF SQUARES PAID: the
  pairs that are not far at most `m q⁴`, and the parts of THE CHOICES THAT ARE NO PAIR OF SQUARES at
  most `s q²`, with `s ≤ 1612/10000` and `m + 19/100 (s + 288/10000) ≤ (19/100)²`.

THE PROOF. The box of the side two at the coupling reads at most `a` when the normalised trace of
the slice `4³` at the time two is at most `exp (a / 2)`; at `a = 139/1000`, under `7/50`, that is
`exp (139/2000) ≥ 1 + 139/2000 + (139/2000)²/2 = 1.07191`. The statements on the layer hold at every
bar. The parts of the pairs of squares are the numbers of root 2809 at the ceilings of the level and
of the coupling.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. `(√(61/10000) + 19/100)² ≤ 0.07188`, under
`0.0719`. With `t ≤ 0.23527`: `384 t⁶ (0.2888)² = 0.00543` and
`768 t⁶ · 4 (0.38)² (0.48892 · 0.6353) = 0.02337`, together `0.02880`. So the choices that are no
pair of squares may take `0.1612 q²` when no pair is near.

THE CONTROLS. With `s = 0` the statement on two sums is the one on the other choices at the ceiling
`0.0361`. Every pair of ceilings `m`, `s` that the bar one tenth admits (root 2808) is admitted
here: `m + 0.19 s ≤ 0.0281`.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`, for the cold schedule,
the first premise of the end theorem of SU(2): the two sums over the other choices of spins of the
slice of side four, with more room and with the pairs of squares taken out.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.SecondRungAtTheBarSevenFiftieths4D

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
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.BarSevenFiftieths4D (cold_of_lt_seven_fiftieths)
open Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D
  (su2_carrierTwoLoopStep_twice_tenth_bounds)
open Aperanton.SecondRungFromFourLinkWalksAndTheRest4D (restKernel
  centred_lt_of_finite_part_and_rest)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam walkCoef continuous_walkFam
  level_one_le_window)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.PartOfAWalkInTheMean4D (choicePart)
open Aperanton.PairsOfOnePlane4D (rectChoice)
open Aperanton.PairsOfTwoPlanes4D (Corner cornerChoice sum_means_le_rect_add_corner_add_rest)
open Aperanton.ClassesOfPairsOfSquares4D (sum_pairs_four_link_walks_le_classes)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov le_sq_of_le_add_sqrt_mul)
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef restCoef_nonneg)
open Aperanton.SecondRungFromTheOtherChoices4D (cenForm_restKernel_le_of_other_choices)
open Aperanton.SecondRungFromNearPairsAndMeans4D (farIdx suppList other_choices_le_near_add_means)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. A cold coupling from a box under the bar seven fiftieths -/

section AnyGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A box that reads under seven fiftieths makes a cold coupling**: the box of `4096` times its
side reads at most `1/80`. -/
theorem coldCoupling_of_box_lt_seven_fiftieths {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : ℕ}
    (hN : 0 < N) (h : swapDefect4D G (charPlaq G R) β N < 7 / 50) :
    ColdCoupling (swapDefect4D G (charPlaq G R)) β :=
  ⟨64 * (64 * N), by omega, cold_of_lt_seven_fiftieths G R β N h⟩

/-- **A cold coupling from the excited trace of the slice `4³` at the time two, at the bar
`719/10000`.** -/
theorem coldCoupling_of_eventually_excited_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 719 / 10000) :
    ColdCoupling (swapDefect4D G (charPlaq G R)) β := by
  have hbox : swapDefect4D G (charPlaq G R) β 2 ≤ 139 / 1000 := by
    refine swapDefect4D_le_of_eventually_normTrace_le_exp G R hβ 2 ?_
    filter_upwards [hev] with K hK
    have h1 : 1 + (139 : ℝ) / 2000 + (139 / 2000) ^ 2 / 2 ≤ Real.exp (139 / 2000) :=
      Real.quadratic_le_exp_of_nonneg (by norm_num)
    have e : (139 / 1000 : ℝ) / 2 = 139 / 2000 := by norm_num
    have h2 : (1 : ℝ) + 719 / 10000 ≤ 1 + 139 / 2000 + (139 / 2000) ^ 2 / 2 := by norm_num
    rw [e]
    linarith
  exact coldCoupling_of_box_lt_seven_fiftieths G R β (N := 2) (by norm_num)
    (lt_of_le_of_lt hbox (by norm_num))

end AnyGroup

/-! ## Section 2. The doubly centred layer of SU(2) on the slice `4³` at the larger bar -/

/-- **A cold coupling of SU(2) from the doubly centred layer on the slice `4³`, at every coupling
and every bar up to `719/10000`.** -/
theorem su2_coldCoupling_of_centred_seven_fiftieths {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (hbar : ε ≤ 719 / 10000) {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group (su2Car).rep) β)
    (h :
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
        kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
      ε *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β := by
  subst hw
  have hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2)
      (wilsonP (charPlaq SU2Group (su2Car).rep) β) < ε :=
    projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hβ _) hε h
  have hev := eventually_excited_le_of_wilson SU2Group (su2Car).rep hβ
    (fun _ : Fin 3 ↦ 2 * 2) hlt
  exact coldCoupling_of_eventually_excited_le SU2Group (su2Car).rep hβ
    (hev.mono fun K hK ↦ hK.trans hbar)

/-- **The second rung of SU(2) from the start `1/10`, from the centred inequality at a bar up to
`719/10000`** on the interval of the second point of the orbit. -/
theorem su2_second_rung_of_centred_seven_fiftieths {ε : ℝ} (hε : 0 < ε) (hbar : ε ≤ 719 / 10000)
    (h : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ, w = wilsonP (charPlaq SU2Group (su2Car).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
        ε *
          (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  obtain ⟨hlo, hhi⟩ := su2_carrierTwoLoopStep_twice_tenth_bounds
  exact su2_coldCoupling_of_centred_seven_fiftieths (le_trans (by norm_num) hlo) hε hbar rfl
    (h _ hlo hhi _ rfl)

/-! ## Section 3. The rest of the layer and the other choices of spins, with more room -/

/-- The numbers `61/10000` and `361/10000` meet the bar `719/10000`. -/
theorem sqrt_add_sqrt_sq_lt_seven_fiftieths :
    (Real.sqrt (61 / 10000) + Real.sqrt (361 / 10000)) ^ 2 < 719 / 10000 := by
  have h1 : Real.sqrt (61 / 10000) ≤ 78103 / 1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (361 / 10000) ≤ 190000 / 1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h0 : 0 ≤ Real.sqrt (61 / 10000) + Real.sqrt (361 / 10000) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : Real.sqrt (61 / 10000) + Real.sqrt (361 / 10000) ≤ 268103 / 1000000 := by
    linarith
  calc (Real.sqrt (61 / 10000) + Real.sqrt (361 / 10000)) ^ 2
      ≤ (268103 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ < 719 / 10000 := by norm_num

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer**, with a ceiling
`C` of its centred form such that `(√(61/10000) + √C)² < 719/10000`. -/
theorem su2_second_rung_of_rest_seven_fiftieths {C : ℝ} (hC : 0 ≤ C)
    (hnum : (Real.sqrt (61 / 10000) + Real.sqrt C) ^ 2 < 719 / 10000)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        C * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_centred_seven_fiftieths (ε := 719 / 10000) (by norm_num) le_rfl
    fun β h1 h2 w hw ↦ ?_
  have hrep : (su2Car).rep = su2FundRep := rfl
  rw [hrep] at hw
  subst hw
  exact centred_lt_of_finite_part_and_rest β (walkCoef β) walkFam continuous_walkFam
    (by norm_num) hC (sum_pairs_four_link_walks_le_classes h1 h2) (hrest β h1 h2) hnum

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer at most
`361/10000`.** -/
theorem su2_second_rung_of_rest_at_seven_fiftieths
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        361 / 10000 * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_of_rest_seven_fiftieths (by norm_num) sqrt_add_sqrt_sq_lt_seven_fiftieths hrest

/-- **The second rung of SU(2) from the start `1/10`, from the sums over the pairs of the other
choices of spins of the layer at most `361/10000 q⁴`.** -/
theorem su2_second_rung_of_other_choices_seven_fiftieths
    (hoth : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
        361 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_of_rest_at_seven_fiftieths fun β h1 h2 ↦
    cenForm_restKernel_le_of_other_choices (by norm_num) (hoth β h1 h2)

/-! ## Section 4. The near pairs and the conditional means, with more room -/

/-- The condition on the two ceilings in the units of the square of the total. -/
theorem scale_cond_seven_fiftieths {m s q : ℝ} (hms : m + 19 / 100 * s ≤ (19 / 100) ^ 2)
    (hq : 0 ≤ q ^ 4) :
    m * q ^ 4 + 19 / 100 * q ^ 2 * (s * q ^ 2) ≤ (19 / 100 * q ^ 2) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hms hq
  calc m * q ^ 4 + 19 / 100 * q ^ 2 * (s * q ^ 2) = (m + 19 / 100 * s) * q ^ 4 := by ring
    _ ≤ (19 / 100) ^ 2 * q ^ 4 := h
    _ = (19 / 100 * q ^ 2) ^ 2 := by ring

/-- The square of `19/100` is `361/10000`, in the units of the fourth power of the
total. -/
theorem scale_ceiling_seven_fiftieths {q : ℝ} (hq : 0 ≤ q ^ 4) :
    (19 / 100 * q ^ 2) ^ 2 ≤ 361 / 10000 * q ^ 4 := by
  have h := mul_le_mul_of_nonneg_right (by norm_num : ((19 : ℝ) / 100) ^ 2 ≤ 361 / 10000) hq
  calc (19 / 100 * q ^ 2) ^ 2 = (19 / 100) ^ 2 * q ^ 4 := by ring
    _ ≤ 361 / 10000 * q ^ 4 := h

/-- **The second rung of SU(2) from the start `1/10`, from the pairs of the other choices that
are not far and the conditional means, at the bar seven fiftieths.** -/
theorem su2_second_rung_of_near_and_means_seven_fiftieths {m s : ℝ} (hs : 0 ≤ s)
    (hsc : s ≤ 19 / 100) (hms : m + 19 / 100 * s ≤ (19 / 100) ^ 2)
    (hnear : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      (∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), if farIdx i j then 0 else
        restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2) ≤
        m * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4)
    (hmean : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ i : Idx M4 (N + 1), restCoef β N i *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
            (condList SU2Group (wilsonP χ β) (suppList i) (ft i)) ≤
        s * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_other_choices_seven_fiftieths fun β h1 h2 N ↦ ?_
  have hβ : 0 ≤ β := le_trans (by norm_num) h1
  have hq4 : 0 ≤ (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 := by
    positivity
  have hH0 : 0 ≤ ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
      wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (restCoef_nonneg hβ N i) (restCoef_nonneg hβ N j)) (sq_nonneg _)
  have hle := (other_choices_le_near_add_means hβ N).trans
    (add_le_add (hnear β h1 h2 N)
      (mul_le_mul_of_nonneg_left (hmean β h1 h2 N) (Real.sqrt_nonneg _)))
  have hfin := le_sq_of_le_add_sqrt_mul hH0 (mul_nonneg hs (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hsc (sq_nonneg _)) hle (scale_cond_seven_fiftieths hms hq4)
  exact hfin.trans (scale_ceiling_seven_fiftieths hq4)

/-! ## Section 5. The pairs of squares with a common link are paid -/

/-- The parts of the `384` pairs of squares of one plane and of the `768` pairs of two planes, at
the window of the second rung, take at most `288/10000` of the square of the total. -/
theorem parts_of_pairs_le {β q : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 48892 / 100000) :
    384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 * q ^ 2) +
      768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) * q ^ 2) ≤
      288 / 10000 * q ^ 2 := by
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_nonneg 1 hβ0
  have ht6 : spinLevel 1 β ^ 6 ≤ (23527 / 100000) ^ 6 :=
    pow_le_pow_left₀ ht0 (level_one_le_window hβ0 hβ2) 6
  have h1 : 384 * (2888 / 10000) ^ 2 + 768 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) ≤
      384 * (2888 / 10000) ^ 2 +
        768 * (4 * (38 / 100) ^ 2 * (48892 / 100000 * (6353 / 10000))) := by
    linarith
  have h2 : spinLevel 1 β ^ 6 *
      (384 * (2888 / 10000) ^ 2 + 768 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000)))) ≤
      (23527 / 100000) ^ 6 * (384 * (2888 / 10000) ^ 2 +
        768 * (4 * (38 / 100) ^ 2 * (48892 / 100000 * (6353 / 10000)))) :=
    mul_le_mul ht6 h1 (by positivity) (by positivity)
  have h3 : ((23527 : ℝ) / 100000) ^ 6 * (384 * (2888 / 10000) ^ 2 +
      768 * (4 * (38 / 100) ^ 2 * (48892 / 100000 * (6353 / 10000)))) ≤ 288 / 10000 := by
    norm_num
  calc 384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 * q ^ 2) +
        768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) * q ^ 2)
      = spinLevel 1 β ^ 6 *
          (384 * (2888 / 10000) ^ 2 + 768 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000)))) *
          q ^ 2 := by ring
    _ ≤ 288 / 10000 * q ^ 2 := mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg q)

/-- **THE SECOND RUNG OF SU(2) FROM THE START `1/10`, WITH THE PAIRS OF SQUARES PAID.** The pairs of
the other choices that are not far at most `m q⁴`, and the parts of the choices that are of no pair
of squares with a common link at most `s q²`. -/
theorem su2_second_rung_of_near_and_rest_of_means {m s : ℝ} (hs : 0 ≤ s)
    (hsc : s ≤ 1612 / 10000) (hms : m + 19 / 100 * (s + 288 / 10000) ≤ (19 / 100) ^ 2)
    (hnear : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      (∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), if farIdx i j then 0 else
        restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2) ≤
        m * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ J ∈ ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N) ∪
          (Finset.univ : Finset Corner).image (cornerChoice N))ᶜ, choicePart β N J ≤
        s * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_near_and_means_seven_fiftieths (m := m) (s := s + 288 / 10000)
    (by linarith) (by linarith) hms hnear fun β h1 h2 N ↦ ?_
  have hβ : 0 ≤ β := le_trans (by norm_num) h1
  refine (sum_means_le_rect_add_corner_add_rest h1 h2 N).trans ?_
  have h3 := parts_of_pairs_le
    (q := ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) hβ h2
  have h4 := hrest β h1 h2 N
  linarith

end

end Aperanton.SecondRungAtTheBarSevenFiftieths4D
