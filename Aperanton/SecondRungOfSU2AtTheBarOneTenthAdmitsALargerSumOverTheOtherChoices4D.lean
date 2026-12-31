/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D
import Aperanton.SecondRungOfSU2FromTheNearPairsOfTheOtherChoicesAndTheirConditionalMeans4D

/-!
# The second rung of SU(2) at the bar one tenth admits a larger sum over the other choices

WHAT IT BINDS. `cold_of_tenth`, a box that reads at most `1/10` makes a cold coupling (root 2459);
`swapDefect4D_le_of_eventually_normTrace_le_exp`, the reading of the box of the side two from the
normalised trace of the slice `4³` at the time two; `projectedTotals_lt_of_centred`,
`eventually_excited_le_of_wilson`, the excited trace from the doubly centred layer;
`centred_lt_of_finite_part_and_rest`, `sum_pairs_four_link_walks_le_classes`,
`cenForm_restKernel_le_of_other_choices`, `other_choices_le_near_add_means`, the centred layer of
the slice of side four from the four-link walks, the other choices of spins, their near pairs and
their conditional means (roots 2405, 2475, 2476).

WHAT IT PROVES.
* `coldCoupling_of_box_le_tenth`, `coldCoupling_of_eventually_excited_le_tenth`: for every compact
  group, every representation and every `β ≥ 0`, A BOX THAT READS AT MOST `1/10`, or an excited
  trace of the slice `4³` at the time two of at most `512/10000` at every large truncation, makes
  `β` a cold coupling.
* `su2_coldCoupling_of_centred_tenth`: for SU(2) at every coupling, the doubly centred inequality of
  the slice `4³` at every bar up to `512/10000`, in the place of `49/2000`.
* `su2_second_rung_at_tenth_of_centred`, `su2_second_rung_at_tenth_of_rest`,
  `su2_second_rung_at_tenth_of_rest_at`, `su2_second_rung_at_tenth_of_other_choices`: THE SECOND
  RUNG OF SU(2) FROM THE START `1/10` with the ceiling `219/10000` for the rest of the layer, and
  for the sum over the pairs of the other choices of spins, in the place of `61/10000`.
* `su2_second_rung_at_tenth_of_near_and_means`: THE SAME RUNG FROM TWO SUMS: the pairs that are not
  far at most `m q⁴`, the conditional means at most `s q²`, with `0 ≤ s ≤ 1479/10000` and
  `m + 1479/10000 · s ≤ (1479/10000)²`, in the place of `78/1000`.

THE PROOF. The box of the side two at the coupling reads at most `a` when the normalised trace of
the slice `4³` at the time two is at most `exp (a / 2)`; at `a = 1/10` that is `exp (1/20) ≥ 1 +
1/20 + 1/800 = 1.05125`. The bar `49/2000` came from a chain of eight stages that ended at the bar
`1/45`; the doubling law with the bar `1/10` takes its place. The statements on the layer hold at
every bar.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. `(√(61/10000) + √(219/10000))² ≤ 0.05112`,
under `0.0512`; `(1479/10000)² = 0.02187441 ≤ 0.0219`. The conditional means may take `0.1479 q²`
here, where the bar `49/2000` left them `0.078 q²`; the pairs of squares of one plane with a
common link (root 2651) take `0.0054 q²` of it.

THE CONTROLS. With `s = 0` the last statement is the one on the other choices at the ceiling
`0.02187441`; at `C = 61/10000` the statement on the rest is implied by the one at the bar
`49/2000`.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`, for the cold schedule,
the first premise of the end theorem of SU(2): the two sums over the other choices of spins of the
slice of side four, each with more room.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.SecondRungAtTheBarOneTenth4D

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
open Aperanton.FifteenDoubles4D (cold_of_tenth)
open Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D
  (su2_carrierTwoLoopStep_twice_tenth_bounds)
open Aperanton.SecondRungFromFourLinkWalksAndTheRest4D (restKernel
  centred_lt_of_finite_part_and_rest)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam walkCoef continuous_walkFam)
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

/-! ## Section 1. A cold coupling from a box at the bar one tenth -/

section AnyGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A box that reads at most one tenth makes a cold coupling**: the box of sixty-four times its
side reads at most `1/80`. -/
theorem coldCoupling_of_box_le_tenth {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : ℕ}
    (hN : 0 < N) (h : swapDefect4D G (charPlaq G R) β N ≤ 1 / 10) :
    ColdCoupling (swapDefect4D G (charPlaq G R)) β :=
  ⟨64 * N, by omega, cold_of_tenth G R β N h⟩

/-- **A cold coupling from the excited trace of the slice `4³` at the time two, at the bar
`512/10000`.** -/
theorem coldCoupling_of_eventually_excited_le_tenth {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 512 / 10000) :
    ColdCoupling (swapDefect4D G (charPlaq G R)) β := by
  refine coldCoupling_of_box_le_tenth G R β (N := 2) (by norm_num) ?_
  refine swapDefect4D_le_of_eventually_normTrace_le_exp G R hβ 2 ?_
  filter_upwards [hev] with K hK
  have h1 : 1 + (1 : ℝ) / 20 + (1 / 20) ^ 2 / 2 ≤ Real.exp (1 / 20) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have e : (1 / 10 : ℝ) / 2 = 1 / 20 := by norm_num
  have h2 : (1 : ℝ) + 512 / 10000 ≤ 1 + 1 / 20 + (1 / 20) ^ 2 / 2 := by norm_num
  rw [e]
  linarith

end AnyGroup

/-! ## Section 2. The doubly centred layer of SU(2) on the slice `4³` at the larger bar -/

/-- **A cold coupling of SU(2) from the doubly centred layer on the slice `4³`, at every coupling
and every bar up to `512/10000`.** -/
theorem su2_coldCoupling_of_centred_tenth {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (hbar : ε ≤ 512 / 10000) {w : Plane4 → SU2Group → ℝ}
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
  exact coldCoupling_of_eventually_excited_le_tenth SU2Group (su2Car).rep hβ
    (hev.mono fun K hK ↦ hK.trans hbar)

/-- **The second rung of SU(2) from the start `1/10`, from the centred inequality at a bar up to
`512/10000`** on the interval of the second point of the orbit. -/
theorem su2_second_rung_at_tenth_of_centred {ε : ℝ} (hε : 0 < ε) (hbar : ε ≤ 512 / 10000)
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
  exact su2_coldCoupling_of_centred_tenth (le_trans (by norm_num) hlo) hε hbar rfl
    (h _ hlo hhi _ rfl)

/-! ## Section 3. The rest of the layer and the other choices of spins, with more room -/

/-- The numbers `61/10000` and `219/10000` meet the bar `512/10000`. -/
theorem sqrt_add_sqrt_sq_lt_tenth :
    (Real.sqrt (61 / 10000) + Real.sqrt (219 / 10000)) ^ 2 < 512 / 10000 := by
  have h1 : Real.sqrt (61 / 10000) ≤ 78103 / 1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (219 / 10000) ≤ 147987 / 1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h0 : 0 ≤ Real.sqrt (61 / 10000) + Real.sqrt (219 / 10000) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : Real.sqrt (61 / 10000) + Real.sqrt (219 / 10000) ≤ 226090 / 1000000 := by
    linarith
  calc (Real.sqrt (61 / 10000) + Real.sqrt (219 / 10000)) ^ 2
      ≤ (226090 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ < 512 / 10000 := by norm_num

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer**, with a ceiling
`C` of its centred form such that `(√(61/10000) + √C)² < 512/10000`. -/
theorem su2_second_rung_at_tenth_of_rest {C : ℝ} (hC : 0 ≤ C)
    (hnum : (Real.sqrt (61 / 10000) + Real.sqrt C) ^ 2 < 512 / 10000)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        C * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_at_tenth_of_centred (ε := 512 / 10000) (by norm_num) le_rfl
    fun β h1 h2 w hw ↦ ?_
  have hrep : (su2Car).rep = su2FundRep := rfl
  rw [hrep] at hw
  subst hw
  exact centred_lt_of_finite_part_and_rest β (walkCoef β) walkFam continuous_walkFam
    (by norm_num) hC (sum_pairs_four_link_walks_le_classes h1 h2) (hrest β h1 h2) hnum

/-- **The second rung of SU(2) from the start `1/10`, from the rest of the layer at most
`219/10000`.** -/
theorem su2_second_rung_at_tenth_of_rest_at
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      cenForm (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) (spatW SU2Group (wilsonP χ β))
          (restKernel β (walkCoef β) walkFam) (restKernel β (walkCoef β) walkFam) ≤
        219 / 10000 * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          (∫ V, spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_at_tenth_of_rest (by norm_num) sqrt_add_sqrt_sq_lt_tenth hrest

/-- **The second rung of SU(2) from the start `1/10`, from the sums over the pairs of the other
choices of spins of the layer at most `219/10000 q⁴`.** -/
theorem su2_second_rung_at_tenth_of_other_choices
    (hoth : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
        219 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) :=
  su2_second_rung_at_tenth_of_rest_at fun β h1 h2 ↦
    cenForm_restKernel_le_of_other_choices (by norm_num) (hoth β h1 h2)

/-! ## Section 4. The near pairs and the conditional means, with more room -/

/-- The condition on the two ceilings in the units of the square of the total. -/
theorem scale_cond_tenth {m s q : ℝ} (hms : m + 1479 / 10000 * s ≤ (1479 / 10000) ^ 2)
    (hq : 0 ≤ q ^ 4) :
    m * q ^ 4 + 1479 / 10000 * q ^ 2 * (s * q ^ 2) ≤ (1479 / 10000 * q ^ 2) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hms hq
  calc m * q ^ 4 + 1479 / 10000 * q ^ 2 * (s * q ^ 2) = (m + 1479 / 10000 * s) * q ^ 4 := by ring
    _ ≤ (1479 / 10000) ^ 2 * q ^ 4 := h
    _ = (1479 / 10000 * q ^ 2) ^ 2 := by ring

/-- The square of `1479/10000` is at most `219/10000`, in the units of the fourth power of the
total. -/
theorem scale_ceiling_tenth {q : ℝ} (hq : 0 ≤ q ^ 4) :
    (1479 / 10000 * q ^ 2) ^ 2 ≤ 219 / 10000 * q ^ 4 := by
  have h := mul_le_mul_of_nonneg_right (by norm_num : ((1479 : ℝ) / 10000) ^ 2 ≤ 219 / 10000) hq
  calc (1479 / 10000 * q ^ 2) ^ 2 = (1479 / 10000) ^ 2 * q ^ 4 := by ring
    _ ≤ 219 / 10000 * q ^ 4 := h

/-- **The second rung of SU(2) from the start `1/10`, from the pairs of the other choices that
are not far and the conditional means, at the bar one tenth.** -/
theorem su2_second_rung_at_tenth_of_near_and_means {m s : ℝ} (hs : 0 ≤ s)
    (hsc : s ≤ 1479 / 10000) (hms : m + 1479 / 10000 * s ≤ (1479 / 10000) ^ 2)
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
  refine su2_second_rung_at_tenth_of_other_choices fun β h1 h2 N ↦ ?_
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
    (mul_le_mul_of_nonneg_right hsc (sq_nonneg _)) hle (scale_cond_tenth hms hq4)
  exact hfin.trans (scale_ceiling_tenth hq4)

end

end Aperanton.SecondRungAtTheBarOneTenth4D
