/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondRungOfSU2FromTheSumOverThePairsOfTheOtherChoicesOfSpinsOfTheLayer4D
import Aperanton.PairsWithNoCommonLinkOfAnExpansionOverTheSliceArePaidByTheConditionalMeans4D

/-!
# The second rung of SU(2) from the near pairs of the other choices of spins and their
# conditional means

WHAT IT BINDS. `ent J p`, `feat J p`, `ft i`, the functions of one slice of the spin expansion of
the cut layer (root 2261); `gauge3D`, the gauge members of the sites acting on a slice;
`restCoef β N i`, the coefficients of the rest of the cut layer (root 2473); `wcov`, the
covariance under the weight of the slice in the units of the square of its total (root 2430);
`condList G w l f`, the mean of `f` over the links of the list `l`, every other link given
(root 1997); the step for the law of the slice (root 2436) and its closing step (root 2430); the
second rung of SU(2) from the sum over the pairs of the other choices (root 2475).

WHAT IT PROVES.
* `ent_update_of_spin_zero`, `gauge3D_update`, `feat_update_of_spin_zero`,
  `ft_update_of_spin_zero`: A FUNCTION OF THE EXPANSION DOES NOT READ A LINK WHERE ITS SPIN IS
  ZERO: `ft i (Function.update V e x) = ft i V` when the spin of `i` at `e` is zero.
* `farIdx i j`: no link holds a spin above zero in `i` and in `j`; `suppList i`: the links where
  `i` holds a spin above zero.
* `other_choices_le_near_add_means`: THE STEP ON THE OTHER CHOICES. On the slice of side four,
  for `β ≥ 0` and every cut, with `H` the sum over the pairs of indices of
  `restCoef β N i * restCoef β N j * wcov (ft i) (ft j) ^ 2`: `H` is at most the same sum over the
  pairs that are not far plus `√H` times the sum over the indices of `restCoef β N i` times the
  covariance with itself of the mean of `ft i` over the links of `suppList i`.
* `su2_second_rung_from_tenth_of_near_and_means`: THE SECOND RUNG OF SU(2) FROM THE START `1/10`
  FROM TWO SUMS. If on the window `0.48890 ≤ β ≤ 0.48892`, for every cut, the sum over the pairs
  that are not far is at most `m q⁴` and the sum of the conditional means is at most `s q²`,
  with `0 ≤ s ≤ 78/1000` and `m + 78/1000 · s ≤ (78/1000)²`, the second point of the orbit of
  `1/10` is a cold coupling.

THE PROOF. A link of the spin zero enters `ent` through the entry of the representation of the
spin zero, which is one at every member; the gauge members act on a changed slice by a change at
the same link. The step is the one of root 2436 with the functions `ft i`, the coefficients of
the rest, which are not negative, and the lists `suppList i`; the closing step is
`le_sq_of_le_add_sqrt_mul` of root 2430 in the units `q²`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `(78/1000)² = 0.006084 ≤ 61/10000`, the ceiling
of root 2405; the condition reads `m ≤ 0.006084 − 0.078 s`: `m ≤ 0.0030` at `s = 0.04` and
`m ≤ 0.0061` at `s = 0`. In sampling runs of the slice (readings, not bounds) the simple walks of
six links enter `s` with about `0.006` and the pairs that are not far enter `m` with about
`0.0001`.

THE CONTROLS: an index is not far from itself unless all its spins are zero, so the diagonal of
the sum stays in the first sum; the choices with a pendant site have functions zero and enter
neither sum; with `s = 0` the statement is the one of root 2475 at the ceiling `0.006084`.

THE FIELD IT WORKS TOWARDS. The second rung of the first premise `ColdSchedule F M b e` of the
end theorem (root 1594) for SU(2): the hypothesis `hrest` of root 2405 in two sums, the pairs of
the other choices with a common link and the variances of the conditional means.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.SecondRungFromNearPairsAndMeans4D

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
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov cenForm_rankOne_sum_eq_wcov
  le_sq_of_le_add_sqrt_mul)
open Aperanton.PairsWithNoCommonLinkPaidByConditionalMeans4D (cenForm_slice_le_near_add_condList)
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinRep)
open Aperanton.VanishingInTheSpinExpansionOfTheLayerOfSU2 (spinRep_apply_of_eq_zero)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ent feat ft ft_mk_true ft_mk_false
  continuous_ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef restCoef_nonneg)
open Aperanton.SecondRungFromTheOtherChoices4D (su2_second_rung_from_tenth_of_other_choices)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. A function of the expansion does not read a link of the spin zero -/

/-- The product of the entries does not change when the member of a link of the spin zero is
changed. -/
theorem ent_update_of_spin_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {J : Link3D M → ℕ}
    {e : Link3D M} (hJ : J e = 0) (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1))
    (A : Link3D M → SU2Group) (x : SU2Group) :
    ent J p (Function.update A e x) = ent J p A := by
  unfold ent
  refine Finset.prod_congr rfl fun e' _ ↦ ?_
  by_cases h : e' = e
  · subst h
    rw [spinRep_apply_of_eq_zero hJ, spinRep_apply_of_eq_zero hJ]
  · rw [Function.update_of_ne h]

/-- The gauge members of the sites act on a slice changed at one link by a change at that
link. -/
theorem gauge3D_update {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (V : Link3D M → SU2Group)
    (e : Link3D M) (x : SU2Group) :
    gauge3D τ (Function.update V e x) =
      Function.update (gauge3D τ V) e (τ e.1 * x * (τ (shiftSite3D e.1 e.2))⁻¹) := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp only [gauge3D, Function.update_self]
  · simp only [gauge3D, Function.update_of_ne h]

theorem feat_update_of_spin_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {J : Link3D M → ℕ}
    {e : Link3D M} (hJ : J e = 0) (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1))
    (V : Link3D M → SU2Group) (x : SU2Group) :
    feat J p (Function.update V e x) = feat J p V := by
  unfold feat
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦
    (congrArg (ent J p) (gauge3D_update τ V e x)).trans
      (ent_update_of_spin_zero hJ p (gauge3D τ V) _))

/-- **A function of the expansion does not read a link where its spin is zero.** -/
theorem ft_update_of_spin_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {N : ℕ} (i : Idx M N)
    {e : Link3D M} (h0 : (i.1 e : ℕ) = 0) (V : Link3D M → SU2Group) (x : SU2Group) :
    ft i (Function.update V e x) = ft i V := by
  obtain ⟨J, p, b⟩ := i
  cases b
  · rw [ft_mk_false, ft_mk_false,
      feat_update_of_spin_zero (J := fun e ↦ ((J e : Fin (N + 1)) : ℕ)) (e := e) h0 p V x]
  · rw [ft_mk_true, ft_mk_true,
      feat_update_of_spin_zero (J := fun e ↦ ((J e : Fin (N + 1)) : ℕ)) (e := e) h0 p V x]

/-! ## Section 2. The step on the other choices of the slice of side four -/

/-- Two indices of the expansion are far: no link holds a spin above zero in both. -/
def farIdx {N : ℕ} (i j : Idx M4 (N + 1)) : Prop :=
  ∀ e : Link3D M4, (i.1 e : ℕ) ≠ 0 → (j.1 e : ℕ) = 0

instance {N : ℕ} (i j : Idx M4 (N + 1)) : Decidable (farIdx i j) :=
  inferInstanceAs (Decidable (∀ e : Link3D M4, (i.1 e : ℕ) ≠ 0 → (j.1 e : ℕ) = 0))

/-- The links where an index of the expansion holds a spin above zero. -/
def suppList {N : ℕ} (i : Idx M4 (N + 1)) : List (Link3D M4) :=
  (Finset.univ : Finset (Link3D M4)).toList.filter fun e ↦ decide ((i.1 e : ℕ) ≠ 0)

theorem spin_ne_zero_of_mem_suppList {N : ℕ} {i : Idx M4 (N + 1)} {e : Link3D M4}
    (h : e ∈ suppList i) : (i.1 e : ℕ) ≠ 0 := by
  unfold suppList at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- **The step on the other choices.** The sum over the pairs of the other choices of the
squares of their covariances is at most the sum over the pairs that are not far plus its own
square root times the sum of the coefficients times the covariances with themselves of the
means over the links of the spins above zero. -/
theorem other_choices_le_near_add_means {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
        wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
      (∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), if farIdx i j then 0 else
        restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2) +
        Real.sqrt (∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2) *
          ∑ i : Idx M4 (N + 1), restCoef β N i *
            wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
              (condList SU2Group (wilsonP χ β) (suppList i) (ft i)) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hpos : ∀ p g, 0 < wilsonP χ β p g := fun _ _ ↦ Real.exp_pos _
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M4 → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have h := cenForm_slice_le_near_add_condList SU2Group hw hpos
    (farIdx (N := N)) (restCoef β N) (restCoef_nonneg hβ N) ft (fun i ↦ continuous_ft i)
    suppList (fun i j hij e he V x ↦
      ft_update_of_spin_zero j (hij e (spin_ne_zero_of_mem_suppList he)) V x)
  rw [cenForm_rankOne_sum_eq_wcov (sliceHaar3D SU2Group M4) hρ (restCoef β N) ft
    (fun i ↦ continuous_ft i)] at h
  exact h

/-! ## Section 3. The second rung from the two sums -/

/-- The condition on the two ceilings in the units of the square of the total. -/
theorem scale_cond {m s q : ℝ} (hms : m + 78 / 1000 * s ≤ (78 / 1000) ^ 2) (hq : 0 ≤ q ^ 4) :
    m * q ^ 4 + 78 / 1000 * q ^ 2 * (s * q ^ 2) ≤ (78 / 1000 * q ^ 2) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hms hq
  calc m * q ^ 4 + 78 / 1000 * q ^ 2 * (s * q ^ 2) = (m + 78 / 1000 * s) * q ^ 4 := by ring
    _ ≤ (78 / 1000) ^ 2 * q ^ 4 := h
    _ = (78 / 1000 * q ^ 2) ^ 2 := by ring

/-- The square of `78/1000` is at most `61/10000`, in the units of the fourth power of the
total. -/
theorem scale_ceiling {q : ℝ} (hq : 0 ≤ q ^ 4) :
    (78 / 1000 * q ^ 2) ^ 2 ≤ 61 / 10000 * q ^ 4 := by
  have h := mul_le_mul_of_nonneg_right (by norm_num : ((78 : ℝ) / 1000) ^ 2 ≤ 61 / 10000) hq
  calc (78 / 1000 * q ^ 2) ^ 2 = (78 / 1000) ^ 2 * q ^ 4 := by ring
    _ ≤ 61 / 10000 * q ^ 4 := h

/-- **The second rung of SU(2) from the start `1/10`, from the pairs of the other choices that
are not far and the conditional means.** -/
theorem su2_second_rung_from_tenth_of_near_and_means {m s : ℝ} (hs : 0 ≤ s)
    (hsc : s ≤ 78 / 1000) (hms : m + 78 / 1000 * s ≤ (78 / 1000) ^ 2)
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
  refine su2_second_rung_from_tenth_of_other_choices fun β h1 h2 N ↦ ?_
  have hβ : 0 ≤ β := le_trans (by norm_num) h1
  have hq4 : 0 ≤ (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 :=
    by positivity
  have hH0 : 0 ≤ ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
      wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (restCoef_nonneg hβ N i) (restCoef_nonneg hβ N j)) (sq_nonneg _)
  have hle := (other_choices_le_near_add_means hβ N).trans
    (add_le_add (hnear β h1 h2 N)
      (mul_le_mul_of_nonneg_left (hmean β h1 h2 N) (Real.sqrt_nonneg _)))
  have hfin := le_sq_of_le_add_sqrt_mul hH0 (mul_nonneg hs (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hsc (sq_nonneg _)) hle (scale_cond hms hq4)
  exact hfin.trans (scale_ceiling hq4)

end

end Aperanton.SecondRungFromNearPairsAndMeans4D
