/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
import Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
import Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
/-!
# A configuration of a block step with small defects is regular, by the volume of small balls

Namespace
`Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a held coarse field `V`. `SmallSite` says
of a coarse site that its plaquettes and framed links are within `η` of the unit, its lines within
`η` of the value of their coarse link, and the frames of its fine sites in their own block within
`η` of the unit. `RegularSite` asks the same and two means: that of the energy of the frames of the
site under its own weight, and that of the distance of a line from the value of its link under the
law of the link. `gibbsMean ν E f` is the mean of `f` under the probability with the weight
`exp (- E)`.

## What it proves

1. `mean_self_le`: THE MEAN OF AN ENERGY UNDER ITS OWN WEIGHT is at most `E₀` less the logarithm of
   the measure of any set on which the energy is at most `E₀`.
2. `mean_frames_le`: for a field that some frames bring within `η` of the unit the mean energy of
   the frames of a coarse site is at most `648 L ^ 4 (m η ^ 2 + 128 + log M)`, for `m ≤ M ^ 2`.
3. `mean_value_le`, `mean_line_le`: the same for the value of a coarse link, with
   `2 a η ^ 2 + 64 + 8 log M`, and for the distance of a line from it.
4. `regularSite_of_small`: SMALL DEFECTS MAKE A REGULAR SITE, with a number `η'` that pays for the
   two means.
5. `smallSite_move`: SMALL DEFECTS STAY SMALL AFTER SMALL MOVES: moves of at most `ρ` of the cells
   of a coarse site and of the frames of its next ones add at most `(L + 4) ρ`.

## The proof

The weight is at least `exp (- E₀)` on the set where the energy is at most `E₀`, and the inequality
of Gibbs turns a lower bound of its integral into an upper bound of the mean energy. The set is a
product of balls round the frames, or the ball round the value, and the Haar measure of a ball of
the squared radius `32 / M ^ 2` is at least `M ^ (-8)`.

## The row

The gap of the potential is stated at regular configurations, with means that are integrals. This
module gives them from the configuration alone, so that a clean set can be a set of cells near a
reference.

## The constants at the values the hypotheses force

`η' ^ 2` of the order `L ^ 4 log M / m` and `log M / a`, plus the defects. AGAINST THE QUANTITY IT
STANDS BESIDE: the gap asks `η'` below a power of `1 / L`, so the sharpnesses have to be above a
power of the side; the sharpness and the side are otherwise free.

## The controls

A configuration that does not move: its defects stay. The forged claim lets the cells move and keeps
the defects: from a configuration without any defect a move of one held frame makes one.

## The field it works towards

The gap of the potential on a set of clean cells at every outside, which the exchange of outsides at
every level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`weight_ge`; `mean_self_le`; `neg_log_smallBall_le`; `sharp_mul_radius_le`;
`norm_framedLink_sub_le`; `mean_frames_le`; `valueEnergy_eq`; `mean_value_le`; `mean_line_le`;
`SmallSite`; `regularSite_of_small`; `dev_move_le`; `smallSite_move`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every coarse
field; positive sharpnesses of at most `M ^ 2` for a natural number `M`.
-/

set_option autoImplicit false

namespace Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linkLaw coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg integrable_cont)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat smallBall smallBall_ge smallBall_pos card_cubeLinks_le_side)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
  (nearSet mem_nearSet_iff norm_sub_le_of_near measurableSet_nearSet measure_nearSet near_mass_eq
    measurableSet_near norm_mul_sub_le norm_inv_sub_eq norm_axisHol_sub_le)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  midBlock near_place)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The mean of an energy under its own weight, from the volume where it is small -/

section Volume

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {E : S → ℝ}

/-- The integral of a weight is at least its value at the energy `E₀` times the measure of any set
on which the energy is at most `E₀`. -/
theorem weight_ge (hE : Continuous E) {s : Set S} (hs : MeasurableSet s) {E₀ : ℝ}
    (h : ∀ x ∈ s, E x ≤ E₀) : Real.exp (-E₀) * ν.real s ≤ ∫ y, Real.exp (-E y) ∂ν := by
  have h1 : ∫ y, s.indicator (fun _ ↦ Real.exp (-E₀)) y ∂ν = Real.exp (-E₀) * ν.real s := by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]
  rw [← h1]
  refine integral_mono ((integrable_const _).indicator hs)
    (integrable_cont (continuous_weight hE)) fun y ↦ ?_
  change s.indicator (fun _ ↦ Real.exp (-E₀)) y ≤ Real.exp (-E y)
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]
    exact Real.exp_le_exp.mpr (neg_le_neg (h y hy))
  · rw [Set.indicator_of_notMem hy]
    exact (Real.exp_pos _).le

/-- **THE MEAN OF AN ENERGY UNDER ITS OWN WEIGHT** is at most `E₀` less the logarithm of the measure
of a set on which the energy is at most `E₀`. -/
theorem mean_self_le (hE : Continuous E) {s : Set S} (hs : MeasurableSet s) {E₀ : ℝ}
    (h : ∀ x ∈ s, E x ≤ E₀) (hv : 0 < ν.real s) :
    gibbsMean ν E E ≤ E₀ - Real.log (ν.real s) := by
  have h1 := gibbsMean_self_le (ν := ν) hE (mul_pos (Real.exp_pos (-E₀)) hv) (weight_ge hE hs h)
  rw [Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp] at h1
  linarith only [h1]

end Volume

/-- The logarithm of the measure of the elements of SU(2) whose squared distance from a given one is
at most `32 / M ^ 2`. -/
theorem neg_log_smallBall_le {M : ℕ} (hM : 0 < M) :
    -Real.log (smallBall (32 / (M : ℝ) ^ 2)) ≤ 8 * Real.log M := by
  have M0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : 16 < 32 / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 M0.ne')]
    norm_num
  have h2 := Real.log_le_log (inv_pos.mpr (pow_pos M0 8)) (smallBall_ge hM h1)
  rw [Real.log_inv, Real.log_pow] at h2
  push_cast at h2
  linarith only [h2]

/-- The radius of the balls against a sharpness of at most `M ^ 2`. -/
theorem sharp_mul_radius_le {m : ℝ} {M : ℕ} (hM : 0 < M) (hmM : m ≤ (M : ℝ) ^ 2) :
    m * (32 / (M : ℝ) ^ 2) ≤ 32 := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hM) 2
  have h1 := mul_le_mul_of_nonneg_right hmM (div_pos (by norm_num : (0 : ℝ) < 32) M0).le
  rwa [mul_div_cancel₀ _ M0.ne'] at h1

/-! ## 2. The frames of a coarse site at a configuration with small framed links -/

section Frames

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] in
/-- A framed link moves by at most the moves of its link and of its two frames. -/
theorem norm_framedLink_sub_le (U U' : Link4D Nf → SU2Group) (q q' : Site4D Nf → SU2Group)
    (e : Link4D Nf) : ‖quat (framedLink U' q' e) - quat (framedLink U q e)‖ ≤
      ‖quat (q' e.1) - quat (q e.1)‖ + ‖quat (U' e) - quat (U e)‖ +
        ‖quat (q' (shiftSite4D e.1 e.2)) - quat (q (shiftSite4D e.1 e.2))‖ := by
  have h1 := norm_mul_sub_le ((q' e.1)⁻¹ * U' e) (q' (shiftSite4D e.1 e.2)) ((q e.1)⁻¹ * U e)
    (q (shiftSite4D e.1 e.2))
  have h2 := norm_mul_sub_le (q' e.1)⁻¹ (U' e) (q e.1)⁻¹ (U e)
  rw [norm_inv_sub_eq] at h2
  exact h1.trans (by linarith only [h2])

/-- **THE MEAN ENERGY OF THE FRAMES OF A COARSE SITE UNDER THEIR OWN WEIGHT**, at a field for which
some frames put all framed links of the cube within `η` of the unit: at most `648 L ^ 4` times
`m η ^ 2 + 128 + log M`, for a sharpness `m ≤ M ^ 2`. -/
theorem mean_frames_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) {m : ℝ}
    (hm : 0 ≤ m) {M : ℕ} (hM : 0 < M) (hmM : m ≤ (M : ℝ) ^ 2) (y : Site4D Nc)
    (U : Link4D Nf → SU2Group) (q₀ : Site4D Nf → SU2Group) {η : ℝ}
    (h : ∀ e ∈ cubeLinks L y, ‖quat (framedLink U q₀ e) - 1‖ ≤ η) :
    gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y) U q)
      (fun q ↦ m * siteEnergy χ (cubeLinks L y) U q) ≤
        648 * L ^ 4 * (m * η ^ 2 + 128 + Real.log M) := by
  classical
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 32 / (M : ℝ) ^ 2 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    have := zero_lt_one.trans_le M1
    positivity
  have hmε : m * ε ≤ 32 := by
    rw [hε]
    exact sharp_mul_radius_le hM hmM
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Site4D Nf), Q = nearFine L y := ⟨_, rfl⟩
  have hQc : (Q.card : ℝ) ≤ 81 * (L : ℝ) ^ 4 := by
    rw [hQ]
    exact card_nearFine_le hL hNf y
  have hD : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 324 * (L : ℝ) ^ 4 := by
    have h2 := card_cubeLinks_le_side hL hNf h4 y
    have h3 : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 4 * (3 * L) ^ 4 := by
      exact_mod_cast h2
    exact h3.trans (le_of_eq (by ring))
  have hE : Continuous fun q : Site4D Nf → SU2Group ↦ m * siteEnergy χ (cubeLinks L y) U q :=
    continuous_const.mul (continuous_siteEnergy _ U)
  have h1 : ∀ q ∈ {x : Site4D Nf → SU2Group | ∀ i ∈ Q, x i ∈ nearSet ε (q₀ i)},
      m * siteEnergy χ (cubeLinks L y) U q ≤ 648 * L ^ 4 * (m * η ^ 2 + 128) := fun q hq ↦ by
    have h2 : ∀ e ∈ cubeLinks L y,
        ‖quat (framedLink U q e) - 1‖ ^ 2 ≤ 2 * η ^ 2 + 8 * ε := fun e he ↦ by
      obtain ⟨k1, k2⟩ : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) :=
        (Finset.mem_filter.mp he).2
      have j1 := norm_sub_le_of_near (hq e.1 (by
        rw [hQ]
        exact mem_nearFine.mpr k1))
      have j2 := norm_sub_le_of_near (hq (shiftSite4D e.1 e.2) (by
        rw [hQ]
        exact mem_nearFine.mpr k2))
      have j3 := norm_framedLink_sub_le U U q₀ q e
      rw [sub_self, norm_zero, add_zero] at j3
      have j4 : ‖quat (framedLink U q e) - 1‖ ≤ η + 2 * √ε := by
        have e1 : quat (framedLink U q e) - 1 = quat (framedLink U q₀ e) - 1 +
          (quat (framedLink U q e) - quat (framedLink U q₀ e)) := by abel
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        linarith only [j1, j2, j3, h e he]
      have j5 := pow_le_pow_left₀ (norm_nonneg _) j4 2
      have j6 := Real.sq_sqrt ε0.le
      have j7 := sq_nonneg (η - 2 * √ε)
      linarith only [j5, j6, j7]
    have h3 : siteEnergy χ (cubeLinks L y) U q ≤
        (cubeLinks L y : Finset (Link4D Nf)).card * (2 * η ^ 2 + 8 * ε) := by
      rw [siteEnergy_eq_sum]
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have h5 := mul_le_mul_of_nonneg_left h3 hm
    have h6 : 0 ≤ 2 * (m * η ^ 2) + 256 := by positivity
    have h7 : m * (2 * η ^ 2 + 8 * ε) ≤ 2 * (m * η ^ 2) + 256 := by linarith only [hmε]
    have h8 := mul_le_mul_of_nonneg_left h7
      (Nat.cast_nonneg (cubeLinks L y : Finset (Link4D Nf)).card : (0 : ℝ) ≤ _)
    have h9 := mul_le_mul_of_nonneg_right hD h6
    linarith only [h5, h8, h9]
  have hv : (siteHaar Nf).real {x : Site4D Nf → SU2Group | ∀ i ∈ Q, x i ∈ nearSet ε (q₀ i)} =
      smallBall ε ^ Q.card := near_mass_eq Q q₀ ε
  have h2 := mean_self_le (ν := siteHaar Nf) hE (measurableSet_near Q q₀ ε) h1 (by
    rw [hv]
    exact pow_pos (smallBall_pos ε0) _)
  rw [hv, Real.log_pow] at h2
  have h3 := neg_log_smallBall_le hM
  rw [← hε] at h3
  have h4' := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ _)
  have h5 : 0 ≤ 8 * Real.log M := mul_nonneg (by norm_num) (Real.log_nonneg M1)
  have h6 := mul_le_mul_of_nonneg_right hQc h5
  linarith only [h2, h4', h6]

end Frames

/-! ## 3. The value of a coarse link at a configuration with small lines -/

section Value

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nc μ)] in
/-- The energy of a value is the sharpness times the mean square of its distances from the lines. -/
theorem valueEnergy_eq (a : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (u : SU2Group) :
    valueEnergy a L (blockWeight L) U r ℓ u = a * ∑ z ∈ starts (blockWeight L) ℓ,
      blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖ ^ 2 := by
  rw [Finset.mul_sum]
  change ∑ z ∈ starts (blockWeight L) ℓ,
    a * blockWeight L ℓ z * ‖quat (u⁻¹ * framedLine L U r ℓ z) - 1‖ ^ 2 = _
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [norm_quat_inv_mul_sub_one, mul_assoc]

/-- **THE MEAN ENERGY OF THE VALUE OF A COARSE LINK UNDER ITS OWN WEIGHT**, at a configuration whose
lines are within `η` of one element: at most `2 a η ^ 2 + 64 + 8 log M`, for a sharpness
`a ≤ M ^ 2`. -/
theorem mean_value_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {a : ℝ} (ha : 0 ≤ a) {M : ℕ}
    (hM : 0 < M) (haM : a ≤ (M : ℝ) ^ 2) {U : Link4D Nf → SU2Group}
    {r : Site4D Nc × Site4D Nf → SU2Group} {ℓ : Link4D Nc} {v : SU2Group} {η : ℝ}
    (h : ∀ z ∈ starts (blockWeight L) ℓ, ‖quat (framedLine L U r ℓ z) - quat v‖ ≤ η) :
    gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (valueEnergy a L (blockWeight L) U r ℓ) ≤ 2 * (a * η ^ 2) + 64 + 8 * Real.log M := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 32 / (M : ℝ) ^ 2 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    have : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    positivity
  have haε : a * ε ≤ 32 := by
    rw [hε]
    exact sharp_mul_radius_le hM haM
  have w1 : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ (z : Site4D Nf) = 1 :=
    sum_starts_weight hL hNf _
  have h1 : ∀ u ∈ nearSet ε v, valueEnergy a L (blockWeight L) U r ℓ u ≤
      2 * (a * η ^ 2) + 64 := fun u hu ↦ by
    have j1 := norm_sub_le_of_near hu
    have h2 : ∑ z ∈ starts (blockWeight L) ℓ,
        blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖ ^ 2 ≤
          ∑ z ∈ (starts (blockWeight L) ℓ : Finset (Site4D Nf)),
            blockWeight L ℓ z * (2 * η ^ 2 + 2 * ε) :=
      Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (by
        have j2 : ‖quat (framedLine L U r ℓ z) - quat u‖ ≤ η + √ε := by
          have e1 : quat (framedLine L U r ℓ z) - quat u =
              quat (framedLine L U r ℓ z) - quat v - (quat u - quat v) := by abel
          rw [e1]
          refine (norm_sub_le _ _).trans ?_
          linarith only [j1, h z hz]
        have j3 := pow_le_pow_left₀ (norm_nonneg _) j2 2
        have j4 := Real.sq_sqrt ε0.le
        have j5 := sq_nonneg (η - √ε)
        linarith only [j3, j4, j5]) (blockWeight_nonneg L _ z)
    rw [← Finset.sum_mul, w1, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 ha
    rw [valueEnergy_eq]
    linarith only [h3, haε]
  have h2 := mean_self_le (ν := probHaar SU2Group)
    (continuous_valueEnergy a L (blockWeight L) U r ℓ) (measurableSet_nearSet ε v) h1 (by
      rw [measure_nearSet]
      exact smallBall_pos ε0)
  rw [measure_nearSet] at h2
  have h3 := neg_log_smallBall_le hM
  rw [← hε] at h3
  linarith only [h2, h3]

/-- **THE MEAN DISTANCE OF A LINE FROM THE VALUE OF ITS COARSE LINK** under the law of the link: at
most `2 η` and the root of the mean energy of the value over the sharpness. -/
theorem mean_line_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {a : ℝ} (ha : 0 < a)
    {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group} {ℓ : Link4D Nc}
    {v : SU2Group} {η B : ℝ}
    (h : ∀ z ∈ starts (blockWeight L) ℓ, ‖quat (framedLine L U r ℓ z) - quat v‖ ≤ η)
    (hB : gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (valueEnergy a L (blockWeight L) U r ℓ) ≤ B) {W : SU2Group} (hW : ‖quat W - quat v‖ ≤ η) :
    gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (fun u ↦ ‖quat W - quat u‖) ≤ 2 * η + √(B / a) := by
  have w1 : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ (z : Site4D Nf) = 1 :=
    sum_starts_weight hL hNf _
  have hE := continuous_valueEnergy a L (blockWeight L) U r ℓ
  obtain ⟨g, hg⟩ : ∃ g : SU2Group → ℝ, ∀ u, g u = ∑ z ∈ starts (blockWeight L) ℓ,
      blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖ := ⟨_, fun _ ↦ rfl⟩
  have gc : Continuous g := by
    have e : g = fun u ↦ ∑ z ∈ starts (blockWeight L) ℓ,
        blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖ := funext hg
    rw [e]
    exact continuous_finsetSum _ fun z _ ↦
      continuous_const.mul (continuous_const.sub continuous_quat).norm
  have h1 : ∀ u, ‖quat W - quat u‖ ≤ 2 * η + g u := fun u ↦ by
    have h2 : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ (z : Site4D Nf) *
        ‖quat W - quat u‖ ≤ ∑ z ∈ starts (blockWeight L) ℓ, (blockWeight L ℓ z * (2 * η) +
          blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖) :=
      Finset.sum_le_sum fun z hz ↦ by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (blockWeight_nonneg L _ z)
        have e1 : quat W - quat u = quat W - quat v - (quat (framedLine L U r ℓ z) - quat v) +
          (quat (framedLine L U r ℓ z) - quat u) := by abel
        have j1 := norm_add_le (quat W - quat v - (quat (framedLine L U r ℓ z) - quat v))
          (quat (framedLine L U r ℓ z) - quat u)
        have j2 := norm_sub_le (quat W - quat v) (quat (framedLine L U r ℓ z) - quat v)
        rw [e1]
        linarith only [j1, j2, hW, h z hz]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, w1, one_mul, one_mul,
      ← hg] at h2
    exact h2
  have h2 : ∀ u, a * g u ^ 2 ≤ valueEnergy a L (blockWeight L) U r ℓ u := fun u ↦ by
    have j1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (starts (blockWeight L) ℓ : Finset (Site4D Nf)) (r := fun z ↦
        blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖)
      (f := fun z ↦ blockWeight L ℓ z) (g := fun z ↦
        blockWeight L ℓ z * ‖quat (framedLine L U r ℓ z) - quat u‖ ^ 2)
      (fun z _ ↦ blockWeight_nonneg L _ z)
      (fun z _ ↦ mul_nonneg (blockWeight_nonneg L _ z) (sq_nonneg _)) fun z _ ↦
        le_of_eq (by ring)
    rw [w1, one_mul, ← hg] at j1
    rw [valueEnergy_eq]
    exact mul_le_mul_of_nonneg_left j1 ha.le
  have g2 : Continuous fun u ↦ g u ^ 2 := gc.pow 2
  have h3 : a * gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (fun u ↦ g u ^ 2) ≤ B := by
    rw [← gibbsMean_const_mul]
    exact (gibbsMean_mono hE (continuous_const.mul g2) hE h2).trans hB
  have h5 : gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ) g ≤
      √(B / a) := by
    refine Real.le_sqrt_of_sq_le ((sq_gibbsMean_le hE gc).trans ?_)
    rw [le_div_iff₀ ha]
    linarith only [h3]
  have c1 : Continuous fun _ : SU2Group ↦ 2 * η := continuous_const
  have h6 := gibbsMean_mono (ν := probHaar SU2Group) hE
    (continuous_const.sub continuous_quat).norm (c1.add gc) h1
  have h7 : gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (fun u ↦ 2 * η + g u) = 2 * η +
        gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ) g := by
    rw [gibbsMean_add hE c1 gc, gibbsMean_const hE]
  have h8 : gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (fun u ↦ ‖quat W - quat u‖) ≤ gibbsMean (probHaar SU2Group)
        (valueEnergy a L (blockWeight L) U r ℓ) fun u ↦ 2 * η + g u := h6
  rw [h7] at h8
  linarith only [h8, h5]

end Value

/-! ## 4. A configuration with small defects is regular, and stays so after small moves -/

section Small

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **A COARSE SITE WITH SMALL DEFECTS**: the part of the demands on a regular coarse site that
reads the configuration alone, without a mean. -/
structure SmallSite (L : ℕ) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (η : ℝ) (y : Site4D Nc) : Prop where
  plaqs : ∀ p ∈ sitePlaqs L y, ‖quat (plaquetteHolonomy4D U p) - 1‖ ≤ η
  framed : ∀ e ∈ cubeLinks L y, ‖quat (framedLink U (framesAt r y) e) - 1‖ ≤ η
  value : ∀ ν, ∀ b ∈ midBlock L,
    ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) b)) - quat (V (y, ν))‖ ≤ η
  own : ∀ z, (coarseOf L z : Site4D Nc) = y → ‖quat (r (y, z)) - 1‖ ≤ η

variable {L : ℕ} {V : Link4D Nc → SU2Group} {U U' : Link4D Nf → SU2Group}
  {r r' : Site4D Nc × Site4D Nf → SU2Group} {η : ℝ} {y : Site4D Nc}

/-- **SMALL DEFECTS MAKE A REGULAR SITE.** The two mean energies are bounded by the volume of small
balls round the configuration. -/
theorem regularSite_of_small (hs : SmallSite L V U r η y) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (hmM : m ≤ (M : ℝ) ^ 2) (haM : a ≤ (M : ℝ) ^ 2) {η' : ℝ} (hη : η ≤ η')
    (h1 : 648 * L ^ 4 * (m * η ^ 2 + 128 + Real.log M) ≤ m * η' ^ 2)
    (h2 : 2 * η + √((2 * (a * η ^ 2) + 64 + 8 * Real.log M) / a) ≤ η') :
    RegularSite L m a V U r η' y where
  plaqs p hp := (hs.plaqs p hp).trans hη
  framed e he := (hs.framed e he).trans hη
  mean := by
    have h3 := (mean_frames_le hL hNf h4 hm.le hM hmM y U (framesAt r y) hs.framed).trans h1
    rw [gibbsMean_const_mul] at h3
    exact le_of_mul_le_mul_left h3 hm
  value ν b hb := (hs.value ν b hb).trans hη
  lineMean ν b hb := by
    have h3 : ∀ z ∈ starts (blockWeight L) ((y, ν) : Link4D Nc),
        ‖quat (framedLine L U r (y, ν) z) - quat (V (y, ν))‖ ≤ η := fun z hz ↦ by
      obtain ⟨b', hb', rfl⟩ := exists_start hL hNf hz
      exact hs.value ν b' hb'
    exact (mean_line_le hL hNf ha h3 (mean_value_le hL hNf ha.le hM haM h3)
      (hs.value ν b hb)).trans h2
  own z hz := (hs.own z hz).trans hη

theorem dev_move_le {g g' : SU2Group} {η c : ℝ} (h : ‖quat g - 1‖ ≤ η)
    (h' : ‖quat g' - quat g‖ ≤ c) : ‖quat g' - 1‖ ≤ η + c := by
  have e : quat g' - 1 = quat g - 1 + (quat g' - quat g) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h h')

/-- **SMALL DEFECTS STAY SMALL AFTER SMALL MOVES.** If the links of the cube of `y`, its frames
there and the frames of the next coarse sites move by at most `ρ`, then the defects grow by at most
`(L + 4) ρ`. -/
theorem smallSite_move (hs : SmallSite L V U r η y) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hU : ∀ e ∈ cubeLinks L y, ‖quat (U' e) - quat (U e)‖ ≤ ρ)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ ρ)
    (hr' : ∀ ν z, NearBlock L (shiftSite4D y ν) z →
      ‖quat (r' (shiftSite4D y ν, z)) - quat (r (shiftSite4D y ν, z))‖ ≤ ρ) :
    SmallSite L V U' r' (η + (L + 4) * ρ) y := by
  classical
  have L0 : 0 ≤ (L : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg L) hρ
  refine ⟨fun p hp ↦ ?_, fun e he ↦ ?_, fun ν b hb ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨p1, p2, p3, p4⟩ := sitePlaqs_links hL hNf h4 hp
    have h1 : ‖quat (plaquetteHolonomy4D U' p) - quat (plaquetteHolonomy4D U p)‖ ≤ 4 * ρ := by
      have k1 := norm_mul_sub_le (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹) (U' (p.1, p.2.1.2))⁻¹
        (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹) (U (p.1, p.2.1.2))⁻¹
      have k2 := norm_mul_sub_le (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
        (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
      have k3 := norm_mul_sub_le (U' (p.1, p.2.1.1)) (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U (p.1, p.2.1.1)) (U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      rw [norm_inv_sub_eq] at k1 k2
      exact k1.trans (by linarith only [k2, k3, hU _ p1, hU _ p2, hU _ p3, hU _ p4])
    exact (dev_move_le (hs.plaqs p hp) h1).trans (by linarith only [L0])
  · obtain ⟨k1, k2⟩ : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) :=
      (Finset.mem_filter.mp he).2
    have h1 := norm_framedLink_sub_le U U' (framesAt r y) (framesAt r' y) e
    have j1 : ‖quat (framesAt r' y e.1) - quat (framesAt r y e.1)‖ ≤ ρ := hr _ k1
    have j2 : ‖quat (framesAt r' y (shiftSite4D e.1 e.2)) -
      quat (framesAt r y (shiftSite4D e.1 e.2))‖ ≤ ρ := hr _ k2
    exact (dev_move_le (hs.framed e he)
      (h1.trans (by linarith only [j1, j2, hU e he] : _ ≤ 3 * ρ))).trans
        (by linarith only [L0, hρ])
  · have hb' := (own_room hb).1
    have j1 := hr (pt (cubeBase L y) b) (near_place hL hNf y hb')
    have j2 := norm_axisHol_sub_le (U := U) (U' := U') (z := pt (cubeBase L y) b) (ν := ν) L
      fun i hi ↦ hU _ (line_links hL hNf h4 y ν hb hi)
    have j3 := hr' ν (along (pt (cubeBase L y) b) ν L) (by
      rw [line_end hNf y ν b]
      exact near_place hL hNf (shiftSite4D y ν) hb')
    have k1 := norm_mul_sub_le
      ((r' (y, pt (cubeBase L y) b))⁻¹ * axisHol U' (pt (cubeBase L y) b) ν L)
      (r' (shiftSite4D y ν, along (pt (cubeBase L y) b) ν L))
      ((r (y, pt (cubeBase L y) b))⁻¹ * axisHol U (pt (cubeBase L y) b) ν L)
      (r (shiftSite4D y ν, along (pt (cubeBase L y) b) ν L))
    have k2 := norm_mul_sub_le (r' (y, pt (cubeBase L y) b))⁻¹
      (axisHol U' (pt (cubeBase L y) b) ν L) (r (y, pt (cubeBase L y) b))⁻¹
      (axisHol U (pt (cubeBase L y) b) ν L)
    rw [norm_inv_sub_eq] at k2
    have h1 : ‖quat (framedLine L U' r' (y, ν) (pt (cubeBase L y) b)) -
        quat (framedLine L U r (y, ν) (pt (cubeBase L y) b))‖ ≤ (L + 2) * ρ :=
      k1.trans (by linarith only [k2, j1, j2, j3])
    have e1 : quat (framedLine L U' r' (y, ν) (pt (cubeBase L y) b)) - quat (V (y, ν)) =
        quat (framedLine L U r (y, ν) (pt (cubeBase L y) b)) - quat (V (y, ν)) +
          (quat (framedLine L U' r' (y, ν) (pt (cubeBase L y) b)) -
            quat (framedLine L U r (y, ν) (pt (cubeBase L y) b))) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith only [hs.value ν b hb, h1, hρ]
  · have h1 := hr z (by
      rw [← hz]
      exact own_near z)
    exact (dev_move_le (hs.own z hz) h1).trans (by linarith only [L0, hρ])

end Small

end

end Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
