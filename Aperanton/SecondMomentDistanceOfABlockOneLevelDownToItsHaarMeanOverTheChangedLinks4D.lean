/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
import Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D

/-!
# The second-moment distance of a block one level down to its Haar mean over the changed links

Namespace `Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D`.

## What it proves

`levelMean`, `levelStep`, `towerBlock` are the letters of root 2589 (the mean of a level of a
ladder of block steps, the mean of one block step at the weight of the level above, the blocks
of a function of the finest field). `‖f‖_k` is the root of the mean of `f²` at the level `k`.
`RelativeW` (root 2624) is the relative mixing of a step; `regionCondExpect G s 0 S` (root 661
at the coupling zero) is the Haar mean over the links of a set `S`.

1. THE MEAN OF A LEVEL. `levelMean_mono` (monotone on continuous functions);
   `levelMean_mul_le_sqrt` (the mean of a product is at most the product of the two roots);
   `sqrt_levelMean_sq_add_le` (`‖f + g‖_k ≤ ‖f‖_k + ‖g‖_k`); `levelMean_sq_levelStep_le` (for
   `j < r` the mean of one step does not raise the second moment:
   `‖levelStep j X‖_j ≤ ‖X‖_(j+1)` in squares).
2. ONE STEP. For `j < r`, continuous `A`, `P` of the field of the level `j + 1` with
   `|P| ≤ CP`, a continuous `P'` of the field of the level `j` with `|P'| ≤ CP`, a number
   `c ≥ 0` and a measurable set `E` of fields of the level `j` off which
   `|P' - levelStep j P| ≤ c · levelStep j |P|`
   (`sqrt_levelMean_sq_levelStep_sub_le_of_relative_off_exception`):
   `‖levelStep j A - P'‖_j ≤ ‖A - P‖_(j+1) + c ‖P‖_(j+1) + 2 CP √w`, `w` the weight of `E` under
   the mean of the level `j`; and (`sqrt_levelMean_sq_le_of_relative_off_exception`)
   `‖P'‖_j ≤ (1 + c) ‖P‖_(j+1) + 2 CP √w`.
3. THE BLOCKS (`sqrt_levelMean_sq_towerBlock_sub_le_of_relative_off_exception`). For a
   continuous `H` of the finest field with its blocks `B_k`:
   `‖B_j - P'‖_j ≤ (1 + c) ‖B_(j+1) - P‖_(j+1) + c ‖B_(j+1)‖_(j+1) + 2 CP √w`.
4. THE HAAR MEANS OVER THE CHANGED LINKS. With `P'` the Haar mean over a set `S` of links of
   the level `j` of `levelStep j P` and `c = exp (2 δ) - 1`, where the step has `RelativeW`
   with the number `δ ≥ 0` off `E`: FAR: `P` reads the tree gauge on a region `Λ_F`, the
   mixing is for `Λ_F` and the non-tree links of a region `Λ_T`, the two sites of every link
   of `S` lie in a set disjoint from `Λ_T`; INSIDE: `P` is constant along the links of a set
   `T`, the mixing is for `Λ_F` and `T`, the two sites of every link of `S` lie in `Λ_F`.
   In both (`sqrt_levelMean_sq_farMean_le`, `sqrt_levelMean_sq_insideMean_le`):
   `‖P'‖_j ≤ exp (2 δ) ‖P‖_(j+1) + 2 CP √w`, and for the blocks
   (`sqrt_levelMean_sq_towerBlock_sub_farMean_le`,
   `sqrt_levelMean_sq_towerBlock_sub_insideMean_le`):
   `‖B_j - P'‖_j ≤ exp (2 δ) ‖B_(j+1) - P‖_(j+1) + (exp (2 δ) - 1) ‖B_(j+1)‖_(j+1) + 2 CP √w`.
5. THE HAAR MEAN ONE LEVEL DOWN. `continuous_haarMean_levelStep`, `abs_haarMean_levelStep_le`
   (continuous, bounded by `CP`); `haarMean_levelStep_gauge_inv` (for a gauge-invariant `P` it
   is gauge-invariant); `haarMean_levelStep_readsTreeGaugeOn` (for a gauge-invariant `P` it
   reads the tree gauge, for the step one level down, on every set of blocks that holds the
   blocks of the links off `S`).

## The row in the library

Root 2629 bounds the covariance of a level with the distances in the mean of the two blocks to
a function of a region and to a function off a set; root 2638 with the distances in the second
moment, and no sup bound of a block. Root 2637 holds, at one coarse field where the step has
the relative mixing, the distance of the mean of one step to its Haar mean over the changed
links relative to the mean of the absolute value. This text carries that pointwise statement
to the second moments under the law of the level, with the fields where the mixing fails
charged by their weight, and states it for the blocks: the distance at the level `j` from the
distance at the level `j + 1`, the second moment of the block at the level `j + 1`, and the
weight of the exceptional set. For Wilson's weight and SU(2), `integrated_change` and
`wilson_erase` of root 1704 hold the mean square of the erasure of the inside under the
retained law at the first block level.

## The constants at the values the hypotheses force

With `δ ≤ 1/2`: `exp (2 δ) ≤ 1 + 4 δ`. Statement 4 reads `d_j ≤ exp (2 δ_j) d_(j+1) +
(exp (2 δ_j) - 1) b_(j+1) + 2 CP √w_j` for the distances `d`, the second moments `b` of the
blocks and the weights `w`; from `d_r = 0` (the function itself at the finest level) the
distance at the level `j` is a sum over the levels `k` from `j` to `r - 1` of
`(exp (2 δ_k) - 1) b_(k+1) + 2 CP √w_k`, each with the product of `exp (2 δ_i)` over
`j ≤ i < k` in front. The sup bound `CP` stands in the term of the exceptional set alone.

## The controls

`c = 0`, `E` empty, `P' = levelStep j P`: statement 2 reads `‖levelStep j A - levelStep j P‖_j
≤ ‖A - P‖_(j+1)`, the contraction of one step. `P = A`: the distance of `levelStep j A` to
`P'` is at most `c ‖A‖_(j+1) + 2 CP √w`. `E` the whole space of fields: `w = 1` and the bound
is at least `2 CP`, above the distance of two functions bounded by `CP`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374): by roots 2511 and 2589 the moments
of the annulus mean are sums over the levels of the covariances `levelCov` of the cell field
and a function of the outside, and roots 2629, 2638 bound the covariance of a level by the
relative mixing of its step, the weight of an exceptional set, and the distances of the two
blocks of the level to a function of a region and to a function off a set. Statement 4 gives
those two distances at every level from the level above, with statement 5 for the readings of
the two Haar means in the step below.

## Domain of the theorems

Every compact group with a continuous class function, every ladder of block steps, every level
below the top; the Haar means: every set of links of the level, every sharpness.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D

open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.RegionConditionalExpectation4D (regionCondExpect continuous_regionCondExpect
  abs_regionCondExpect_le)
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelStep_add levelMean_add levelMean_const_mul levelMean_nonneg)
open Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
  (abs_weightCondFluctExpect_le_of_abs_le)
open Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D
  (abs_insideMean_weightCondFluctExpect_sub_le abs_farMean_weightCondFluctExpect_sub_le
  weightCondFluctExpect_gaugeTransform regionCondExpect_gauge_inv
  regionCondExpect_readsTreeGaugeOn)

/-! ## Section 1. Rules of numbers and of a mean under a density -/

/-- From `x ≤ c² a + C² w` with `a, w, c, C ≥ 0`: `√x ≤ c √a + C √w`. -/
private lemma sqrt_le_mul_sqrt_add_mul_sqrt {a w c C x : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hx : x ≤ c ^ 2 * a + C ^ 2 * w) :
    Real.sqrt x ≤ c * Real.sqrt a + C * Real.sqrt w := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))
    (mul_nonneg hC (Real.sqrt_nonneg _)), ?_⟩
  have e : (c * Real.sqrt a + C * Real.sqrt w) ^ 2 =
      c ^ 2 * Real.sqrt a ^ 2 + C ^ 2 * Real.sqrt w ^ 2 +
        2 * (c * Real.sqrt a) * (C * Real.sqrt w) := by ring
  rw [e, Real.sq_sqrt ha, Real.sq_sqrt hw]
  have hcross : 0 ≤ 2 * (c * Real.sqrt a) * (C * Real.sqrt w) :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hc (Real.sqrt_nonneg _)))
      (mul_nonneg hC (Real.sqrt_nonneg _))
  linarith

/-- For a density `D ≥ 0` and `g ≤ p + B 1_E` at every point: the mean of `g` under `D` is at
    most the mean of `p` plus `B` times the weight of `E`. -/
private lemma density_mean_le_of_le_add_indicator {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {D g p : α → ℝ} {E : Set α} {B : ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : Integrable D ν) (hDg : Integrable (fun x ↦ D x * g x) ν)
    (hDp : Integrable (fun x ↦ D x * p x) ν) (hE : MeasurableSet E)
    (h : ∀ x, g x ≤ p x + B * E.indicator (fun _ ↦ (1 : ℝ)) x) :
    (∫ x, D x * g x ∂ν) / (∫ x, D x ∂ν) ≤
      (∫ x, D x * p x ∂ν) / (∫ x, D x ∂ν) +
        B * ((∫ x, D x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν) / ∫ x, D x ∂ν) := by
  have hZ0 : 0 ≤ ∫ x, D x ∂ν := integral_nonneg hD0
  have hI : Integrable (fun x ↦ D x * E.indicator (fun _ ↦ (1 : ℝ)) x) ν := by
    have e : (fun x ↦ D x * E.indicator (fun _ ↦ (1 : ℝ)) x) = E.indicator D := by
      funext x
      by_cases hx : x ∈ E
      · simp only [Set.indicator_of_mem hx, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    rw [e]
    exact hD.indicator hE
  have hpt : ∀ x, D x * g x ≤
      D x * p x + B * (D x * E.indicator (fun _ ↦ (1 : ℝ)) x) := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (h x) (hD0 x)
    have e : D x * (p x + B * E.indicator (fun _ ↦ (1 : ℝ)) x) =
        D x * p x + B * (D x * E.indicator (fun _ ↦ (1 : ℝ)) x) := by ring
    rw [e] at h1
    exact h1
  have h1 : ∫ x, D x * g x ∂ν ≤
      ∫ x, D x * p x ∂ν + B * ∫ x, D x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
    have hb : ∫ x, D x * g x ∂ν ≤
        ∫ x, (D x * p x + B * (D x * E.indicator (fun _ ↦ (1 : ℝ)) x)) ∂ν :=
      integral_mono hDg (hDp.add (hI.const_mul B)) hpt
    rw [integral_add hDp (hI.const_mul B), integral_const_mul] at hb
    exact hb
  have h2 := div_le_div_of_nonneg_right h1 hZ0
  rw [add_div, mul_div_assoc] at h2
  exact h2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The mean of a level -/

/-- **(1) `levelMean_mono`.** The mean of a level is monotone on continuous functions. -/
theorem levelMean_mono {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ X, f X ≤ g X) :
    levelMean s aSeq β₀ Nc r k f ≤ levelMean s aSeq β₀ Nc r k g := by
  have h := levelMean_nonneg hs hs_conj aSeq β₀ Nc r k (g := fun X ↦ g X - f X)
    (fun X ↦ sub_nonneg.mpr (hfg X))
  rw [levelMean_sub hs hs_conj aSeq β₀ Nc r k hg hf] at h
  linarith

/-- **(1) `levelMean_mul_le_sqrt`.** The mean of a level of a product of two continuous
    functions is at most the product of the roots of the means of their squares. -/
theorem levelMean_mul_le_sqrt {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ f X * g X) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2)) *
        Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2)) := by
  have ha : 0 ≤ levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2) :=
    levelMean_nonneg hs hs_conj aSeq β₀ Nc r k fun X ↦ sq_nonneg (f X)
  have hc : 0 ≤ levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2) :=
    levelMean_nonneg hs hs_conj aSeq β₀ Nc r k fun X ↦ sq_nonneg (g X)
  have key : levelMean s aSeq β₀ Nc r k (fun X ↦ f X * g X) ≤
      1 * (Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2)) *
        Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2))) := by
    refine le_mul_sqrt_mul_sqrt_of_forall zero_le_one ha hc fun τ _ ↦ ?_
    have h0 : 0 ≤ levelMean s aSeq β₀ Nc r k (fun X ↦ (f X - τ * g X) ^ 2) :=
      levelMean_nonneg hs hs_conj aSeq β₀ Nc r k fun X ↦ sq_nonneg _
    have e : (fun X ↦ (f X - τ * g X) ^ 2) =
        fun X ↦ f X ^ 2 + (-(2 * τ) * (f X * g X) + τ ^ 2 * g X ^ 2) := by
      funext X
      ring
    have c1 : Continuous (fun X ↦ f X ^ 2) := hf.pow 2
    have c2 : Continuous (fun X ↦ -(2 * τ) * (f X * g X)) :=
      continuous_const.mul (hf.mul hg)
    have c3 : Continuous (fun X ↦ τ ^ 2 * g X ^ 2) := continuous_const.mul (hg.pow 2)
    have c23 : Continuous (fun X ↦ -(2 * τ) * (f X * g X) + τ ^ 2 * g X ^ 2) := c2.add c3
    rw [e, levelMean_add hs hs_conj aSeq β₀ Nc r k c1 c23,
      levelMean_add hs hs_conj aSeq β₀ Nc r k c2 c3, levelMean_const_mul,
      levelMean_const_mul] at h0
    linarith
  rw [one_mul] at key
  exact key

/-- **(1) `sqrt_levelMean_sq_add_le`.** The triangle inequality of the root of the second
    moment at a level, for continuous functions. -/
theorem sqrt_levelMean_sq_add_le {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ (f X + g X) ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2)) := by
  have ha : 0 ≤ levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2) :=
    levelMean_nonneg hs hs_conj aSeq β₀ Nc r k fun X ↦ sq_nonneg (f X)
  have hc : 0 ≤ levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2) :=
    levelMean_nonneg hs hs_conj aSeq β₀ Nc r k fun X ↦ sq_nonneg (g X)
  have hb := levelMean_mul_le_sqrt hs hs_conj aSeq β₀ Nc r k hf hg
  have e : (fun X ↦ (f X + g X) ^ 2) =
      fun X ↦ f X ^ 2 + (2 * (f X * g X) + g X ^ 2) := by
    funext X
    ring
  have c1 : Continuous (fun X ↦ f X ^ 2) := hf.pow 2
  have c2 : Continuous (fun X ↦ 2 * (f X * g X)) := continuous_const.mul (hf.mul hg)
  have c3 : Continuous (fun X ↦ g X ^ 2) := hg.pow 2
  have c23 : Continuous (fun X ↦ 2 * (f X * g X) + g X ^ 2) := c2.add c3
  rw [e, levelMean_add hs hs_conj aSeq β₀ Nc r k c1 c23,
    levelMean_add hs hs_conj aSeq β₀ Nc r k c2 c3, levelMean_const_mul]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have e2 : (Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2))) ^ 2 =
      Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2)) ^ 2 +
        2 * (Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2)) *
          Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2))) +
        Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ g X ^ 2)) ^ 2 := by ring
  rw [e2, Real.sq_sqrt ha, Real.sq_sqrt hc]
  linarith

/-- **(1) `levelMean_sq_levelStep_le`.** THE MEAN OF ONE STEP DOES NOT RAISE THE SECOND MOMENT:
    for `j < r` and a continuous `X` of the field of the level `j + 1`, the mean at the level
    `j` of the square of the one-step mean of `X` is at most the mean at the level `j + 1` of
    `X²`. -/
theorem levelMean_sq_levelStep_le {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {X : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hX : Continuous X) :
    levelMean s aSeq β₀ Nc r j (fun V ↦ levelStep s aSeq β₀ Nc r j X V ^ 2) ≤
      levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ X U ^ 2) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨CX, hCX⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hXb : ∀ U, |X U| ≤ CX := fun U ↦ by
    simpa only [Real.norm_eq_abs] using hCX U (Set.mem_univ U)
  have hpt : ∀ V : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j X V ^ 2 ≤
        levelStep s aSeq β₀ Nc r j (fun U ↦ X U ^ 2) V := fun V ↦ by
    have := stepLaw_isProbabilityMeasure G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos V
    have key := prob_sq_integral_le (stepLaw G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) V)
      hX.measurable hXb
    rw [integral_stepLaw G hs (aSeq j) hW1c hW1pos V X,
      integral_stepLaw G hs (aSeq j) hW1c hW1pos V (fun U ↦ X U ^ 2)] at key
    exact key
  have h1 := levelMean_mono hs hs_conj aSeq β₀ Nc r j
    ((continuous_levelStep hs hs_conj aSeq β₀ Nc r j hX).pow 2)
    (continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hX.pow 2)) hpt
  rw [← levelMean_succ hs hs_conj aSeq β₀ Nc hj (hX.pow 2)] at h1
  exact h1

/-! ## Section 3. One step: a function within a relative bound of the one-step mean -/

/-- **(2) `sqrt_levelMean_sq_levelStep_sub_le_of_relative_off_exception`.** ONE STEP IN SECOND
    MOMENTS: for `j < r`, continuous `A`, `P` of the field of the level `j + 1` with
    `|P| ≤ CP`, a continuous `P'` of the field of the level `j` with `|P'| ≤ CP`, `c ≥ 0` and a
    measurable set `E` of fields of the level `j` off which
    `|P' - levelStep j P| ≤ c · levelStep j |P|`:
    `‖levelStep j A - P'‖_j ≤ ‖A - P‖_(j+1) + c ‖P‖_(j+1) + 2 CP √w`, `w` the weight of `E`. -/
theorem sqrt_levelMean_sq_levelStep_sub_le_of_relative_off_exception
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {A P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hA : Continuous A) (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    {P' : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hP' : Continuous P')
    {c : ℝ} (hc : 0 ≤ c)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |P' V - levelStep s aSeq β₀ Nc r j P V| ≤
        c * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V)
    (hall : ∀ V : Link4D (scaleBox4D j Nc) → G, |P' V| ≤ CP) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ (levelStep s aSeq β₀ Nc r j A V - P' V) ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (A U - P U) ^ 2)) +
          c * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) +
        2 * CP * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r j
  have hCP0 : 0 ≤ CP := (abs_nonneg (P fun _ ↦ 1)).trans (hPb _)
  have hAP : Continuous (fun U ↦ A U - P U) := hA.sub hP
  have hP2 : Continuous (fun U ↦ P U ^ 2) := hP.pow 2
  have hfc : Continuous (fun V ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) V) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j hAP
  have hmc : Continuous (fun V ↦ levelStep s aSeq β₀ Nc r j P V) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP
  have hgc : Continuous (fun V ↦ levelStep s aSeq β₀ Nc r j P V - P' V) := hmc.sub hP'
  -- the split of the difference
  have hsplit : (fun V ↦ (levelStep s aSeq β₀ Nc r j A V - P' V) ^ 2) =
      fun V ↦ (levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) V +
        (levelStep s aSeq β₀ Nc r j P V - P' V)) ^ 2 := by
    funext V
    have h : levelStep s aSeq β₀ Nc r j A V =
        levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) V +
          levelStep s aSeq β₀ Nc r j P V := by
      simpa only [sub_add_cancel] using
        levelStep_add hs hs_conj aSeq β₀ Nc r j hAP hP V
    rw [h]
    ring
  have hmink : Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ (levelStep s aSeq β₀ Nc r j A V - P' V) ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun V ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) V ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun V ↦ (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2)) := by
    rw [hsplit]
    exact sqrt_levelMean_sq_add_le hs hs_conj aSeq β₀ Nc r j hfc hgc
  -- the first part
  have h3 : Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) V ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (A U - P U) ^ 2)) :=
    Real.sqrt_le_sqrt (levelMean_sq_levelStep_le hs hs_conj aSeq β₀ Nc hj hAP)
  -- the second part at every field of the level
  have hjen : ∀ V : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V *
          levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V ≤
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V := fun V ↦ by
    have h2 : 2 * 1 * (levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V *
          levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V) ≤
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V +
          1 ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V :=
      two_mul_weightCondFluctExpect_abs_mul_abs_le G hs (aSeq j) hW1c hW1pos hP.measurable
        hP.measurable hPb hPb 1 V
    linarith
  have hpt : ∀ V : Link4D (scaleBox4D j Nc) → G,
      (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2 ≤
        c ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V +
          (2 * CP) ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) V := fun V ↦ by
    have hp2 : 0 ≤ c ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V :=
      mul_nonneg (sq_nonneg c) ((mul_self_nonneg _).trans (hjen V))
    by_cases hV : V ∈ E
    · simp only [Set.indicator_of_mem hV, mul_one]
      have h1 : |levelStep s aSeq β₀ Nc r j P V| ≤ CP :=
        abs_weightCondFluctExpect_le_of_abs_le G hs (aSeq j) hW1c hW1pos hP.measurable hPb V
      have h2 : |levelStep s aSeq β₀ Nc r j P V - P' V| ≤ 2 * CP := by
        have h0 := abs_sub (levelStep s aSeq β₀ Nc r j P V) (P' V)
        linarith [hall V]
      have h4 : (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2 ≤ (2 * CP) ^ 2 := by
        rw [← sq_abs (levelStep s aSeq β₀ Nc r j P V - P' V)]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith
    · simp only [Set.indicator_of_notMem hV, mul_zero, add_zero]
      have h1 : |levelStep s aSeq β₀ Nc r j P V - P' V| ≤
          c * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V := by
        rw [abs_sub_comm]
        exact hoff V hV
      have h2 : (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2 ≤
          (c * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V) ^ 2 := by
        rw [← sq_abs (levelStep s aSeq β₀ Nc r j P V - P' V)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : (c * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V) ^ 2 =
          c ^ 2 * (levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V *
            levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V) := by ring
      have h5 := mul_le_mul_of_nonneg_left (hjen V) (sq_nonneg c)
      linarith
  -- its mean at the level
  have hgsq : Continuous (fun V ↦ (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2) := hgc.pow 2
  have hp2c : Continuous
      (fun V ↦ c ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V) :=
    continuous_const.mul (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP2)
  have hmean : levelMean s aSeq β₀ Nc r j
        (fun V ↦ (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2) ≤
      levelMean s aSeq β₀ Nc r j
          (fun V ↦ c ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V) +
        (2 * CP) ^ 2 * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)) := by
    unfold levelMean
    exact density_mean_le_of_le_add_indicator (linkHaar4D G (scaleBox4D j Nc))
      (D := towerLevelWeight G s aSeq β₀ Nc r j)
      (g := fun V ↦ (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2)
      (p := fun V ↦ c ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) V)
      (B := (2 * CP) ^ 2)
      (fun X ↦ (hWpos X).le) (integrable_continuous_linkHaar4D G hWc)
      (integrable_continuous_linkHaar4D G (hWc.mul hgsq))
      (integrable_continuous_linkHaar4D G (hWc.mul hp2c)) hE hpt
  rw [levelMean_const_mul, ← levelMean_succ hs hs_conj aSeq β₀ Nc hj hP2] at hmean
  have hw0 : 0 ≤ levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)) := by
    refine levelMean_nonneg hs hs_conj aSeq β₀ Nc r j fun X ↦ ?_
    by_cases hx : X ∈ E
    · simp only [Set.indicator_of_mem hx]
      exact zero_le_one
    · simp only [Set.indicator_of_notMem hx]
      exact le_refl _
  have ha0 : 0 ≤ levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2) :=
    levelMean_nonneg hs hs_conj aSeq β₀ Nc r (j + 1) fun U ↦ sq_nonneg (P U)
  have h4 := sqrt_le_mul_sqrt_add_mul_sqrt ha0 hw0 hc (mul_nonneg zero_le_two hCP0) hmean
  linarith [hmink, h3, h4]

/-- **(2) `sqrt_levelMean_sq_le_of_relative_off_exception`.** Under the hypotheses of the
    statement above on `P`, `P'`, `c`, `E`: `‖P'‖_j ≤ (1 + c) ‖P‖_(j+1) + 2 CP √w`. -/
theorem sqrt_levelMean_sq_le_of_relative_off_exception
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    {P' : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hP' : Continuous P')
    {c : ℝ} (hc : 0 ≤ c)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |P' V - levelStep s aSeq β₀ Nc r j P V| ≤
        c * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V)
    (hall : ∀ V : Link4D (scaleBox4D j Nc) → G, |P' V| ≤ CP) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j (fun V ↦ P' V ^ 2)) ≤
      (1 + c) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) +
        2 * CP * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  have hmc : Continuous (fun V ↦ levelStep s aSeq β₀ Nc r j P V) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP
  have hd := sqrt_levelMean_sq_levelStep_sub_le_of_relative_off_exception hs hs_conj aSeq β₀
    Nc hj hP hP hPb hP' hc hE hoff hall
  have hz : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (P U - P U) ^ 2) = 0 := by
    have e : (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦ (P U - P U) ^ 2) =
        fun U ↦ 0 * P U := by
      funext U
      ring
    rw [e, levelMean_const_mul, zero_mul]
  rw [hz, Real.sqrt_zero, zero_add] at hd
  have hgc : Continuous (fun V ↦ P' V - levelStep s aSeq β₀ Nc r j P V) := hP'.sub hmc
  have e1 : (fun V ↦ P' V ^ 2) = fun V ↦ (levelStep s aSeq β₀ Nc r j P V +
      (P' V - levelStep s aSeq β₀ Nc r j P V)) ^ 2 := by
    funext V
    ring
  have e2 : (fun V ↦ (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2) =
      fun V ↦ (P' V - levelStep s aSeq β₀ Nc r j P V) ^ 2 := by
    funext V
    ring
  have hmink : Real.sqrt (levelMean s aSeq β₀ Nc r j (fun V ↦ P' V ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun V ↦ levelStep s aSeq β₀ Nc r j P V ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun V ↦ (levelStep s aSeq β₀ Nc r j P V - P' V) ^ 2)) := by
    rw [e1, e2]
    exact sqrt_levelMean_sq_add_le hs hs_conj aSeq β₀ Nc r j hmc hgc
  have h3 : Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ levelStep s aSeq β₀ Nc r j P V ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) :=
    Real.sqrt_le_sqrt (levelMean_sq_levelStep_le hs hs_conj aSeq β₀ Nc hj hP)
  linarith [hmink, hd, h3]

/-! ## Section 4. The blocks of a function of the finest field -/

/-- **(3) `sqrt_levelMean_sq_towerBlock_sub_le_of_relative_off_exception`.** THE BLOCKS: for
    `j < r`, a continuous `H` of the finest field with its blocks `B_k`, and `P`, `P'`, `c`,
    `E` as in statement 2:
    `‖B_j - P'‖_j ≤ (1 + c) ‖B_(j+1) - P‖_(j+1) + c ‖B_(j+1)‖_(j+1) + 2 CP √w`. -/
theorem sqrt_levelMean_sq_towerBlock_sub_le_of_relative_off_exception
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    {P' : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hP' : Continuous P')
    {c : ℝ} (hc : 0 ≤ c)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |P' V - levelStep s aSeq β₀ Nc r j P V| ≤
        c * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V)
    (hall : ∀ V : Link4D (scaleBox4D j Nc) → G, |P' V| ≤ CP) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ (towerBlock s aSeq β₀ Nc r H j V - P' V) ^ 2)) ≤
      (1 + c) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) ^ 2)) +
          c * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U ^ 2)) +
        2 * CP * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  have hB := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have hd := sqrt_levelMean_sq_levelStep_sub_le_of_relative_off_exception hs hs_conj aSeq β₀
    Nc hj hB hP hPb hP' hc hE hoff hall
  have hstep : (fun V ↦ (towerBlock s aSeq β₀ Nc r H j V - P' V) ^ 2) =
      fun V ↦ (levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r H (j + 1)) V -
        P' V) ^ 2 := by
    rw [towerBlock_step s aSeq β₀ Nc hj H]
  rw [hstep]
  have hgc : Continuous (fun U ↦ P U - towerBlock s aSeq β₀ Nc r H (j + 1) U) := hP.sub hB
  have e1 : (fun U ↦ P U ^ 2) = fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U +
      (P U - towerBlock s aSeq β₀ Nc r H (j + 1) U)) ^ 2 := by
    funext U
    ring
  have e2 : (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) ^ 2) =
      fun U ↦ (P U - towerBlock s aSeq β₀ Nc r H (j + 1) U) ^ 2 := by
    funext U
    ring
  have hmink : Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) ^ 2)) := by
    rw [e1, e2]
    exact sqrt_levelMean_sq_add_le hs hs_conj aSeq β₀ Nc r (j + 1) hB hgc
  have hcm := mul_le_mul_of_nonneg_left hmink hc
  linarith [hd, hcm]

/-! ## Section 5. The Haar means over the changed links -/

/-- **(5) `continuous_haarMean_levelStep`.** The Haar mean over the links of a set of the mean
    of one step of a continuous function is continuous. -/
theorem continuous_haarMean_levelStep {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S] :
    Continuous (fun V ↦ regionCondExpect G s 0 S
      (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V) :=
  (continuous_regionCondExpect G hs 0 S
    (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP)).2

/-- **(5) `abs_haarMean_levelStep_le`.** A bound of a continuous function is a bound of the
    Haar mean over the links of a set of its one-step mean. -/
theorem abs_haarMean_levelStep_le {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (V : Link4D (scaleBox4D j Nc) → G) :
    |regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V| ≤ CP := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  exact abs_regionCondExpect_le G hs 0 S (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP)
    (fun V' ↦ abs_weightCondFluctExpect_le_of_abs_le G hs (aSeq j) hW1c hW1pos
      hP.measurable hPb V') V

/-- **(4) `sqrt_levelMean_sq_towerBlock_sub_farMean_le`.** THE BLOCK AGAINST THE HAAR MEAN OVER
    THE FAR LINKS: for `j < r`, a continuous `H` of the finest field with its blocks `B_k`, a
    continuous `P` with `|P| ≤ CP` that reads the tree gauge on a region `Λ_F`, a set `S` of
    links of the level `j` whose two sites lie in a set `Λ_o` disjoint from a region `Λ_T`,
    and a measurable set `E` off which the step has `RelativeW` for `Λ_F` and the non-tree
    links of `Λ_T` with the number `δ ≥ 0`; `P'` the Haar mean over `S` of `levelStep j P`:
    `‖B_j - P'‖_j ≤ exp (2 δ) ‖B_(j+1) - P‖_(j+1) + (exp (2 δ) - 1) ‖B_(j+1)‖_(j+1) +
      2 CP √w`. -/
theorem sqrt_levelMean_sq_towerBlock_sub_farMean_le
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    {Λ_F Λ_T Λ_o : Finset (Site4D (scaleBox4D j Nc))} (hdisj : Disjoint Λ_o Λ_T)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (hS : ∀ ℓ : Link4D (scaleBox4D j Nc), S ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F
        (regNonTreeLinkSet hNf Λ_T) δ V) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ (towerBlock s aSeq β₀ Nc r H j V -
          regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V) ^ 2)) ≤
      Real.exp (2 * δ) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) ^ 2)) +
          (Real.exp (2 * δ) - 1) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U ^ 2)) +
        2 * CP * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hc : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V -
          levelStep s aSeq β₀ Nc r j P V| ≤
        (Real.exp (2 * δ) - 1) * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V :=
    fun V hV ↦ abs_farMean_weightCondFluctExpect_sub_le hNf hs (aSeq j) hW1c hW1pos hdisj hδ
      hP hPb hP_reads S hS V (hrel V hV)
  have h := sqrt_levelMean_sq_towerBlock_sub_le_of_relative_off_exception hs hs_conj aSeq β₀
    Nc hj hH hP hPb (continuous_haarMean_levelStep hs hs_conj aSeq β₀ Nc r j hP S) hc hE hoff
    (abs_haarMean_levelStep_le hs hs_conj aSeq β₀ Nc r j hP hPb S)
  have e : 1 + (Real.exp (2 * δ) - 1) = Real.exp (2 * δ) := by ring
  rw [e] at h
  exact h

/-- **(4) `sqrt_levelMean_sq_towerBlock_sub_insideMean_le`.** THE BLOCK AGAINST THE HAAR MEAN
    OVER THE LINKS INSIDE: for `j < r`, a continuous `H` of the finest field with its blocks
    `B_k`, a continuous `K` with `|K| ≤ CK` constant along the links of a set `T`, a set `S` of
    links of the level `j` whose two sites lie in a region `Λ_F`, and a measurable set `E` off
    which the step has `RelativeW` for `Λ_F` and `T` with the number `δ ≥ 0`; `K'` the Haar
    mean over `S` of `levelStep j K`:
    `‖B_j - K'‖_j ≤ exp (2 δ) ‖B_(j+1) - K‖_(j+1) + (exp (2 δ) - 1) ‖B_(j+1)‖_(j+1) +
      2 CK √w`. -/
theorem sqrt_levelMean_sq_towerBlock_sub_insideMean_le
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H)
    {K : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hK : Continuous K)
    {CK : ℝ} (hKb : ∀ U, |K U| ≤ CK)
    {Λ_F : Finset (Site4D (scaleBox4D j Nc))}
    {T : Link4D (scaleBox4D (j + 1) Nc) → Prop} [DecidablePred T]
    (hK_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      K (patchLinks T u U) = K U)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (hS : ∀ ℓ : Link4D (scaleBox4D j Nc), S ℓ → ℓ.1 ∈ Λ_F ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ V) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ (towerBlock s aSeq β₀ Nc r H j V -
          regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j K V') V) ^ 2)) ≤
      Real.exp (2 * δ) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - K U) ^ 2)) +
          (Real.exp (2 * δ) - 1) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U ^ 2)) +
        2 * CK * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hc : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j K V') V -
          levelStep s aSeq β₀ Nc r j K V| ≤
        (Real.exp (2 * δ) - 1) * levelStep s aSeq β₀ Nc r j (fun U ↦ |K U|) V :=
    fun V hV ↦ abs_insideMean_weightCondFluctExpect_sub_le hNf hs (aSeq j) hW1c hW1pos hδ
      hK hKb hK_off S hS V (hrel V hV)
  have h := sqrt_levelMean_sq_towerBlock_sub_le_of_relative_off_exception hs hs_conj aSeq β₀
    Nc hj hH hK hKb (continuous_haarMean_levelStep hs hs_conj aSeq β₀ Nc r j hK S) hc hE hoff
    (abs_haarMean_levelStep_le hs hs_conj aSeq β₀ Nc r j hK hKb S)
  have e : 1 + (Real.exp (2 * δ) - 1) = Real.exp (2 * δ) := by ring
  rw [e] at h
  exact h

/-- **(4) `sqrt_levelMean_sq_farMean_le`.** Under the hypotheses of the far side on `P`, `S`,
    `E`: the Haar mean `P'` over `S` of `levelStep j P` has
    `‖P'‖_j ≤ exp (2 δ) ‖P‖_(j+1) + 2 CP √w`. -/
theorem sqrt_levelMean_sq_farMean_le
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    {Λ_F Λ_T Λ_o : Finset (Site4D (scaleBox4D j Nc))} (hdisj : Disjoint Λ_o Λ_T)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (hS : ∀ ℓ : Link4D (scaleBox4D j Nc), S ℓ → ℓ.1 ∈ Λ_o ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_o)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F
        (regNonTreeLinkSet hNf Λ_T) δ V) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ regionCondExpect G s 0 S
          (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V ^ 2)) ≤
      Real.exp (2 * δ) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) +
        2 * CP * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hc : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V -
          levelStep s aSeq β₀ Nc r j P V| ≤
        (Real.exp (2 * δ) - 1) * levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) V :=
    fun V hV ↦ abs_farMean_weightCondFluctExpect_sub_le hNf hs (aSeq j) hW1c hW1pos hdisj hδ
      hP hPb hP_reads S hS V (hrel V hV)
  have h := sqrt_levelMean_sq_le_of_relative_off_exception hs hs_conj aSeq β₀ Nc hj hP hPb
    (continuous_haarMean_levelStep hs hs_conj aSeq β₀ Nc r j hP S) hc hE hoff
    (abs_haarMean_levelStep_le hs hs_conj aSeq β₀ Nc r j hP hPb S)
  have e : 1 + (Real.exp (2 * δ) - 1) = Real.exp (2 * δ) := by ring
  rw [e] at h
  exact h

/-- **(4) `sqrt_levelMean_sq_insideMean_le`.** Under the hypotheses of the inside on `K`, `S`,
    `E`: the Haar mean `K'` over `S` of `levelStep j K` has
    `‖K'‖_j ≤ exp (2 δ) ‖K‖_(j+1) + 2 CK √w`. -/
theorem sqrt_levelMean_sq_insideMean_le
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {K : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hK : Continuous K)
    {CK : ℝ} (hKb : ∀ U, |K U| ≤ CK)
    {Λ_F : Finset (Site4D (scaleBox4D j Nc))}
    {T : Link4D (scaleBox4D (j + 1) Nc) → Prop} [DecidablePred T]
    (hK_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      K (patchLinks T u U) = K U)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (hS : ∀ ℓ : Link4D (scaleBox4D j Nc), S ℓ → ℓ.1 ∈ Λ_F ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λ_F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ V) :
    Real.sqrt (levelMean s aSeq β₀ Nc r j
        (fun V ↦ regionCondExpect G s 0 S
          (fun V' ↦ levelStep s aSeq β₀ Nc r j K V') V ^ 2)) ≤
      Real.exp (2 * δ) * Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ K U ^ 2)) +
        2 * CK * Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hc : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hoff : ∀ V : Link4D (scaleBox4D j Nc) → G, V ∉ E →
      |regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j K V') V -
          levelStep s aSeq β₀ Nc r j K V| ≤
        (Real.exp (2 * δ) - 1) * levelStep s aSeq β₀ Nc r j (fun U ↦ |K U|) V :=
    fun V hV ↦ abs_insideMean_weightCondFluctExpect_sub_le hNf hs (aSeq j) hW1c hW1pos hδ
      hK hKb hK_off S hS V (hrel V hV)
  have h := sqrt_levelMean_sq_le_of_relative_off_exception hs hs_conj aSeq β₀ Nc hj hK hKb
    (continuous_haarMean_levelStep hs hs_conj aSeq β₀ Nc r j hK S) hc hE hoff
    (abs_haarMean_levelStep_le hs hs_conj aSeq β₀ Nc r j hK hKb S)
  have e : 1 + (Real.exp (2 * δ) - 1) = Real.exp (2 * δ) := by ring
  rw [e] at h
  exact h

/-! ## Section 6. The Haar mean one level down -/

/-- **(5) `haarMean_levelStep_gauge_inv`.** For a continuous gauge-invariant `P` of the field of
    the level `j + 1`, the Haar mean over the links of a set of the mean of one step of `P` is
    gauge-invariant in the field of the level `j`. -/
theorem haarMean_levelStep_gauge_inv {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    (hP_inv : ∀ (γ : Site4D (scaleBox4D (j + 1) Nc) → G)
      (U : Link4D (scaleBox4D (j + 1) Nc) → G), P (gaugeTransform4D γ U) = P U)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (γ : Site4D (scaleBox4D j Nc) → G) (V : Link4D (scaleBox4D j Nc) → G) :
    regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j P V')
        (gaugeTransform4D γ V) =
      regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r j P V') V := by
  obtain ⟨_, _, hW1inv⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  exact regionCondExpect_gauge_inv G hs hs_conj 0 S
    (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP)
    (fun γ' V' ↦ weightCondFluctExpect_gaugeTransform G hNf hs hs_conj (aSeq j) hW1inv
      hP_inv γ' V') γ V

/-- **(5) `haarMean_levelStep_readsTreeGaugeOn`.** For a continuous gauge-invariant `P` of the
    field of the level `i + 2`, the Haar mean over the links of a set `S` of the level `i + 1`
    of the mean of one step of `P` reads, for the step from the level `i + 1` to the level
    `i`, the tree gauge on every set of blocks that holds the blocks of the links off `S`. -/
theorem haarMean_levelStep_readsTreeGaugeOn {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r i : ℕ)
    (hN0 : ∀ μ : Fin 4, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ)
    (hN1 : ∀ μ : Fin 4, scaleBox4D (i + 1 + 1) Nc μ = 2 * scaleBox4D (i + 1) Nc μ)
    {P : (Link4D (scaleBox4D (i + 1 + 1) Nc) → G) → ℝ} (hP : Continuous P)
    (hP_inv : ∀ (γ : Site4D (scaleBox4D (i + 1 + 1) Nc) → G)
      (U : Link4D (scaleBox4D (i + 1 + 1) Nc) → G), P (gaugeTransform4D γ U) = P U)
    (S : Link4D (scaleBox4D (i + 1) Nc) → Prop) [DecidablePred S]
    (Λ : Finset (Site4D (scaleBox4D i Nc)))
    (hB : ∀ e : Link4D (scaleBox4D (i + 1) Nc), ¬ S e → fineBlock4D hN0 e.1 ∈ Λ) :
    ReadsTreeGaugeOn hN0 Λ
      (regionCondExpect G s 0 S (fun V' ↦ levelStep s aSeq β₀ Nc r (i + 1) P V')) := by
  obtain ⟨_, _, hW1inv⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (i + 1 + 1)
  exact regionCondExpect_readsTreeGaugeOn G hN0 hs hs_conj 0 S
    (continuous_levelStep hs hs_conj aSeq β₀ Nc r (i + 1) hP)
    (fun γ' V' ↦ weightCondFluctExpect_gaugeTransform G hN1 hs hs_conj (aSeq (i + 1)) hW1inv
      hP_inv γ' V') Λ hB

end

end Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
