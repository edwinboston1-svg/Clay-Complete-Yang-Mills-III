/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
import Aperanton.CovarianceOfALevelOfTwoWeightedSumsInSecondMomentsOfLocalFunctions4D
import Aperanton.FineFibreGaussianShift4D

/-!
# The covariance of a level from the mixing numbers of the levels above, along the Haar blocks

Namespace
`Aperanton.CovarianceOfALevelFromTheMixingNumbersOfTheLevelsAboveAlongTheHaarBlocks4D`.

## What it binds

The mean, the one-step mean, the blocks and the covariance of a level of a ladder of block
steps (`levelMean`, `levelStep`, `towerBlock`, `levelCov`, root 2589); the relative mixing
`RelativeW` of a step (root 2624); the distance of a block to the Haar mean over the changed
links of the one-step mean of a local function, one level down
(`sqrt_levelMean_sq_towerBlock_sub_farMean_le`,
`sqrt_levelMean_sq_towerBlock_sub_insideMean_le`, with the readings
`haarMean_levelStep_gauge_inv`, `haarMean_levelStep_readsTreeGaugeOn`, root 2649;
`regionCondExpect_patchLinks_of_subset`, root 2637); the covariance of a level in second
moments in the letters of the norms of a level (`levelNorm`, `exceptNorm`,
`abs_levelCov_le_levelNorm`, `exceptNorm_le`, root 2647).

## What it holds

1. A RECURSION DOWN THE LEVELS (`downward_exp_recursion`, with its form in the distance from
   the top `downward_exp_recursion_add`). If `d k ≤ exp (γ k) d (k + 1) + t k` at every `k`
   with `j ≤ k < r`, with `γ, t ≥ 0` and `d r ≥ 0`, then
   `d j ≤ exp (∑ γ k) (d r + ∑ t k)`, the sums over `j ≤ k < r`. Beside it `cov_bound_arith`,
   the bound of a covariance in the numbers of the two towers.
2. THE HAAR BLOCKS OF A FUNCTION (`haarBlock`, `haarBlock_top`, `haarBlock_step`,
   `continuous_haarBlock`, `abs_haarBlock_le`, `haarBlock_gauge_inv`,
   `haarBlock_readsTreeGaugeOn`, `haarBlock_patchLinks_of_subset`). For a family `S` of sets
   of links, one at each level, `haarBlock … S F k` is `F` at the level `r` and, at a level
   `k < r`, the Haar mean over the links of `S k` of the one-step mean of the Haar block at
   the level `k + 1`. The Haar blocks of a continuous function are continuous, with every
   bound of the function, and gauge-invariant when the function is. Below the top the Haar
   block at the level `i + 1` reads, for the step to the level `i`, the tree gauge on every
   set of blocks that holds the blocks of the links off `S (i + 1)`, and the Haar block at a
   level `k` is constant along the links of every set inside `S k`.
3. THE MEAN OF A LEVEL OF A BOUNDED FUNCTION (`levelMean_one`, `levelMean_le_of_le_const`,
   `exceptNorm_le_of_abs_le`). The mean of a level of the constant one is one; the mean of a
   continuous function that is at most `C` is at most `C`; for `|P| ≤ CP` the norm of the
   exceptional set is at most `CP` times the fourth root of the weight of the set.
4. THE DISTANCE OF THE BLOCKS TO THE HAAR BLOCKS ALONG THE LEVELS
   (`levelNorm_towerBlock_sub_haarBlock_top`, `levelNorm_towerBlock_sub_haarBlock_far_le`,
   `levelNorm_towerBlock_sub_haarBlock_inside_le`). For `j ≤ r`, a continuous `H` with
   `|H| ≤ CP` and, at every level `k` with `j ≤ k < r`, the hypotheses of root 2649 for the
   step from the level `k + 1` to the level `k` with the Haar block at the level `k + 1` as
   its local function (FAR: the two sites of every link of `S k` in a set disjoint from a
   region `ΛT k`, the Haar block reading the tree gauge on a region `ΛF k`, the mixing for
   `ΛF k` and the non-tree links of `ΛT k`; INSIDE: the two sites of every link of `S k` in
   `ΛF k`, the Haar block constant along the links of a set `T k`, the mixing for `ΛF k` and
   `T k`), with the numbers `δ k ≥ 0` off measurable sets `E k`:

       ‖B_j - haarBlock_j‖_j ≤ exp (∑ 2 δ k) ∑ ((exp (2 δ k) - 1) ‖B_(k+1)‖_(k+1) + 2 CP √w_k),

   the sums over `j ≤ k < r`, `B_k` the blocks of `H`, `w_k` the weight of `E k` under the
   mean of the level `k`. At the level `r` the distance is zero.
5. THE COVARIANCE OF A LEVEL FROM TWO LOCAL FUNCTIONS (`abs_levelCov_le_of_local_functions`).
   Under the hypotheses of root 2638 on `P`, `Q`, the set `E` and the relative mixing, with
   `|P| ≤ CP` and bounds `DH`, `DF` of the norms of the two blocks less `P`, `Q`:

       |levelCov H F j| ≤ (exp (2 δ) - 1) (bH + DH) (bF + DF) + CP w^(1/4) (bF + DF)
                            + DH bF + (bH + DH) DF,

   `bH`, `bF` the norms of the two blocks at the level `j + 1`, `w` the weight of `E`.
6. THE COVARIANCE OF A LEVEL FROM THE NUMBERS OF THE LEVELS ABOVE (`abs_levelCov_le_of_towers`).
   With a far tower for `H` and an inside tower for `F` at the levels `k` with
   `j + 1 ≤ k < r`, and at the level `j` the Haar block of `H` reading the tree gauge on
   `Λ_F`, the Haar block of `F` constant along the links of `T` and the relative mixing for
   `Λ_F`, `T`: the bound of 5 with `DH`, `DF` the two bounds of 4 at the level `j + 1`.

## From which hypotheses

Statement 1: real sequences. Statement 2: continuity, and for the gauge statements a
gauge-invariant function. Statement 3: continuity and a bound. Statements 4 to 6: at every
level of the range, the hypotheses of root 2649 (resp. of root 2638 at the level `j`) with the
Haar blocks as the local functions; no hypothesis names a distance of a block to a local
function.

## The constants at the values the hypotheses force

With `∑ δ k ≤ 1/4` over the range: `exp (∑ 2 δ k) ≤ exp (1/2) < 2` and
`exp (2 δ k) - 1 ≤ 4 δ k`, so the distance at the level `j` is at most
`2 ∑ (4 δ k ‖B_(k+1)‖ + 2 CP √w_k)`. The norms of the blocks fall from level to level
(`levelNorm_towerBlock_le_succ`, root 2647), so every `‖B_(k+1)‖` is at most the norm of the
function under Wilson's mean. The sup bound `CP` stands in the terms of the exceptional sets
alone: with the weight `w` at the level `j` through its fourth root, with the weights of the
levels above through their square roots.

## The controls

`r = j`: both sums of statement 4 are empty and the distance at the level `r` is zero. Every
`δ k = 0` and every `E k` empty: the bound of statement 4 is zero, the Haar block is the
block. In statement 5 with `DH = DF = 0`, `δ = 0` and `E` empty: the bound is zero, the
covariance of a level of a function of a region and a function off the set under exact
mixing. `downward_exp_recursion` at `γ = 0`: `d j ≤ d r + ∑ t k`, the telescoped sum.

## The row

Root 2649 holds one step of the recursion of the distances; root 2638 and root 2647 hold the
covariance of a level from the distances of the two blocks to two local functions. Searched
on 2026-12-25: root 2649 alone names its two statements on the distance one level down, so no
module carries the recursion along the levels; no module defines a function of the finest
field carried down the levels by Haar means (the names `haarBlock`,
`downward_exp_recursion` are new names of the library).

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489), and the moment clause, the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371): each number of a rung is a term
of a lower level plus the covariances `levelCov` of the levels between (roots 2589, 2597);
statement 6 bounds the covariance of every such level by the mixing numbers `δ`, the weights
of the exceptional sets and the norms of the blocks at the levels above it.

## The names it supplies

`downward_exp_recursion_add`; `downward_exp_recursion`; `cov_bound_arith`; `haarBlock`;
`haarBlock_top`; `haarBlock_step`; `continuous_haarBlock`; `abs_haarBlock_le`;
`haarBlock_gauge_inv`; `haarBlock_readsTreeGaugeOn`; `haarBlock_patchLinks_of_subset`;
`levelMean_one`; `levelMean_le_of_le_const`; `exceptNorm_le_of_abs_le`;
`levelNorm_towerBlock_sub_haarBlock_top`; `levelNorm_towerBlock_sub_haarBlock_far_le`;
`levelNorm_towerBlock_sub_haarBlock_inside_le`; `abs_levelCov_le_of_local_functions`;
`abs_levelCov_le_of_towers`.

## The domain of the statements

Every compact group with a continuous class function, every ladder of block steps, every
family of sets of links, every range of levels below the top.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfALevelFromTheMixingNumbersOfTheLevelsAboveAlongTheHaarBlocks4D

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
open Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
open Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D
  (regionCondExpect_patchLinks_of_subset)
open Aperanton.CovarianceOfALevelOfTwoWeightedSumsInSecondMomentsOfLocalFunctions4D
  (levelNorm exceptNorm levelNorm_nonneg exceptNorm_nonneg abs_levelCov_le_levelNorm
  exceptNorm_le)
open Aperanton.FineFibreGaussianShift4D (integral_linkHaar4D_pos)

/-! ## Section 1. A recursion down the levels -/

/-- The recursion down `n` levels from the level `j + n`. -/
theorem downward_exp_recursion_add {d t γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (ht : ∀ k, 0 ≤ t k)
    (n : ℕ) : ∀ j : ℕ, 0 ≤ d (j + n) →
      (∀ k, j ≤ k → k < j + n → d k ≤ Real.exp (γ k) * d (k + 1) + t k) →
      d j ≤ Real.exp (∑ k ∈ Finset.Ico j (j + n), γ k) *
        (d (j + n) + ∑ k ∈ Finset.Ico j (j + n), t k) := by
  induction n with
  | zero =>
    intro j _ _
    simp
  | succ n ih =>
    intro j h0 hrec
    have e : j + (n + 1) = j + 1 + n := by omega
    rw [e] at h0 hrec ⊢
    have hlt : j < j + 1 + n := by omega
    have hih := ih (j + 1) h0 (fun k hk1 hk2 ↦ hrec k (by omega) hk2)
    have hstep := hrec j le_rfl hlt
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt γ, Finset.sum_eq_sum_Ico_succ_bot hlt t,
      Real.exp_add]
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (∑ k ∈ Finset.Ico (j + 1) (j + 1 + n), γ k) :=
      ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ k ∈ Finset.Ico (j + 1) (j + 1 + n), t k := ⟨_, rfl⟩
    rw [← hA, ← hT] at hih ⊢
    have hA1 : 1 ≤ A := by
      rw [hA]
      exact Real.one_le_exp (Finset.sum_nonneg fun k _ ↦ hγ k)
    have hG1 : 1 ≤ Real.exp (γ j) := Real.one_le_exp (hγ j)
    have hGA : 1 ≤ Real.exp (γ j) * A := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hG1) (sub_nonneg.mpr hA1)]
    have h1 : Real.exp (γ j) * d (j + 1) ≤ Real.exp (γ j) * (A * (d (j + 1 + n) + T)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have h2 : t j ≤ Real.exp (γ j) * A * t j := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hGA) (ht j)]
    calc d j ≤ Real.exp (γ j) * d (j + 1) + t j := hstep
      _ ≤ Real.exp (γ j) * (A * (d (j + 1 + n) + T)) + Real.exp (γ j) * A * t j := by
          linarith
      _ = Real.exp (γ j) * A * (d (j + 1 + n) + (t j + T)) := by ring

/-- **(1) `downward_exp_recursion`.** A RECURSION DOWN THE LEVELS: if `d k ≤ exp (γ k) d (k + 1)
    + t k` at every `k` with `j ≤ k < r`, with `γ, t ≥ 0` and `d r ≥ 0`, then `d j` is at most
    `exp (∑ γ)` times `d r` plus the sum of the `t k`, the sums over `j ≤ k < r`. -/
theorem downward_exp_recursion {d t γ : ℕ → ℝ} {j r : ℕ} (hj : j ≤ r) (hγ : ∀ k, 0 ≤ γ k)
    (ht : ∀ k, 0 ≤ t k) (hdr : 0 ≤ d r)
    (hrec : ∀ k, j ≤ k → k < r → d k ≤ Real.exp (γ k) * d (k + 1) + t k) :
    d j ≤ Real.exp (∑ k ∈ Finset.Ico j r, γ k) * (d r + ∑ k ∈ Finset.Ico j r, t k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact downward_exp_recursion_add hγ ht n j hdr hrec

/-- **(1) `cov_bound_arith`.** The bound of a covariance in the numbers of the two towers: with
    `nP ≤ bH + dP`, `nQ ≤ bF + dQ`, `dP ≤ DH`, `dQ ≤ DF`, `xP ≤ X` and every number at least
    zero, `e (nP nQ) + xP nQ + dP bF + nP dQ` is at most
    `e ((bH + DH) (bF + DF)) + X (bF + DF) + DH bF + (bH + DH) DF`. -/
theorem cov_bound_arith {e nP nQ xP dP dQ bH bF DH DF X : ℝ} (he : 0 ≤ e) (hnQ0 : 0 ≤ nQ)
    (hxP0 : 0 ≤ xP) (hdP0 : 0 ≤ dP) (hdQ0 : 0 ≤ dQ) (hbH : 0 ≤ bH) (hbF : 0 ≤ bF)
    (hnP : nP ≤ bH + dP) (hnQ : nQ ≤ bF + dQ) (hdP : dP ≤ DH) (hdQ : dQ ≤ DF) (hxP : xP ≤ X) :
    e * (nP * nQ) + xP * nQ + dP * bF + nP * dQ ≤
      e * ((bH + DH) * (bF + DF)) + X * (bF + DF) + DH * bF + (bH + DH) * DF := by
  have hP' : nP ≤ bH + DH := by linarith [hnP, hdP]
  have hQ' : nQ ≤ bF + DF := by linarith [hnQ, hdQ]
  have hb0 : 0 ≤ bH + DH := by linarith [hbH, hdP0, hdP]
  have hX0 : 0 ≤ X := le_trans hxP0 hxP
  have h1 : nP * nQ ≤ (bH + DH) * (bF + DF) := mul_le_mul hP' hQ' hnQ0 hb0
  have h2 : xP * nQ ≤ X * (bF + DF) := mul_le_mul hxP hQ' hnQ0 hX0
  have h3 : dP * bF ≤ DH * bF := mul_le_mul_of_nonneg_right hdP hbF
  have h4 : nP * dQ ≤ (bH + DH) * DF := mul_le_mul hP' hdQ hdQ0 hb0
  have h5 := mul_le_mul_of_nonneg_left h1 he
  linarith [h2, h3, h4, h5]

/-! ## Section 2. The Haar blocks of a function of the finest field -/

/-- **(2) `haarBlock`.** THE HAAR BLOCK OF A FUNCTION OF THE FINEST FIELD AT THE LEVEL `k`, for
    a family `S` of sets of links, one at each level: `F` at the level `r`, and at a level
    `k < r` the Haar mean over the links of `S k` of the one-step mean, at the weight of the
    level `k + 1`, of the Haar block at the level `k + 1`. -/
def haarBlock {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (k : ℕ) :
    (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then
    fun V ↦ regionCondExpect G s 0 (S k)
      (fun V' ↦ levelStep s aSeq β₀ Nc r k (haarBlock s aSeq β₀ Nc r S F (k + 1)) V') V
  else if h : k = r then cast (by rw [h]) F
  else fun _ ↦ 0
termination_by r - k

/-- **(2) `haarBlock_top`.** The Haar block at the finest level is the function. -/
theorem haarBlock_top {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    haarBlock s aSeq β₀ Nc r S F r = F := by
  rw [haarBlock]
  simp

/-- **(2) `haarBlock_step`.** Below the finest level the Haar block is the Haar mean over the
    links of the set of the level of the one-step mean of the Haar block one level up. -/
theorem haarBlock_step {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r k : ℕ}
    (hk : k < r)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    haarBlock s aSeq β₀ Nc r S F k =
      fun V ↦ regionCondExpect G s 0 (S k)
        (fun V' ↦ levelStep s aSeq β₀ Nc r k (haarBlock s aSeq β₀ Nc r S F (k + 1)) V') V := by
  conv_lhs => rw [haarBlock]
  simp [hk]

/-- **(2) `continuous_haarBlock`.** The Haar blocks of a continuous function are continuous. -/
theorem continuous_haarBlock {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) (k : ℕ) (hk : k ≤ r) :
    Continuous (haarBlock s aSeq β₀ Nc r S F k) := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [haarBlock_step s aSeq β₀ Nc hlt S F]
    exact continuous_haarMean_levelStep hs hs_conj aSeq β₀ Nc r k
      (continuous_haarBlock hs hs_conj aSeq β₀ Nc r S hF (k + 1) hlt) (S k)
  · obtain rfl : k = r := le_antisymm hk hge
    rw [haarBlock_top]
    exact hF
termination_by r - k

/-- **(2) `abs_haarBlock_le`.** A bound of a continuous function is a bound of its Haar
    blocks. -/
theorem abs_haarBlock_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) {CP : ℝ}
    (hFb : ∀ U, |F U| ≤ CP) (k : ℕ) (hk : k ≤ r) (V : Link4D (scaleBox4D k Nc) → G) :
    |haarBlock s aSeq β₀ Nc r S F k V| ≤ CP := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [haarBlock_step s aSeq β₀ Nc hlt S F]
    exact abs_haarMean_levelStep_le hs hs_conj aSeq β₀ Nc r k
      (continuous_haarBlock hs hs_conj aSeq β₀ Nc r S hF (k + 1) hlt)
      (fun U ↦ abs_haarBlock_le hs hs_conj aSeq β₀ Nc r S hF hFb (k + 1) hlt U) (S k) V
  · obtain rfl : k = r := le_antisymm hk hge
    rw [haarBlock_top]
    exact hFb V
termination_by r - k

/-- **(2) `haarBlock_gauge_inv`.** The Haar blocks of a continuous gauge-invariant function are
    gauge-invariant. -/
theorem haarBlock_gauge_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (hN : ∀ k : ℕ, ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ) (r : ℕ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      F (gaugeTransform4D γ U) = F U)
    (k : ℕ) (hk : k ≤ r) (γ : Site4D (scaleBox4D k Nc) → G)
    (V : Link4D (scaleBox4D k Nc) → G) :
    haarBlock s aSeq β₀ Nc r S F k (gaugeTransform4D γ V) =
      haarBlock s aSeq β₀ Nc r S F k V := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [haarBlock_step s aSeq β₀ Nc hlt S F]
    exact haarMean_levelStep_gauge_inv hs hs_conj aSeq β₀ Nc r k (hN k)
      (continuous_haarBlock hs hs_conj aSeq β₀ Nc r S hF (k + 1) hlt)
      (fun γ' U ↦ haarBlock_gauge_inv hs hs_conj aSeq β₀ Nc hN r S hF hF_inv (k + 1) hlt γ' U)
      (S k) γ V
  · obtain rfl : k = r := le_antisymm hk hge
    rw [haarBlock_top]
    exact hF_inv γ V
termination_by r - k

/-- **(2) `haarBlock_readsTreeGaugeOn`.** BELOW THE TOP THE HAAR BLOCK READS THE TREE GAUGE OF A
    REGION: for a continuous gauge-invariant `F` and `i + 1 < r`, the Haar block at the level
    `i + 1` reads, for the step from the level `i + 1` to the level `i`, the tree gauge on
    every set of blocks that holds the blocks of the links off `S (i + 1)`. -/
theorem haarBlock_readsTreeGaugeOn {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (hN : ∀ k : ℕ, ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ) {r : ℕ}
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      F (gaugeTransform4D γ U) = F U)
    {i : ℕ} (hi : i + 1 < r) (Λ : Finset (Site4D (scaleBox4D i Nc)))
    (hB : ∀ e : Link4D (scaleBox4D (i + 1) Nc), ¬ S (i + 1) e →
      fineBlock4D (hN i) e.1 ∈ Λ) :
    ReadsTreeGaugeOn (hN i) Λ (haarBlock s aSeq β₀ Nc r S F (i + 1)) := by
  rw [haarBlock_step s aSeq β₀ Nc hi S F]
  exact haarMean_levelStep_readsTreeGaugeOn hs hs_conj aSeq β₀ Nc r i (hN i) (hN (i + 1))
    (continuous_haarBlock hs hs_conj aSeq β₀ Nc r S hF (i + 1 + 1) hi)
    (fun γ U ↦ haarBlock_gauge_inv hs hs_conj aSeq β₀ Nc hN r S hF hF_inv (i + 1 + 1) hi γ U)
    (S (i + 1)) Λ hB

/-- **(2) `haarBlock_patchLinks_of_subset`.** BELOW THE TOP THE HAAR BLOCK IS CONSTANT ALONG THE
    LINKS IT WAS AVERAGED OVER: for `k < r` and a set `T` of links of the level `k` inside
    `S k`, the Haar block at the level `k` does not change when the links of `T` change. -/
theorem haarBlock_patchLinks_of_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r k : ℕ}
    (hk : k < r)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    (T : Link4D (scaleBox4D k Nc) → Prop) [DecidablePred T] (hTS : ∀ e, T e → S k e)
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (U : Link4D (scaleBox4D k Nc) → G)
    (u : Subtype T → G) :
    haarBlock s aSeq β₀ Nc r S F k (patchLinks T u U) = haarBlock s aSeq β₀ Nc r S F k U := by
  rw [haarBlock_step s aSeq β₀ Nc hk S F]
  exact regionCondExpect_patchLinks_of_subset G s 0 (S k) T hTS _ U u

/-! ## Section 3. The mean of a level of a bounded function -/

/-- **(3) `levelMean_one`.** The mean of a level of the constant one is one. -/
theorem levelMean_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ) :
    levelMean s aSeq β₀ Nc r k (fun _ ↦ (1 : ℝ)) = 1 := by
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  have hZ := integral_linkHaar4D_pos hWc hWpos
  unfold levelMean
  simp only [mul_one]
  exact div_self hZ.ne'

/-- **(3) `levelMean_le_of_le_const`.** The mean of a level of a continuous function that is at
    most a constant is at most that constant. -/
theorem levelMean_le_of_le_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    {g : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg : Continuous g) {C : ℝ}
    (h : ∀ X, g X ≤ C) :
    levelMean s aSeq β₀ Nc r k g ≤ C := by
  have h1 := levelMean_mono hs hs_conj aSeq β₀ Nc r k hg (continuous_const (y := C)) h
  have h2 : levelMean s aSeq β₀ Nc r k (fun _ : Link4D (scaleBox4D k Nc) → G ↦ C) = C := by
    have h3 := levelMean_const_mul s aSeq β₀ Nc r k C
      (fun _ : Link4D (scaleBox4D k Nc) → G ↦ (1 : ℝ))
    rw [levelMean_one hs hs_conj aSeq β₀ Nc r k, mul_one] at h3
    simpa using h3
  linarith

/-- **(3) `exceptNorm_le_of_abs_le`.** For `j < r`, a measurable set `E` of fields of the level
    `j` and a continuous `P` with `|P| ≤ CP`: the norm of the exceptional set is at most `CP`
    times the fourth root of the weight of `E` under the mean of the level `j`. -/
theorem exceptNorm_le_of_abs_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) {CP : ℝ}
    (hCP : 0 ≤ CP) (hPb : ∀ U, |P U| ≤ CP)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E) :
    exceptNorm s aSeq β₀ Nc r j E P ≤
      CP * Real.sqrt (Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)))) := by
  have h0 := exceptNorm_le hs hs_conj aSeq β₀ Nc hj hP hE
  have hp4c : Continuous (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦ P U ^ 4) := hP.pow 4
  have hp4 : ∀ U : Link4D (scaleBox4D (j + 1) Nc) → G, P U ^ 4 ≤ CP ^ 4 := fun U ↦ by
    have e : P U ^ 4 = |P U| ^ 4 := by
      have e2 : |P U| ^ 4 = (|P U| ^ 2) ^ 2 := by ring
      rw [e2, sq_abs]
      ring
    rw [e]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb U) 4
  have hm := levelMean_le_of_le_const hs hs_conj aSeq β₀ Nc r (j + 1) hp4c hp4
  have h4 : Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 4)) ≤ CP ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨sq_nonneg CP, ?_⟩
    have e : (CP ^ 2) ^ 2 = CP ^ 4 := by ring
    rw [e]
    exact hm
  have h5 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h4
    (Real.sqrt_nonneg (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)))))
  have e5 : Real.sqrt (Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) *
      CP ^ 2) =
      Real.sqrt (Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)))) *
        CP := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq hCP]
  rw [e5] at h5
  linarith [h0.trans h5]

/-! ## Section 4. The distance of the blocks to the Haar blocks along the levels -/

/-- The distance at the finest level is zero. -/
theorem levelNorm_towerBlock_sub_haarBlock_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) :
    levelNorm s aSeq β₀ Nc r r
        (fun V ↦ towerBlock s aSeq β₀ Nc r H r V - haarBlock s aSeq β₀ Nc r S H r V) = 0 := by
  rw [towerBlock_top, haarBlock_top]
  change Real.sqrt (levelMean s aSeq β₀ Nc r r (fun X ↦ (H X - H X) ^ 2)) = 0
  have e : (fun X : Link4D (scaleBox4D r Nc) → G ↦ (H X - H X) ^ 2) =
      fun X ↦ H X - H X := by
    funext X
    simp
  rw [e, levelMean_sub hs hs_conj aSeq β₀ Nc r r hH hH, sub_self, Real.sqrt_zero]

/-- **(4) `levelNorm_towerBlock_sub_haarBlock_far_le`.** THE DISTANCE OF THE BLOCKS OF A FUNCTION
    TO ITS HAAR BLOCKS OVER THE FAR LINKS, ALONG THE LEVELS. For `j ≤ r`, a continuous `H`
    with `|H| ≤ CP`, and at every level `k` with `j ≤ k < r`: the two sites of every link of
    `S k` in a set `Λo k` disjoint from a region `ΛT k`, the Haar block at the level `k + 1`
    reading the tree gauge on a region `ΛF k`, and a measurable set `E k` off which the step
    has `RelativeW` for `ΛF k` and the non-tree links of `ΛT k` with the number `δ k ≥ 0`:
    the norm at the level `j` of the block less the Haar block is at most `exp (∑ 2 δ k)`
    times the sum over `j ≤ k < r` of `(exp (2 δ k) - 1)` times the norm of the block at the
    level `k + 1` plus `2 CP` times the root of the weight of `E k`. -/
theorem levelNorm_towerBlock_sub_haarBlock_far_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j ≤ r)
    (hN : ∀ k : ℕ, ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) {CP : ℝ} (hCP : 0 ≤ CP)
    (hHb : ∀ U, |H U| ≤ CP)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    (ΛF ΛT Λo : ∀ k : ℕ, Finset (Site4D (scaleBox4D k Nc)))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (E : ∀ k : ℕ, Set (Link4D (scaleBox4D k Nc) → G))
    (hdisj : ∀ k, j ≤ k → k < r → Disjoint (Λo k) (ΛT k))
    (hS : ∀ k, j ≤ k → k < r → ∀ ℓ : Link4D (scaleBox4D k Nc), S k ℓ →
      ℓ.1 ∈ Λo k ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Λo k)
    (hE : ∀ k, j ≤ k → k < r → MeasurableSet (E k))
    (hrel : ∀ k, j ≤ k → k < r → ∀ V : Link4D (scaleBox4D k Nc) → G, V ∉ E k →
      RelativeW G (hN k) s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) (ΛF k)
        (regNonTreeLinkSet (hN k) (ΛT k)) (δ k) V)
    (hreads : ∀ k, j ≤ k → k < r →
      ReadsTreeGaugeOn (hN k) (ΛF k) (haarBlock s aSeq β₀ Nc r S H (k + 1))) :
    levelNorm s aSeq β₀ Nc r j
        (fun V ↦ towerBlock s aSeq β₀ Nc r H j V - haarBlock s aSeq β₀ Nc r S H j V) ≤
      Real.exp (∑ k ∈ Finset.Ico j r, 2 * δ k) *
        ∑ k ∈ Finset.Ico j r,
          ((Real.exp (2 * δ k) - 1) *
              levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r H (k + 1)) +
            2 * CP * Real.sqrt
              (levelMean s aSeq β₀ Nc r k ((E k).indicator fun _ ↦ (1 : ℝ)))) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = levelNorm s aSeq β₀ Nc r k
      (fun V ↦ towerBlock s aSeq β₀ Nc r H k V - haarBlock s aSeq β₀ Nc r S H k V) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨γ, hγe⟩ : ∃ γ : ℕ → ℝ, ∀ k, γ k = 2 * δ k := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨t, hte⟩ : ∃ t : ℕ → ℝ, ∀ k, t k = (Real.exp (2 * δ k) - 1) *
        levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r H (k + 1)) +
      2 * CP * Real.sqrt (levelMean s aSeq β₀ Nc r k ((E k).indicator fun _ ↦ (1 : ℝ))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦ by
    rw [hγe k]
    linarith [hδ k]
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ by
    rw [hte k]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith [hδ k])))
      (levelNorm_nonneg s aSeq β₀ Nc r (k + 1) _))
      (mul_nonneg (mul_nonneg zero_le_two hCP) (Real.sqrt_nonneg _))
  have hdr : d r = 0 := by
    rw [hd r]
    exact levelNorm_towerBlock_sub_haarBlock_top hs hs_conj aSeq β₀ Nc r S hH
  have hrec : ∀ k, j ≤ k → k < r → d k ≤ Real.exp (γ k) * d (k + 1) + t k := by
    intro k hk1 hk2
    rw [hd k, hd (k + 1), hγe k, hte k, ← add_assoc, haarBlock_step s aSeq β₀ Nc hk2 S H]
    exact sqrt_levelMean_sq_towerBlock_sub_farMean_le hs hs_conj aSeq β₀ Nc hk2 (hN k) hH
      (continuous_haarBlock hs hs_conj aSeq β₀ Nc r S hH (k + 1) hk2)
      (fun U ↦ abs_haarBlock_le hs hs_conj aSeq β₀ Nc r S hH hHb (k + 1) hk2 U)
      (hdisj k hk1 hk2) (hreads k hk1 hk2) (S k) (hS k hk1 hk2) (hδ k) (hE k hk1 hk2)
      (hrel k hk1 hk2)
  have key := downward_exp_recursion hj hγ0 ht0 (le_of_eq hdr.symm) hrec
  rw [hdr, zero_add] at key
  simp only [hd, hγe, hte] at key
  exact key

/-- **(4) `levelNorm_towerBlock_sub_haarBlock_inside_le`.** THE DISTANCE OF THE BLOCKS OF A
    FUNCTION TO ITS HAAR BLOCKS OVER THE LINKS INSIDE, ALONG THE LEVELS. For `j ≤ r`, a
    continuous `F` with `|F| ≤ CQ`, and at every level `k` with `j ≤ k < r`: the two sites of
    every link of `S k` in a region `ΛF k`, the Haar block at the level `k + 1` constant along
    the links of a set `T k`, and a measurable set `E k` off which the step has `RelativeW`
    for `ΛF k` and `T k` with the number `δ k ≥ 0`: the same bound as on the far side. -/
theorem levelNorm_towerBlock_sub_haarBlock_inside_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j ≤ r)
    (hN : ∀ k : ℕ, ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hFb : ∀ U, |F U| ≤ CQ)
    (S : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (S k)]
    (ΛF : ∀ k : ℕ, Finset (Site4D (scaleBox4D k Nc)))
    (T : ∀ k : ℕ, Link4D (scaleBox4D (k + 1) Nc) → Prop) [∀ k, DecidablePred (T k)]
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (E : ∀ k : ℕ, Set (Link4D (scaleBox4D k Nc) → G))
    (hS : ∀ k, j ≤ k → k < r → ∀ ℓ : Link4D (scaleBox4D k Nc), S k ℓ →
      ℓ.1 ∈ ΛF k ∧ shiftSite4D ℓ.1 ℓ.2 ∈ ΛF k)
    (hE : ∀ k, j ≤ k → k < r → MeasurableSet (E k))
    (hrel : ∀ k, j ≤ k → k < r → ∀ V : Link4D (scaleBox4D k Nc) → G, V ∉ E k →
      RelativeW G (hN k) s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) (ΛF k)
        (T k) (δ k) V)
    (hoff : ∀ k, j ≤ k → k < r → ∀ (U : Link4D (scaleBox4D (k + 1) Nc) → G)
      (u : Subtype (T k) → G),
      haarBlock s aSeq β₀ Nc r S F (k + 1) (patchLinks (T k) u U) =
        haarBlock s aSeq β₀ Nc r S F (k + 1) U) :
    levelNorm s aSeq β₀ Nc r j
        (fun V ↦ towerBlock s aSeq β₀ Nc r F j V - haarBlock s aSeq β₀ Nc r S F j V) ≤
      Real.exp (∑ k ∈ Finset.Ico j r, 2 * δ k) *
        ∑ k ∈ Finset.Ico j r,
          ((Real.exp (2 * δ k) - 1) *
              levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r F (k + 1)) +
            2 * CQ * Real.sqrt
              (levelMean s aSeq β₀ Nc r k ((E k).indicator fun _ ↦ (1 : ℝ)))) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = levelNorm s aSeq β₀ Nc r k
      (fun V ↦ towerBlock s aSeq β₀ Nc r F k V - haarBlock s aSeq β₀ Nc r S F k V) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨γ, hγe⟩ : ∃ γ : ℕ → ℝ, ∀ k, γ k = 2 * δ k := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨t, hte⟩ : ∃ t : ℕ → ℝ, ∀ k, t k = (Real.exp (2 * δ k) - 1) *
        levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r F (k + 1)) +
      2 * CQ * Real.sqrt (levelMean s aSeq β₀ Nc r k ((E k).indicator fun _ ↦ (1 : ℝ))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦ by
    rw [hγe k]
    linarith [hδ k]
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ by
    rw [hte k]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith [hδ k])))
      (levelNorm_nonneg s aSeq β₀ Nc r (k + 1) _))
      (mul_nonneg (mul_nonneg zero_le_two hCQ) (Real.sqrt_nonneg _))
  have hdr : d r = 0 := by
    rw [hd r]
    exact levelNorm_towerBlock_sub_haarBlock_top hs hs_conj aSeq β₀ Nc r S hF
  have hrec : ∀ k, j ≤ k → k < r → d k ≤ Real.exp (γ k) * d (k + 1) + t k := by
    intro k hk1 hk2
    rw [hd k, hd (k + 1), hγe k, hte k, ← add_assoc, haarBlock_step s aSeq β₀ Nc hk2 S F]
    exact sqrt_levelMean_sq_towerBlock_sub_insideMean_le hs hs_conj aSeq β₀ Nc hk2 (hN k) hF
      (continuous_haarBlock hs hs_conj aSeq β₀ Nc r S hF (k + 1) hk2)
      (fun U ↦ abs_haarBlock_le hs hs_conj aSeq β₀ Nc r S hF hFb (k + 1) hk2 U)
      (hoff k hk1 hk2) (S k) (hS k hk1 hk2) (hδ k) (hE k hk1 hk2) (hrel k hk1 hk2)
  have key := downward_exp_recursion hj hγ0 ht0 (le_of_eq hdr.symm) hrec
  rw [hdr, zero_add] at key
  simp only [hd, hγe, hte] at key
  exact key

/-! ## Section 5. The covariance of a level from two local functions and their distances -/

/-- **(5) `abs_levelCov_le_of_local_functions`.** THE COVARIANCE OF A LEVEL FROM TWO LOCAL
    FUNCTIONS AND THE DISTANCES OF THE BLOCKS TO THEM. Under the hypotheses of root 2638 on `P`,
    `Q`, the exceptional set `E` and the relative mixing, with `|P| ≤ CP` and bounds `DH`, `DF`
    of the norms at the level `j + 1` of the two blocks less `P`, `Q`: with `bH`, `bF` the
    norms of the two blocks at the level `j + 1` and `w` the weight of `E` at the level `j`,
    `|levelCov H F j| ≤ (exp (2 δ) - 1) (bH + DH) (bF + DF) + CP w^(1/4) (bF + DF) + DH bF +
      (bH + DH) DF`. -/
theorem abs_levelCov_le_of_local_functions {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {P Q : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {CP : ℝ} (hCP : 0 ≤ CP) (hPb : ∀ U, |P U| ≤ CP)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ Xf : Link4D (scaleBox4D j Nc) → G, Xf ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ Xf)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    {DH DF : ℝ}
    (hDH : levelNorm s aSeq β₀ Nc r (j + 1)
      (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) ≤ DH)
    (hDF : levelNorm s aSeq β₀ Nc r (j + 1)
      (fun U ↦ towerBlock s aSeq β₀ Nc r F (j + 1) U - Q U) ≤ DF) :
    |levelCov s aSeq β₀ Nc r H F j| ≤
      (Real.exp (2 * δ) - 1) *
            ((levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r H (j + 1)) + DH) *
              (levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) + DF)) +
          CP * Real.sqrt (Real.sqrt
              (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)))) *
            (levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) + DF) +
        DH * levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) +
      (levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r H (j + 1)) + DH) * DF := by
  -- the two blocks at the level `j + 1`
  obtain ⟨A, hA⟩ : ∃ A : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ,
      A = towerBlock s aSeq β₀ Nc r H (j + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ,
      B = towerBlock s aSeq β₀ Nc r F (j + 1) := ⟨_, rfl⟩
  have hAc : Continuous A := by
    rw [hA]
    exact continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have hBc : Continuous B := by
    rw [hB]
    exact continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (j + 1) hj
  have h0 : |levelCov s aSeq β₀ Nc r H F j| ≤
      (Real.exp (2 * δ) - 1) *
            (levelNorm s aSeq β₀ Nc r (j + 1) P * levelNorm s aSeq β₀ Nc r (j + 1) Q) +
          exceptNorm s aSeq β₀ Nc r j E P * levelNorm s aSeq β₀ Nc r (j + 1) Q +
        levelNorm s aSeq β₀ Nc r (j + 1) (fun U ↦ A U - P U) *
          levelNorm s aSeq β₀ Nc r (j + 1) B +
      levelNorm s aSeq β₀ Nc r (j + 1) P *
        levelNorm s aSeq β₀ Nc r (j + 1) (fun U ↦ B U - Q U) := by
    rw [hA, hB]
    exact abs_levelCov_le_levelNorm hs hs_conj aSeq β₀ Nc hj hNf hH hF hP hQ Λ_F T hδ hE hrel
      hP_reads hQ_off
  rw [← hA] at hDH ⊢
  rw [← hB] at hDF ⊢
  -- the norms of the two local functions by the triangle inequality
  have tri : ∀ {X Y : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}, Continuous X → Continuous Y →
      levelNorm s aSeq β₀ Nc r (j + 1) Y ≤ levelNorm s aSeq β₀ Nc r (j + 1) X +
        levelNorm s aSeq β₀ Nc r (j + 1) (fun U ↦ X U - Y U) := by
    intro X Y hX hY
    have hgc : Continuous (fun U ↦ Y U - X U) := hY.sub hX
    have h : Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (X U + (Y U - X U)) ^ 2)) ≤
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ X U ^ 2)) +
          Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (Y U - X U) ^ 2)) :=
      sqrt_levelMean_sq_add_le hs hs_conj aSeq β₀ Nc r (j + 1) hX hgc
    have e1 : (fun U ↦ (X U + (Y U - X U)) ^ 2) = fun U ↦ Y U ^ 2 := by
      funext U
      ring
    have e2 : (fun U ↦ (Y U - X U) ^ 2) = fun U ↦ (X U - Y U) ^ 2 := by
      funext U
      ring
    rw [e1, e2] at h
    exact h
  have hnP_le := tri hAc hP
  have hnQ_le := tri hBc hQ
  have hxP_le := exceptNorm_le_of_abs_le hs hs_conj aSeq β₀ Nc hj hP hCP hPb hE
  have he0 : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  exact h0.trans (cov_bound_arith he0 (levelNorm_nonneg s aSeq β₀ Nc r (j + 1) Q)
    (exceptNorm_nonneg s aSeq β₀ Nc r j E P)
    (levelNorm_nonneg s aSeq β₀ Nc r (j + 1) (fun U ↦ A U - P U))
    (levelNorm_nonneg s aSeq β₀ Nc r (j + 1) (fun U ↦ B U - Q U))
    (levelNorm_nonneg s aSeq β₀ Nc r (j + 1) A) (levelNorm_nonneg s aSeq β₀ Nc r (j + 1) B)
    hnP_le hnQ_le hDH hDF hxP_le)

/-! ## Section 6. The covariance of a level from the numbers of the levels above -/

/-- **(6) `abs_levelCov_le_of_towers`.** THE COVARIANCE OF A LEVEL FROM THE MIXING NUMBERS, THE
    WEIGHTS OF THE EXCEPTIONAL SETS AND THE NORMS OF THE BLOCKS OF THE LEVELS ABOVE. For
    `j < r`, continuous `H`, `F` of the finest field with `|H| ≤ CP`, `|F| ≤ CQ`: a far tower
    for `H` and an inside tower for `F` at the levels `k` with `j + 1 ≤ k < r` (the hypotheses
    of the two statements of Section 4), and at the level `j` the hypotheses of root 2638 with
    the Haar block of `H` at the level `j + 1` as the function of a region and the Haar block
    of `F` at the level `j + 1` as the function constant along the links of `T`. Then
    `|levelCov H F j|` is at most the bound of Section 5 with `DH`, `DF` the two bounds of
    Section 4 at the level `j + 1`. -/
theorem abs_levelCov_le_of_towers {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hN : ∀ k : ℕ, ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ) (hHb : ∀ U, |H U| ≤ CP)
    (hFb : ∀ U, |F U| ≤ CQ)
    -- the far tower of `H`
    (SH : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (SH k)]
    (ΛFH ΛTH ΛoH : ∀ k : ℕ, Finset (Site4D (scaleBox4D k Nc)))
    (δH : ℕ → ℝ) (hδH : ∀ k, 0 ≤ δH k)
    (EH : ∀ k : ℕ, Set (Link4D (scaleBox4D k Nc) → G))
    (hdisjH : ∀ k, j + 1 ≤ k → k < r → Disjoint (ΛoH k) (ΛTH k))
    (hSH : ∀ k, j + 1 ≤ k → k < r → ∀ ℓ : Link4D (scaleBox4D k Nc), SH k ℓ →
      ℓ.1 ∈ ΛoH k ∧ shiftSite4D ℓ.1 ℓ.2 ∈ ΛoH k)
    (hEH : ∀ k, j + 1 ≤ k → k < r → MeasurableSet (EH k))
    (hrelH : ∀ k, j + 1 ≤ k → k < r → ∀ V : Link4D (scaleBox4D k Nc) → G, V ∉ EH k →
      RelativeW G (hN k) s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) (ΛFH k)
        (regNonTreeLinkSet (hN k) (ΛTH k)) (δH k) V)
    (hreadsH : ∀ k, j + 1 ≤ k → k < r →
      ReadsTreeGaugeOn (hN k) (ΛFH k) (haarBlock s aSeq β₀ Nc r SH H (k + 1)))
    -- the inside tower of `F`
    (SF : ∀ k : ℕ, Link4D (scaleBox4D k Nc) → Prop) [∀ k, DecidablePred (SF k)]
    (ΛFF : ∀ k : ℕ, Finset (Site4D (scaleBox4D k Nc)))
    (TF : ∀ k : ℕ, Link4D (scaleBox4D (k + 1) Nc) → Prop) [∀ k, DecidablePred (TF k)]
    (δF : ℕ → ℝ) (hδF : ∀ k, 0 ≤ δF k)
    (EF : ∀ k : ℕ, Set (Link4D (scaleBox4D k Nc) → G))
    (hSF : ∀ k, j + 1 ≤ k → k < r → ∀ ℓ : Link4D (scaleBox4D k Nc), SF k ℓ →
      ℓ.1 ∈ ΛFF k ∧ shiftSite4D ℓ.1 ℓ.2 ∈ ΛFF k)
    (hEF : ∀ k, j + 1 ≤ k → k < r → MeasurableSet (EF k))
    (hrelF : ∀ k, j + 1 ≤ k → k < r → ∀ V : Link4D (scaleBox4D k Nc) → G, V ∉ EF k →
      RelativeW G (hN k) s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) (ΛFF k)
        (TF k) (δF k) V)
    (hoffF : ∀ k, j + 1 ≤ k → k < r → ∀ (U : Link4D (scaleBox4D (k + 1) Nc) → G)
      (u : Subtype (TF k) → G),
      haarBlock s aSeq β₀ Nc r SF F (k + 1) (patchLinks (TF k) u U) =
        haarBlock s aSeq β₀ Nc r SF F (k + 1) U)
    -- the level `j`
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ Xf : Link4D (scaleBox4D j Nc) → G, Xf ∉ E →
      RelativeW G (hN j) s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ Xf)
    (hP_reads : ReadsTreeGaugeOn (hN j) Λ_F (haarBlock s aSeq β₀ Nc r SH H (j + 1)))
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      haarBlock s aSeq β₀ Nc r SF F (j + 1) (patchLinks T u U) =
        haarBlock s aSeq β₀ Nc r SF F (j + 1) U)
    {DH DF : ℝ}
    (hDH : DH = Real.exp (∑ k ∈ Finset.Ico (j + 1) r, 2 * δH k) *
      ∑ k ∈ Finset.Ico (j + 1) r,
        ((Real.exp (2 * δH k) - 1) *
            levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r H (k + 1)) +
          2 * CP * Real.sqrt
            (levelMean s aSeq β₀ Nc r k ((EH k).indicator fun _ ↦ (1 : ℝ)))))
    (hDF : DF = Real.exp (∑ k ∈ Finset.Ico (j + 1) r, 2 * δF k) *
      ∑ k ∈ Finset.Ico (j + 1) r,
        ((Real.exp (2 * δF k) - 1) *
            levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r F (k + 1)) +
          2 * CQ * Real.sqrt
            (levelMean s aSeq β₀ Nc r k ((EF k).indicator fun _ ↦ (1 : ℝ))))) :
    |levelCov s aSeq β₀ Nc r H F j| ≤
      (Real.exp (2 * δ) - 1) *
            ((levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r H (j + 1)) + DH) *
              (levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) + DF)) +
          CP * Real.sqrt (Real.sqrt
              (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)))) *
            (levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) + DF) +
        DH * levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) +
      (levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r H (j + 1)) + DH) * DF := by
  have h1 : levelNorm s aSeq β₀ Nc r (j + 1)
      (fun V ↦ towerBlock s aSeq β₀ Nc r H (j + 1) V -
        haarBlock s aSeq β₀ Nc r SH H (j + 1) V) ≤ DH := by
    rw [hDH]
    exact levelNorm_towerBlock_sub_haarBlock_far_le hs hs_conj aSeq β₀ Nc
      (Nat.succ_le_of_lt hj) hN hH hCP hHb SH ΛFH ΛTH ΛoH δH hδH EH hdisjH hSH hEH hrelH
      hreadsH
  have h2 : levelNorm s aSeq β₀ Nc r (j + 1)
      (fun V ↦ towerBlock s aSeq β₀ Nc r F (j + 1) V -
        haarBlock s aSeq β₀ Nc r SF F (j + 1) V) ≤ DF := by
    rw [hDF]
    exact levelNorm_towerBlock_sub_haarBlock_inside_le hs hs_conj aSeq β₀ Nc
      (Nat.succ_le_of_lt hj) hN hF hCQ hFb SF ΛFF TF δF hδF EF hSF hEF hrelF hoffF
  exact abs_levelCov_le_of_local_functions hs hs_conj aSeq β₀ Nc hj (hN j) hH hF
    (continuous_haarBlock hs hs_conj aSeq β₀ Nc r SH hH (j + 1) hj)
    (continuous_haarBlock hs hs_conj aSeq β₀ Nc r SF hF (j + 1) hj) hCP
    (fun U ↦ abs_haarBlock_le hs hs_conj aSeq β₀ Nc r SH hH hHb (j + 1) hj U)
    Λ_F T hδ hE hrel hP_reads hQ_off h1 h2

end

end Aperanton.CovarianceOfALevelFromTheMixingNumbersOfTheLevelsAboveAlongTheHaarBlocks4D
