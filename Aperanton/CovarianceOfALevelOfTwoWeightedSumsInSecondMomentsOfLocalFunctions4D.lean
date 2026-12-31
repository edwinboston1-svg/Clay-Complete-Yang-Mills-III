/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D

/-!
# The covariance of a level of two weighted sums in second moments of local functions

Namespace `Aperanton.CovarianceOfALevelOfTwoWeightedSumsInSecondMomentsOfLocalFunctions4D`.

## What it binds

`levelMean`, `levelStep`, `towerBlock`, `levelCov` of root 2589; the bilinearity and the
positivity of `levelCov` (`levelCov_weighted_sum_left`, `levelCov_weighted_sum_right`,
`levelCov_self_nonneg`, `levelCov_eq_sub`, root 2612); the covariance of a level in second
moments and the term of its exceptional set (`abs_levelCov_le_second_moments`,
`levelMean_indicator_mul_step_sq_le`, `density_mean_abs_le_sqrt`, root 2638); the relative
mixing `RelativeW` of a step (root 2624).

## What it holds

1. THE NORM OF A LEVEL (`levelNorm`, `exceptNorm`, `levelNorm_nonneg`, `exceptNorm_nonneg`).
   `levelNorm k f` is the root of the mean of `f²` under the mean of the level `k`;
   `exceptNorm j E P` is the root of the mean at the level `j` of the indicator of `E` times
   the one-step mean of `P²`.
2. SECOND MOMENTS UNDER THE MEAN OF A LEVEL (`abs_levelMean_mul_le_levelNorm`,
   `levelMean_sq_towerBlock_le_succ`, `levelNorm_towerBlock_le_succ`, `exceptNorm_le`). For
   continuous `f`, `g`: `|E_k (f g)| ≤ levelNorm k f · levelNorm k g`. For `k < r` the second
   moment of the block of a continuous function at the level `k` is at most that of its block
   at the level `k + 1`. `exceptNorm j E P` is at most the root of
   `√(E_j 1_E) · √(E_{j+1} P⁴)`.
3. THE COVARIANCE OF A LEVEL IN THESE LETTERS (`abs_levelCov_le_levelNorm`): root 2638.
4. A RULE OF SUMS (`sum_mul_lin_four`): a weighted sum of a combination of four families is
   the combination of the four weighted sums.
5. THE COVARIANCE OF A LEVEL OF TWO WEIGHTED SUMS (`abs_levelCov_weighted_sums_le_levelNorm`).
   For `j < r`, continuous `φ i`, `ψ k` of the finest field with the blocks `A i`, `B k` at
   the level `j + 1`, continuous `P i` that read the tree gauge on one region, continuous
   `Q k` constant along the links of one set `T`, and a measurable set `E` of fields of the
   level `j` off which the step has the relative mixing `RelativeW` with the number `δ`:

       |levelCov (∑ c i φ i) (∑ d k ψ k) j| ≤
           (exp (2 δ) - 1) (∑ |c i| ‖P i‖) (∑ |d k| ‖Q k‖)
         + (∑ |c i| exceptNorm (P i)) (∑ |d k| ‖Q k‖)
         + (∑ |c i| ‖A i - P i‖) (∑ |d k| ‖B k‖)
         + (∑ |c i| ‖P i‖) (∑ |d k| ‖B k - Q k‖),

   `‖·‖` the norm of the level `j + 1`.

## From which hypotheses

Statements 1, 4: none. Statement 2: continuity, and `k < r` for the blocks. Statements 3, 5:
the hypotheses of root 2638 for every pair `P i`, `Q k`, with one region, one set of links, one
exceptional set and one number `δ` for all pairs.

## The constants at the values the hypotheses force

With `δ ≤ 1/2`: `exp (2 δ) - 1 ≤ 4 δ`. The bound of statement 5 is the sum over the pairs
`i`, `k` of `|c i| |d k|` times the bound of root 2638 at the pair: no cross term between two
different `i` or two different `k` enters, and the weights enter through `∑ |c i|`-weighted
sums of norms of single terms. For a smeared field the weights are the cell integrals of its
symbol and `∑ |c i|` is at most the `L¹` norm of the symbol (`sum_abs_cellCoeffR_le`).

## The controls

One term on each side with the weights `1`: statement 5 is statement 3. `c = 0`: both sides
are `0`. In `sum_mul_lin_four` with one term: the distributive law. In
`abs_levelMean_mul_le_levelNorm` at `g = f`: `E_k f² ≤ levelNorm k f ²`, an equality.

## The row

Root 2638 holds the covariance of a level of two functions with second moments; root 2612
holds the bilinearity of `levelCov`; root 2619 holds the covariance of the top level of two
weighted sums with sup bounds (`levelCov_top_weighted_sums_abs_le`). Searched on 2026-12-25:
the modules that name `levelMean` are roots 2589, 2592, 2597, 2612, 2629, 2638; none states a
Cauchy–Schwarz inequality under the mean of a level, a norm of a level, or the covariance of a
level of two weighted sums below the top.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489): by root 2597 each of its three
numbers at a rung is a term of a lower level plus the covariances `levelCov` of the levels
between, of smeared fields that are weighted sums over the cells (root 2519). Statement 5 is
the bound of one such covariance at a level below the top in second moments of one local
function per cell.

## The names it supplies

`levelNorm`; `exceptNorm`; `levelNorm_nonneg`; `exceptNorm_nonneg`;
`abs_levelMean_mul_le_levelNorm`; `levelMean_sq_towerBlock_le_succ`;
`levelNorm_towerBlock_le_succ`; `exceptNorm_le`; `abs_levelCov_le_levelNorm`;
`sum_mul_lin_four`; `abs_levelCov_weighted_sums_le_levelNorm`.

## The domain of the statements

Every compact group with a continuous class function, every ladder of block steps, every level
(statement 2) and every level below the top (statements 3, 5); every finite index sets.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfALevelOfTwoWeightedSumsInSecondMomentsOfLocalFunctions4D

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

open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelCov_eq_sub levelMean_add levelMean_const_mul levelMean_nonneg)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepLaw stepLaw_isProbabilityMeasure integral_stepLaw)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
  (weightCondFluctExpect_nonneg_of_nonneg)

open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelCov_weighted_sum_left levelCov_weighted_sum_right levelCov_self_nonneg)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
  (abs_levelCov_le_second_moments levelMean_indicator_mul_step_sq_le density_mean_abs_le_sqrt)

/-! ## Section 1. The norm of a level -/

/-- **(1) `levelNorm`.** THE NORM OF A LEVEL: the root of the mean of `f²` under the mean of the
    level `k`. -/
def levelNorm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) (f : (Link4D (scaleBox4D k Nc) → G) → ℝ) : ℝ :=
  Real.sqrt (levelMean s aSeq β₀ Nc r k (fun X ↦ f X ^ 2))

/-- **(1) `exceptNorm`.** The root of the mean at the level `j` of the indicator of a set `E`
    of fields of that level times the one-step mean of `P²`. -/
def exceptNorm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r j : ℕ) (E : Set (Link4D (scaleBox4D j Nc) → G))
    (P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ) : ℝ :=
  Real.sqrt (levelMean s aSeq β₀ Nc r j (fun Xf ↦ E.indicator (fun _ ↦ (1 : ℝ)) Xf *
    levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf))

/-- The norm of a level is not negative. -/
theorem levelNorm_nonneg {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) (f : (Link4D (scaleBox4D k Nc) → G) → ℝ) :
    0 ≤ levelNorm s aSeq β₀ Nc r k f :=
  Real.sqrt_nonneg _

/-- The norm of the exceptional set is not negative. -/
theorem exceptNorm_nonneg {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r j : ℕ) (E : Set (Link4D (scaleBox4D j Nc) → G))
    (P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ) :
    0 ≤ exceptNorm s aSeq β₀ Nc r j E P :=
  Real.sqrt_nonneg _

/-! ## Section 2. Second moments under the mean of a level -/

/-- **(2) `abs_levelMean_mul_le_levelNorm`.** For continuous `f`, `g` of the field of a level:
    the mean of the level of `f g` is at most the product of the two norms in size. -/
theorem abs_levelMean_mul_le_levelNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |levelMean s aSeq β₀ Nc r k (fun X ↦ f X * g X)| ≤
      levelNorm s aSeq β₀ Nc r k f * levelNorm s aSeq β₀ Nc r k g := by
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  have hfg : Continuous (fun X ↦ f X * g X) := hf.mul hg
  have hf2 : Continuous (fun X ↦ f X ^ 2) := hf.pow 2
  have hg2 : Continuous (fun X ↦ g X ^ 2) := hg.pow 2
  have hall : ∀ X : Link4D (scaleBox4D k Nc) → G, ∀ τ : ℝ, 0 < τ →
      2 * τ * |f X * g X| ≤ f X ^ 2 + τ ^ 2 * g X ^ 2 := fun X τ hτ ↦ by
    have e : 2 * τ * |f X * g X| = |2 * τ * (f X * g X)| := by
      rw [abs_mul (2 * τ) (f X * g X), abs_of_nonneg (mul_nonneg zero_le_two hτ.le)]
    rw [e, abs_le]
    constructor
    · nlinarith [sq_nonneg (f X + τ * g X)]
    · nlinarith [sq_nonneg (f X - τ * g X)]
  unfold levelNorm levelMean
  exact density_mean_abs_le_sqrt (linkHaar4D G (scaleBox4D k Nc)) (fun X ↦ (hWpos X).le)
    (integrable_continuous_linkHaar4D G (hWc.mul hfg))
    (integrable_continuous_linkHaar4D G (hWc.mul hf2))
    (integrable_continuous_linkHaar4D G (hWc.mul hg2))
    (fun X ↦ sq_nonneg (f X)) (fun X ↦ sq_nonneg (g X)) hall

/-- **(2) `levelMean_sq_towerBlock_le_succ`.** For `k < r` the second moment of the block of a
    continuous function at the level `k` is at most the second moment of its block at the
    level `k + 1`. -/
theorem levelMean_sq_towerBlock_le_succ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r k : ℕ} (hk : k < r)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ towerBlock s aSeq β₀ Nc r F k X ^ 2) ≤
      levelMean s aSeq β₀ Nc r (k + 1)
        (fun U ↦ towerBlock s aSeq β₀ Nc r F (k + 1) U ^ 2) := by
  have h0 := levelCov_self_nonneg hs hs_conj aSeq β₀ Nc r F k
  rw [levelCov_eq_sub hs hs_conj aSeq β₀ Nc hk hF hF] at h0
  have e1 : (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      towerBlock s aSeq β₀ Nc r F (k + 1) U ^ 2) =
      fun U ↦ towerBlock s aSeq β₀ Nc r F (k + 1) U * towerBlock s aSeq β₀ Nc r F (k + 1) U := by
    funext U
    ring
  have e2 : (fun X : Link4D (scaleBox4D k Nc) → G ↦ towerBlock s aSeq β₀ Nc r F k X ^ 2) =
      fun X ↦ towerBlock s aSeq β₀ Nc r F k X * towerBlock s aSeq β₀ Nc r F k X := by
    funext X
    ring
  rw [e1, e2]
  linarith

/-- **(2) `levelNorm_towerBlock_le_succ`.** For `k < r` the norm of the block of a continuous
    function at the level `k` is at most the norm of its block at the level `k + 1`. -/
theorem levelNorm_towerBlock_le_succ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r k : ℕ} (hk : k < r)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    levelNorm s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r F k) ≤
      levelNorm s aSeq β₀ Nc r (k + 1) (towerBlock s aSeq β₀ Nc r F (k + 1)) := by
  unfold levelNorm
  exact Real.sqrt_le_sqrt (levelMean_sq_towerBlock_le_succ hs hs_conj aSeq β₀ Nc hk hF)

/-- **(2) `exceptNorm_le`.** For `j < r`, a measurable set `E` of fields of the level `j` and a
    continuous `P`: the norm of the exceptional set is at most the root of the product of the
    root of the weight of `E` and the root of the mean of `P⁴` at the level `j + 1`. -/
theorem exceptNorm_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E) :
    exceptNorm s aSeq β₀ Nc r j E P ≤
      Real.sqrt (Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) *
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 4))) := by
  unfold exceptNorm
  exact Real.sqrt_le_sqrt (levelMean_indicator_mul_step_sq_le hs hs_conj aSeq β₀ Nc hj hP hE)

/-! ## Section 3. The covariance of a level in the letters of the norms -/

/-- **(3) `abs_levelCov_le_levelNorm`.** THE COVARIANCE OF A LEVEL IN SECOND MOMENTS (root 2638)
    in the letters of the norms of a level. -/
theorem abs_levelCov_le_levelNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {P Q : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ Xf : Link4D (scaleBox4D j Nc) → G, Xf ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ Xf)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U) :
    |levelCov s aSeq β₀ Nc r H F j| ≤
      (Real.exp (2 * δ) - 1) *
            (levelNorm s aSeq β₀ Nc r (j + 1) P * levelNorm s aSeq β₀ Nc r (j + 1) Q) +
          exceptNorm s aSeq β₀ Nc r j E P * levelNorm s aSeq β₀ Nc r (j + 1) Q +
        levelNorm s aSeq β₀ Nc r (j + 1)
            (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) *
          levelNorm s aSeq β₀ Nc r (j + 1) (towerBlock s aSeq β₀ Nc r F (j + 1)) +
      levelNorm s aSeq β₀ Nc r (j + 1) P *
        levelNorm s aSeq β₀ Nc r (j + 1)
          (fun U ↦ towerBlock s aSeq β₀ Nc r F (j + 1) U - Q U) := by
  unfold levelNorm exceptNorm
  exact abs_levelCov_le_second_moments hs hs_conj aSeq β₀ Nc hj hNf hH hF hP hQ Λ_F T hδ hE
    hrel hP_reads hQ_off

/-! ## Section 4. A rule of sums -/

/-- **(4) `sum_mul_lin_four`.** A weighted sum of a combination of four families is the
    combination of the four weighted sums. -/
theorem sum_mul_lin_four {κ : Type*} (t : Finset κ) (w x₁ x₂ x₃ x₄ : κ → ℝ)
    (α₁ α₂ α₃ α₄ : ℝ) :
    ∑ k ∈ t, w k * (α₁ * x₁ k + α₂ * x₂ k + α₃ * x₃ k + α₄ * x₄ k) =
      α₁ * ∑ k ∈ t, w k * x₁ k + α₂ * ∑ k ∈ t, w k * x₂ k + α₃ * ∑ k ∈ t, w k * x₃ k +
        α₄ * ∑ k ∈ t, w k * x₄ k := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ## Section 5. The covariance of a level of two weighted sums -/

/-- **(5) `abs_levelCov_weighted_sums_le_levelNorm`.** THE COVARIANCE OF A LEVEL OF TWO WEIGHTED
    SUMS IN SECOND MOMENTS OF LOCAL FUNCTIONS: for `j < r`, continuous `φ i`, `ψ k` of the
    finest field, continuous `P i` that read the tree gauge on one region, continuous `Q k`
    constant along the links of one set `T`, and a measurable set `E` of fields of the level
    `j` off which the step has the relative mixing `RelativeW` with the number `δ`: the
    covariance of the level `j` of `∑ c i φ i` and `∑ d k ψ k` is at most the sum over the
    pairs of `|c i| |d k|` times the bound of root 2638 at the pair, in the form of four
    products of weighted sums of norms. -/
theorem abs_levelCov_weighted_sums_le_levelNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {ι κ : Type*} (S : Finset ι) (t : Finset κ) (c : ι → ℝ) (d : κ → ℝ)
    {φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ}
    {ψ : κ → (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ k, Continuous (ψ k))
    {P : ι → (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    {Q : κ → (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hP : ∀ i, Continuous (P i)) (hQ : ∀ k, Continuous (Q k))
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ Xf : Link4D (scaleBox4D j Nc) → G, Xf ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ Xf)
    (hP_reads : ∀ i ∈ S, ReadsTreeGaugeOn hNf Λ_F (P i))
    (hQ_off : ∀ k ∈ t, ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q k (patchLinks T u U) = Q k U) :
    |levelCov s aSeq β₀ Nc r (fun U ↦ ∑ i ∈ S, c i * φ i U)
        (fun U ↦ ∑ k ∈ t, d k * ψ k U) j| ≤
      (Real.exp (2 * δ) - 1) *
            ((∑ i ∈ S, |c i| * levelNorm s aSeq β₀ Nc r (j + 1) (P i)) *
              ∑ k ∈ t, |d k| * levelNorm s aSeq β₀ Nc r (j + 1) (Q k)) +
          (∑ i ∈ S, |c i| * exceptNorm s aSeq β₀ Nc r j E (P i)) *
            (∑ k ∈ t, |d k| * levelNorm s aSeq β₀ Nc r (j + 1) (Q k)) +
        (∑ i ∈ S, |c i| * levelNorm s aSeq β₀ Nc r (j + 1)
            (fun U ↦ towerBlock s aSeq β₀ Nc r (φ i) (j + 1) U - P i U)) *
          (∑ k ∈ t, |d k| * levelNorm s aSeq β₀ Nc r (j + 1)
            (towerBlock s aSeq β₀ Nc r (ψ k) (j + 1))) +
      (∑ i ∈ S, |c i| * levelNorm s aSeq β₀ Nc r (j + 1) (P i)) *
        ∑ k ∈ t, |d k| * levelNorm s aSeq β₀ Nc r (j + 1)
          (fun U ↦ towerBlock s aSeq β₀ Nc r (ψ k) (j + 1) U - Q k U) := by
  -- the letters of the bound
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℝ, k₀ = Real.exp (2 * δ) - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = fun i ↦ levelNorm s aSeq β₀ Nc r (j + 1) (P i) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ι → ℝ, e = fun i ↦ exceptNorm s aSeq β₀ Nc r j E (P i) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ι → ℝ, f = fun i ↦ levelNorm s aSeq β₀ Nc r (j + 1)
      (fun U ↦ towerBlock s aSeq β₀ Nc r (φ i) (j + 1) U - P i U) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : κ → ℝ, b = fun k ↦ levelNorm s aSeq β₀ Nc r (j + 1) (Q k) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : κ → ℝ, g = fun k ↦ levelNorm s aSeq β₀ Nc r (j + 1)
      (towerBlock s aSeq β₀ Nc r (ψ k) (j + 1)) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : κ → ℝ, h = fun k ↦ levelNorm s aSeq β₀ Nc r (j + 1)
      (fun U ↦ towerBlock s aSeq β₀ Nc r (ψ k) (j + 1) U - Q k U) := ⟨_, rfl⟩
  -- the bound of one pair
  have hpair : ∀ i ∈ S, ∀ k ∈ t, |levelCov s aSeq β₀ Nc r (φ i) (ψ k) j| ≤
      k₀ * (a i * b k) + e i * b k + f i * g k + a i * h k := fun i hi k hk ↦ by
    rw [hk₀, ha, he, hf, hb, hg, hh]
    exact abs_levelCov_le_levelNorm hs hs_conj aSeq β₀ Nc hj hNf (hφ i) (hψ k) (hP i) (hQ k)
      Λ_F T hδ hE hrel (hP_reads i hi) (hQ_off k hk)
  -- the covariance of the two sums as a double sum
  have hF : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ ∑ k ∈ t, d k * ψ k U) :=
    continuous_finsetSum t fun k _ ↦ continuous_const.mul (hψ k)
  rw [levelCov_weighted_sum_left hs hs_conj aSeq β₀ Nc hj S c hφ hF]
  have h2 : ∀ i ∈ S,
      c i * levelCov s aSeq β₀ Nc r (φ i) (fun U ↦ ∑ k ∈ t, d k * ψ k U) j =
        c i * ∑ k ∈ t, d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j := fun i _ ↦ by
    rw [levelCov_weighted_sum_right hs hs_conj aSeq β₀ Nc hj t d (hφ i) hψ]
  rw [Finset.sum_congr rfl h2]
  -- the bound in the letters
  have hfinal : |∑ i ∈ S, c i * ∑ k ∈ t, d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j| ≤
      k₀ * ((∑ i ∈ S, |c i| * a i) * ∑ k ∈ t, |d k| * b k) +
          (∑ i ∈ S, |c i| * e i) * (∑ k ∈ t, |d k| * b k) +
        (∑ i ∈ S, |c i| * f i) * (∑ k ∈ t, |d k| * g k) +
      (∑ i ∈ S, |c i| * a i) * ∑ k ∈ t, |d k| * h k := by
    obtain ⟨Bq, hBq⟩ : ∃ Bq : ℝ, Bq = ∑ k ∈ t, |d k| * b k := ⟨_, rfl⟩
    obtain ⟨Bg, hBg⟩ : ∃ Bg : ℝ, Bg = ∑ k ∈ t, |d k| * g k := ⟨_, rfl⟩
    obtain ⟨Bh, hBh⟩ : ∃ Bh : ℝ, Bh = ∑ k ∈ t, |d k| * h k := ⟨_, rfl⟩
    have hinner : ∀ i ∈ S, |∑ k ∈ t, d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j| ≤
        k₀ * a i * Bq + e i * Bq + f i * Bg + a i * Bh := fun i hi ↦ by
      calc |∑ k ∈ t, d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j|
          ≤ ∑ k ∈ t, |d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ t, |d k| * (k₀ * a i * b k + e i * b k + f i * g k + a i * h k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hp := hpair i hi k hk
            have e1 : k₀ * a i * b k = k₀ * (a i * b k) := by ring
            rw [e1]
            exact hp
        _ = k₀ * a i * Bq + e i * Bq + f i * Bg + a i * Bh := by
            rw [hBq, hBg, hBh]
            exact sum_mul_lin_four t (fun k ↦ |d k|) b b g h (k₀ * a i) (e i) (f i) (a i)
    rw [← hBq, ← hBg, ← hBh]
    calc |∑ i ∈ S, c i * ∑ k ∈ t, d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j|
        ≤ ∑ i ∈ S, |c i * ∑ k ∈ t, d k * levelCov s aSeq β₀ Nc r (φ i) (ψ k) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, |c i| * (k₀ * a i * Bq + e i * Bq + f i * Bg + a i * Bh) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hinner i hi) (abs_nonneg _)
      _ = ∑ i ∈ S, |c i| * (k₀ * Bq * a i + Bq * e i + Bg * f i + Bh * a i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = k₀ * Bq * ∑ i ∈ S, |c i| * a i + Bq * ∑ i ∈ S, |c i| * e i +
            Bg * ∑ i ∈ S, |c i| * f i + Bh * ∑ i ∈ S, |c i| * a i :=
          sum_mul_lin_four S (fun i ↦ |c i|) a e f a (k₀ * Bq) Bq Bg Bh
      _ = k₀ * ((∑ i ∈ S, |c i| * a i) * Bq) + (∑ i ∈ S, |c i| * e i) * Bq +
            (∑ i ∈ S, |c i| * f i) * Bg + (∑ i ∈ S, |c i| * a i) * Bh := by ring
  rw [hk₀, ha, he, hf, hb, hg, hh] at hfinal
  exact hfinal

end

end Aperanton.CovarianceOfALevelOfTwoWeightedSumsInSecondMomentsOfLocalFunctions4D
