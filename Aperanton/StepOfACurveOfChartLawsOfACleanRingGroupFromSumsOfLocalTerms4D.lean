/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
import Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D

/-!
# A step of a curve of chart laws of a clean ring group, from sums of local terms

Namespace
`Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The data of a step of a curve in a moving frame, `MovingStep`, and the second difference of
three means along a curve with no cubic remainder, `abs_meanSecondDiff3_curve_le` (root 2153);
the covariances of sums of local terms of the chart of a clean punctured ring group over its
shells (root 2161); `CleanSharpExterior` and `ReadsShells` (root 2160); `SharpChartConvexity`
(root 2132); the covariance of two Lipschitz functions under a midpoint convex law and the sum
over the shells (root 2156).

## What it proves

1. `LipOnBox D r f Lc`: `f` is `Lc`-Lipschitz on the box of the radius `r`, in the Euclidean
   distance. `LipOnBox.mono`, `lipOnBox_sum`: a larger constant; a finite sum.
2. `one_le_shellConst`, `sum_shell_weights_le`: `shellConst p θ ≥ 1`; numbers at most
   `B ϑ ^ (d q)` with at most `N' (k + 1) ^ P'` at the shell `k` have a sum of at most
   `B N' shellConst P' ϑ`.
3. `ShellTerms L hNf z₀ r_in M H w S d g N P`: a family of local terms of the chart of a
   punctured ring group: every term is continuous and reads the shells `d p, …, d p + w`,
   `d p ≤ M`, and the terms at the shell `k` are at most `N (k + 1) ^ P`.
4. `LocalStepData`: THE LOCAL DATA OF A STEP. At a base point `s` and a step `τ` of a curve of
   potentials `Q` and functions `φ`: `φ s` is the sum of local terms `g p`, each
   `Lg`-Lipschitz on the box; `Q (s ± τ) = Q s - τ ∑ u± + k±` with local terms `u± q` that
   are at most `bu ϑ ^ (d q)` on the box and `Lu ϑ ^ (d q)`-Lipschitz, and `u+ + u- = τ u2`
   with `u2 q` `Lu₂ ϑ ^ (d q)`-Lipschitz; `φ (s ± τ) = φ s + τ δ±` with `δ±` continuous,
   `Lδ`-Lipschitz and at most `a₁` on the box, and `δ+ + δ- = τ φ₂` with `φ₂` continuous and
   at most `m₂` on the box.
5. `localStepConst`: the constant of a step,
   `c₂ + c₃ + 2 e c₁ + m₂ + 2 c₄` with `C_m = (1 + (ℓ / κ) ^ 2) / κ / θ ^ (w + 3)`,
   `c₁ = 2 (C_m Lg Lu) N N' shellConst P θ shellConst (P + P') ϑ`, `c₂` the same with `Lu₂`,
   `c₃ = 2 (C_m (Lg (2 bu Lu))) N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`,
   `e = bu N' shellConst P' ϑ`, `c₄ = Lδ (Lu N' shellConst P' ϑ) / κ`.
6. `movingStep_of_localStepData`: THE DATA OF A STEP FROM SUMS OF LOCAL TERMS. For a group with
   `SharpChartConvexity`, on a punctured ring group whose exterior is clean at the base point:
   the local data of a step for the chart laws of a curve of backgrounds and coarse fields
   give `MovingStep` with the suprema `a₁`, `bu N' shellConst P' ϑ` and the constant
   `localStepConst`.
7. `abs_meanSecondDiff3_le_of_localStepData`: THE SECOND DIFFERENCE OF THE THREE MEANS. With
   the exterior clean at every point of the curve between `-t` and `t` and the local data at
   every base point and every step up to `1 / (8 bu N' shellConst P' ϑ)`:
   `|meanSecondDiff3 (Q (-t)) (Q 0) (Q t) (φ (-t)) (φ 0) (φ t)| ≤ localStepConst t ^ 2`.

## The constant at the values its hypotheses force

`localStepConst` holds no number of the terms, no number of the shells and no dimension of
the chart. `C_m` is a number free of `β` over `κ ≥ a_ker β / (16·10⁸)`. For the dilation
defect at the dial `κ_d ≤ β` on the box of the radius `R / sqrt β`: `Lg` and `Lδ` of the
order `(μ - 1) R²`, `Lu`, `Lu₂` of the order `sqrt β R`, `bu` of the order `R²`, `m₂` of the
order `(μ - 1) R³ / sqrt κ_d`: every part of `localStepConst` is `(μ - 1)` times a number
free of the dial over `sqrt κ_d`, the order the hypothesis `hchart` of root 2066 asks, with
`t ^ 2` the square of the step of the coarse link.

## The fields it works towards

The hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt`
(root 2066): statement 7 with `Q s` the regional chart potential at the dial `μ ^ 2 κ` at
the exact frame of the coarse field `V s` and `φ s` its dilation defect is that hypothesis for
the stencil `V (-t)`, `V 0`, `V t`.

## Domain of the theorems

1, 2: every dimension. 3 to 7: groups with `SharpChartConvexity` (SU(2):
`su2_sharpChartConvexity`, root 2132); punctured ring groups of every number of shells; every
curve of backgrounds and coarse fields with a clean exterior; every two index types of the
local terms.
-/

set_option autoImplicit false

namespace Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D

noncomputable section

/-! ## Section 1. Lipschitz functions on a box, and sums over the shells -/

/-- A function is `Lc`-Lipschitz on the box of the radius `r`, in the Euclidean distance. -/
def LipOnBox (D : ℕ) (r : ℝ) (f : (Fin D → ℝ) → ℝ) (Lc : ℝ) : Prop :=
  ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, x' i ∈ Set.Icc (-r) r) →
    |f x - f x'| ≤ Lc * Real.sqrt (∑ i, (x i - x' i) ^ 2)

/-- A function that is Lipschitz on a box with a constant is Lipschitz with every larger
    one. -/
theorem LipOnBox.mono {D : ℕ} {r Lc Lc' : ℝ} {f : (Fin D → ℝ) → ℝ} (h : LipOnBox D r f Lc)
    (hL : Lc ≤ Lc') : LipOnBox D r f Lc' :=
  fun x x' hx hx' ↦ (h x x' hx hx').trans
    (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))

/-- A finite sum of functions that are Lipschitz on a box is Lipschitz with the sum of the
    constants. -/
theorem lipOnBox_sum {D : ℕ} {r : ℝ} {ι : Type*} (T : Finset ι)
    (u : ι → (Fin D → ℝ) → ℝ) (c : ι → ℝ) (h : ∀ q ∈ T, LipOnBox D r (u q) (c q)) :
    LipOnBox D r (fun x ↦ ∑ q ∈ T, u q x) (∑ q ∈ T, c q) := by
  intro x x' hx hx'
  have e : (∑ q ∈ T, u q x) - ∑ q ∈ T, u q x' = ∑ q ∈ T, (u q x - u q x') := by
    rw [Finset.sum_sub_distrib]
  change |(∑ q ∈ T, u q x) - ∑ q ∈ T, u q x'| ≤ _
  rw [e, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q hq ↦ h q hq x x' hx hx')

/-- The constant of the shells is at least one. -/
theorem one_le_shellConst (p : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : 1 ≤ shellConst p θ := by
  have hs := summable_shell_weight p h0 h1
  have h := hs.le_tsum 0 fun j _ ↦ mul_nonneg (pow_nonneg (by positivity) p) (pow_nonneg h0 j)
  simpa [shellConst] using h

/-- Numbers at most `B ϑ ^ (d q)`, with at most `N' (k + 1) ^ P'` of them at the shell `k`,
    have a sum of at most `B N' shellConst P' ϑ`. -/
theorem sum_shell_weights_le {ι : Type*} (T : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    {B N' ϑ : ℝ} {P' : ℕ} (hB : 0 ≤ B) (hN' : 0 ≤ N') (h0 : 0 ≤ ϑ) (h1 : ϑ < 1)
    (hc : ∀ q ∈ T, c q ≤ B * ϑ ^ d q)
    (hcard : ∀ k : ℕ, ((T.filter fun q ↦ d q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    ∑ q ∈ T, c q ≤ B * N' * shellConst P' ϑ := by
  have h := sum_le_of_shell_decay_poly (P := 0) T d c hB hN' h0 h1
    (fun q hq ↦ by
      rw [pow_zero, one_mul]
      exact hc q hq) hcard
  rw [Nat.zero_add] at h
  exact h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. Families of local terms and the local data of a step -/

/-- **A family of local terms of the chart of a punctured ring group**: every term is
    continuous and reads the shells `d p, …, d p + w` with `d p ≤ M`, and the terms at the
    shell `k` are at most `N (k + 1) ^ P`. -/
def ShellTerms (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (w : ℕ) {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (N : ℝ) (P : ℕ) : Prop :=
  (∀ p ∈ S, d p ≤ M ∧ Continuous (g p) ∧
    ReadsShells L hNf z₀ r_in M H (d p) (d p + w) (g p)) ∧
  ∀ k : ℕ, ((S.filter fun p ↦ d p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P

/-- **THE LOCAL DATA OF A STEP OF A CURVE.** At the base point `s` and the step `τ`: the
    function `φ s` is a sum of local terms; the potentials at `s ± τ` are the potential at `s`
    less `τ` times sums of local terms whose sizes fall with the shell, up to constants, and
    the sum of the two changes is `τ ^ 2` times a sum of local terms; the functions at `s ± τ`
    are the function at `s` plus `τ` times Lipschitz changes whose sum is `τ ^ 2` times a
    bounded function. -/
def LocalStepData (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (r_sf : ℝ) (w : ℕ) {ι ι' : Type*} (S : Finset ι)
    (T : Finset ι')
    (Q φ : ℝ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' : ℝ) (P P' : ℕ) : Prop :=
  ∃ (dS : ι → ℕ) (dT : ι' → ℕ)
    (g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (up um u2 : ι' →
      (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (kp km : ℝ)
    (δp δm φ₂ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ),
    ShellTerms L hNf z₀ r_in M H w S dS g N P ∧
    (∀ p ∈ S, LipOnBox _ r_sf (g p) Lg) ∧
    (∀ x, φ s x = ∑ p ∈ S, g p x) ∧
    ShellTerms L hNf z₀ r_in M H w T dT up N' P' ∧
    ShellTerms L hNf z₀ r_in M H w T dT um N' P' ∧
    ShellTerms L hNf z₀ r_in M H w T dT u2 N' P' ∧
    (∀ q ∈ T, LipOnBox _ r_sf (up q) (Lu * ϑ ^ dT q) ∧
      LipOnBox _ r_sf (um q) (Lu * ϑ ^ dT q) ∧ LipOnBox _ r_sf (u2 q) (Lu₂ * ϑ ^ dT q) ∧
      (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |up q x| ≤ bu * ϑ ^ dT q) ∧
      (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |um q x| ≤ bu * ϑ ^ dT q) ∧
      ∀ x, up q x + um q x = τ * u2 q x) ∧
    (∀ x, Q (s + τ) x = Q s x - τ * (∑ q ∈ T, up q x) + kp) ∧
    (∀ x, Q (s - τ) x = Q s x - τ * (∑ q ∈ T, um q x) + km) ∧
    Continuous δp ∧ Continuous δm ∧ Continuous φ₂ ∧
    (∀ x, φ (s + τ) x = φ s x + τ * δp x) ∧ (∀ x, φ (s - τ) x = φ s x + τ * δm x) ∧
    (∀ x, δp x + δm x = τ * φ₂ x) ∧
    LipOnBox _ r_sf δp Lδ ∧ LipOnBox _ r_sf δm Lδ ∧
    (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |δp x| ≤ a₁) ∧
    (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |δm x| ≤ a₁) ∧
    ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |φ₂ x| ≤ m₂

/-- **The constant of a step from sums of local terms.** -/
def localStepConst (κ ℓ θ ϑ Lg Lu Lu₂ bu Lδ m₂ N N' : ℝ) (w P P' : ℕ) : ℝ :=
  2 * ((1 + (ℓ / κ) ^ 2) / κ / θ ^ (w + 3) * (Lg * Lu₂)) * N * N' * shellConst P θ *
      shellConst (P + P') ϑ +
    2 * ((1 + (ℓ / κ) ^ 2) / κ / θ ^ (w + 3) * (Lg * (2 * bu * Lu))) * N * shellConst P θ *
      (N' * shellConst (P + 1 + P') ϑ) ^ 2 +
    2 * (bu * N' * shellConst P' ϑ) *
      (2 * ((1 + (ℓ / κ) ^ 2) / κ / θ ^ (w + 3) * (Lg * Lu)) * N * N' * shellConst P θ *
        shellConst (P + P') ϑ) +
    m₂ + 2 * (Lδ * (Lu * N' * shellConst P' ϑ) / κ)

/-- A clean exterior at a radius of the chart is a clean exterior at every larger radius. -/
theorem cleanSharpExterior_mono (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {a_ker β r_sf r_plaq r_align r_0 r_0' : ℝ}
    {W_bg : NonTreeIn4D Nc Nf hNf Λ → G} {W_out : NonTreeOut4D Nc Nf hNf Λ → G}
    {V : Link4D Nc → G} (hr : r_0 ≤ r_0')
    (h : CleanSharpExterior L hNf Λ a_ker β r_sf r_plaq r_align r_0 W_bg W_out V) :
    CleanSharpExterior L hNf Λ a_ker β r_sf r_plaq r_align r_0' W_bg W_out V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7.trans hr, h8, h9, h10, h11⟩

/-! ## Section 3. The data of a step from sums of local terms -/

/-- **THE DATA OF A STEP OF A CURVE OF CHART LAWS FROM SUMS OF LOCAL TERMS.** For a group with
    `SharpChartConvexity`, on a punctured ring group whose exterior is clean at the base
    point `s`: the local data of the step `τ` for the chart laws of a curve of backgrounds
    `Bg` and coarse fields `Vc` and a curve of functions `φ` give `MovingStep` with the
    suprema `a₁` and `bu N' shellConst P' ϑ` and the constant `localStepConst`. -/
theorem movingStep_of_localStepData {ι ι' : Type*}
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align θ ϑ Lg Lu Lu₂ bu Lδ a₁ m₂ N N' s τ : ℝ} {w P P' : ℕ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (Vc : ℝ → Link4D Nc → G)
        (φ : ℝ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
        (S : Finset ι) (T : Finset ι'),
        CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf r_plaq r_align
          r_0 (Bg s) W_out (Vc s) →
        0 < θ → θ < 1 →
        Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
          (annulusCleanCrossConst L (a_ker * β) β ^ 2 + kappaSharpChart L a_ker β ^ 2)) ≤ θ →
        0 < ϑ → ϑ < 1 → 0 < Lg → 0 < Lu → 0 < Lu₂ → 0 < bu → 0 < Lδ → 0 ≤ N → 0 < N' →
        LocalStepData L hNf z₀ r_in M H r_sf w S T
          (fun s' ↦ regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * β) β (Bg s') W_out (Vc s')) φ s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' P P' →
        MovingStep (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
          (fun s' ↦ regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * β) β (Bg s') W_out (Vc s')) φ s τ a₁ (bu * N' * shellConst P' ϑ)
          (localStepConst (kappaSharpChart L a_ker β)
            (annulusCleanCrossConst L (a_ker * β) β) θ ϑ Lg Lu Lu₂ bu Lδ m₂ N N' w P P') := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hsum⟩ :=
    puncturedChartLaw_boxCov_sums_le_sharp (ι := ι) (ι' := ι') L hS
  obtain ⟨r₂, hr₂_pos, -, -, hsq⟩ :=
    puncturedChartLaw_boxCov_sum_sq_sum_le_sharp (ι := ι) (ι' := ι') L hS
  obtain ⟨r₃, hr₃_pos, -, -, hconv⟩ := hS
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos),
    (min_le_left _ _).trans_lt hr₁_lt, (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker β r_sf r_plaq r_align θ ϑ Lg Lu Lu₂ bu Lδ a₁ m₂ N N'
    s τ w P P' Bg W_out Vc φ S T hclean hθ hθ1 hθθ hϑ hϑ1 hLg hLu hLu₂ hbu hLδ hN hN' hdata
  have hclean₁ := cleanSharpExterior_mono L hNf _ (min_le_left r₁ (min r₂ r₃)) hclean
  have hclean₂ := cleanSharpExterior_mono L hNf _
    ((min_le_right r₁ (min r₂ r₃)).trans (min_le_left r₂ r₃)) hclean
  obtain ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le, hr_cap, -, hplaq_col,
    halign_act⟩ := hclean
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv hNf (puncturedAnnulus4D z₀ r_in M H) (Bg s) W_out
    (Vc s) ha_pos ha_one ha4 hrsf_pos.le hrplaq hralign
    (hrm_le.trans ((min_le_right r₁ (min r₂ r₃)).trans (min_le_right r₂ r₃))) hplaq_col
    halign_act hr_cap
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨dS, dT, g, up, um, u2, kp, km, δp, δm, φ₂, ⟨hg, hcardS⟩, hg_lip, hφeq, ⟨hup, hcardT⟩,
    ⟨hum, -⟩, ⟨hu2, -⟩, hT, hQp, hQm, hδpc, hδmc, hφ₂c, hφp, hφm, hδsum, hδp_lip, hδm_lip,
    hδp_sup, hδm_sup, hφ₂_sup⟩ := hdata
  have eφ : φ s = fun x ↦ ∑ p ∈ S, g p x := funext hφeq
  have hsC : 1 ≤ shellConst P' ϑ := one_le_shellConst P' hϑ.le hϑ1
  have hb_pos : 0 < Lu * N' * shellConst P' ϑ :=
    mul_pos (mul_pos hLu hN') (lt_of_lt_of_le one_pos hsC)
  -- the hypotheses of the two statements on the sums
  have hgS : ∀ p ∈ S, dS p ≤ M ∧ Continuous (g p) ∧
      ReadsShells L hNf z₀ r_in M H (dS p) (dS p + w) (g p) ∧
      ∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
        |g p x - g p x'| ≤ Lg * Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
    fun p hp ↦ ⟨(hg p hp).1, (hg p hp).2.1, (hg p hp).2.2, hg_lip p hp⟩
  -- the three sums of the changes of the potential
  have hUp_c : Continuous fun x ↦ ∑ q ∈ T, up q x :=
    continuous_finsetSum T fun q hq ↦ (hup q hq).2.1
  have hUm_c : Continuous fun x ↦ ∑ q ∈ T, um q x :=
    continuous_finsetSum T fun q hq ↦ (hum q hq).2.1
  have hU2_c : Continuous fun x ↦ ∑ q ∈ T, u2 q x :=
    continuous_finsetSum T fun q hq ↦ (hu2 q hq).2.1
  have hsup : ∀ v : ι' →
      (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ,
      (∀ q ∈ T, ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |v q x| ≤ bu * ϑ ^ dT q) →
      ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf,
        |∑ q ∈ T, v q x| ≤ bu * N' * shellConst P' ϑ := by
    intro v hv x hx
    have hx' : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ hx i (Set.mem_univ i)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_shell_weights_le T dT (fun q ↦ |v q x|) hbu.le hN'.le hϑ.le hϑ1
        (fun q hq ↦ hv q hq x hx') hcardT)
  have hlipU : ∀ v : ι' →
      (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ,
      (∀ q ∈ T, LipOnBox _ r_sf (v q) (Lu * ϑ ^ dT q)) →
      LipOnBox _ r_sf (fun x ↦ ∑ q ∈ T, v q x) (Lu * N' * shellConst P' ϑ) := by
    intro v hv
    exact (lipOnBox_sum T v (fun q ↦ Lu * ϑ ^ dT q) hv).mono
      (sum_shell_weights_le T dT (fun q ↦ Lu * ϑ ^ dT q) hLu.le hN'.le hϑ.le hϑ1
        (fun q _ ↦ le_rfl) hcardT)
  have hUp_sup := hsup up fun q hq ↦ (hT q hq).2.2.2.1
  have hUm_sup := hsup um fun q hq ↦ (hT q hq).2.2.2.2.1
  have hUp_lip := hlipU up fun q hq ↦ (hT q hq).1
  have hUm_lip := hlipU um fun q hq ↦ (hT q hq).2.1
  -- the covariances of the function with the changes
  have hc₁ : ∀ v : ι' →
      (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ,
      (∀ q ∈ T, dT q ≤ M ∧ Continuous (v q) ∧
        ReadsShells L hNf z₀ r_in M H (dT q) (dT q + w) (v q)) →
      ∀ {Lv : ℝ}, 0 < Lv → (∀ q ∈ T, LipOnBox _ r_sf (v q) (Lv * ϑ ^ dT q)) →
      |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * β) β (Bg s) W_out (Vc s)) (φ s) (fun x ↦ ∑ q ∈ T, v q x)| ≤
        2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
              kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
            θ ^ (w + 3) * (Lg * Lv)) * N * N' * shellConst P θ * shellConst (P + P') ϑ := by
    intro v hv Lv hLv hv_lip
    rw [eφ]
    exact hsum hNf z₀ r_in M H (Bg s) W_out (Vc s) hclean₁ hθ hθ1 hθθ w S T dS dT g v hLg hLv
      hϑ hϑ1 hN hN'.le hgS
      (fun q hq ↦ ⟨(hv q hq).1, (hv q hq).2.1, (hv q hq).2.2, hv_lip q hq⟩) hcardS hcardT
  have hc₃ : ∀ v : ι' →
      (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ,
      (∀ q ∈ T, dT q ≤ M ∧ Continuous (v q) ∧
        ReadsShells L hNf z₀ r_in M H (dT q) (dT q + w) (v q)) →
      (∀ q ∈ T, LipOnBox _ r_sf (v q) (Lu * ϑ ^ dT q)) →
      (∀ q ∈ T, ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |v q x| ≤ bu * ϑ ^ dT q) →
      |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * β) β (Bg s) W_out (Vc s)) (φ s)
          (fun x ↦ (∑ q ∈ T, v q x) * (∑ q ∈ T, v q x))| ≤
        2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
              kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
            θ ^ (w + 3) * (Lg * (2 * bu * Lu))) * N * shellConst P θ *
          (N' * shellConst (P + 1 + P') ϑ) ^ 2 := by
    intro v hv hv_lip hv_sup
    rw [eφ]
    exact hsq hNf z₀ r_in M H (Bg s) W_out (Vc s) hclean₂ hθ hθ1 hθθ w S T dS dT g v hLg hLu
      hbu hϑ hϑ1 hN hN'.le hgS
      (fun q hq ↦ ⟨(hv q hq).1, (hv q hq).2.1, (hv q hq).2.2, hv_sup q hq, hv_lip q hq⟩)
      hcardS hcardT
  -- the covariances of the changes of the function with the changes of the potential
  have hc₄ : ∀ {δ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
      {U : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ},
      Continuous δ → Continuous U → LipOnBox _ r_sf δ Lδ →
      LipOnBox _ r_sf U (Lu * N' * shellConst P' ϑ) →
      |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * β) β (Bg s) W_out (Vc s)) δ U| ≤
        Lδ * (Lu * N' * shellConst P' ϑ) / kappaSharpChart L a_ker β :=
    fun hδc hUc hδl hUl ↦
      abs_boxCov_le_of_lipschitz hlt hκ_pos hLδ hb_pos hW_c hδc hUc hW_sc hδl hUl
  refine ⟨fun x ↦ ∑ q ∈ T, up q x, fun x ↦ ∑ q ∈ T, um q x, fun x ↦ ∑ q ∈ T, u2 q x, δp, δm,
    φ₂, kp, km, bu * N' * shellConst P' ϑ,
    2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
          kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
        θ ^ (w + 3) * (Lg * Lu)) * N * N' * shellConst P θ * shellConst (P + P') ϑ,
    2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
          kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
        θ ^ (w + 3) * (Lg * Lu₂)) * N * N' * shellConst P θ * shellConst (P + P') ϑ,
    2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
          kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
        θ ^ (w + 3) * (Lg * (2 * bu * Lu))) * N * shellConst P θ *
      (N' * shellConst (P + 1 + P') ϑ) ^ 2,
    Lδ * (Lu * N' * shellConst P' ϑ) / kappaSharpChart L a_ker β, m₂,
    hUp_c, hUm_c, hU2_c, hδpc, hδmc, hφ₂c, hQp, hQm, hφp, hφm, ?_, hδsum, ?_, ?_, hUp_sup,
    hUm_sup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq ↦ (hT q hq).2.2.2.2.2 x
  · exact fun x hx ↦ hδp_sup x fun i ↦ hx i (Set.mem_univ i)
  · exact fun x hx ↦ hδm_sup x fun i ↦ hx i (Set.mem_univ i)
  · exact abs_boxProbExpect_le_of_abs_le hlt hW_c hUp_c hUp_sup
  · exact abs_boxProbExpect_le_of_abs_le hlt hW_c hUm_c hUm_sup
  · exact hc₁ u2 hu2 hLu₂ fun q hq ↦ (hT q hq).2.2.1
  · exact hc₁ up hup hLu fun q hq ↦ (hT q hq).1
  · exact hc₁ um hum hLu fun q hq ↦ (hT q hq).2.1
  · exact hc₃ up hup (fun q hq ↦ (hT q hq).1) fun q hq ↦ (hT q hq).2.2.2.1
  · exact hc₃ um hum (fun q hq ↦ (hT q hq).2.1) fun q hq ↦ (hT q hq).2.2.2.2.1
  · exact hc₄ hδpc hUp_c hδp_lip hUp_lip
  · exact hc₄ hδmc hUm_c hδm_lip hUm_lip
  · exact abs_boxProbExpect_le_of_abs_le hlt hW_c hφ₂c
      fun x hx ↦ hφ₂_sup x fun i ↦ hx i (Set.mem_univ i)
  · unfold localStepConst
    exact le_of_eq (by ring)

/-! ## Section 4. The second difference of the three means -/

/-- **THE SECOND DIFFERENCE OF THE MEANS OVER A STENCIL OF A CURVE OF CHART LAWS, FROM SUMS OF
    LOCAL TERMS.** For a group with `SharpChartConvexity`, on a punctured ring group, a curve
    of backgrounds `Bg` and coarse fields `Vc` whose exterior is clean at every point between
    `-t` and `t`, and a curve of functions `φ`: with the local data at every base point and
    every step up to `1 / (8 bu N' shellConst P' ϑ)`, the second difference of the means of
    `φ (-t)`, `φ 0`, `φ t` under the chart laws at `-t`, `0`, `t` is at most
    `localStepConst t ^ 2`. -/
theorem abs_meanSecondDiff3_le_of_localStepData {ι ι' : Type*}
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align θ ϑ Lg Lu Lu₂ bu Lδ a a₁ m₂ N N' t : ℝ} {w P P' : ℕ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (Vc : ℝ → Link4D Nc → G)
        (φ : ℝ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
        (S : Finset ι) (T : Finset ι'),
        0 ≤ t →
        (∀ s : ℝ, |s| ≤ t → CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
          r_sf r_plaq r_align r_0 (Bg s) W_out (Vc s)) →
        0 < θ → θ < 1 →
        Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
          (annulusCleanCrossConst L (a_ker * β) β ^ 2 + kappaSharpChart L a_ker β ^ 2)) ≤ θ →
        0 < ϑ → ϑ < 1 → 0 < Lg → 0 < Lu → 0 < Lu₂ → 0 < bu → 0 < Lδ → 0 ≤ N → 0 < N' →
        (∀ s : ℝ, Continuous (regStapledChartNegLogDensity L hNf
          (puncturedAnnulus4D z₀ r_in M H) (a_ker * β) β (Bg s) W_out (Vc s))) →
        (∀ s : ℝ, Continuous (φ s)) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf,
            |φ s x| ≤ a) →
        (∀ s τ : ℝ, 0 < τ → τ ≤ 1 / (8 * (bu * N' * shellConst P' ϑ)) → |s| + τ ≤ t →
          LocalStepData L hNf z₀ r_in M H r_sf w S T
            (fun s' ↦ regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              (a_ker * β) β (Bg s') W_out (Vc s')) φ s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' P P') →
        |meanSecondDiff3 (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              (a_ker * β) β (Bg (-t)) W_out (Vc (-t)))
            (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              (a_ker * β) β (Bg 0) W_out (Vc 0))
            (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              (a_ker * β) β (Bg t) W_out (Vc t))
            (φ (-t)) (φ 0) (φ t)| ≤
          localStepConst (kappaSharpChart L a_ker β)
            (annulusCleanCrossConst L (a_ker * β) β) θ ϑ Lg Lu Lu₂ bu Lδ m₂ N N' w P P' *
            t ^ 2 := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hstep₀⟩ :=
    movingStep_of_localStepData (ι := ι) (ι' := ι') L hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker β r_sf r_plaq r_align θ ϑ Lg Lu Lu₂ bu Lδ a a₁ m₂ N N'
    t w P P' Bg W_out Vc φ S T ht hclean hθ hθ1 hθθ hϑ hϑ1 hLg hLu hLu₂ hbu hLδ hN hN' hQc hφc
    ha hdata
  have hrsf_pos : 0 < r_sf := (hclean 0 (by rw [abs_zero]; exact ht)).2.2.2.1
  have hlt : -r_sf < r_sf := by linarith
  have hsC : 1 ≤ shellConst P' ϑ := one_le_shellConst P' hϑ.le hϑ1
  have hb : 0 < bu * N' * shellConst P' ϑ :=
    mul_pos (mul_pos hbu hN') (lt_of_lt_of_le one_pos hsC)
  have hτ₀ : 0 < 1 / (8 * (bu * N' * shellConst P' ϑ)) := by positivity
  have hτb : 1 / (8 * (bu * N' * shellConst P' ϑ)) * (bu * N' * shellConst P' ϑ) ≤ 1 / 8 := by
    have e : 1 / (8 * (bu * N' * shellConst P' ϑ)) * (bu * N' * shellConst P' ϑ) = 1 / 8 := by
      field_simp
    exact e.le
  exact abs_meanSecondDiff3_curve_le hlt
    (Q := fun s' ↦ regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
      (a_ker * β) β (Bg s') W_out (Vc s')) hQc hφc ht hτ₀ hb hτb ha
    fun s τ hτ hττ hsτ ↦ hstep₀ hNf z₀ r_in M H Bg W_out Vc φ S T
      (hclean s (by linarith)) hθ hθ1 hθθ hϑ hϑ1 hLg hLu hLu₂ hbu hLδ hN hN'
      (hdata s τ hτ hττ hsτ)

end

end Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
