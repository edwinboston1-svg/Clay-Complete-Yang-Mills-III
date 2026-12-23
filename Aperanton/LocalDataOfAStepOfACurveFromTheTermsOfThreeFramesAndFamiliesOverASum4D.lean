/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D

/-!
# The local data of a step of a curve from the terms of three frames, and families over a sum

Namespace
`Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`ShellTerms`, `LocalStepData`, `LipOnBox` (root 2164), `ReadsShells` (root 2160), on the chart
of a punctured ring group.

## What it proves

1. `ShellTerms.mono` (a family of local terms with a larger count and a larger power),
   `filter_elim_disjSum`, `ShellTerms.disjSum` (THE UNION OF TWO FAMILIES OF LOCAL TERMS OVER
   THE SUM OF THEIR INDEX TYPES IS A FAMILY OF LOCAL TERMS, the counts add),
   `forall_mem_disjSum`, `LipOnBox.abs_sub_zero_le` (a function that is Lipschitz on a box
   differs from its value at the centre by at most `Lc (sqrt D r)`), `lipOnBox_zero_fun`.
2. `localStepData_of_frame_terms`: THE LOCAL DATA OF A STEP FROM THE TERMS OF THE THREE FRAMES.
   If at the three points `s`, `s + τ`, `s - τ` the potentials are
   `Q x = -(sum over T of the terms F q x) + a constant + J x` with one function `J` for the
   three, and the functions are `φ x = sum over S of the terms g p x`; the terms `g` of the
   base point are `ShellTerms` and Lipschitz with `Lg`; the changes of the terms of `T` between
   the base point and each of the two others read the shells of their index, are Lipschitz
   with `τ (Lu ϑ ^ d)` and at most `τ (bu ϑ ^ d)` on the box, the second differences Lipschitz
   with `τ ^ 2 (Lu₂ ϑ ^ d)`; the changes of the terms of `S` are Lipschitz with `τ cδ p`,
   vanish at the centre, and the second differences are at most `τ ^ 2 m p` on the box; the
   sums of `cδ` and of `m` are at most `Lδ` and `m₂`: then `LocalStepData` holds with the
   constants `Lg`, `Lu`, `Lu₂`, `bu`, `Lδ`, `Lδ (sqrt D r_sf)`, `m₂`.

## The fields it works towards

The local step data that `lawInTheDial_of_localStepData` (root 2195) takes at every dial and
dilation, and through it the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066): the chart potentials of
three frames of a curve are sums of terms of plaquettes and of coarse links (roots 2173, 2186,
2194), their centred dilation defects sums of terms of plaquettes, coarse links and non-tree
links (roots 2168, 2186, 2194, 2196); this module turns the bounds of those terms into the one
statement `LocalStepData`.

## Domain of the theorems

Every compact connected simple group, every pair of lattices with `Nf = 2 Nc`, every punctured
ring group, every pair of index types.
-/

set_option autoImplicit false

namespace Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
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
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
open Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D
open Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D

/-! ## Section 1. Lipschitz functions on a box and index sets over a sum -/

/-- A function that is Lipschitz on a box differs from its value at the centre by at most
    `Lc (sqrt D r)` on the box. -/
theorem LipOnBox.abs_sub_zero_le {D : ℕ} {r Lc : ℝ} {f : (Fin D → ℝ) → ℝ}
    (h : LipOnBox D r f Lc) (hr : 0 ≤ r) (hL : 0 ≤ Lc) (x : Fin D → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r) r) : |f x - f 0| ≤ Lc * (Real.sqrt (D : ℝ) * r) := by
  have h0 : ∀ i : Fin D, (0 : Fin D → ℝ) i ∈ Set.Icc (-r) r := fun _ ↦
    ⟨by rw [Pi.zero_apply]; linarith, by rw [Pi.zero_apply]; exact hr⟩
  have hs : ∑ i, (x i - (0 : Fin D → ℝ) i) ^ 2 ≤ (D : ℝ) * r ^ 2 := by
    have h1 : ∑ i : Fin D, (x i - (0 : Fin D → ℝ) i) ^ 2 ≤ ∑ _i : Fin D, r ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Pi.zero_apply, sub_zero]
        exact sq_le_sq' (hx i).1 (hx i).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hq : Real.sqrt (∑ i, (x i - (0 : Fin D → ℝ) i) ^ 2) ≤ Real.sqrt (D : ℝ) * r := by
    have h2 := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq hr] at h2
    exact h2
  exact (h x 0 hx h0).trans (mul_le_mul_of_nonneg_left hq hL)

/-- The zero function is Lipschitz on every box with every nonnegative constant. -/
theorem lipOnBox_zero_fun {D : ℕ} {r c : ℝ} (hc : 0 ≤ c) :
    LipOnBox D r (fun _ : Fin D → ℝ ↦ (0 : ℝ)) c := by
  intro x x' _ _
  rw [sub_self, abs_zero]
  exact mul_nonneg hc (Real.sqrt_nonneg _)

/-- A statement on the members of a sum of two index sets is the pair of the statements on
    the two sets. -/
theorem forall_mem_disjSum {ι₁ ι₂ : Type*} {S₁ : Finset ι₁} {S₂ : Finset ι₂}
    {C : ι₁ ⊕ ι₂ → Prop} (h₁ : ∀ a ∈ S₁, C (Sum.inl a)) (h₂ : ∀ b ∈ S₂, C (Sum.inr b)) :
    ∀ q ∈ S₁.disjSum S₂, C q := by
  intro q hq
  rcases q with a | b
  · exact h₁ a (Finset.inl_mem_disjSum.mp hq)
  · exact h₂ b (Finset.inr_mem_disjSum.mp hq)

/-- The members of a sum of two index sets with a given value of the joined label are the sum
    of the members of the two sets with that value. -/
theorem filter_elim_disjSum {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂) (d₁ : ι₁ → ℕ)
    (d₂ : ι₂ → ℕ) (k : ℕ) :
    ((S₁.disjSum S₂).filter fun q ↦ Sum.elim d₁ d₂ q = k) =
      (S₁.filter fun a ↦ d₁ a = k).disjSum (S₂.filter fun b ↦ d₂ b = k) := by
  ext q
  rcases q with a | b
  · rw [Finset.mem_filter, Finset.inl_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_filter,
      Sum.elim_inl]
  · rw [Finset.mem_filter, Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter,
      Sum.elim_inr]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. Families of local terms: larger counts, and the union over a sum -/

/-- A family of local terms is a family of local terms with every larger count and every
    larger power. -/
theorem ShellTerms.mono {L : IsCompactConnectedSimpleLieGroup G}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {z₀ : Site4D Nc} {r_in M : ℕ}
    {H : Finset (Site4D Nc)} {w : ℕ} {ι : Type*} {S : Finset ι} {d : ι → ℕ}
    {g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {N N₁ : ℝ} {P P₁ : ℕ} (h : ShellTerms L hNf z₀ r_in M H w S d g N P) (hN0 : 0 ≤ N)
    (hN : N ≤ N₁) (hP : P ≤ P₁) : ShellTerms L hNf z₀ r_in M H w S d g N₁ P₁ := by
  refine ⟨h.1, fun k ↦ (h.2 k).trans ?_⟩
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  exact mul_le_mul hN (pow_le_pow_right₀ hk hP) (by positivity) (hN0.trans hN)

/-- **THE UNION OF TWO FAMILIES OF LOCAL TERMS OVER THE SUM OF THEIR INDEX TYPES IS A FAMILY
    OF LOCAL TERMS**, with the sum of the counts. -/
theorem ShellTerms.disjSum {L : IsCompactConnectedSimpleLieGroup G}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {z₀ : Site4D Nc} {r_in M : ℕ}
    {H : Finset (Site4D Nc)} {w : ℕ} {ι₁ ι₂ : Type*} {S₁ : Finset ι₁} {S₂ : Finset ι₂}
    {d₁ : ι₁ → ℕ} {d₂ : ι₂ → ℕ}
    {g₁ : ι₁ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {g₂ : ι₂ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {N₁ N₂ : ℝ} {P : ℕ} (h₁ : ShellTerms L hNf z₀ r_in M H w S₁ d₁ g₁ N₁ P)
    (h₂ : ShellTerms L hNf z₀ r_in M H w S₂ d₂ g₂ N₂ P) :
    ShellTerms L hNf z₀ r_in M H w (S₁.disjSum S₂) (Sum.elim d₁ d₂) (Sum.elim g₁ g₂)
      (N₁ + N₂) P := by
  refine ⟨forall_mem_disjSum
    (C := fun q ↦ Sum.elim d₁ d₂ q ≤ M ∧ Continuous (Sum.elim g₁ g₂ q) ∧
      ReadsShells L hNf z₀ r_in M H (Sum.elim d₁ d₂ q) (Sum.elim d₁ d₂ q + w)
        (Sum.elim g₁ g₂ q))
    (fun a ha ↦ h₁.1 a ha) (fun b hb ↦ h₂.1 b hb), fun k ↦ ?_⟩
  rw [filter_elim_disjSum, Finset.card_disjSum, Nat.cast_add, add_mul]
  exact add_le_add (h₁.2 k) (h₂.2 k)

/-! ## Section 3. The local data of a step from the terms of the three frames -/

/-- **THE LOCAL DATA OF A STEP OF A CURVE FROM THE TERMS OF THE THREE FRAMES.** The potentials
    at `s`, `s + τ`, `s - τ` are minus sums over `T` of terms, plus constants, plus one
    function `J`; the functions at the three points are sums over `S` of terms. The terms of
    `S` at the base point are a family of local terms, Lipschitz with `Lg`. The changes of the
    terms of `T` read the shells of their index, are Lipschitz with `τ (Lu ϑ ^ d)` and at most
    `τ (bu ϑ ^ d)` on the box, their second differences Lipschitz with `τ ^ 2 (Lu₂ ϑ ^ d)`.
    The changes of the terms of `S` are Lipschitz with `τ cδ p` and vanish at the centre,
    their second differences are at most `τ ^ 2 m p` on the box. Then the local data of the
    step hold. -/
theorem localStepData_of_frame_terms {ι ι' : Type*} (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {r_sf : ℝ} {w : ℕ} (S : Finset ι) (T : Finset ι')
    (Q φ : ℝ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    {s τ Lg Lu Lu₂ bu Lδ m₂ ϑ N N' : ℝ} {P P' : ℕ} (hτ : 0 < τ) (hr : 0 ≤ r_sf)
    (dS : ι → ℕ) (dT : ι' → ℕ)
    (g gp gm : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (F Fp Fm : ι' → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (J : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
    (c cp cm : ℝ) (cδ mδ : ι → ℝ)
    (hg : ShellTerms L hNf z₀ r_in M H w S dS g N P)
    (hgL : ∀ p ∈ S, LipOnBox _ r_sf (g p) Lg)
    (hφ0 : ∀ x, φ s x = ∑ p ∈ S, g p x)
    (hφp : ∀ x, φ (s + τ) x = ∑ p ∈ S, gp p x)
    (hφm : ∀ x, φ (s - τ) x = ∑ p ∈ S, gm p x)
    (hQ0 : ∀ x, Q s x = -(∑ q ∈ T, F q x) + c + J x)
    (hQp : ∀ x, Q (s + τ) x = -(∑ q ∈ T, Fp q x) + cp + J x)
    (hQm : ∀ x, Q (s - τ) x = -(∑ q ∈ T, Fm q x) + cm + J x)
    (hT : ∀ q ∈ T, dT q ≤ M ∧ Continuous (F q) ∧ Continuous (Fp q) ∧ Continuous (Fm q) ∧
      ReadsShells L hNf z₀ r_in M H (dT q) (dT q + w) (fun x ↦ Fp q x - F q x) ∧
      ReadsShells L hNf z₀ r_in M H (dT q) (dT q + w) (fun x ↦ Fm q x - F q x))
    (hTcard : ∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P')
    (hTL : ∀ q ∈ T,
      LipOnBox _ r_sf (fun x ↦ Fp q x - F q x) (τ * (Lu * ϑ ^ dT q)) ∧
      LipOnBox _ r_sf (fun x ↦ Fm q x - F q x) (τ * (Lu * ϑ ^ dT q)) ∧
      LipOnBox _ r_sf (fun x ↦ Fp q x + Fm q x - 2 * F q x) (τ ^ 2 * (Lu₂ * ϑ ^ dT q)) ∧
      (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |Fp q x - F q x| ≤ τ * (bu * ϑ ^ dT q)) ∧
      (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |Fm q x - F q x| ≤ τ * (bu * ϑ ^ dT q)))
    (hgc : ∀ p ∈ S, Continuous (gp p) ∧ Continuous (gm p))
    (hδL : ∀ p ∈ S, LipOnBox _ r_sf (fun x ↦ gp p x - g p x) (τ * cδ p) ∧
      LipOnBox _ r_sf (fun x ↦ gm p x - g p x) (τ * cδ p))
    (hδsum : ∑ p ∈ S, cδ p ≤ Lδ) (hLδ : 0 ≤ Lδ)
    (hδ0 : ∀ p ∈ S, gp p 0 = g p 0 ∧ gm p 0 = g p 0)
    (h2 : ∀ p ∈ S, ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |gp p x + gm p x - 2 * g p x| ≤ τ ^ 2 * mδ p)
    (h2sum : ∑ p ∈ S, mδ p ≤ m₂) :
    LocalStepData L hNf z₀ r_in M H r_sf w S T Q φ s τ Lg Lu Lu₂ bu Lδ
      (Lδ * (Real.sqrt ((regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        r_sf)) m₂ ϑ N N' P P' := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hpos : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hpos2 : 0 < (τ ^ 2)⁻¹ := inv_pos.mpr (pow_pos hτ 2)
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0
  have einv : τ * (τ ^ 2)⁻¹ = τ⁻¹ := by
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
  -- the shell terms of the changes of the potentials
  have hup : ShellTerms L hNf z₀ r_in M H w T dT (fun q x ↦ τ⁻¹ * (Fp q x - F q x)) N' P' := by
    refine ⟨fun q hq ↦ ?_, hTcard⟩
    obtain ⟨hM, hc0, hcp, -, hrp, -⟩ := hT q hq
    have hcu : Continuous fun x ↦ τ⁻¹ * (Fp q x - F q x) :=
      continuous_const.mul (hcp.sub hc0)
    refine ⟨hM, hcu, ?_⟩
    intro x x' h
    have e : Fp q x - F q x = Fp q x' - F q x' := hrp x x' h
    change τ⁻¹ * (Fp q x - F q x) = τ⁻¹ * (Fp q x' - F q x')
    rw [e]
  have hum : ShellTerms L hNf z₀ r_in M H w T dT (fun q x ↦ τ⁻¹ * (Fm q x - F q x)) N' P' := by
    refine ⟨fun q hq ↦ ?_, hTcard⟩
    obtain ⟨hM, hc0, -, hcm, -, hrm⟩ := hT q hq
    have hcu : Continuous fun x ↦ τ⁻¹ * (Fm q x - F q x) :=
      continuous_const.mul (hcm.sub hc0)
    refine ⟨hM, hcu, ?_⟩
    intro x x' h
    have e : Fm q x - F q x = Fm q x' - F q x' := hrm x x' h
    change τ⁻¹ * (Fm q x - F q x) = τ⁻¹ * (Fm q x' - F q x')
    rw [e]
  have hu2 : ShellTerms L hNf z₀ r_in M H w T dT
      (fun q x ↦ (τ ^ 2)⁻¹ * (Fp q x + Fm q x - 2 * F q x)) N' P' := by
    refine ⟨fun q hq ↦ ?_, hTcard⟩
    obtain ⟨hM, hc0, hcp, hcm, hrp, hrm⟩ := hT q hq
    have hcu : Continuous fun x ↦ (τ ^ 2)⁻¹ * (Fp q x + Fm q x - 2 * F q x) :=
      continuous_const.mul ((hcp.add hcm).sub (continuous_const.mul hc0))
    refine ⟨hM, hcu, ?_⟩
    intro x x' h
    have e1 : Fp q x - F q x = Fp q x' - F q x' := hrp x x' h
    have e2 : Fm q x - F q x = Fm q x' - F q x' := hrm x x' h
    have e3 : Fp q x + Fm q x - 2 * F q x = Fp q x' + Fm q x' - 2 * F q x' := by
      linarith only [e1, e2]
    change (τ ^ 2)⁻¹ * (Fp q x + Fm q x - 2 * F q x) =
      (τ ^ 2)⁻¹ * (Fp q x' + Fm q x' - 2 * F q x')
    rw [e3]
  -- the constants of the changes of the potentials
  have hTconst : ∀ q ∈ T,
      LipOnBox _ r_sf (fun x ↦ τ⁻¹ * (Fp q x - F q x)) (Lu * ϑ ^ dT q) ∧
      LipOnBox _ r_sf (fun x ↦ τ⁻¹ * (Fm q x - F q x)) (Lu * ϑ ^ dT q) ∧
      LipOnBox _ r_sf (fun x ↦ (τ ^ 2)⁻¹ * (Fp q x + Fm q x - 2 * F q x))
        (Lu₂ * ϑ ^ dT q) ∧
      (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          |τ⁻¹ * (Fp q x - F q x)| ≤ bu * ϑ ^ dT q) ∧
      (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          |τ⁻¹ * (Fm q x - F q x)| ≤ bu * ϑ ^ dT q) ∧
      ∀ x, τ⁻¹ * (Fp q x - F q x) + τ⁻¹ * (Fm q x - F q x) =
        τ * ((τ ^ 2)⁻¹ * (Fp q x + Fm q x - 2 * F q x)) := by
    intro q hq
    obtain ⟨hLp, hLm, hL2, hbp, hbm⟩ := hTL q hq
    have e1 : |τ⁻¹| * (τ * (Lu * ϑ ^ dT q)) = Lu * ϑ ^ dT q := by
      rw [abs_of_pos hpos, ← mul_assoc, inv_mul_cancel₀ hτ0, one_mul]
    have e2 : |(τ ^ 2)⁻¹| * (τ ^ 2 * (Lu₂ * ϑ ^ dT q)) = Lu₂ * ϑ ^ dT q := by
      rw [abs_of_pos hpos2, ← mul_assoc, inv_mul_cancel₀ hτ2, one_mul]
    have eb : τ⁻¹ * (τ * (bu * ϑ ^ dT q)) = bu * ϑ ^ dT q := by
      rw [← mul_assoc, inv_mul_cancel₀ hτ0, one_mul]
    refine ⟨LipOnBox.mono (LipOnBox.const_mul hLp τ⁻¹) (le_of_eq e1),
      LipOnBox.mono (LipOnBox.const_mul hLm τ⁻¹) (le_of_eq e1),
      LipOnBox.mono (LipOnBox.const_mul hL2 (τ ^ 2)⁻¹) (le_of_eq e2), ?_, ?_, ?_⟩
    · intro x hx
      rw [abs_mul, abs_of_pos hpos, ← eb]
      exact mul_le_mul_of_nonneg_left (hbp x hx) hpos.le
    · intro x hx
      rw [abs_mul, abs_of_pos hpos, ← eb]
      exact mul_le_mul_of_nonneg_left (hbm x hx) hpos.le
    · intro x
      rw [← mul_assoc, einv]
      ring
  -- the changes of the functions
  have hcδp : Continuous fun x ↦ τ⁻¹ * ∑ p ∈ S, (gp p x - g p x) :=
    continuous_const.mul (continuous_finsetSum S fun p hp ↦
      (hgc p hp).1.sub (hg.1 p hp).2.1)
  have hcδm : Continuous fun x ↦ τ⁻¹ * ∑ p ∈ S, (gm p x - g p x) :=
    continuous_const.mul (continuous_finsetSum S fun p hp ↦
      (hgc p hp).2.sub (hg.1 p hp).2.1)
  have hcφ₂ : Continuous fun x ↦ (τ ^ 2)⁻¹ * ∑ p ∈ S, (gp p x + gm p x - 2 * g p x) :=
    continuous_const.mul (continuous_finsetSum S fun p hp ↦
      ((hgc p hp).1.add (hgc p hp).2).sub (continuous_const.mul (hg.1 p hp).2.1))
  have esum : |τ⁻¹| * ∑ p ∈ S, τ * cδ p = ∑ p ∈ S, cδ p := by
    rw [abs_of_pos hpos, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hτ0, one_mul]
  have hLδp : LipOnBox _ r_sf (fun x ↦ τ⁻¹ * ∑ p ∈ S, (gp p x - g p x)) Lδ := by
    have h1 : LipOnBox _ r_sf (fun x ↦ ∑ p ∈ S, (gp p x - g p x)) (∑ p ∈ S, τ * cδ p) :=
      lipOnBox_sum S (fun p x ↦ gp p x - g p x) (fun p ↦ τ * cδ p)
        fun p hp ↦ (hδL p hp).1
    exact LipOnBox.mono (LipOnBox.const_mul h1 τ⁻¹) ((le_of_eq esum).trans hδsum)
  have hLδm : LipOnBox _ r_sf (fun x ↦ τ⁻¹ * ∑ p ∈ S, (gm p x - g p x)) Lδ := by
    have h1 : LipOnBox _ r_sf (fun x ↦ ∑ p ∈ S, (gm p x - g p x)) (∑ p ∈ S, τ * cδ p) :=
      lipOnBox_sum S (fun p x ↦ gm p x - g p x) (fun p ↦ τ * cδ p)
        fun p hp ↦ (hδL p hp).2
    exact LipOnBox.mono (LipOnBox.const_mul h1 τ⁻¹) ((le_of_eq esum).trans hδsum)
  have hδp0 : τ⁻¹ * ∑ p ∈ S, (gp p 0 - g p 0) = 0 := by
    have hz : ∑ p ∈ S, (gp p 0 - g p 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [(hδ0 p hp).1, sub_self]
    rw [hz, mul_zero]
  have hδm0 : τ⁻¹ * ∑ p ∈ S, (gm p 0 - g p 0) = 0 := by
    have hz : ∑ p ∈ S, (gm p 0 - g p 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [(hδ0 p hp).2, sub_self]
    rw [hz, mul_zero]
  have hsupp : ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |τ⁻¹ * ∑ p ∈ S, (gp p x - g p x)| ≤
        Lδ * (Real.sqrt ((regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
          r_sf) := by
    intro x hx
    have h := LipOnBox.abs_sub_zero_le hLδp hr hLδ x hx
    rw [hδp0, sub_zero] at h
    exact h
  have hsupm : ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |τ⁻¹ * ∑ p ∈ S, (gm p x - g p x)| ≤
        Lδ * (Real.sqrt ((regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
          r_sf) := by
    intro x hx
    have h := LipOnBox.abs_sub_zero_le hLδm hr hLδ x hx
    rw [hδm0, sub_zero] at h
    exact h
  have hsup2 : ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
        |(τ ^ 2)⁻¹ * ∑ p ∈ S, (gp p x + gm p x - 2 * g p x)| ≤ m₂ := by
    intro x hx
    have h1 : |∑ p ∈ S, (gp p x + gm p x - 2 * g p x)| ≤ ∑ p ∈ S, τ ^ 2 * mδ p :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ h2 p hp x hx)
    have e : (τ ^ 2)⁻¹ * ∑ p ∈ S, τ ^ 2 * mδ p = ∑ p ∈ S, mδ p := by
      rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hτ2, one_mul]
    rw [abs_mul, abs_of_pos hpos2]
    exact ((mul_le_mul_of_nonneg_left h1 hpos2.le).trans (le_of_eq e)).trans h2sum
  -- the identities
  have hQp' : ∀ x, Q (s + τ) x =
      Q s x - τ * (∑ q ∈ T, τ⁻¹ * (Fp q x - F q x)) + (cp - c) := by
    intro x
    have e : τ * ∑ q ∈ T, τ⁻¹ * (Fp q x - F q x) = (∑ q ∈ T, Fp q x) - ∑ q ∈ T, F q x := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hτ0, one_mul,
        Finset.sum_sub_distrib]
    rw [e, hQp x, hQ0 x]
    ring
  have hQm' : ∀ x, Q (s - τ) x =
      Q s x - τ * (∑ q ∈ T, τ⁻¹ * (Fm q x - F q x)) + (cm - c) := by
    intro x
    have e : τ * ∑ q ∈ T, τ⁻¹ * (Fm q x - F q x) = (∑ q ∈ T, Fm q x) - ∑ q ∈ T, F q x := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hτ0, one_mul,
        Finset.sum_sub_distrib]
    rw [e, hQm x, hQ0 x]
    ring
  have hφp' : ∀ x, φ (s + τ) x = φ s x + τ * (τ⁻¹ * ∑ p ∈ S, (gp p x - g p x)) := by
    intro x
    have e : τ * (τ⁻¹ * ∑ p ∈ S, (gp p x - g p x)) = (∑ p ∈ S, gp p x) - ∑ p ∈ S, g p x := by
      rw [← mul_assoc, mul_inv_cancel₀ hτ0, one_mul, Finset.sum_sub_distrib]
    rw [e, hφp x, hφ0 x]
    ring
  have hφm' : ∀ x, φ (s - τ) x = φ s x + τ * (τ⁻¹ * ∑ p ∈ S, (gm p x - g p x)) := by
    intro x
    have e : τ * (τ⁻¹ * ∑ p ∈ S, (gm p x - g p x)) = (∑ p ∈ S, gm p x) - ∑ p ∈ S, g p x := by
      rw [← mul_assoc, mul_inv_cancel₀ hτ0, one_mul, Finset.sum_sub_distrib]
    rw [e, hφm x, hφ0 x]
    ring
  have hφ2' : ∀ x, τ⁻¹ * ∑ p ∈ S, (gp p x - g p x) + τ⁻¹ * ∑ p ∈ S, (gm p x - g p x) =
      τ * ((τ ^ 2)⁻¹ * ∑ p ∈ S, (gp p x + gm p x - 2 * g p x)) := by
    intro x
    have e : ∑ p ∈ S, (gp p x + gm p x - 2 * g p x) =
        ∑ p ∈ S, (gp p x - g p x) + ∑ p ∈ S, (gm p x - g p x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [← mul_assoc, einv, e]
    ring
  exact ⟨dS, dT, g, fun q x ↦ τ⁻¹ * (Fp q x - F q x), fun q x ↦ τ⁻¹ * (Fm q x - F q x),
    fun q x ↦ (τ ^ 2)⁻¹ * (Fp q x + Fm q x - 2 * F q x), cp - c, cm - c,
    fun x ↦ τ⁻¹ * ∑ p ∈ S, (gp p x - g p x), fun x ↦ τ⁻¹ * ∑ p ∈ S, (gm p x - g p x),
    fun x ↦ (τ ^ 2)⁻¹ * ∑ p ∈ S, (gp p x + gm p x - 2 * g p x),
    hg, hgL, hφ0, hup, hum, hu2, hTconst, hQp', hQm', hcδp, hcδm, hcφ₂, hφp', hφm', hφ2',
    hLδp, hLδm, hsupp, hsupm, hsup2⟩

end

end Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D
