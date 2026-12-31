/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldBeyondACleanAnnulusAtAnyFineWeight4D

/-!
# Relative mixing of a mean over a set of links at any fine weight and the covariance it gives

Namespace
`Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D`.

## What it proves

`E_T` is the mean over the links of a set `T` at a continuous positive weight `W` of the fine
field (`stepSetCondExpectW`, root 2591), given the coarse field `V` and the fine links off `T`;
`m_V` is the mean of one block step (`weightCondFluctExpect`).

1. `RelativeW`: THE RELATIVE MIXING OF A STEP AT ANY FINE WEIGHT, as one predicate of a coarse
   field `V`, a region `Λ_F` of blocks, a set `T` of fine links and a number `δ`: every bounded
   measurable `F ≥ 0` that reads the tree gauge on `Λ_F` has a number `μ₀ ≥ 0` with
   `exp (-δ) μ₀ ≤ E_T F ≤ exp δ μ₀` at every configuration. (`Relative` of root 1704 is the
   predicate of Wilson's weight for a ball.)
2. `relativeW_of_annulus`: ACROSS A CLEAN ANNULUS THE PREDICATE HOLDS with
   `δ = 4 blockRatioOsc + 4 ε + η`, under the three flat properties of the chart potential at
   the clean exteriors and the mean `1 - q` of the cutoff of the annulus, `exp (-η) ≤ 1 - q`
   (root 2616).
3. `RelativeW.mono_set`, `RelativeW.mono_region`: the predicate passes to every larger set of
   links and to every smaller region.
4. `RelativeW.abs_cov_le_of_nonneg`: for `F ≥ 0` reading the tree gauge on `Λ_F`, `K ≥ 0`
   constant along the links of `T`, and every set `T'` that holds `T`:
   `|E_T' (F K) - E_T' F E_T' K| ≤ (exp (2 δ) - 1) E_T' F E_T' K`.
5. `RelativeW.abs_cov_le`: THE COVARIANCE OF A SIGNED FUNCTION OF THE REGION AND A SIGNED FUNCTION
   OFF THE SET, RELATIVE TO THE MEANS OF THE ABSOLUTE VALUES. For every bounded measurable `f`
   that reads the tree gauge on `Λ_F` and every bounded measurable `H` constant along the links
   of `T`: `|E_T' (f H) - E_T' f E_T' H| ≤ (exp (2 δ) - 1) E_T' |f| E_T' |H|`.
6. `RelativeW.abs_cov_step_le`: statement 5 for the mean of one block step:
   `|m_V (f H) - m_V f m_V H| ≤ (exp (2 δ) - 1) m_V |f| m_V |H|`.

## The row in the library

For Wilson's weight root 1704 holds statement 4 with a signed outer function
(`Relative.product_bound`, with `8 (1/2)^J` in the place of `exp (2 δ) - 1`) and root 1837 holds
the product of two nonnegative functions relative to both means (`local_relative`). Statement 5
holds the covariance for two signed functions, relative to the means of their absolute values,
at every continuous positive fine weight: a function small in mean enters with its own mean.
Root 2621 holds the product for two nonnegative functions within a factor of local ones.

## The constants at the values the hypotheses force

With `δ = 4 blockRatioOsc + 4 ε + η` of root 2616 and `δ ≤ 1/2`: `exp (2 δ) - 1 ≤ 4 δ`, so the
covariance of statement 5 is at most `(16 blockRatioOsc + 16 ε + 4 η) E |f| E |H|`.

## The controls

`H = 1`: both sides of statement 5 read `0 ≤ (exp (2 δ) - 1) E |f|`. `δ = 0` (the mean over `T`
of every function of the region is the same at every configuration): the covariance is zero.
`f ≥ 0`, `H ≥ 0`: statement 5 is statement 4.

## The field it works towards

The covariances `levelCov` of the levels below the top (root 2589) for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371): the leading term of the block of the cell field at a
level is a function of a region of the field of that level, of the size of the dial of the
level; statement 6 bounds its covariance, under one step, with a function of the outside by the
product of the two means of absolute values times `exp (2 δ) - 1`.

## Domain of the theorems

Statements 1, 3 to 6: every compact group, every doubled lattice, every continuous positive
fine weight, every sharpness. Statement 2: every compact connected simple Lie group in the frame
of the library, every centre, inner radius and numbers `m`, `r` of shells.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D

noncomputable section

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
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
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
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D
open Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D
open Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D

open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect patchLinks)
open Aperanton.RegionalFourPointInnerSideStep4D (regGlueOut)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D (wOnGroup
  stepSetCondExpectW stepChartPot CollarClean)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_nonneg stepSetCondExpectW_add stepSetCondExpectW_true_eq)
open Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
  (stepSetCondExpectW_larger_enclosure annulus_stepSetCondExpectW_two_sided_no_cutoff)
open Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldBeyondACleanAnnulusAtAnyFineWeight4D
  (stepSetCondExpectW_product_two_sided)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (weightCondFluctExpect)

/-! ## Section 1. The predicate -/

/-- **(1) `RelativeW`.** THE RELATIVE MIXING OF A STEP AT ANY FINE WEIGHT: at the coarse field
    `V`, every bounded measurable `F ≥ 0` that reads the tree gauge on the region `Λ_F` has a
    number `μ₀ ≥ 0` with `exp (-δ) μ₀ ≤ E_T F ≤ exp δ μ₀` at every configuration. -/
def RelativeW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    (Λ_F : Finset (Site4D Nc)) (T : Link4D Nf → Prop) [DecidablePred T] (δ : ℝ)
    (V : Link4D Nc → G) : Prop :=
  ∀ F : (Link4D Nf → G) → ℝ, Measurable F → (∃ B : ℝ, ∀ U, |F U| ≤ B) → (∀ U, 0 ≤ F U) →
    ReadsTreeGaugeOn hNf Λ_F F →
    ∃ μ₀ : ℝ, 0 ≤ μ₀ ∧ ∀ U : Link4D Nf → G,
      Real.exp (-δ) * μ₀ ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F V U ∧
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T F V U ≤ Real.exp δ * μ₀

/-- **(2) `relativeW_of_annulus`.** ACROSS A CLEAN ANNULUS THE RELATIVE MIXING HOLDS with
    `δ = 4 blockRatioOsc + 4 ε + η`, under the three flat properties of the chart potential at
    the clean exteriors and the mean `1 - q` of the cutoff of the annulus over the non-tree
    links of `Λ₁`, `exp (-η) ≤ 1 - q` (root 2616). -/
theorem relativeW_of_annulus
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf r_plaq r_align κ ℓ₀ Λ₀ γ ε : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ) (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (Vc : Link4D Nc → G)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, wOnGroup L W_H (gaugeTransform4D g U) = wOnGroup L W_H U)
    (Λ_F Λ₁ : Finset (Site4D Nc)) (T : Link4D Nf → Prop) [DecidablePred T]
    (hΛF : Λ_F ⊆ annulusHoleBlocks4D z₀ r_in) (hdisj : Disjoint Λ_F Λ₁)
    (hT : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf
        (concentricBlockAnnulus4D z₀ r_in (m + 1 + r) ∪ annulusHoleBlocks4D z₀ r_in) e →
      T e)
    (hT₁ : ∀ e : Link4D Nf, regNonTreeLinkSet hNf Λ₁ e → T e)
    {q η : ℝ} (hη : Real.exp (-η) ≤ 1 - q) :
    let Γ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let Λ_i := annulusHoleBlocks4D z₀ r_in
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let P : (NonTreeOut4D Nc Nf hNf Γ → G) → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ :=
      fun W y ↦ stepChartPot L hNf Γ a W_H W_bg W Vc (fun i ↦ y (e i))
    let χ_Γ : (Link4D Nf → G) → ℝ := fun U' ↦
      (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        annulusInnerCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U' *
        annulusOuterCollarLift4D L hNf z₀ r_in (m + 1 + r) W_bg Vc r_plaq r_align U'
    let c := 4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf (P (regGlueOut hNf Γ Λ_i W_i W_o)) κ ∧
        ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
          (P (regGlueOut hNf Γ Λ_i W_i W_o))) →
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o') Vc r_plaq r_align →
      ExpLayerForceLipOn D (-r_sf) r_sf Λ₀ γ (m + 1 + r)
        (fun y ↦ P (regGlueOut hNf Γ Λ_i W_i W_o) y -
          P (regGlueOut hNf Γ Λ_i W_i W_o') y)) →
    (∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i W_o') Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i' W_o) Vc r_plaq r_align →
      CollarClean L hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i' W_o') Vc r_plaq r_align →
      ∃ d : (Fin (flatDim (fun j ↦ D (m + 1 + j)) r) → ℝ) → ℝ, Continuous d ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o) z - P (regGlueOut hNf Γ Λ_i W_i' W_o) z -
            d (flatInnerBlock D m r z)| ≤ ε) ∧
        (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          |P (regGlueOut hNf Γ Λ_i W_i W_o') z - P (regGlueOut hNf Γ Λ_i W_i' W_o') z -
            d (flatInnerBlock D m r z)| ≤ ε)) →
    (∀ U : Link4D Nf → G, 1 - q ≤
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H)
        (regNonTreeLinkSet hNf Λ₁) χ_Γ Vc U) →
    RelativeW G hNf L.carrier.wilsonPlaq a (wOnGroup L W_H) Λ_F T (c + η) Vc := by
  intro Γ Λ_i D e P χ_Γ c hflat hforce hsand hcost F hF_m hF_bd hF0 hF_reads
  obtain ⟨B, hF_b⟩ := hF_bd
  exact annulus_stepSetCondExpectW_two_sided_no_cutoff L hNf z₀ r_in hr_pos hr_lt hκ hℓ hΛ hγ0
    hγ1 hε hk1 m r hmk a W_bg Vc hW hW0 hW_inv F Λ_F Λ₁ T hF_m hF_b hF0 hF_reads hΛF hdisj hT
    hT₁ hη hflat hforce hsand hcost

/-- **(3) `RelativeW.mono_set`.** The relative mixing passes to every larger set of links. -/
theorem RelativeW.mono_set {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {s : G → ℝ} {a : ℝ} {W : (Link4D Nf → G) → ℝ}
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ}
    {V : Link4D Nc → G} (hr : RelativeW G hNf s a W Λ_F T δ V)
    (hs : Continuous s) (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (T' : Link4D Nf → Prop) [DecidablePred T'] (hTT' : ∀ e : Link4D Nf, T e → T' e) :
    RelativeW G hNf s a W Λ_F T' δ V := by
  intro F hF_m hF_bd hF0 hF_reads
  obtain ⟨B, hF_b⟩ := hF_bd
  obtain ⟨μ₀, hμ₀, he⟩ := hr F hF_m ⟨B, hF_b⟩ hF0 hF_reads
  exact ⟨μ₀, hμ₀, fun U ↦
    stepSetCondExpectW_larger_enclosure G hs a hW hWpos T T' hTT' hF_m hF_b V he U⟩

/-- **(3) `RelativeW.mono_region`.** The relative mixing passes to every smaller region. -/
theorem RelativeW.mono_region {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {s : G → ℝ} {a : ℝ} {W : (Link4D Nf → G) → ℝ}
    {Λ_F Λ_F' : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ}
    {V : Link4D Nc → G} (hr : RelativeW G hNf s a W Λ_F T δ V) (hsub : Λ_F' ⊆ Λ_F) :
    RelativeW G hNf s a W Λ_F' T δ V := fun F hF_m hF_bd hF0 hF_reads ↦
  hr F hF_m hF_bd hF0 (hF_reads.mono fun _ hw ↦ hsub hw)

/-! ## Section 2. The covariance of two nonnegative functions -/

/-- From a two-sided ratio of `A` against `x ≥ 0`: `|A - x| ≤ (exp (2 δ) - 1) x`. -/
private lemma abs_sub_le_of_two_sided {A x δ : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x)
    (hlo : Real.exp (-(2 * δ)) * x ≤ A) (hhi : A ≤ Real.exp (2 * δ) * x) :
    |A - x| ≤ (Real.exp (2 * δ) - 1) * x := by
  have ht : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have hts : Real.exp (2 * δ) * Real.exp (-(2 * δ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs1 : Real.exp (-(2 * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum : 2 ≤ Real.exp (2 * δ) + Real.exp (-(2 * δ)) := by
    have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs1)
    have e : (Real.exp (2 * δ) - 1) * (1 - Real.exp (-(2 * δ))) =
        Real.exp (2 * δ) + Real.exp (-(2 * δ)) -
          Real.exp (2 * δ) * Real.exp (-(2 * δ)) - 1 := by ring
    rw [e, hts] at h
    linarith
  have e1 : (Real.exp (2 * δ) - 1) * x = Real.exp (2 * δ) * x - x := by ring
  have h1 : (1 - Real.exp (-(2 * δ))) * x ≤ (Real.exp (2 * δ) - 1) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  have e2 : (1 - Real.exp (-(2 * δ))) * x = x - Real.exp (-(2 * δ)) * x := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- **(4) `RelativeW.abs_cov_le_of_nonneg`.** For `F ≥ 0` reading the tree gauge on the region,
    `K ≥ 0` constant along the links of `T` and every set `T'` that holds `T`:
    `|E_T' (F K) - E_T' F E_T' K| ≤ (exp (2 δ) - 1) E_T' F E_T' K`. -/
theorem RelativeW.abs_cov_le_of_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {s : G → ℝ} {a : ℝ} {W : (Link4D Nf → G) → ℝ}
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ}
    {V : Link4D Nc → G} (hr : RelativeW G hNf s a W Λ_F T δ V)
    (hs : Continuous s) (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (hδ : 0 ≤ δ)
    (T' : Link4D Nf → Prop) [DecidablePred T'] (hTT' : ∀ e : Link4D Nf, T e → T' e)
    {F K : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {X : ℝ} (hF_b : ∀ U, |F U| ≤ X)
    (hF0 : ∀ U, 0 ≤ F U) (hF_reads : ReadsTreeGaugeOn hNf Λ_F F)
    (hK_m : Measurable K) {Y : ℝ} (hK_b : ∀ U, |K U| ≤ Y) (hK0 : ∀ U, 0 ≤ K U)
    (hK_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), K (patchLinks T u U) = K U)
    (U : Link4D Nf → G) :
    |stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' (fun U' ↦ F U' * K U') V U -
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' F V U *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' K V U| ≤
      (Real.exp (2 * δ) - 1) *
        (stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' F V U *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' K V U) := by
  obtain ⟨μ₀, -, he⟩ := hr F hF_m ⟨X, hF_b⟩ hF0 hF_reads
  have hp := stepSetCondExpectW_product_two_sided G hs a hW hWpos T T' hTT' hF_m hF_b hK_m hK_b
    hK0 hK_off V he U
  have hEF0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos T' hF_m hF_b hF0
    V U
  have hEK0 := stepSetCondExpectW_nonneg G (Nf := Nf) (Nc := Nc) hs a hW hWpos T' hK_m hK_b hK0
    V U
  exact abs_sub_le_of_two_sided hδ (mul_nonneg hEF0 hEK0) hp.1 hp.2

/-! ## Section 3. The covariance of two signed functions -/

/-- The arithmetic of the covariance of two signed functions from their four nonnegative
    parts. -/
private lemma signed_cov_arith {t a₁ a₂ a₃ a₄ p n P N ef eH efH af aH : ℝ}
    (h1 : |a₁ - p * P| ≤ (t - 1) * (p * P)) (h2 : |a₂ - n * N| ≤ (t - 1) * (n * N))
    (h3 : |a₃ - p * N| ≤ (t - 1) * (p * N)) (h4 : |a₄ - n * P| ≤ (t - 1) * (n * P))
    (hp : p = ef + n) (hP : P = eH + N) (haf : af = p + n) (haH : aH = P + N)
    (hsum : a₁ + a₂ = efH + (a₃ + a₄)) :
    |efH - ef * eH| ≤ (t - 1) * (af * aH) := by
  have e1 : efH - ef * eH =
      (a₁ - p * P) + (a₂ - n * N) - (a₃ - p * N) - (a₄ - n * P) := by
    have h5 : efH = a₁ + a₂ - a₃ - a₄ := by linarith
    have h6 : ef = p - n := by linarith
    have h7 : eH = P - N := by linarith
    rw [h5, h6, h7]
    ring
  have e2 : (t - 1) * (af * aH) =
      (t - 1) * (p * P) + (t - 1) * (n * N) + (t - 1) * (p * N) + (t - 1) * (n * P) := by
    rw [haf, haH]
    ring
  rw [e1, e2, abs_le]
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  obtain ⟨h4a, h4b⟩ := abs_le.mp h4
  constructor
  · linarith
  · linarith

/-- **(5) `RelativeW.abs_cov_le`.** THE COVARIANCE OF A SIGNED FUNCTION OF THE REGION AND A
    SIGNED FUNCTION OFF THE SET, RELATIVE TO THE MEANS OF THE ABSOLUTE VALUES: for a bounded
    measurable `f` that reads the tree gauge on the region and a bounded measurable `H` constant
    along the links of `T`, and every set `T'` that holds `T`:
    `|E_T' (f H) - E_T' f E_T' H| ≤ (exp (2 δ) - 1) E_T' |f| E_T' |H|`. -/
theorem RelativeW.abs_cov_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {s : G → ℝ} {a : ℝ} {W : (Link4D Nf → G) → ℝ}
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ}
    {V : Link4D Nc → G} (hr : RelativeW G hNf s a W Λ_F T δ V)
    (hs : Continuous s) (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (hδ : 0 ≤ δ)
    (T' : Link4D Nf → Prop) [DecidablePred T'] (hTT' : ∀ e : Link4D Nf, T e → T' e)
    {f H : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {X : ℝ} (hf_b : ∀ U, |f U| ≤ X)
    (hf_reads : ReadsTreeGaugeOn hNf Λ_F f)
    (hH_m : Measurable H) {Y : ℝ} (hH_b : ∀ U, |H U| ≤ Y)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), H (patchLinks T u U) = H U)
    (U : Link4D Nf → G) :
    |stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' (fun U' ↦ f U' * H U') V U -
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' f V U *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' H V U| ≤
      (Real.exp (2 * δ) - 1) *
        (stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' (fun U' ↦ |f U'|) V U *
          stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' (fun U' ↦ |H U'|) V U) := by
  -- the four nonnegative parts
  obtain ⟨fp, hfp⟩ : ∃ g : (Link4D Nf → G) → ℝ, g = fun U' ↦ (|f U'| + f U') / 2 := ⟨_, rfl⟩
  obtain ⟨fn, hfn⟩ : ∃ g : (Link4D Nf → G) → ℝ, g = fun U' ↦ (|f U'| - f U') / 2 := ⟨_, rfl⟩
  obtain ⟨Hp, hHp⟩ : ∃ g : (Link4D Nf → G) → ℝ, g = fun U' ↦ (|H U'| + H U') / 2 := ⟨_, rfl⟩
  obtain ⟨Hn, hHn⟩ : ∃ g : (Link4D Nf → G) → ℝ, g = fun U' ↦ (|H U'| - H U') / 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hf_b U)
  have hfp_m : Measurable fp := by
    rw [hfp]
    exact (hf_m.abs.add hf_m).div_const 2
  have hfn_m : Measurable fn := by
    rw [hfn]
    exact (hf_m.abs.sub hf_m).div_const 2
  have hHp_m : Measurable Hp := by
    rw [hHp]
    exact (hH_m.abs.add hH_m).div_const 2
  have hHn_m : Measurable Hn := by
    rw [hHn]
    exact (hH_m.abs.sub hH_m).div_const 2
  have hfp0 : ∀ U' : Link4D Nf → G, 0 ≤ fp U' := fun U' ↦ by
    rw [hfp]
    have h := neg_abs_le (f U')
    change 0 ≤ (|f U'| + f U') / 2
    linarith
  have hfn0 : ∀ U' : Link4D Nf → G, 0 ≤ fn U' := fun U' ↦ by
    rw [hfn]
    have h := le_abs_self (f U')
    change 0 ≤ (|f U'| - f U') / 2
    linarith
  have hHp0 : ∀ U' : Link4D Nf → G, 0 ≤ Hp U' := fun U' ↦ by
    rw [hHp]
    have h := neg_abs_le (H U')
    change 0 ≤ (|H U'| + H U') / 2
    linarith
  have hHn0 : ∀ U' : Link4D Nf → G, 0 ≤ Hn U' := fun U' ↦ by
    rw [hHn]
    have h := le_abs_self (H U')
    change 0 ≤ (|H U'| - H U') / 2
    linarith
  have hfp_b : ∀ U' : Link4D Nf → G, |fp U'| ≤ X := fun U' ↦ by
    rw [abs_of_nonneg (hfp0 U'), hfp]
    have h1 := le_abs_self (f U')
    have h2 := hf_b U'
    change (|f U'| + f U') / 2 ≤ X
    linarith
  have hfn_b : ∀ U' : Link4D Nf → G, |fn U'| ≤ X := fun U' ↦ by
    rw [abs_of_nonneg (hfn0 U'), hfn]
    have h1 := neg_abs_le (f U')
    have h2 := hf_b U'
    change (|f U'| - f U') / 2 ≤ X
    linarith
  have hHp_b : ∀ U' : Link4D Nf → G, |Hp U'| ≤ Y := fun U' ↦ by
    rw [abs_of_nonneg (hHp0 U'), hHp]
    have h1 := le_abs_self (H U')
    have h2 := hH_b U'
    change (|H U'| + H U') / 2 ≤ Y
    linarith
  have hHn_b : ∀ U' : Link4D Nf → G, |Hn U'| ≤ Y := fun U' ↦ by
    rw [abs_of_nonneg (hHn0 U'), hHn]
    have h1 := neg_abs_le (H U')
    have h2 := hH_b U'
    change (|H U'| - H U') / 2 ≤ Y
    linarith
  have hfp_reads : ReadsTreeGaugeOn hNf Λ_F fp := fun U₁ U₂ h ↦ by
    have e := hf_reads U₁ U₂ h
    rw [hfp]
    change (|f U₁| + f U₁) / 2 = (|f U₂| + f U₂) / 2
    rw [e]
  have hfn_reads : ReadsTreeGaugeOn hNf Λ_F fn := fun U₁ U₂ h ↦ by
    have e := hf_reads U₁ U₂ h
    rw [hfn]
    change (|f U₁| - f U₁) / 2 = (|f U₂| - f U₂) / 2
    rw [e]
  have hHp_off : ∀ (U' : Link4D Nf → G) (u : Subtype T → G), Hp (patchLinks T u U') = Hp U' :=
    fun U' u ↦ by
      rw [hHp]
      change (|H (patchLinks T u U')| + H (patchLinks T u U')) / 2 = (|H U'| + H U') / 2
      rw [hH_off U' u]
  have hHn_off : ∀ (U' : Link4D Nf → G) (u : Subtype T → G), Hn (patchLinks T u U') = Hn U' :=
    fun U' u ↦ by
      rw [hHn]
      change (|H (patchLinks T u U')| - H (patchLinks T u U')) / 2 = (|H U'| - H U') / 2
      rw [hH_off U' u]
  -- the mean over `T'` at the configuration, as one function of the integrand
  obtain ⟨E, hE⟩ : ∃ E : ((Link4D Nf → G) → ℝ) → ℝ,
      E = fun g ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W T' g V U := ⟨_, rfl⟩
  have hadd : ∀ (g₁ g₂ : (Link4D Nf → G) → ℝ) (B₁ B₂ : ℝ), Measurable g₁ → Measurable g₂ →
      (∀ U', |g₁ U'| ≤ B₁) → (∀ U', |g₂ U'| ≤ B₂) →
      E (fun U' ↦ g₁ U' + g₂ U') = E g₁ + E g₂ := fun g₁ g₂ B₁ B₂ hg₁ hg₂ hb₁ hb₂ ↦ by
    rw [hE]
    exact stepSetCondExpectW_add G hs a hW hWpos T' hg₁ hg₂ hb₁ hb₂ V U
  -- the four covariances of the nonnegative parts
  have hcov : ∀ (F K : (Link4D Nf → G) → ℝ), Measurable F → (∀ U', |F U'| ≤ X) →
      (∀ U', 0 ≤ F U') → ReadsTreeGaugeOn hNf Λ_F F → Measurable K → (∀ U', |K U'| ≤ Y) →
      (∀ U', 0 ≤ K U') →
      (∀ (U' : Link4D Nf → G) (u : Subtype T → G), K (patchLinks T u U') = K U') →
      |E (fun U' ↦ F U' * K U') - E F * E K| ≤ (Real.exp (2 * δ) - 1) * (E F * E K) :=
    fun F K hF_m hF_b hF0 hF_r hK_m hK_b hK0 hK_off ↦ by
      rw [hE]
      exact hr.abs_cov_le_of_nonneg hs hW hWpos hδ T' hTT' hF_m hF_b hF0 hF_r hK_m hK_b hK0
        hK_off U
  have h1 := hcov fp Hp hfp_m hfp_b hfp0 hfp_reads hHp_m hHp_b hHp0 hHp_off
  have h2 := hcov fn Hn hfn_m hfn_b hfn0 hfn_reads hHn_m hHn_b hHn0 hHn_off
  have h3 := hcov fp Hn hfp_m hfp_b hfp0 hfp_reads hHn_m hHn_b hHn0 hHn_off
  have h4 := hcov fn Hp hfn_m hfn_b hfn0 hfn_reads hHp_m hHp_b hHp0 hHp_off
  have hmulb : ∀ (g₁ g₂ : (Link4D Nf → G) → ℝ) (B₁ B₂ : ℝ), 0 ≤ B₁ →
      (∀ U', |g₁ U'| ≤ B₁) → (∀ U', |g₂ U'| ≤ B₂) →
      ∀ U' : Link4D Nf → G, |g₁ U' * g₂ U'| ≤ B₁ * B₂ := fun g₁ g₂ B₁ B₂ hB hb₁ hb₂ U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hb₁ U') (hb₂ U') (abs_nonneg _) hB
  -- the five identities between the means
  have hp : E fp = E f + E fn := by
    have e : fp = fun U' ↦ f U' + fn U' := by
      funext U'
      simp only [hfp, hfn]
      ring
    rw [e]
    exact hadd f fn X X hf_m hfn_m hf_b hfn_b
  have hP : E Hp = E H + E Hn := by
    have e : Hp = fun U' ↦ H U' + Hn U' := by
      funext U'
      simp only [hHp, hHn]
      ring
    rw [e]
    exact hadd H Hn Y Y hH_m hHn_m hH_b hHn_b
  have haf : E (fun U' ↦ |f U'|) = E fp + E fn := by
    have e : (fun U' : Link4D Nf → G ↦ |f U'|) = fun U' ↦ fp U' + fn U' := by
      funext U'
      simp only [hfp, hfn]
      ring
    rw [e]
    exact hadd fp fn X X hfp_m hfn_m hfp_b hfn_b
  have haH : E (fun U' ↦ |H U'|) = E Hp + E Hn := by
    have e : (fun U' : Link4D Nf → G ↦ |H U'|) = fun U' ↦ Hp U' + Hn U' := by
      funext U'
      simp only [hHp, hHn]
      ring
    rw [e]
    exact hadd Hp Hn Y Y hHp_m hHn_m hHp_b hHn_b
  have hsum : E (fun U' ↦ fp U' * Hp U') + E (fun U' ↦ fn U' * Hn U') =
      E (fun U' ↦ f U' * H U') +
        (E (fun U' ↦ fp U' * Hn U') + E (fun U' ↦ fn U' * Hp U')) := by
    have e : (fun U' : Link4D Nf → G ↦ fp U' * Hp U' + fn U' * Hn U') =
        fun U' ↦ f U' * H U' + (fp U' * Hn U' + fn U' * Hp U') := by
      funext U'
      simp only [hfp, hfn, hHp, hHn]
      ring
    have hl : E (fun U' ↦ fp U' * Hp U' + fn U' * Hn U') =
        E (fun U' ↦ fp U' * Hp U') + E (fun U' ↦ fn U' * Hn U') :=
      hadd (fun U' ↦ fp U' * Hp U') (fun U' ↦ fn U' * Hn U') (X * Y) (X * Y)
        (hfp_m.mul hHp_m) (hfn_m.mul hHn_m) (hmulb fp Hp X Y hX0 hfp_b hHp_b)
        (hmulb fn Hn X Y hX0 hfn_b hHn_b)
    have hi : E (fun U' ↦ fp U' * Hn U' + fn U' * Hp U') =
        E (fun U' ↦ fp U' * Hn U') + E (fun U' ↦ fn U' * Hp U') :=
      hadd (fun U' ↦ fp U' * Hn U') (fun U' ↦ fn U' * Hp U') (X * Y) (X * Y)
        (hfp_m.mul hHn_m) (hfn_m.mul hHp_m) (hmulb fp Hn X Y hX0 hfp_b hHn_b)
        (hmulb fn Hp X Y hX0 hfn_b hHp_b)
    have hbi : ∀ U' : Link4D Nf → G, |fp U' * Hn U' + fn U' * Hp U'| ≤ X * Y + X * Y :=
      fun U' ↦ (abs_add_le _ _).trans (add_le_add (hmulb fp Hn X Y hX0 hfp_b hHn_b U')
        (hmulb fn Hp X Y hX0 hfn_b hHp_b U'))
    have ho : E (fun U' ↦ f U' * H U' + (fp U' * Hn U' + fn U' * Hp U')) =
        E (fun U' ↦ f U' * H U') + E (fun U' ↦ fp U' * Hn U' + fn U' * Hp U') :=
      hadd (fun U' ↦ f U' * H U') (fun U' ↦ fp U' * Hn U' + fn U' * Hp U') (X * Y)
        (X * Y + X * Y) (hf_m.mul hH_m) ((hfp_m.mul hHn_m).add (hfn_m.mul hHp_m))
        (hmulb f H X Y hX0 hf_b hH_b) hbi
    rw [← hl, e, ho, hi]
  have key := signed_cov_arith h1 h2 h3 h4 hp hP haf haH hsum
  rw [hE] at key
  exact key

/-- **(6) `RelativeW.abs_cov_step_le`.** Statement (5) for the mean of one block step:
    `|m_V (f H) - m_V f m_V H| ≤ (exp (2 δ) - 1) m_V |f| m_V |H|`. -/
theorem RelativeW.abs_cov_step_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {s : G → ℝ} {a : ℝ} {W : (Link4D Nf → G) → ℝ}
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ}
    {V : Link4D Nc → G} (hr : RelativeW G hNf s a W Λ_F T δ V)
    (hs : Continuous s) (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (hδ : 0 ≤ δ)
    {f H : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {X : ℝ} (hf_b : ∀ U, |f U| ≤ X)
    (hf_reads : ReadsTreeGaugeOn hNf Λ_F f)
    (hH_m : Measurable H) {Y : ℝ} (hH_b : ∀ U, |H U| ≤ Y)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), H (patchLinks T u U) = H U) :
    |weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U' ↦ f U' * H U') V -
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W f V *
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W H V| ≤
      (Real.exp (2 * δ) - 1) *
        (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U' ↦ |f U'|) V *
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U' ↦ |H U'|) V) := by
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D Nf → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  have h := hr.abs_cov_le hs hW hWpos hδ (fun _ : Link4D Nf ↦ True) (fun _ _ ↦ trivial) hf_m
    hf_b hf_reads hH_m hH_b hH_off U₀
  rw [stepSetCondExpectW_true_eq G hs a W (fun U' ↦ f U' * H U') V U₀,
    stepSetCondExpectW_true_eq G hs a W f V U₀, stepSetCondExpectW_true_eq G hs a W H V U₀,
    stepSetCondExpectW_true_eq G hs a W (fun U' ↦ |f U'|) V U₀,
    stepSetCondExpectW_true_eq G hs a W (fun U' ↦ |H U'|) V U₀] at h
  exact h

end

end Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
