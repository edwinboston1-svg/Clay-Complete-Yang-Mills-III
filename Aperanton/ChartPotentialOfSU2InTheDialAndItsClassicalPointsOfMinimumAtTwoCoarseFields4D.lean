/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
import Aperanton.RadiusOfThePathsOfACoarseLinkAsATermOnAGaugeBallOfTheComplexifiedChart4D
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The chart potential of SU(2) in the dial, and its classical points of minimum at two fields

Namespace
`Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D`.

## What it binds

`abs_regStapledChartNegLogDensity_centred_sub_le`, `classicalChart`,
`pathPairMean_ge_of_aligned`, `regChartField_zero`, `blockFibreGroupField_zero` of root 2113;
`su2_centred_log_stapledLinkNorm_chartField`, `chartPathRadius` of root 2111;
`puncturedChart_classical_minimiser_displacement_of_centred` of root 2110;
`regStapledChartNegLogDensity_punctured_eq_flatLayered` of root 940; the congruences of root
2099.

## What it proves

Sections 1 to 3 are stated for EVERY compact connected simple Lie group `L` in its carrier,
with one hypothesis on the group: `RadiusNormaliserLaw L`, the statement that root 2111 proves
for SU(2). Section 4 is SU(2).

1. `RadiusNormaliserLaw L`: at a background whose mean over the pairs of the paths of a coarse
   link is at least `1`, on the box of the radius `r` with `ρ (sqrt m r) ≤ 1 / 2016`, `ρ ≥ 2`,
   and at a sharpness `a ≥ 2`: the logarithm of the normaliser of the link at the chart field,
   less its value at the centre, is within `21 / ρ + 11 / 32` of `2 a` times the radius of the
   paths less its value at the centre.
2. `radiusTerm`: twice `a_ker` times the radius of the paths of a coarse link at the fine field
   of the regional chart; `continuous_radiusTerm`, `continuous_pathPairMean`.
3. `regional_normaliser_law`: under the law, on the box of a regional chart and for
   `a_ker β ≥ 2`, the logarithm of the normaliser at the sharpness `a_ker β`, less its value at
   zero, is within `21 / 2 + 11 / 32` of `β` times the radius term less its value at zero.
4. `classicalChain`: the centred classical part of the chart potential of a punctured ring
   group in the coordinates of the chain: minus Wilson's action at the coupling one, minus the
   link actions of the active coarse links at `a_ker`, plus `2 a_ker` times their radii, less
   the value at zero. It holds no coupling. `continuous_classicalChain`.
5. `puncturedChart_centred_chains_approx`: under the law, for every `η > 0` there is a
   coupling `β > 0` at which the chains of the chart potentials at `V'` and at `V`, each less
   its value at zero, are within `η β` of `β` times the centred classical parts. The coupling
   is `max (2 / a_ker) (C / η)`, `C = card (active links) (21 / 2 + 11 / 32) + 49 |Λ| m log 2`.
6. `ClassicalMinimiserDisplacement L`: THE STATEMENT OF ROOT 2108 WITH NO HYPOTHESIS ON THE
   POTENTIALS: for every punctured ring group with a clean collar and two coarse fields
   aligned with the background that agree off the innermost shell distance, the centred
   classical parts at `V'` and at `V` have points of minimum `x`, `y` of the box with the
   growth `κ₀ / 4`, and `layerDist (n + 1 - m) x y ≤
   innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`.
   `classicalMinimiserDisplacement_of_radiusLaw`: it holds under the law.
7. `su2_radiusNormaliserLaw` and `su2_classicalMinimiserDisplacement`: SU(2) obeys the law, so
   the statement (6) holds for SU(2).

## The field it works towards

The frame of the law in the dial (the plan page of the wall, 24.21 and 24.22): the chart at a
background that is a point of minimum of the part of the chart potential linear in the
coupling. (7) is the first item of 24.22: those points exist for SU(2) at every coarse field
of the hypotheses of root 1988, and the points at two coarse fields that differ on the
innermost shell are within a geometric bound on every shell. The fields: the bounds of the
first differences of the backgrounds at two coarse fields (`h1` of
`frobNorm_mixed22_stapledPath_le`, root 2046, and of the plaquette statements of roots 2028
and 2042) and, through them, `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws`
(root 2066).

## Domain of the theorems

Sections 1 to 3: every compact connected simple Lie group with `RadiusNormaliserLaw`; every
punctured ring group with a clean collar; `0 < a_ker ≤ 1 / (10 ^ 17 d ^ 2)`; the box of the
radius `r_sf` with `sqrt m r_sf ≤ r_0`, `r_0 ≤ 1 / 4032`. Section 4: SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D

noncomputable section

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
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D

/-! ## Section 1. The law of the normalisers with the radius of the paths -/

/-- The mean over the pairs of the paths of a coarse link is continuous in the field. -/
theorem continuous_pathPairMean {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf Nc : Fin 4 → ℕ} {s : H → ℝ} (hs : Continuous s) (ℓ : Link4D Nc) :
    Continuous fun U : Link4D Nf → H ↦ pathPairMean s U ℓ := by
  unfold pathPairMean
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun η' _ ↦
      continuous_finsetSum _ fun σ' _ ↦ hs.comp
        ((continuous_stapledPathHolonomy H ℓ η σ).inv.mul
          (continuous_stapledPathHolonomy H ℓ η' σ')))

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE LAW OF THE NORMALISERS WITH THE RADIUS OF THE PATHS.** The statement, for a group in
    its carrier, that root 2111 proves for SU(2): at a background whose mean over the pairs of
    the paths of a coarse link is at least `1`, on the box of the radius `r` with
    `ρ (sqrt m r) ≤ 1 / 2016`, `ρ ≥ 2`, and at a sharpness `a ≥ 2`, the logarithm of the
    normaliser of the link at the chart field, less its value at the centre of the chart, is
    within `21 / ρ + 11 / 32` of `2 a` times the radius of the paths less its value at the
    centre. -/
def RadiusNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc),
    1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ →
    ∀ {ρ r : ℝ}, 2 ≤ ρ → 0 ≤ r →
      ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2016 →
      ∀ x : Fin (blockFibreDim L Nc Nf) → ℝ, (∀ j, |x j| ≤ r) → ∀ {a : ℝ}, 2 ≤ a →
        |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg x) ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg 0) ℓ) -
            2 * a * (chartPathRadius L Nc Nf V_bg ℓ x - chartPathRadius L Nc Nf V_bg ℓ 0)| ≤
          21 / ρ + 11 / 32

/-- The part of the logarithm of the normaliser of a coarse link that is linear in the dial
    under the law of the radius, at the sharpness `a_ker`: twice `a_ker` times the radius of
    the paths of the link at the fine field of the regional chart. -/
def radiusTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (ℓ : Link4D Nc) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  2 * a_ker * rangePathRadius L (regChartField L hNf Λ W_bg W_out x) ℓ

/-- The radius term is continuous in the chart point. -/
theorem continuous_radiusTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (ℓ : Link4D Nc) : Continuous (radiusTerm L hNf Λ a_ker W_bg W_out ℓ) := by
  have h : Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      2 * a_ker * Real.sqrt (pathPairMean (matrixPlaq L)
        (regChartField L hNf Λ W_bg W_out x) ℓ / 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (((continuous_pathPairMean (continuous_matrixPlaq L) ℓ).comp
        (continuous_regChartField L hNf Λ W_bg W_out)).div_const 2))
  exact h

/-- **THE LAW OF THE NORMALISER OF A COARSE LINK ON THE BOX OF A REGIONAL CHART.** Under the law
    of the radius, for a background whose mean over the pairs of the paths of the link is at
    least `1`, a chart point of the box of the radius `r` with `2 (sqrt m r) ≤ 1 / 2016`,
    and `a_ker β ≥ 2`: the logarithm of the normaliser at the sharpness `a_ker β`, less its
    value at the zero of the chart, is within `21 / 2 + 11 / 32` of `β` times the radius
    term less its value at zero. -/
theorem regional_normaliser_law (L : IsCompactConnectedSimpleLieGroup G)
    (hlaw : RadiusNormaliserLaw L) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a_ker β r : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L)
      (nonTreeBgToGroupField L
        (patchNonTree hNf Λ W_bg W_out)) ℓ)
    (hr0 : 0 ≤ r)
    (hbox : 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2016)
    (ha : 2 ≤ a_ker * β)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
          (regChartField L hNf Λ W_bg W_out x) ℓ) -
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
          (regChartField L hNf Λ W_bg W_out 0) ℓ) -
        β * (radiusTerm L hNf Λ a_ker W_bg W_out ℓ x -
          radiusTerm L hNf Λ a_ker W_bg W_out ℓ 0)| ≤ 21 / 2 + 11 / 32 := by
  have hbg' : 1 ≤ pathPairMean (matrixPlaq L)
      (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg W_out)) 0) ℓ := by
    rw [blockFibreGroupField_zero L hNf]
    exact hbg
  have hxe : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦
    abs_le.mpr ((embedRegChartVec_laws L hNf Λ).2.2.2.1 hr0 x hx j)
  have h := hlaw Nc Nf
    (nonTreeBgToGroupField L
      (patchNonTree hNf Λ W_bg W_out)) ℓ hbg'
    (le_refl (2 : ℝ)) hr0 hbox (embedRegChartVec L hNf Λ x) hxe ha
  have h0 : regChartField L hNf Λ W_bg W_out 0 =
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg W_out)) 0 := by
    rw [regChartField_zero L hNf Λ W_bg W_out, blockFibreGroupField_zero L hNf]
  unfold chartPathRadius at h
  unfold radiusTerm
  rw [h0]
  unfold regChartField
  refine le_of_eq_of_le (congrArg (fun t : ℝ ↦ |t|) ?_) h
  ring

/-! ## Section 2. The classical part of the chain of a punctured ring group -/

/-- **THE CENTRED CLASSICAL PART OF THE CHART POTENTIAL OF A PUNCTURED RING GROUP, IN THE
    COORDINATES OF THE CHAIN.** The classical part of the regional chart potential with the
    radius term, at the chart point of the chain coordinates, less its value at the zero of the
    chart: minus Wilson's action at the coupling one, minus the link actions of the active
    coarse links at `a_ker`, plus `2 a_ker` times their radii. It holds no coupling. -/
def classicalChain (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) : ℝ :=
  classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) -
    classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V 0

/-- The centred classical part of the chain is continuous. -/
theorem continuous_classicalChain (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) :
    Continuous (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V) := by
  have hc := continuous_classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
    (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out)
    (fun ℓ ↦ continuous_radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out ℓ)
    W_bg W_out V
  have hz : Continuous fun z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ ↦
      fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) :=
    continuous_pi fun i ↦ continuous_apply _
  exact (hc.comp hz).sub continuous_const

/-- **THE CENTRED CHAINS OF THE CHART POTENTIAL OF A PUNCTURED RING GROUP ARE THE COUPLING TIMES
    THEIR CLASSICAL PARTS, UP TO `η β`.** Under the law of the radius: a background whose mean
    over the pairs of the paths of every active coarse link is at least `1`, the box of the
    radius `r_sf` with `2 (sqrt m r_sf) ≤ 1 / 2016`, two coarse fields that agree off the
    innermost shell distance: for every `η > 0` there is a coupling `β > 0` at which the chain
    at `V'` and the chain at `V`, each less its value at zero, are within `η β` of `β` times
    the centred classical parts. This is the hypothesis on the potentials of root 2110. -/
theorem puncturedChart_centred_chains_approx (L : IsCompactConnectedSimpleLieGroup G)
    (hlaw : RadiusNormaliserLaw L) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) {a_ker r_sf : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (V V' : Link4D Nc → G)
    (ha_pos : 0 < a_ker) (hrsf : 0 ≤ r_sf)
    (hbox : 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤ 1 / 2016)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) :
    let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
    ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z) -
          (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 (fun _ ↦ 0))) -
            β * classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z| ≤ η * β) ∧
      (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z) -
          (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 (fun _ ↦ 0))) -
            β * classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z| ≤ η * β) := by
  intro D η hη
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC0 : 0 ≤ ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
        (21 / 2 + 11 / 32) +
        ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
          Real.log 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (mul_nonneg (Nat.cast_nonneg _) hl2)
  refine ⟨max (2 / a_ker)
    ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
        (21 / 2 + 11 / 32) +
        ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
          Real.log 2) / η),
    lt_max_of_lt_left (by positivity), ?_, ?_⟩
  all_goals
    intro z hz
    have hβ2 : 2 ≤ a_ker * max (2 / a_ker)
        ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
            (21 / 2 + 11 / 32) +
            ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
              Real.log 2) / η) := by
      calc (2 : ℝ) = a_ker * (2 / a_ker) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) ha_pos.le
    have hβC : ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
          (21 / 2 + 11 / 32) +
          ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
            Real.log 2 ≤
        η * max (2 / a_ker)
          ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
              (21 / 2 + 11 / 32) +
              ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
                Real.log 2) / η) := by
      calc ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
            (21 / 2 + 11 / 32) +
            ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
              Real.log 2
          = η * ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
              (21 / 2 + 11 / 32) +
              ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
                Real.log 2) / η) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
    generalize max (2 / a_ker)
      ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
          (21 / 2 + 11 / 32) +
          ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
            Real.log 2) / η) = β at hβ2 hβC ⊢
    have hlaw' : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
        |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
              (regChartField L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
              (regChartField L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out 0) ℓ) -
            β * (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out ℓ
                (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) -
              radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out ℓ 0)| ≤
          21 / 2 + 11 / 32 :=
      fun ℓ hℓ ↦ regional_normaliser_law L hlaw hNf
        (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out ℓ
        (hbg ℓ hℓ) hrsf hbox hβ2
        (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))
        (fun i ↦ hz (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))
  · -- the chain at the second coarse field, with the couplings of the first
    have key := abs_regStapledChartNegLogDensity_centred_sub_le L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H)
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out) W_bg W_out V'
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) hlaw'
    have hA_eq : ∀ k < n + 1,
        puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' k =
          puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V k :=
      fun k hk ↦ funext fun y ↦ funext fun x ↦
        puncturedLayerCoupling_congr_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out
          hV hk y x
    have hB_eq : puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' =
        puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V :=
      funext fun x₀ ↦
        puncturedOuterPot_congr_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out hV x₀
    have hdens : flatLayeredDensity D
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
          (n + 1) 0 =
        flatLayeredDensity D
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (n + 1) 0 :=
      (flatLayeredDensity_congr_couplings D
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V') 0
        (n + 1) hA_eq).trans
        (flatLayeredDensity_congr D
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (B := fun _ ↦
            puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
          (B' := fun _ ↦
            puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (t := 0) (t' := 0) hB_eq (n + 1))
    have e1 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (n + 1) 0 z :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V' z
    have e0 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          0 =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (n + 1) 0 (fun _ ↦ 0) :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V' (fun _ ↦ 0)
    have hcen : ((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) -
        (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) (fun _ ↦ 0)) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 (fun _ ↦ 0))) =
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) -
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          0 := by
      rw [e1, e0, congrFun hdens z, congrFun hdens (fun _ ↦ 0)]
      ring
    rw [hcen]
    unfold classicalChain
    exact key.trans hβC
  · -- the chain at the first coarse field
    have key := abs_regStapledChartNegLogDensity_centred_sub_le L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H)
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out) W_bg W_out V
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) hlaw'
    have e1 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V z
    have e0 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          0 =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 (fun _ ↦ 0) :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V (fun _ ↦ 0)
    have hcen : ((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) -
        (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) (fun _ ↦ 0)) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 (fun _ ↦ 0))) =
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) -
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          0 := by
      rw [e1, e0]
      ring
    rw [hcen]
    unfold classicalChain
    exact key.trans hβC

/-! ## Section 3. The classical points of minimum of the chart of a clean ring group -/

/-- **THE STATEMENT ON THE CLASSICAL POINTS OF MINIMUM OF THE CHART OF A CLEAN RING GROUP AT TWO
    COARSE FIELDS, WITH NO HYPOTHESIS ON THE POTENTIALS.** There is `r_0 > 0`, at most
    `1 / 4032`, such that for every punctured ring group of `n + 2` shells with a clean collar
    (the hypotheses of root 1988, which hold no coupling) and two coarse fields `V`, `V'`,
    both aligned with the background, that agree off the innermost shell distance: for
    `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`, `ℓ₁ = annulusCleanCrossConst a_ker 1` and
    every `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2`, the centred classical parts of the chains at
    `V'` and at `V` have points of minimum `x`, `y` of the box, from which they grow like
    `κ₀ / 4` times the square of the distance, and on the `m`-th shell from the inside
    `layerDist (n + 1 - m) x y ≤
    innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`. -/
def ClassicalMinimiserDisplacement (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 4032 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
      {a_ker r_sf r_plaq r_align : ℝ}
      (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (V V' : Link4D Nc → G),
      0 < a_ker →
      a_ker ≤ 1 / (10 ^ 17 * ((L).repDim : ℝ) ^ 2) →
      0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
        sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * ((L).repDim : ℝ)) →
      2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
        cleanCollarPathRadius L →
      (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L
              (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
      (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) →
      let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
      ∀ r : ℝ, 1 ≤ r →
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < sharpNonTreeCoercivityConst a_ker / 8 / 2 →
        ∃ x y : Fin (flatDim D (n + 1)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧ (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) ∧
          (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x +
                sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - x i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z) ∧
          (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V y +
                sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - y i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) ∧
          ∀ m ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - m) x y ≤
            innerCoarseCrossConst L z₀ r_in a_ker V V' /
              ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)

/-- **UNDER THE LAW OF THE RADIUS THE STATEMENT ON THE CLASSICAL POINTS OF MINIMUM HOLDS.** -/
theorem classicalMinimiserDisplacement_of_radiusLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hlaw : RadiusNormaliserLaw L) : ClassicalMinimiserDisplacement L := by
  obtain ⟨r_a, hra_pos, hra_lt, -, hmain⟩ :=
    puncturedChart_classical_minimiser_displacement_of_centred L
  refine ⟨min r_a (1 / 4032), lt_min hra_pos (by norm_num),
    (min_le_left _ _).trans_lt hra_lt, min_le_right _ _, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV D r hr hδ
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hbox : 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤ 1 / 2016 := by
    have h := hrm_le.trans (min_le_right _ _)
    linarith
  have hral4 : r_align ≤ 1 / 4 := by
    have hsh : sharpNonTreeCoercivityConst a_ker ≤ 1 / 364 := by
      unfold sharpNonTreeCoercivityConst
      exact min_le_left _ _
    have h1 : sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hrsf_pos.le
    linarith
  have hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ := by
    intro ℓ hℓ
    have h := pathPairMean_ge_of_aligned L
      (nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ
      (carrierOnto L (V ℓ)) (halign ℓ hℓ)
    have hr2 : r_align ^ 2 ≤ 1 / 16 := by
      nlinarith [mul_nonneg hralign (sub_nonneg.mpr hral4)]
    linarith
  exact hmain hNf z₀ r_in n H W_bg W_out V V'
    (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
    (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V')
    ha_pos ha_max hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap hcollar_cap
    hplaq_col halign halign' hV
    (continuous_classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
    (continuous_classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V')
    (puncturedChart_centred_chains_approx L hlaw hNf z₀ r_in n H W_bg W_out V V' ha_pos
      hrsf_pos.le hbox hbg hV) r hr hδ

end Carrier

/-! ## Section 4. SU(2) -/

/-- **SU(2) OBEYS THE LAW OF THE RADIUS** (root 2111). -/
theorem su2_radiusNormaliserLaw : RadiusNormaliserLaw su2IsCompactConnectedSimpleLieGroup := by
  unfold RadiusNormaliserLaw
  intro Nc Nf _ _ V_bg ℓ hbg ρ r hρ hr0 hbox x hx a ha
  exact su2_centred_log_stapledLinkNorm_chartField Nc Nf V_bg ℓ hbg hρ hr0 hbox x hx ha

/-- **THE CLASSICAL POINTS OF MINIMUM OF THE CHART OF A CLEAN RING GROUP OF SU(2) AT TWO COARSE
    FIELDS, WITH NO HYPOTHESIS ON THE POTENTIALS.** The statement of root 2108 for SU(2): the
    centred classical parts of the chains at two coarse fields that agree off the innermost
    shell distance have points of minimum of the box, with the growth `κ₀ / 4`, within
    `innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` of each other on the
    `m`-th shell from the inside. -/
theorem su2_classicalMinimiserDisplacement :
    ClassicalMinimiserDisplacement su2IsCompactConnectedSimpleLieGroup :=
  classicalMinimiserDisplacement_of_radiusLaw su2IsCompactConnectedSimpleLieGroup
    su2_radiusNormaliserLaw

end

end Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
