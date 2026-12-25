/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D
import Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D

/-!
# The quotient of two pickups of an annulus at two exteriors and two coarse fields

Namespace `Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The annulus `concentricBlockAnnulus4D z₀ r_in (m + 1 + r)` of `m + 2 + r` shells of blocks, its
chart box, the relabelling `annulusChartEquivFlatDim` of the chart coordinates by shells (root
886), the inner block `flatInnerBlock` of the shells `m + 1, …, m + 1 + r` and the quotient of
two pickups of exponentially coupled layers at two data (root 2583), the
chart potential `regStapledChartNegLogDensity` of the kernel with Wilson's weight, the chart set
`regInChartSet4D` and the chart form of an integral over the chart set with a further positive
weight (root 2528).

## What it proves

Write `D` for the dimensions of the shells, `e` for the relabelling,
`Ω := blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r`, with `m + 1 = k N` and `N` the macro step of
root 925 at `ℓ₀ / κ` and `γ`.

1. `annulusBox_blockPickup_quotient_of_flat`: THE QUOTIENT OF TWO BOX MEANS AT TWO POTENTIALS,
   WITH PICKUPS THAT READ EVERY SHELL. For two continuous potentials `P₀`, `P₁` on the chart box
   of the annulus whose forms in the shell coordinates have the modulus `κ` and the couplings
   `(ℓ₀, γ)`, with a difference of force constants `(Λ₀, γ)`; continuous `g₁ ≥ 0`, `g₂ > 0` of
   the inner block of the shells; continuous `A₀, A₁, B₀, B₁` of the chart vector with, at every
   vector `z` of the box in the shell coordinates, `A₁ ≤ exp ε (g₁ at the inner block)`,
   `exp (-ε) (g₁ at the inner block) ≤ A₀`, `B₀ ≤ exp ε (g₂ at the inner block)`,
   `exp (-ε) (g₂ at the inner block) ≤ B₁`, `0 < B₀`: the quotient of the box means of `A₁`
   and `B₁` under `P₁` is at most `exp (4 Ω + 4 ε)` times the quotient of the box means of
   `A₀` and `B₀` under `P₀`.
2. `annulus_weighted_chartSet_quotient_two_data`: THE QUOTIENT ON THE CHART SET AT TWO EXTERIORS
   AND TWO COARSE FIELDS. For two exteriors `W_out₀`, `W_out₁` of the annulus, two coarse fields
   `Vc₀`, `Vc₁`, a continuous positive `W_H` and continuous `F₁`, `F₂` of the fine field whose
   values at the chart fields of the two exteriors satisfy the comparisons of statement 1 with
   `g₁`, `g₂`: the quotient of the integrals over the chart set of kernel times Wilson's weight
   times `W_H F₁` and of kernel times Wilson's weight times `W_H F₂` at the datum
   `(W_out₁, Vc₁)` is at most `exp (4 Ω + 4 ε)` times the same quotient at `(W_out₀, Vc₀)`, if
   the potentials `regStapledChartNegLogDensity - log W_H` at the two data have, in the shell
   coordinates, the modulus `κ`, the couplings `(ℓ₀, γ)` and a difference with the force
   constants `(Λ₀, γ)`.

The hypotheses are symmetric in the two data up to the four one-sided comparisons, so with the
comparisons in the two directions each quotient is within the factor `exp (4 Ω + 4 ε)` of the
other.

## From which hypotheses

The three properties of the two potentials in the shell coordinates, the continuity of the
weight and of the pickups, the comparisons of the pickups with functions of the inner block of
the shells. No hypothesis is taken on the fields inside the hole of the annulus or outside it
beyond these.

## The row in the library

Root 2536 holds the ratio for ONE nonnegative pickup of the innermost shell at two exteriors
with one coarse field. A mean over a region that holds the annulus and its hole, of a function
of the hole, is the quotient of two integrals over the annulus whose pickups are the integrals
over the hole. For Wilson's weight such a pickup reads the innermost shell alone. For the weight
of a level below the top the couplings reach every distance and a pickup reads every shell and
the exterior; the statement here takes pickups of that kind, and lets the coarse field differ
at the two data.

## The constants at the values the hypotheses force

`exp (4 Ω + 4 ε)`, `Ω = Λ₀ (1/2)^k sqrt (dimension of the inner r + 1 shells) 2 r_sf /
sqrt (1 - γ²)`: the exponent `Ω` halves with every macro step by which the outer part of the
annulus is widened; `ε` is the logarithm of the factor by which a pickup departs from a function
of the inner shells.

## The controls

With `Λ₀ = 0` and `ε = 0` the two quotients are equal (the statement in the two directions).
With `ε = 0`, `F₂ = 1` and `F₁` a function of the inner shells, statement 2 is the ratio of the
conditional means of root 2536 with the exponent doubled.

## The field it works towards

The clause of the screens of the class of a level in the form a pin of a level reads (a mean
over a ball of the ladder's links of a function of its centre, against the mean of a cutoff of
a screen), and the decay of the mixed second differences of the weight of a level, which is the
logarithm of a quotient of two one-step means of a kernel ratio at two coarse fields (root
1042): for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise
of the end theorems in the form of root 2374. The three properties of the chart potential of a
level and the comparisons of the pickups are hypotheses here.

## The names it supplies

`annulusBox_blockPickup_quotient_of_flat`; `annulus_weighted_chartSet_quotient_two_data`.

## The domain of the statements

Every compact connected simple group in its carrier, every pair of lattices with the fine one
the double of the coarse one, every centre `z₀`, inner radius `r_in`, `k ≥ 1`, `r` and real `ε`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D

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

/-! ## Section 1. The quotient of two box means at two potentials -/

/-- **(1) `annulusBox_blockPickup_quotient_of_flat`.** THE QUOTIENT OF TWO BOX MEANS OF PICKUPS
    ON THE CHART BOX OF AN ANNULUS AT TWO POTENTIALS. If two continuous potentials have, in the
    coordinates of the shells, the modulus `κ`, the couplings `(ℓ₀, γ)` and a difference with
    the force constants `(Λ₀, γ)`, and the pickups `A₀, A₁, B₀, B₁` are compared in the shell
    coordinates with functions `g₁ ≥ 0`, `g₂ > 0` of the inner block of the shells up to the
    factors `exp (± ε)`, then the quotient of the box means of `A₁`, `B₁` under `P₁` is at most
    `exp (4 blockRatioOsc + 4 ε)` times the quotient of the box means of `A₀`, `B₀` under
    `P₀`. -/
theorem annulusBox_blockPickup_quotient_of_flat
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf κ ℓ₀ Λ₀ γ ε : ℝ} (hr_pos : 0 < r_sf) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    {P₀ P₁ : (Fin (regBlockFibreDim L hNf
      (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ) → ℝ}
    (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (hsc₀ : MidConvexOn (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r))
      (-r_sf) r_sf
      (fun y ↦ P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) κ)
    (hsc₁ : MidConvexOn (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r))
      (-r_sf) r_sf
      (fun y ↦ P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) κ)
    (hX₀ : ExpLayerCrossLipOn (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf ℓ₀ γ
      (m + 1 + r)
      (fun y ↦ P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))))
    (hX₁ : ExpLayerCrossLipOn (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf ℓ₀ γ
      (m + 1 + r)
      (fun y ↦ P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))))
    (hF : ExpLayerForceLipOn (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf Λ₀ γ
      (m + 1 + r)
      (fun y ↦ P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)) -
        P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))))
    {g₁ g₂ : (Fin (flatDim
      (fun q ↦ annulusShellDim4D L hNf z₀ r_in (m + 1 + r) (m + 1 + q)) r) → ℝ) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hg₁0 : ∀ y : Fin (flatDim
        (fun q ↦ annulusShellDim4D L hNf z₀ r_in (m + 1 + r) (m + 1 + q)) r) → ℝ,
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ g₁ y)
    (hg₂0 : ∀ y : Fin (flatDim
        (fun q ↦ annulusShellDim4D L hNf z₀ r_in (m + 1 + r) (m + 1 + q)) r) → ℝ,
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) → 0 < g₂ y)
    {A₀ A₁ B₀ B₁ : (Fin (regBlockFibreDim L hNf
      (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ) → ℝ}
    (hA₀ : Continuous A₀) (hA₁ : Continuous A₁) (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hA₁hi : ∀ z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      A₁ (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)) ≤
        Real.exp ε *
          g₁ (flatInnerBlock (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) m r z))
    (hA₀lo : ∀ z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      Real.exp (-ε) *
          g₁ (flatInnerBlock (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) m r z) ≤
        A₀ (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)))
    (hB₀hi : ∀ z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      B₀ (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)) ≤
        Real.exp ε *
          g₂ (flatInnerBlock (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) m r z))
    (hB₁lo : ∀ z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      Real.exp (-ε) *
          g₂ (flatInnerBlock (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) m r z) ≤
        B₁ (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)))
    (hB₀pos : ∀ z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      0 < B₀ (fun i ↦ z (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) :
    boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
          (-r_sf) r_sf P₁ A₁ /
        boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
          (-r_sf) r_sf P₁ B₁ ≤
      Real.exp (4 * blockRatioOsc (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (-r_sf) r_sf
          Λ₀ γ k m r + 4 * ε) *
        (boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
            (-r_sf) r_sf P₀ A₀ /
          boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
            (-r_sf) r_sf P₀ B₀) := by
  have hlt : -r_sf < r_sf := by linarith
  have hre : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦ fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)) :=
    continuous_pi fun i ↦ continuous_apply _
  have hback : ∀ (P : (Fin (regBlockFibreDim L hNf
      (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ) → ℝ),
      (fun x : Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ ↦
        P (fun i ↦ x ((annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)).symm
          (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)))) = P := by
    intro P
    funext x
    exact congrArg P (funext fun i ↦ congrArg x (Equiv.symm_apply_apply _ i))
  have key : ∀ {P A : (Fin (regBlockFibreDim L hNf
      (concentricBlockAnnulus4D z₀ r_in (m + 1 + r))) → ℝ) → ℝ}, Continuous P → Continuous A →
      boxProbExpect (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)))
          (-r_sf) r_sf P A =
        boxProbExpect (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r)) (m + 1 + r))
          (-r_sf) r_sf
          (fun y ↦ P (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i)))
          (fun y ↦ A (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := by
    intro P A hP hA
    have hQ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ ↦
        P (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hP.comp hre
    have hφ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
        (m + 1 + r)) → ℝ ↦
        A (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hA.comp hre
    have h := boxProbExpect_reindex hlt.le
      (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)) hQ hφ
    rw [hback P, hback A] at h
    exact h
  have hQ₀ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      P₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hP₀.comp hre
  have hQ₁ : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      P₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hP₁.comp hre
  have hA₀f : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      A₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hA₀.comp hre
  have hA₁f : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      A₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hA₁.comp hre
  have hB₀f : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      B₀ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hB₀.comp hre
  have hB₁f : Continuous (fun y : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in (m + 1 + r))
      (m + 1 + r)) → ℝ ↦
      B₁ (fun i ↦ y (annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r) i))) := hB₁.comp hre
  rw [key hP₁ hA₁, key hP₁ hB₁, key hP₀ hA₀, key hP₀ hB₀]
  exact expCoupledFlatBox_twoData_blockPickup_quotient hlt hκ hℓ hΛ hγ0 hγ1 hk1 m r hmk
    hQ₀ hQ₁ hsc₀ hsc₁ hX₀ hX₁ hF hg₁ hg₂ hg₁0 hg₂0 hA₀f hA₁f hB₀f hB₁f
    hA₁hi hA₀lo hB₀hi hB₁lo hB₀pos

/-! ## Section 2. The quotient on the chart set at two exteriors and two coarse fields -/

/-- **(2) `annulus_weighted_chartSet_quotient_two_data`.** THE QUOTIENT OF TWO PICKUPS ON THE
    CHART SET OF AN ANNULUS AT TWO EXTERIORS AND TWO COARSE FIELDS, FOR ANY POSITIVE FINE
    WEIGHT. For a continuous positive `W_H` and continuous `F₁`, `F₂` whose values at the chart
    fields of the two exteriors are compared in the shell coordinates with functions `g₁ ≥ 0`,
    `g₂ > 0` of the inner block of the shells up to the factors `exp (± ε)`: if the potentials
    `regStapledChartNegLogDensity - log W_H` at the two data have, in the coordinates of the
    shells, the modulus `κ`, the couplings `(ℓ₀, γ)` and a difference with the force constants
    `(Λ₀, γ)`, the quotient of the two integrals over the chart set at the datum
    `(W_out₁, Vc₁)` is at most `exp (4 blockRatioOsc + 4 ε)` times that at `(W_out₀, Vc₀)`. -/
theorem annulus_weighted_chartSet_quotient_two_data
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    {r_sf κ ℓ₀ Λ₀ γ ε : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (W_out₀ W_out₁ :
      NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (m + 1 + r)) → G)
    (Vc₀ Vc₁ : Link4D Nc → G)
    {W_H F₁ F₂ : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (hF₁c : Continuous F₁) (hF₂c : Continuous F₂) :
    let Λ := concentricBlockAnnulus4D z₀ r_in (m + 1 + r)
    let D := annulusShellDim4D L hNf z₀ r_in (m + 1 + r)
    let e := annulusChartEquivFlatDim L hNf z₀ r_in (m + 1 + r)
    let g : (NonTreeOut4D Nc Nf hNf Λ → G) → (Fin (regBlockFibreDim L hNf Λ) → ℝ) →
        Link4D Nf → carrierRange L := fun W_out x ↦
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (embedRegChartVec L hNf Λ x)
    let P : (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nc → G) →
        (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ :=
      fun W_out Vc x ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out Vc x -
        Real.log (W_H (g W_out x))
    let num : (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nc → G) →
        ((Link4D Nf → carrierRange L) → ℝ) → ℝ := fun W_out Vc F ↦
      ∫ W_in in regInChartSet4D L hNf Λ W_bg r_sf,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            (W_H (fun l ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) l)) *
              F (fun l ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) l)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ)
    ∀ {g₁ g₂ : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ},
      Continuous g₁ → Continuous g₂ →
      (∀ y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ,
        (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ g₁ y) →
      (∀ y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ,
        (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) → 0 < g₂ y) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        F₁ (g W_out₁ (fun i ↦ z (e i))) ≤ Real.exp ε * g₁ (flatInnerBlock D m r z)) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        Real.exp (-ε) * g₁ (flatInnerBlock D m r z) ≤ F₁ (g W_out₀ (fun i ↦ z (e i)))) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        F₂ (g W_out₀ (fun i ↦ z (e i))) ≤ Real.exp ε * g₂ (flatInnerBlock D m r z)) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        Real.exp (-ε) * g₂ (flatInnerBlock D m r z) ≤ F₂ (g W_out₁ (fun i ↦ z (e i)))) →
      (∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        0 < F₂ (g W_out₀ (fun i ↦ z (e i)))) →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf
        (fun y ↦ P W_out₀ Vc₀ (fun i ↦ y (e i))) κ →
      MidConvexOn (flatDim D (m + 1 + r)) (-r_sf) r_sf
        (fun y ↦ P W_out₁ Vc₁ (fun i ↦ y (e i))) κ →
      ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
        (fun y ↦ P W_out₀ Vc₀ (fun i ↦ y (e i))) →
      ExpLayerCrossLipOn D (-r_sf) r_sf ℓ₀ γ (m + 1 + r)
        (fun y ↦ P W_out₁ Vc₁ (fun i ↦ y (e i))) →
      ExpLayerForceLipOn D (-r_sf) r_sf Λ₀ γ (m + 1 + r)
        (fun y ↦ P W_out₁ Vc₁ (fun i ↦ y (e i)) - P W_out₀ Vc₀ (fun i ↦ y (e i))) →
      num W_out₁ Vc₁ F₁ / num W_out₁ Vc₁ F₂ ≤
        Real.exp (4 * blockRatioOsc D (-r_sf) r_sf Λ₀ γ k m r + 4 * ε) *
          (num W_out₀ Vc₀ F₁ / num W_out₀ Vc₀ F₂) := by
  intro Λ D e g P num g₁ g₂ hg₁ hg₂ hg₁0 hg₂0 hA₁hi hA₀lo hB₀hi hB₁lo hB₀pos
    hsc₀ hsc₁ hX₀ hX₁ hF
  have hgc : ∀ W_out : NonTreeOut4D Nc Nf hNf Λ → G, Continuous (g W_out) := fun W_out ↦
    (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Λ).1
  have hPc : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G),
      Continuous (P W_out Vc) := by
    intro W_out Vc
    obtain ⟨-, -, hc, -⟩ := nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ a β
      W_bg hr_pos hr_lt Vc W_out
    exact hc.sub ((hW.comp (hgc W_out)).log fun x ↦ (hW0 _).ne')
  have hFg : ∀ {F : (Link4D Nf → carrierRange L) → ℝ}, Continuous F →
      ∀ W_out : NonTreeOut4D Nc Nf hNf Λ → G,
      Continuous (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ F (g W_out x)) :=
    fun hFc W_out ↦ hFc.comp (hgc W_out)
  -- the integral of kernel times Wilson's weight times `W_H` over the chart set
  let nrm : (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nc → G) → ℝ := fun W_out Vc ↦
    ∫ W_in in regInChartSet4D L hNf Λ W_bg r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          W_H (fun l ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) l))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)
  have hform : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
      {F : (Link4D Nf → carrierRange L) → ℝ}, Continuous F →
      num W_out Vc F = nrm W_out Vc *
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf (P W_out Vc)
          (fun x ↦ F (g W_out x)) := by
    intro W_out Vc F hFc
    exact nonTreeIn_regInChartSet_weighted_integral_eq L hNf Λ a β W_bg hr_pos hr_lt Vc W_out
      hW hW0 hFc
  have hnrm : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G),
      nrm W_out Vc ≠ 0 := by
    intro W_out Vc
    obtain ⟨-, hZ, hc, hint⟩ := nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ a β
      W_bg hr_pos hr_lt Vc W_out
    have hpos : 0 < boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out Vc)
        (fun x_Λ ↦ W_H (g W_out x_Λ)) :=
      boxProbExpect_pos (by linarith) hc (hW.comp (hgc W_out)) (fun x _ ↦ hW0 _)
    have h2 := hint (Ψ_H := W_H) hW
    have h3 : nrm W_out Vc = _ := h2
    rw [h3]
    exact (mul_pos hZ hpos).ne'
  have hq : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G),
      num W_out Vc F₁ / num W_out Vc F₂ =
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf (P W_out Vc)
            (fun x ↦ F₁ (g W_out x)) /
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf (P W_out Vc)
            (fun x ↦ F₂ (g W_out x)) := by
    intro W_out Vc
    rw [hform W_out Vc hF₁c, hform W_out Vc hF₂c]
    exact mul_div_mul_left _ _ (hnrm W_out Vc)
  rw [hq W_out₁ Vc₁, hq W_out₀ Vc₀]
  exact annulusBox_blockPickup_quotient_of_flat L hNf z₀ r_in hr_pos hκ hℓ hΛ hγ0 hγ1 hk1 m r
    hmk (hPc W_out₀ Vc₀) (hPc W_out₁ Vc₁) hsc₀ hsc₁ hX₀ hX₁ hF hg₁ hg₂ hg₁0 hg₂0
    (hFg hF₁c W_out₀) (hFg hF₁c W_out₁) (hFg hF₂c W_out₀) (hFg hF₂c W_out₁)
    hA₁hi hA₀lo hB₀hi hB₁lo hB₀pos

end

end Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D
