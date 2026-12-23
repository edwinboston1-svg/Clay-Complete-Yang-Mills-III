/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormaliserOfSU2AtTheChartFieldInClosedFormAndThePairsOfThePathsAsTracesOfWords4D
import Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
import Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
import Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The regional chart potential in the dial, from a law of the normalisers of its coarse links

Namespace
`Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D`.

## What it binds

`regStapledChartNegLogDensity`, `embedRegChartVec_laws`, `regActiveCoarseLinks` of the regional
chart; `log_stapledBlockKer_eq_sum`; `stapledLinkKer_congr_off_region`;
`haarJacobianChartSum_reg_bounds`; `pathPairMean` of root 2109;
`two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b`; `frobNorm_range_mul_sub_le`.

## What it proves

For every compact connected simple Lie group in its carrier and every region `Λ` of coarse
sites, with `regChartField x` the fine field of the regional chart at the chart point `x`:

1. `pathPairMean_ge_of_aligned`: if every one of the 192 paths of a coarse link is within
   `2 r` of one element of the carrier, the mean over the pairs of the paths of the plaquette
   function is at least `d - 8 r ^ 2`. With `le_pathPairMean`, `frobNorm_mul_inv_sub_one_le`.
2. `blockFibreGroupField_zero`, `embedRegChartVec_zero`, `regChartField_zero`: the chart
   field at the zero of the chart is the background; `continuous_blockFibreGroupField_chart`,
   `continuous_regChartField`: the chart field is continuous in the chart point.
3. `regStapledChartNegLogDensity_eq_dial`: at the sharpness `a_ker β` and the coupling `β` the
   regional chart potential is `β` times (minus Wilson's action at the coupling one, minus the
   link actions of the active coarse links at the sharpness `a_ker`), plus the logarithms of
   the normalisers of the active coarse links, minus the logarithms of the link kernels of the
   other coarse links AT THE BACKGROUND, minus the Jacobian sum.
4. `classicalChart`: minus Wilson's action at the coupling one, minus the sum over the active
   coarse links of the link action at `a_ker` less a function `g ℓ` of the chart point;
   `continuous_classicalChart`.
5. `abs_regStapledChartNegLogDensity_centred_sub_le`: THE CENTRED REGIONAL CHART POTENTIAL IS
   THE DIAL TIMES ITS CENTRED CLASSICAL PART, UP TO A CONSTANT THAT HOLDS NO DIAL. If the
   logarithm of the normaliser of every active coarse link at the sharpness `a_ker β`, less
   its value at the zero of the chart, is within `P` of `β (g ℓ x - g ℓ 0)`, then
   `|Φ_β x - Φ_β 0 - β (classicalChart x - classicalChart 0)| ≤
   card (active links) P + 49 |Λ| m log 2`.

## The field it works towards

The hypothesis on the potentials of `puncturedChart_classical_minimiser_displacement_of_centred`
(root 2110): for every `η > 0` a coupling `β > 0` at which the chain of the chart potential
less its value at zero is within `η β` of `β w`. By (5) that hypothesis holds with `w` the
centred classical part at every `β ≥ C / η`, once a law of the normalisers is in hand; for
SU(2) the law is `su2_centred_log_stapledLinkNorm_chartField` with `g ℓ` twice `a_ker` times
the radius of the paths and `P = 21 / 2 + 11 / 32`, and (1) gives its hypothesis on the
background from the alignment hypothesis of root 1988.

## Domain of the theorems

Every compact connected simple Lie group; every region; every sharpness and coupling. (5)
holds the law of the normalisers as its one hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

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
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D

/-! ## Section 1. Two tools -/

/-- A sum of centred terms less a multiple of centred terms, as the sums of its four parts. -/
theorem sum_centred_split {ι : Type*} (s : Finset ι) (nx n0 gx g0 : ι → ℝ) (β : ℝ) :
    ∑ i ∈ s, (nx i - n0 i - β * (gx i - g0 i)) =
      (∑ i ∈ s, nx i) - (∑ i ∈ s, n0 i) - β * ((∑ i ∈ s, gx i) - (∑ i ∈ s, g0 i)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

private lemma dite_pos_rcp {α : Type*} {P : Prop} [Decidable P] (h : P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = f h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_rcp {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = g h := by
  simp only [h, ↓reduceDIte]

/-! ## Section 2. The mean over the pairs of the paths of an aligned coarse link -/

/-- A lower bound of every term is a lower bound of the mean over the pairs of the paths. -/
theorem le_pathPairMean {H : Type*} [Group H] {Nf Nc : Fin 4 → ℕ} (s : H → ℝ)
    (U : Link4D Nf → H) (ℓ : Link4D Nc) {lo : ℝ}
    (h : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4), ∀ η' ∈ faceOffsets4D ℓ.2,
      ∀ σ' : Equiv.Perm (Fin 4),
        lo ≤ s ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ')) :
    lo ≤ pathPairMean s U ℓ := by
  have hcard : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
      ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ' : Equiv.Perm (Fin 4), lo) = 192 ^ 2 * lo := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_faceOffsets4D, show Nat.factorial 4 = 24 by decide, nsmul_eq_mul]
    push_cast
    ring
  have hlo : 192 ^ 2 * lo ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ') := by
    rw [← hcard]
    exact Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦
      Finset.sum_le_sum fun η' hη' ↦ Finset.sum_le_sum fun σ' _ ↦ h η hη σ η' hη' σ'
  unfold pathPairMean
  calc lo = 1 / 192 ^ 2 * (192 ^ 2 * lo) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- In the carrier the distance from the unit of `A B⁻¹` is at most the sum of the distances
    from the unit of `A` and of `B`. -/
theorem frobNorm_mul_inv_sub_one_le (L : IsCompactConnectedSimpleLieGroup G)
    (A B : carrierRange L) :
    frobNorm ((A * B⁻¹).1.1 - 1) ≤ frobNorm (A.1.1 - 1) + frobNorm (B.1.1 - 1) := by
  have h := frobNorm_range_mul_sub_le L A B B⁻¹ B⁻¹
  rw [mul_inv_cancel B, sub_self, frobNorm_zero, add_zero] at h
  have h2 : A.1.1 - B.1.1 = (A.1.1 - 1) - (B.1.1 - 1) := by abel
  rw [h2] at h
  exact h.trans (frobNorm_sub_le _ _)

/-- **THE MEAN OVER THE PAIRS OF THE PATHS OF AN ALIGNED COARSE LINK.** If every one of the 192
    paths of a coarse link is within `2 r` of one element `v` of the carrier, in the Frobenius
    distance of `Γ⁻¹ v` from the unit, then the mean over the pairs of the paths of the
    plaquette function of the carrier is at least `d - 8 r ^ 2`, `d` the dimension of the
    representation. -/
theorem pathPairMean_ge_of_aligned (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) {r : ℝ}
    (h : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - 1) ≤ 2 * r) :
    (L.repDim : ℝ) - 8 * r ^ 2 ≤ pathPairMean (matrixPlaq L) U ℓ := by
  refine le_pathPairMean (matrixPlaq L) U ℓ fun η hη σ η' hη' σ' ↦ ?_
  have hg : (stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ' =
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) *
        ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v)⁻¹ := by
    group
  have hf : frobNorm
      (((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ').1.1 - 1) ≤
      4 * r := by
    rw [hg]
    exact (frobNorm_mul_inv_sub_one_le L _ _).trans (by linarith [h η hη σ, h η' hη' σ'])
  have hd := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
    ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ')
  have hsq : frobNorm
      (((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ').1.1 - 1) ^ 2 ≤
      (4 * r) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hf 2
  have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
  rw [e] at hsq
  linarith

/-! ## Section 3. The chart field at the zero of the chart, and its continuity -/

/-- The embedding of the zero of a regional chart is the zero of the chart. -/
theorem embedRegChartVec_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    embedRegChartVec L hNf Λ 0 = 0 := by
  have h := (embedRegChartVec_laws L hNf Λ).2.2.1 0 0
  rwa [zero_smul, zero_smul] at h

/-- The chart field at the zero of the chart is the background. -/
theorem blockFibreGroupField_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) :
    blockFibreGroupField L Nc Nf V_bg 0 = V_bg := by
  funext e
  have h := ((embedRegChartVec_laws L hNf (∅ : Finset (Site4D Nc))).2.2.2.2.2 V_bg 0 e
    (by simp)).2
  rwa [embedRegChartVec_zero L hNf] at h

/-- The chart field is a continuous function of the chart point. -/
theorem continuous_blockFibreGroupField_chart (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) :
    Continuous (blockFibreGroupField L Nc Nf V_bg) := by
  refine continuous_pi fun e ↦ ?_
  unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp_rw [dite_pos_rcp he]
    exact continuous_const.mul ((continuous_expEucl (carrierRange L)
      (isClosed_carrierRange L)).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)))
  · simp_rw [dite_neg_rcp he]
    exact continuous_const

/-! ## Section 4. The regional chart potential in the dial -/

/-- The fine field of a regional chart at a chart point. -/
abbrev regChartField (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : Link4D Nf → carrierRange L :=
  blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
    (embedRegChartVec L hNf Λ x)

/-- The fine field of a regional chart is a continuous function of the chart point. -/
theorem continuous_regChartField (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      regChartField L hNf Λ W_bg W_out x :=
  (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Λ).1

/-- The fine field of a regional chart at the zero of the chart is the background. -/
theorem regChartField_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regChartField L hNf Λ W_bg W_out 0 =
      nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) := by
  change blockFibreGroupField L Nc Nf _ (embedRegChartVec L hNf Λ 0) = _
  rw [embedRegChartVec_zero L hNf Λ, blockFibreGroupField_zero L hNf]

/-- **THE CLASSICAL PART OF THE REGIONAL CHART POTENTIAL.** Minus Wilson's action of the chart
    field at the coupling one, minus the sum over the active coarse links of the link action of
    the kernel at the sharpness `a_ker` less a function `g ℓ` of the chart point, the part of
    the logarithm of the normaliser of the link that is linear in the dial. -/
def classicalChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (g : Link4D Nc → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  -wilsonAction4D (matrixPlaq L) 1 (regChartField L hNf Λ W_bg W_out x) -
    ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
        (carrierOnto L (V ℓ)) - g ℓ x)

/-- The classical part of the regional chart potential is continuous where every `g ℓ` is. -/
theorem continuous_classicalChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (g : Link4D Nc → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ)
    (hg : ∀ ℓ, Continuous (g ℓ))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) :
    Continuous (classicalChart L hNf Λ a_ker g W_bg W_out V) := by
  have hU := continuous_regChartField L hNf Λ W_bg W_out
  have h : Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      -wilsonAction4D (matrixPlaq L) 1 (regChartField L hNf Λ W_bg W_out x) -
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
            (carrierOnto L (V ℓ)) - g ℓ x) :=
    (((continuous_wilsonAction4D_field (carrierRange L) (continuous_matrixPlaq L) 1).comp
      hU).neg).sub (continuous_finsetSum _ fun ℓ _ ↦
        ((continuous_stapledLinkAct_fineField (continuous_matrixPlaq L) a_ker ℓ
          (carrierOnto L (V ℓ))).comp hU).sub (hg ℓ))
  exact h

/-- **THE REGIONAL CHART POTENTIAL IN THE DIAL.** At the sharpness `a_ker β` and the coupling
    `β` the regional chart potential is `β` times (minus Wilson's action at the coupling one,
    minus the link actions of the active coarse links at the sharpness `a_ker`), plus the
    logarithms of the normalisers of the active coarse links, minus the logarithms of the link
    kernels of the other coarse links at the background, minus the Jacobian sum. -/
theorem regStapledChartNegLogDensity_eq_dial (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out V x =
      β * (-wilsonAction4D (matrixPlaq L) 1 (regChartField L hNf Λ W_bg W_out x) -
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
              (carrierOnto L (V ℓ))) +
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
            (regChartField L hNf Λ W_bg W_out x) ℓ) -
        ∑ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) (a_ker * β)
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ
            (carrierOnto L (V ℓ))) -
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x) := by
  have hs : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hdef : regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out V x =
      (-wilsonAction4D (matrixPlaq L) β (regChartField L hNf Λ W_bg W_out x)) -
        Real.log (stapledBlockKer (carrierRange L) (matrixPlaq L) (a_ker * β)
          (regChartField L hNf Λ W_bg W_out x) (fun ℓ ↦ carrierOnto L (V ℓ))) -
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x) := rfl
  have hact : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) (a_ker * β)
        (regChartField L hNf Λ W_bg W_out x) ℓ (carrierOnto L (V ℓ))) =
        β * stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
            (carrierOnto L (V ℓ)) -
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
            (regChartField L hNf Λ W_bg W_out x) ℓ) := by
    intro ℓ _
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne'
        (stapledLinkNorm_pos (carrierRange L) hs (a_ker * β) _ ℓ).ne',
      Real.log_exp, stapledLinkAct_def, stapledLinkAct_def]
    ring
  have hoff : ∀ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) (a_ker * β)
        (regChartField L hNf Λ W_bg W_out x) ℓ (carrierOnto L (V ℓ))) =
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) (a_ker * β)
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ
          (carrierOnto L (V ℓ))) := by
    intro ℓ hℓ
    exact congrArg Real.log (stapledLinkKer_congr_off_region (carrierRange L) hNf
      (matrixPlaq L) (a_ker * β) Λ
      (U₁ := regChartField L hNf Λ W_bg W_out x)
      (U₂ := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
      (fun e he ↦ ((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 _ x e he).2)
      (Finset.mem_compl.mp hℓ) (carrierOnto L (V ℓ)))
  have h1 : ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L)
        (a_ker * β) (regChartField L hNf Λ W_bg W_out x) ℓ (carrierOnto L (V ℓ))) =
      (β * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
            (carrierOnto L (V ℓ)) -
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
            (regChartField L hNf Λ W_bg W_out x) ℓ)) +
        ∑ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) (a_ker * β)
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ
            (carrierOnto L (V ℓ))) := by
    rw [← Finset.sum_add_sum_compl (regActiveCoarseLinks Nc Λ), Finset.sum_congr rfl hact,
      Finset.sum_congr rfl hoff, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hw : wilsonAction4D (matrixPlaq L) β (regChartField L hNf Λ W_bg W_out x) =
      β * wilsonAction4D (matrixPlaq L) 1 (regChartField L hNf Λ W_bg W_out x) := by
    unfold wilsonAction4D
    ring
  rw [hdef, log_stapledBlockKer_eq_sum (carrierRange L) hs (a_ker * β)
    (regChartField L hNf Λ W_bg W_out x) (fun ℓ ↦ carrierOnto L (V ℓ)), h1, hw]
  ring

/-- **THE CENTRED REGIONAL CHART POTENTIAL IS THE DIAL TIMES ITS CENTRED CLASSICAL PART, UP TO A
    CONSTANT THAT HOLDS NO DIAL.** If at the sharpness `a_ker β` the logarithm of the normaliser
    of every active coarse link, less its value at the zero of the chart, is within `P` of
    `β (g ℓ x - g ℓ 0)`, then the regional chart potential less its value at zero is within
    `card (active links) P + 49 |Λ| m log 2` of `β` times the classical part less its value at
    zero. -/
theorem abs_regStapledChartNegLogDensity_centred_sub_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a_ker β P : ℝ}
    (g : Link4D Nc → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hnorm : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
            (regChartField L hNf Λ W_bg W_out x) ℓ) -
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
            (regChartField L hNf Λ W_bg W_out 0) ℓ) -
          β * (g ℓ x - g ℓ 0)| ≤ P) :
    |regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out V x -
        regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out V 0 -
        β * (classicalChart L hNf Λ a_ker g W_bg W_out V x -
          classicalChart L hNf Λ a_ker g W_bg W_out V 0)| ≤
      ((regActiveCoarseLinks Nc Λ).card : ℝ) * P +
        ((49 * Λ.card * blockFibreLieDim L : ℕ) : ℝ) * Real.log 2 := by
  have hJx := haarJacobianChartSum_reg_bounds L hNf Λ x
  have hJ0 := haarJacobianChartSum_reg_bounds L hNf Λ 0
  have hT := sum_centred_split (regActiveCoarseLinks Nc Λ)
    (fun ℓ ↦ Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
      (regChartField L hNf Λ W_bg W_out x) ℓ))
    (fun ℓ ↦ Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
      (regChartField L hNf Λ W_bg W_out 0) ℓ))
    (fun ℓ ↦ g ℓ x) (fun ℓ ↦ g ℓ 0) β
  have hsum : |∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
          (regChartField L hNf Λ W_bg W_out x) ℓ) -
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
          (regChartField L hNf Λ W_bg W_out 0) ℓ) -
        β * (g ℓ x - g ℓ 0))| ≤ ((regActiveCoarseLinks Nc Λ).card : ℝ) * P := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
              (regChartField L hNf Λ W_bg W_out x) ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
              (regChartField L hNf Λ W_bg W_out 0) ℓ) -
            β * (g ℓ x - g ℓ 0)|
        ≤ ∑ _ℓ ∈ regActiveCoarseLinks Nc Λ, P := Finset.sum_le_sum hnorm
      _ = ((regActiveCoarseLinks Nc Λ).card : ℝ) * P := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hT] at hsum
  rw [regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker β W_bg W_out V x,
    regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker β W_bg W_out V 0]
  unfold classicalChart
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hb := abs_le.mp hsum
  rw [abs_le]
  constructor <;> linarith [hJx.1, hJx.2, hJ0.1, hJ0.2, hb.1, hb.2]

end Carrier

end

end Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
