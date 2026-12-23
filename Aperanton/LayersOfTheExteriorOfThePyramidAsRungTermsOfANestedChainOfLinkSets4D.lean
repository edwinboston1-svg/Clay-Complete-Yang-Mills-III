/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
/-!
# The layers of the exterior of the pyramid as rung terms of a nested chain of link sets

Namespace `Aperanton.LayersOfTheExteriorOfThePyramidAsRungTermsOfANestedChainOfLinkSets4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`trajCondExpect`, `trajCondExpect_congr_off`, `pyrCondExpect_eq_trajCondExpect`, `pyrLinkPred`
(roots 566, 893); `continuous_trajCondExpect_joint` (root 899);
`continuous_trajTopConfig_joint` (root 890); `continuous_castCfg` (root 892); `fieldMean`;
`iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies` (root 1156).

## What it proves

1. `condMeanOfPair`: the conditional mean over a set of the ladder's links of a function of
   the coarsest field and the trajectory, as a function of the pair;
   `continuous_condMeanOfPair`; `condMeanOfPair_congr_off` (it does not read the links of the
   set).
2. `layerTerm`: THE RUNG TERMS OF THE LAYERS of a chain of sets `Q` for a function `Φ` and a
   constant `c`: the term `j < n` is the conditional mean over `Q j` less the conditional
   mean over `Q (j + 1)`; the term `n` is the conditional mean over `Q n` less `c`.
   `continuous_layerTerm`; `layerTerm_congr_off` (for a nested chain the term `j` does not
   read the links of `Q j`); `sum_layerTerm`: THE TERMS TELESCOPE, the sum of the terms
   `0, …, n` is the conditional mean over `Q 0` less `c`.
3. `ladder_bound_of_layer_proxies`: THE LADDER BOUND FROM THE PROXIES OF THE LAYERS. For a
   nested chain `Q 0 ⊆ … ⊆ Q (r + 1)` whose first conditional mean of the cell function is the
   pyramid's, a continuous cutoff with values in `[0, 1]` that does not read `Q (r + 1)`,
   proxies `w j`, continuous and not reading `Q (j + 1)`, with the conditional mean over
   `Q (j + 1)` of `exp (2 sgn (layer j))` at most `exp (w j)`, and a bound `M_W` of the
   ladder's mean of the cutoff times `exp (Σ w j)`: the ladder's mean of the cutoff times
   `exp (sgn (pyramid mean - mean of the field))` is at most `(1 + M_W) / 2`.
   `ladder_bound_of_layer_proxies_from_pyramid`: the same for a chain with `Q 0` the pyramid.

## The field it works towards

`htel_eq`, `hd_cont` and `hd_off` of `iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies`
(root 1156), the telescope, the continuity and the sets not read of the rung terms in the
named statements `RungProxiesUVWindowHyp` (root 1156) and `RungMomentSignProductsUVWindowHyp`
(root 1180), whose conclusion is `hpyr_large` of roots 965 and 966: with the layers as rung
terms the three hold for every nested chain that starts at the pyramid. The layers `j < r`
are differences of two conditional means; the last one is a conditional mean less the mean
of the field. Wilson's weight enters through `trajCondExpect` and `iterTowerExpect4D` at
every continuous `s` and every coupling.

## The constant at the values its hypotheses force

The module has no constant of its own: the bound `(1 + M_W) / 2` is that of root 1156, and
`M_W` and the proxies are those of the hypotheses.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling and ladder; every chain of decidable sets of the ladder's links
(statements 2), nested (the sets not read and statement 3).
-/

set_option autoImplicit false

namespace Aperanton.LayersOfTheExteriorOfThePyramidAsRungTermsOfANestedChainOfLinkSets4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
open Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
open Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
open Aperanton.MatchingFinishLineOnTheTwoLadderBoundsAndTheRungForms4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FinishLineOnTheStepLawOfTheLastColdCouplingAndTheNamedStatements4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The conditional mean over a set of links as a function of the pair -/

/-- The conditional mean over a set of the ladder's links of a function of the coarsest field
    and the trajectory, as a function of the coarsest field and the trajectory. -/
def condMeanOfPair (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ)
    (p : (Link4D Nc → G) × (TrajLink4D Nc r → G)) : ℝ :=
  trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (p.1, ω')) p.1 p.2

/-- The conditional mean of a continuous function of the pair is continuous in the pair. -/
theorem continuous_condMeanOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    {Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      condMeanOfPair s aSeq β₀ Nc r P Φ p) := by
  unfold condMeanOfPair
  exact continuous_trajCondExpect_joint G hs aSeq β₀ Nc r P hΦ

omit [T2Space G] [SecondCountableTopology G] in
/-- The conditional mean over a set does not read the links of the set. -/
theorem condMeanOfPair_congr_off (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ) (V : Link4D Nc → G)
    {ω₁ ω₂ : TrajLink4D Nc r → G} (h : ∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) :
    condMeanOfPair s aSeq β₀ Nc r P Φ (V, ω₁) = condMeanOfPair s aSeq β₀ Nc r P Φ (V, ω₂) := by
  unfold condMeanOfPair
  exact trajCondExpect_congr_off G s aSeq β₀ Nc r P (fun ω' ↦ Φ (V, ω')) V h

/-! ## Section 2. The rung terms of the layers of a chain of sets -/

/-- The rung terms of the layers of a chain of sets `Q` for a function `Φ` and a constant `c`:
    the term `j < n` is the conditional mean over `Q j` less the conditional mean over
    `Q (j + 1)`; the term `n` is the conditional mean over `Q n` less `c`. -/
def layerTerm (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (Q : ℕ → TrajLink4D Nc r → Prop) [∀ k, DecidablePred (Q k)]
    (Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ) (c : ℝ) (n j : ℕ)
    (p : (Link4D Nc → G) × (TrajLink4D Nc r → G)) : ℝ :=
  if j < n then
    condMeanOfPair s aSeq β₀ Nc r (Q j) Φ p - condMeanOfPair s aSeq β₀ Nc r (Q (j + 1)) Φ p
  else condMeanOfPair s aSeq β₀ Nc r (Q j) Φ p - c

/-- The rung terms of the layers are continuous. -/
theorem continuous_layerTerm {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ k, DecidablePred (Q k)]
    {Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) (n j : ℕ) :
    Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      layerTerm s aSeq β₀ Nc r Q Φ c n j p) := by
  by_cases hj : j < n
  · have e : (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        layerTerm s aSeq β₀ Nc r Q Φ c n j p) =
        fun p ↦ condMeanOfPair s aSeq β₀ Nc r (Q j) Φ p -
          condMeanOfPair s aSeq β₀ Nc r (Q (j + 1)) Φ p := by
      funext p
      unfold layerTerm
      rw [ite_eq_left hj]
    rw [e]
    exact (continuous_condMeanOfPair hs aSeq β₀ Nc r (Q j) hΦ).sub
      (continuous_condMeanOfPair hs aSeq β₀ Nc r (Q (j + 1)) hΦ)
  · have e : (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        layerTerm s aSeq β₀ Nc r Q Φ c n j p) =
        fun p ↦ condMeanOfPair s aSeq β₀ Nc r (Q j) Φ p - c := by
      funext p
      unfold layerTerm
      rw [ite_eq_right hj]
    rw [e]
    exact (continuous_condMeanOfPair hs aSeq β₀ Nc r (Q j) hΦ).sub continuous_const

omit [T2Space G] [SecondCountableTopology G] in
/-- The rung term `j` of the layers of a nested chain does not read the links of `Q j`. -/
theorem layerTerm_congr_off (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D Nc r, Q k q → Q (k + 1) q)
    (Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ) (c : ℝ) (n j : ℕ)
    (V : Link4D Nc → G) {ω₁ ω₂ : TrajLink4D Nc r → G}
    (h : ∀ q : TrajLink4D Nc r, ¬ Q j q → ω₁ q = ω₂ q) :
    layerTerm s aSeq β₀ Nc r Q Φ c n j (V, ω₁) = layerTerm s aSeq β₀ Nc r Q Φ c n j (V, ω₂) := by
  have h0 := condMeanOfPair_congr_off s aSeq β₀ Nc r (Q j) Φ V h
  have h1 := condMeanOfPair_congr_off s aSeq β₀ Nc r (Q (j + 1)) Φ V
    (fun q hq ↦ h q (fun hqj ↦ hq (hQ j q hqj)))
  unfold layerTerm
  rw [h0, h1]

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE RUNG TERMS OF THE LAYERS TELESCOPE.** The sum of the terms `0, …, n` is the
    conditional mean over `Q 0` less the constant. -/
theorem sum_layerTerm (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ k, DecidablePred (Q k)]
    (Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ) (c : ℝ) (n : ℕ)
    (p : (Link4D Nc → G) × (TrajLink4D Nc r → G)) :
    ∑ j ∈ Finset.range (n + 1), layerTerm s aSeq β₀ Nc r Q Φ c n j p =
      condMeanOfPair s aSeq β₀ Nc r (Q 0) Φ p - c := by
  have hlo : ∑ j ∈ Finset.range n, layerTerm s aSeq β₀ Nc r Q Φ c n j p =
      ∑ j ∈ Finset.range n, (condMeanOfPair s aSeq β₀ Nc r (Q j) Φ p -
        condMeanOfPair s aSeq β₀ Nc r (Q (j + 1)) Φ p) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    unfold layerTerm
    rw [ite_eq_left (Finset.mem_range.mp hj)]
  have htop : layerTerm s aSeq β₀ Nc r Q Φ c n n p =
      condMeanOfPair s aSeq β₀ Nc r (Q n) Φ p - c := by
    unfold layerTerm
    rw [ite_eq_right (lt_irrefl n)]
  rw [Finset.sum_range_succ, hlo, htop,
    Finset.sum_range_sub' (fun j ↦ condMeanOfPair s aSeq β₀ Nc r (Q j) Φ p) n]
  ring

/-! ## Section 3. The ladder bound from the proxies of the layers -/

/-- **THE LADDER BOUND FROM THE PROXIES OF THE LAYERS OF THE EXTERIOR.** For a nested chain of
    sets `Q 0 ⊆ … ⊆ Q (r + 1)` of the ladder's links whose first conditional mean is the
    pyramid's, with the cutoff not reading `Q (r + 1)`: the rung terms are the layers, the
    conditional mean of the cell function over `Q j` less the one over `Q (j + 1)` for
    `j < r`, and the conditional mean over `Q r` less the mean of the field for `j = r`. If
    proxies `w j`, continuous and not reading `Q (j + 1)`, bound the logarithms of the
    conditional moments over `Q (j + 1)` of `exp (2 sgn (layer j))`, and `M_W` bounds the
    ladder's mean of the cutoff times `exp (Σ w j)`, then the ladder's mean of the cutoff
    times `exp (sgn (pyramid mean - mean of the field))` is at most `(1 + M_W) / 2`. -/
theorem ladder_bound_of_layer_proxies {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) {M r R' M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (hQ0 : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      condMeanOfPair s aSeq β₀ (cube4 M) (r + 1) (Q 0)
          (fun q ↦ ψ 0 (castCfg h (trajTopConfig q.1 q.2))) p =
        pyrCondExpect G s aSeq β₀ M (r + 1) R' 0 (fun U ↦ ψ 0 (castCfg h U)) p.1 p.2)
    (w : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hw_cont : ∀ j < r + 1, Continuous (w j))
    (hw_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
      w j (V, ω₁) = w j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁)))) =
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂)))))
    (sgn : ℝ)
    (hstep : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp ((2 * sgn) *
          layerTerm s aSeq β₀ (cube4 M) (r + 1) Q
            (fun q ↦ ψ 0 (castCfg h (trajTopConfig q.1 q.2)))
            (fieldMean s β₀ (cube4 M') ψ) r j (V, ω'))) V ω ≤ Real.exp (w j (V, ω)))
    {M_W : ℝ}
    (hW : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (∑ j ∈ Finset.range (r + 1),
            w j (towerToTrajHomeomorph G (cube4 M) (r + 1) tr))) ≤ M_W) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ (1 + M_W) / 2 := by
  have hΦ : Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) ↦
      ψ 0 (castCfg h (trajTopConfig q.1 q.2))) :=
    hψ.comp ((continuous_castCfg (G := G) h).comp
      (continuous_trajTopConfig_joint G (cube4 M) (r + 1)))
  exact iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies G hs aSeq β₀ h hχ hχ0 hχ1 Q hQ
    (fun j p ↦ layerTerm s aSeq β₀ (cube4 M) (r + 1) Q
      (fun q ↦ ψ 0 (castCfg h (trajTopConfig q.1 q.2)))
      (fieldMean s β₀ (cube4 M') ψ) r j p) w
    (fun j _ ↦ continuous_layerTerm hs aSeq β₀ (cube4 M) (r + 1) Q hΦ
      (fieldMean s β₀ (cube4 M') ψ) r j)
    (fun j _ V ω₁ ω₂ hω ↦ layerTerm_congr_off s aSeq β₀ (cube4 M) (r + 1) Q hQ
      (fun q ↦ ψ 0 (castCfg h (trajTopConfig q.1 q.2)))
      (fieldMean s β₀ (cube4 M') ψ) r j V hω)
    hw_cont hw_off hχ_off_top
    (fun p ↦ by
      rw [sum_layerTerm s aSeq β₀ (cube4 M) (r + 1) Q
        (fun q ↦ ψ 0 (castCfg h (trajTopConfig q.1 q.2)))
        (fieldMean s β₀ (cube4 M') ψ) r p, hQ0 p])
    sgn hstep hW

/-- **The ladder bound from the proxies of the layers of a chain that starts at the
    pyramid.** The statement of `ladder_bound_of_layer_proxies` for a chain of sets above the
    pyramid: `Q 0` is the pyramid. -/
theorem ladder_bound_of_layer_proxies_from_pyramid {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (hQ0 : Q 0 = pyrLinkPred M (r + 1) R' 0)
    (w : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hw_cont : ∀ j < r + 1, Continuous (w j))
    (hw_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
      w j (V, ω₁) = w j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁)))) =
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂)))))
    (sgn : ℝ)
    (hstep : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp ((2 * sgn) *
          layerTerm s aSeq β₀ (cube4 M) (r + 1) Q
            (fun q ↦ ψ 0 (castCfg h (trajTopConfig q.1 q.2)))
            (fieldMean s β₀ (cube4 M') ψ) r j (V, ω'))) V ω ≤ Real.exp (w j (V, ω)))
    {M_W : ℝ}
    (hW : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (∑ j ∈ Finset.range (r + 1),
            w j (towerToTrajHomeomorph G (cube4 M) (r + 1) tr))) ≤ M_W) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ (1 + M_W) / 2 := by
  refine ladder_bound_of_layer_proxies hs aSeq β₀ h hψ hχ hχ0 hχ1 Q hQ (fun p ↦ ?_) w hw_cont
    hw_off hχ_off_top sgn hstep hW
  unfold condMeanOfPair
  rw [pyrCondExpect_eq_trajCondExpect]
  congr 1

end

end Aperanton.LayersOfTheExteriorOfThePyramidAsRungTermsOfANestedChainOfLinkSets4D
