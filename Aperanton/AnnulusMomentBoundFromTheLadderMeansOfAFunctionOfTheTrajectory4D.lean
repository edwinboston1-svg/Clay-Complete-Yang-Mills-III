/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
/-!
# The annulus moment bound from the ladder means of a function of the trajectory

Namespace `Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`trajCondExpect`, `iterTowerExpect4D_mul_trajCondExpect_eq`, `finestLinkSet` and the proof of
the step for any set of the ladder's links (root 899); `iterTowerExpect4D_topConfig_eq_ymExpect4D`,
`iterTowerExpect4D_mono`, `iterTowerExpect4D_add_const_mul` (root 890); `ballCondExpect`,
`castCfg`, `ymExpect4D_castCfg`, `coarseProjSite_zero` and the proof of the tie of the ball
(root 892); `ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall`,
`softGoodExteriorEvent`, `annulusCondCentred`; `pyrMeanOfPair` (root 2206), `pyrLinkPred`.

## What it proves

1. `expMoment_exteriorMean_le_ladder_pairMean`, `expMoment_abs_exteriorMean_le_ladder_pairMean`:
   THE STEP FOR A FUNCTION OF THE TRAJECTORY. `P` a set of the ladder's links whose members of
   the finest level lie in a set `P_top` of finest links; `Φ` a continuous function of the pair
   (coarsest field, trajectory); `b` and `χ ≥ 0` continuous functions of the finest
   configuration that read no link of `P_top`. If for every continuous `G_ext` that reads no
   link of `P_top` the ladder's mean of `G_ext (finest configuration) Φ` is Wilson's mean of
   `G_ext b`, then for every real `a`, `c`

       E_Wilson[χ exp (a (b - c))] ≤ E_ladder[χ(top) exp (a (trajCondExpect P Φ - c))],

   and the form with `a |b - c|` on the left and the sum of the two signs on the right.
2. `expMoment_abs_ballCondExpect_le_ladder_pyrMeanOfPair`,
   `expMoment_abs_ballCondExpect_origin_le_ladder_pyrMeanOfPair`: on a cube that is the finest
   box of a ladder, `Φ` a continuous function of the pair such that for every continuous `g` of
   the finest configuration the ladder's mean of `g(top) Φ` is the ladder's mean of
   `g(top) ψ'(top)`. Then, when `2 ^ (r + 1) (R' + 1) ≤ ρ + 1`,

       E_Wilson[χ' exp (a |ballCondExpect ρ ψ' - c|)]
         ≤ E_ladder[χ'(top) exp (a (pyrMeanOfPair R' Φ - c))]
           + E_ladder[χ'(top) exp (-a (pyrMeanOfPair R' Φ - c))].

3. `annulusCondCentred_mgf_and_compl_of_pyramid_pairMean`: THE ANNULUS MEAN. Under the
   hypothesis of 2 for the cell field `ψ 0`: if the two ladder means of `χ(top)` times
   `exp (± a (pyrMeanOfPair R' Φ - fieldMean ψ))` are at most `M₁`, the exponential moment of
   `a` times the annulus mean of `ψ` on the soft event is at most `e (2 M₁ + 1)` and the
   complement of the event weighs at most `R (a B + 1)` times the weight of `1 - χ`. The
   conclusion is that of `ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid` (root 892),
   word for word.

## The row

Root 892 asks the two ladder means for the pyramid mean of the function `ψ 0` of the FINEST
configuration. Here the same conclusion follows from the two ladder means for the pyramid mean
of ANY continuous function `Φ` of the whole trajectory with the same ladder mean against every
continuous function of the finest configuration. Example of such a `Φ`: the function of the
finest configuration plus a sum of functions of the trajectory whose conditional mean given the
finest configuration is zero. The proof is the supporting line of the exponential, as in roots
890 and 899: at every point of the ladder
`Gx (1 - a b) + a Gx D ≤ χ exp (a (D - c))` with `Gx = χ exp (a (b - c))` and `D` the
conditional mean of `Φ` over the set; the ladder's mean of `Gx D` is that of `Gx Φ` by the
ladder's law of the set (`Gx` reads no link of the set), and that is Wilson's mean of `Gx b`
by the hypothesis.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the end
theorem, root 1594), through `hpyr_large` (roots 965, 966): its two ladder bounds are the
hypotheses `hpyr_pos`, `hpyr_neg` of root 892's annulus statement. With this module the two
bounds may be proved for the pyramid mean of a function of the trajectory in the place of the
function of the finest configuration; the ladder bounds of root 2206
(`ladder_bound_of_decomposition`, `two_ladder_bounds_of_decomposition`) are stated for such
pyramid means.

## The constant

No constant enters: the bound `e (2 M₁ + 1)` and the weight `R (a B + 1)` are those of root
892.

## The names it supplies

`expMoment_exteriorMean_le_ladder_pairMean`; `expMoment_abs_exteriorMean_le_ladder_pairMean`;
`expMoment_abs_ballCondExpect_le_ladder_pyrMeanOfPair`;
`expMoment_abs_ballCondExpect_origin_le_ladder_pyrMeanOfPair`;
`annulusCondCentred_mgf_and_compl_of_pyramid_pairMean`.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D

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
open Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
open Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

/-! ## Section 1. The step of the ladder for a function of the coarsest field and the trajectory -/

/-- **THE STEP FOR A FUNCTION OF THE TRAJECTORY.** For a set `P` of the ladder's links whose
    members of the finest level lie in `P_top`, a continuous function `Φ` of the coarsest field
    and the trajectory, and a function `b` of the finest configuration that reads no link of
    `P_top`: if the ladder's mean of `G_ext (finest configuration) Φ` is Wilson's mean of
    `G_ext b` for every continuous `G_ext` that reads no link of `P_top`, then for a continuous
    weight `χ ≥ 0` that reads no link of `P_top` and every real `a`, `c`: Wilson's mean of
    `χ exp (a (b - c))` is at most the ladder's mean of `χ` of the finest configuration times
    `exp (a (conditional mean of Φ over P - c))`. -/
theorem expMoment_exteriorMean_le_ladder_pairMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (P_top : Link4D (scaleBox4D (r + 1) Nc) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) Nc), finestLinkSet P e → P_top e)
    {Φ : (Link4D Nc → G) × (TrajLink4D Nc (r + 1) → G) → ℝ}
    {b χ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hΦ : Continuous Φ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ G_ext (towerTopConfig (r + 1) tr) *
            Φ (towerToTrajHomeomorph G Nc (r + 1) tr)) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c))) ≤
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) := by
  -- the conditional mean over the set, as a function on the ladder
  obtain ⟨D, hD⟩ : ∃ D : ScaleTower4D G Nc (r + 1) → ℝ, D = fun tr ↦
      trajCondExpect G s aSeq β₀ Nc (r + 1) P
        (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
        (towerToTrajHomeomorph G Nc (r + 1) tr).1
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 := ⟨_, rfl⟩
  have hD_apply : ∀ tr : ScaleTower4D G Nc (r + 1), D tr =
      trajCondExpect G s aSeq β₀ Nc (r + 1) P
        (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
        (towerToTrajHomeomorph G Nc (r + 1) tr).1
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 := fun tr ↦ by rw [hD]
  have hDc : Continuous D := by
    rw [hD]
    exact (continuous_trajCondExpect_joint G hs aSeq β₀ Nc (r + 1) P
      (Φ := Φ) hΦ).comp
      (towerToTrajHomeomorph G Nc (r + 1)).continuous
  have hgoal : (fun tr : ScaleTower4D G Nc (r + 1) ↦ χ (towerTopConfig (r + 1) tr) *
        Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
          (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
          (towerToTrajHomeomorph G Nc (r + 1) tr).1
          (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) =
      fun tr ↦ χ (towerTopConfig (r + 1) tr) * Real.exp (a * (D tr - c)) := by
    funext tr
    rw [hD_apply tr]
  rw [hgoal]
  -- the exterior weight
  obtain ⟨Gx, hGx⟩ : ∃ Gx : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ,
      Gx = fun U ↦ χ U * Real.exp (a * (b U - c)) := ⟨_, rfl⟩
  have hGx_apply : ∀ U, Gx U = χ U * Real.exp (a * (b U - c)) := fun U ↦ by rw [hGx]
  have hGxc : Continuous Gx := by
    rw [hGx]
    exact hχ.mul (Real.continuous_exp.comp (continuous_const.mul (hb.sub continuous_const)))
  have hGx_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → Gx U₁ = Gx U₂ := by
    intro U₁ U₂ h
    rw [hGx_apply U₁, hGx_apply U₂, hχ_ext U₁ U₂ h, hb_ext U₁ U₂ h]
  have htopc : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      towerTopConfig (r + 1) tr) := continuous_towerTopConfig (r + 1)
  -- the finest configuration of the trajectory
  have htop : ∀ tr : ScaleTower4D G Nc (r + 1),
      trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 = towerTopConfig (r + 1) tr :=
    fun tr ↦
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc (r + 1) tr).2.1
  have hGextc : Continuous (fun ω : TrajLink4D Nc (r + 1) → G ↦
      Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω)) :=
    hGxc.comp (continuous_trajTopConfig G (fun _ : Link4D Nc ↦ (1 : G)))
  have hGext_ext : ∀ ω₁ ω₂ : TrajLink4D Nc (r + 1) → G,
      (∀ q : TrajLink4D Nc (r + 1), ¬ P q → ω₁ q = ω₂ q) →
      Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω₁) =
        Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω₂) := by
    intro ω₁ ω₂ h
    refine hGx_ext _ _ fun e he ↦ ?_
    exact h ⟨⟨r, Nat.lt_succ_self r⟩, e⟩ fun hq ↦ he (hgeo e hq)
  -- the ladder's law of the set, for the exterior weight
  have hT2 : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          Φ (towerToTrajHomeomorph G Nc (r + 1) tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr) := by
    have hJ : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            Φ (towerToTrajHomeomorph G Nc (r + 1) tr)) =
        iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            trajCondExpect G s aSeq β₀ Nc (r + 1) P
              (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
              (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) :=
      iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ Nc (r + 1) P
        (G_ext := fun ω ↦ Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω))
        (Φ := Φ) hGextc hΦ hGext_ext
    have hL : (fun tr : ScaleTower4D G Nc (r + 1) ↦
          Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            Φ (towerToTrajHomeomorph G Nc (r + 1) tr)) =
        fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          Φ (towerToTrajHomeomorph G Nc (r + 1) tr) := by
      funext tr
      rw [htop tr]
    have hR : (fun tr : ScaleTower4D G Nc (r + 1) ↦
          Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            trajCondExpect G s aSeq β₀ Nc (r + 1) P
              (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
              (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) =
        fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr := by
      funext tr
      rw [htop tr, ← hD_apply tr]
    rw [hL, hR] at hJ
    exact hJ
  -- continuity of the pieces
  have hH₁c : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      Gx U * (1 - a * b U)) := hGxc.mul (continuous_const.sub (continuous_const.mul hb))
  have hGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      Gx U * b U) := hGxc.mul hb
  have haGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      a * (Gx U * b U)) := continuous_const.mul hGbc
  have hA : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr))) :=
    hH₁c.comp htopc
  have hBc : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * D tr) := (hGxc.comp htopc).mul hDc
  have hF₁c : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr)) +
        a * (Gx (towerTopConfig (r + 1) tr) * D tr)) :=
    hA.add (continuous_const.mul hBc)
  have hF₂c : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      χ (towerTopConfig (r + 1) tr) * Real.exp (a * (D tr - c))) :=
    (hχ.comp htopc).mul
      (Real.continuous_exp.comp (continuous_const.mul (hDc.sub continuous_const)))
  -- the convexity of the exponential, at every point of the ladder
  have hpt : ∀ tr : ScaleTower4D G Nc (r + 1),
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) * D tr) ≤
        χ (towerTopConfig (r + 1) tr) * Real.exp (a * (D tr - c)) := by
    intro tr
    obtain ⟨pt, hpt⟩ : ∃ pt : ℝ, pt = D tr := ⟨_, rfl⟩
    obtain ⟨bt, hbt⟩ : ∃ bt : ℝ, bt = b (towerTopConfig (r + 1) tr) := ⟨_, rfl⟩
    obtain ⟨χt, hχt⟩ : ∃ χt : ℝ, χt = χ (towerTopConfig (r + 1) tr) := ⟨_, rfl⟩
    have hχt0 : 0 ≤ χt := by
      rw [hχt]
      exact hχ0 _
    rw [← hpt, hGx_apply (towerTopConfig (r + 1) tr), ← hbt, ← hχt]
    have h1 := Real.add_one_le_exp (a * (pt - bt))
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hχt0 (Real.exp_pos (a * (bt - c))).le)
    have e : χt * Real.exp (a * (bt - c)) * Real.exp (a * (pt - bt)) =
        χt * Real.exp (a * (pt - c)) := by
      rw [mul_assoc, ← Real.exp_add]
      have harg : a * (bt - c) + a * (pt - bt) = a * (pt - c) := by ring
      rw [harg]
    rw [e] at h2
    have e' : χt * Real.exp (a * (bt - c)) * (1 - a * bt) +
          a * (χt * Real.exp (a * (bt - c)) * pt) =
        χt * Real.exp (a * (bt - c)) * (a * (pt - bt) + 1) := by ring
    rw [e']
    exact h2
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ Nc (r + 1) hF₁c hF₂c hpt
  -- the left side is Wilson's expectation of the exterior weight
  have hsplit : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) * D tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr))) +
        a * iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr) :=
    iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc (r + 1) hA hBc a
  have e1 : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          (1 - a * b (towerTopConfig (r + 1) tr))) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * (1 - a * b U)) :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ Nc (r + 1) hH₁c
  have hB_eq : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * b U) :=
    hT2.symm.trans (hlaw Gx hGxc hGx_ext)
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ Gx U * (1 - a * b U) + a * (Gx U * b U)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * (1 - a * b U)) +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ a * (Gx U * b U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) Nc)
      hH₁c haGbc
  have hcm : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ a * (Gx U * b U)) =
      a * ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * b U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β₀
      (scaleBox4D (r + 1) Nc) a (fun U ↦ Gx U * b U)
  have hfun : (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
        Gx U * (1 - a * b U) + a * (Gx U * b U)) =
      fun U ↦ χ U * Real.exp (a * (b U - c)) := by
    funext U
    rw [hGx_apply U]
    ring
  have hE : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) * D tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c))) := by
    rw [hsplit, e1, hB_eq, ← hcm, ← hadd, hfun]
  exact (le_of_eq hE.symm).trans hmono

/-- The form with the absolute value: Wilson's mean of `χ exp (a |b - c|)` is at most the sum of
    the two ladder means with `a` and `-a`. -/
theorem expMoment_abs_exteriorMean_le_ladder_pairMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (P_top : Link4D (scaleBox4D (r + 1) Nc) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) Nc), finestLinkSet P e → P_top e)
    {Φ : (Link4D Nc → G) × (TrajLink4D Nc (r + 1) → G) → ℝ}
    {b χ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hΦ : Continuous Φ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ G_ext (towerTopConfig (r + 1) tr) *
            Φ (towerToTrajHomeomorph G Nc (r + 1) tr)) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * |b U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) +
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (-a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc (r + 1) tr).1, ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) := by
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦ b U - c) :=
    hb.sub continuous_const
  have hLc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (a * |b U - c|)) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc.abs))
  have hPc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (a * (b U - c))) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hNc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (-a * (b U - c))) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hSc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c))) := hPc.add hNc
  have hpt : ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G,
      χ U * Real.exp (a * |b U - c|) ≤
        χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c)) := by
    intro U
    rcases le_total 0 (b U - c) with hsgn | hsgn
    · rw [abs_of_nonneg hsgn]
      have h0 := mul_nonneg (hχ0 U) (Real.exp_pos (-a * (b U - c))).le
      linarith
    · rw [abs_of_nonpos hsgn]
      have e : a * -(b U - c) = -a * (b U - c) := by ring
      rw [e]
      have h0 := mul_nonneg (hχ0 U) (Real.exp_pos (a * (b U - c))).le
      linarith
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β₀
    (scaleBox4D (r + 1) Nc) hLc hSc hpt
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c))) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
          (fun U ↦ χ U * Real.exp (a * (b U - c))) +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
          (fun U ↦ χ U * Real.exp (-a * (b U - c))) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) Nc)
      hPc hNc
  rw [hadd] at hmono
  have hP := expMoment_exteriorMean_le_ladder_pairMean G hs
    aSeq β₀ Nc r P P_top hgeo hΦ hb hχ hχ0 hb_ext hχ_ext hlaw a c
  have hN := expMoment_exteriorMean_le_ladder_pairMean G hs
    aSeq β₀ Nc r P P_top hgeo hΦ hb hχ hχ0 hb_ext hχ_ext hlaw (-a) c
  exact hmono.trans (add_le_add hP hN)

/-! ## Section 2. The ball, the pyramid and the annulus -/

/-- **THE CONDITIONAL MEAN OVER A BALL AGAINST THE PYRAMID MEAN OF A FUNCTION OF THE
    TRAJECTORY.** On a cube that is the finest box of a ladder, for a continuous function `Φ`
    of the coarsest field and the trajectory whose ladder mean against every continuous
    function of the finest configuration is that of `ψ'`: Wilson's mean of
    `χ' exp (a |ballCondExpect ρ ψ' - c|)` is at most the sum of the ladder's means of `χ'`
    times `exp (± a (pyramid mean of Φ - c))`, when `2 ^ (r + 1) (R' + 1) ≤ ρ + 1`. -/
theorem expMoment_abs_ballCondExpect_le_ladder_pyrMeanOfPair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' ρ : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M)))
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ ρ + 1)
    {ψ' χ' : (Link4D (cube4 M') → G) → ℝ}
    (hψ' : Continuous ψ') (hχ' : Continuous χ') (hχ'0 : ∀ U, 0 ≤ χ' U)
    (hχ'_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ (castSite h z_f) e → U₁ e = U₂ e) →
      χ' U₁ = χ' U₂)
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ}
    (hΦ : Continuous Φ)
    (hΦtop : ∀ g : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous g →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ g (towerTopConfig (r + 1) tr) *
            Φ (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
        iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ g (towerTopConfig (r + 1) tr) *
            ψ' (castCfg h (towerTopConfig (r + 1) tr))))
    (a c : ℝ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ' U * Real.exp (a *
          |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R'
            (coarseProjSite (r + 1) z_f) Φ tr - c))) +
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R'
            (coarseProjSite (r + 1) z_f) Φ tr - c))) := by
  have hcast : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have hψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ψ' (castCfg h U)) := hψ'.comp hcast
  have hbc' : Continuous (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ') :=
    (continuous_ballCondExpect G hs β₀ M' ρ (castSite h z_f) hψ').2
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := hbc'.comp hcast
  have hχc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ' (castCfg h U)) := hχ'.comp hcast
  -- the pyramid's finest links lie in the ball
  have hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e.1) ≤ R' →
      ballLinkPred M' ρ (castSite h z_f) (castLink h e) := by
    intro e he
    change torusInfDist M' (castSite h z_f) (castLink h e).1 ≤ ρ
    rw [castLink_fst]
    have h1 : torusInfDist M' (castSite h z_f) (castSite h e.1) = siteInfDist z_f e.1 :=
      siteInfDist_castSite h z_f e.1
    rw [h1]
    have h2 := siteInfDist_add_one_le_two_pow_mul_coarseProjSite (r + 1) z_f e.1
    have h3 : siteInfDist (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e.1) ≤ R' := he
    have h4 := Nat.mul_le_mul_left (2 ^ (r + 1)) (Nat.add_le_add_right h3 1)
    exact Nat.le_of_add_le_add_right (h2.trans (h4.trans hρ))
  -- the law of the ball's conditional mean, transported
  have hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ ballLinkPred M' ρ (castSite h z_f) (castLink h e) → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U * ψ' (castCfg h U)) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U *
            ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := by
    intro G_ext hGc hGext
    have hGx'c : Continuous (fun U' : Link4D (cube4 M') → G ↦
        G_ext (castCfg h.symm U')) := hGc.comp (continuous_castCfg h.symm)
    have hGx'_ext : ∀ U₁' U₂' : Link4D (cube4 M') → G,
        (∀ e' : Link4D (cube4 M'), ¬ ballLinkPred M' ρ (castSite h z_f) e' →
          U₁' e' = U₂' e') →
        G_ext (castCfg h.symm U₁') = G_ext (castCfg h.symm U₂') := fun U₁' U₂' hag ↦
      hGext _ _ (castCfg_symm_agree_of_agree h hag)
    have hlib := ymExpect4D_mul_ballCondExpect_eq G hs β₀ (r := ρ) (castSite h z_f)
      hGx'c hψ' hGx'_ext
    have t1 := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ G_ext (castCfg h.symm U') * ψ' U')
    have t2 := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ G_ext (castCfg h.symm U') *
        ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U')
    have e1 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
          G_ext U * ψ' (castCfg h U)) =
        fun U ↦ G_ext (castCfg h.symm (castCfg h U)) * ψ' (castCfg h U) := by
      funext U
      rw [castCfg_symm_castCfg]
    have e2 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
          G_ext U * ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) =
        fun U ↦ G_ext (castCfg h.symm (castCfg h U)) *
          ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U) := by
      funext U
      rw [castCfg_symm_castCfg]
    rw [e1, e2]
    exact t1.trans (hlib.trans t2.symm)
  have hlawΦ : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ ballLinkPred M' ρ (castSite h z_f) (castLink h e) → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂) →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ G_ext (towerTopConfig (r + 1) tr) *
            Φ (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U *
            ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := by
    intro G_ext hGc hGext
    have e1 := hΦtop G_ext hGc
    have e2 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ G_ext (towerTopConfig (r + 1) tr) *
            ψ' (castCfg h (towerTopConfig (r + 1) tr))) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U * ψ' (castCfg h U)) :=
      iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) (r + 1)
        (hGc.mul hψc)
    exact e1.trans (e2.trans (hlaw G_ext hGc hGext))
  have hgeoP : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      finestLinkSet (pyrLinkPred M (r + 1) R' (coarseProjSite (r + 1) z_f)) e →
      ballLinkPred M' ρ (castSite h z_f) (castLink h e) := fun e he ↦ hgeo e he
  have hstep := expMoment_abs_exteriorMean_le_ladder_pairMean G hs aSeq β₀ (cube4 M) r
    (pyrLinkPred M (r + 1) R' (coarseProjSite (r + 1) z_f))
    (fun e ↦ ballLinkPred M' ρ (castSite h z_f) (castLink h e)) hgeoP
    hΦ hbc hχc (fun U ↦ hχ'0 (castCfg h U))
    (fun U₁ U₂ hag ↦ ballCondExpect_congr_exterior G s β₀ (castSite h z_f) ψ'
      (castCfg_agree_of_agree h hag))
    (fun U₁ U₂ hag ↦ hχ'_ext _ _ (castCfg_agree_of_agree h hag))
    hlawΦ a c
  have hleft := ymExpect4D_castCfg G s β₀ h
    (fun U' ↦ χ' U' * Real.exp (a *
      |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U' - c|))
  unfold pyrMeanOfPair
  exact (le_of_eq hleft.symm).trans hstep

/-- The moment of the conditional mean over the ball around the origin from the ladder means
    of the pyramid mean of a function of the coarsest field and the trajectory. -/
theorem expMoment_abs_ballCondExpect_origin_le_ladder_pyrMeanOfPair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' ρ : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ ρ + 1)
    {ψ' χ' : (Link4D (cube4 M') → G) → ℝ}
    (hψ' : Continuous ψ') (hχ' : Continuous χ') (hχ'0 : ∀ U, 0 ≤ χ' U)
    (hχ'_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ 0 e → U₁ e = U₂ e) → χ' U₁ = χ' U₂)
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ}
    (hΦ : Continuous Φ)
    (hΦtop : ∀ g : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous g →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ g (towerTopConfig (r + 1) tr) *
            Φ (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
        iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ g (towerTopConfig (r + 1) tr) *
            ψ' (castCfg h (towerTopConfig (r + 1) tr))))
    (a c : ℝ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ' U * Real.exp (a * |ballCondExpect G s β₀ M' ρ 0 ψ' U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0 Φ tr - c))) +
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0 Φ tr - c))) := by
  have hz : castSite h (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) = 0 := castSite_zero h
  have hχz : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ
        (castSite h (0 : Site4D (scaleBox4D (r + 1) (cube4 M)))) e → U₁ e = U₂ e) →
      χ' U₁ = χ' U₂ := by
    rw [hz]
    exact hχ'_ext
  have h3 := expMoment_abs_ballCondExpect_le_ladder_pyrMeanOfPair G hs aSeq β₀ h
    (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) hρ hψ' hχ' hχ'0 hχz hΦ hΦtop a c
  rw [hz, coarseProjSite_zero] at h3
  exact h3

/-- **THE ANNULUS MEAN FROM THE LADDER MEANS OF A FUNCTION OF THE TRAJECTORY.** For a
    continuous function `Φ` of the coarsest field and the trajectory whose ladder mean against
    every continuous function of the finest configuration is that of the cell field `ψ 0`: if
    the ladder's `χ`-weighted exponential moments of `a` times and of `-a` times the centred
    pyramid mean of `Φ` are at most `M₁`, the exponential moment of `a` times the annulus mean
    of `ψ` on the soft event is at most `e (2 M₁ + 1)` and the complement of the event weighs
    at most `R (a B + 1)` times the weight of `1 - χ`. -/
theorem annulusCondCentred_mgf_and_compl_of_pyramid_pairMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {a B M₁ : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ}
    (hΦ : Continuous Φ)
    (hΦtop : ∀ g : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous g →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ g (towerTopConfig (r + 1) tr) *
            Φ (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
        iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ g (towerTopConfig (r + 1) tr) *
            ψ 0 (castCfg h (towerTopConfig (r + 1) tr))))
    (hpyr_pos : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0 Φ tr -
            fieldMean s β₀ (cube4 M') ψ))) ≤ M₁)
    (hpyr_neg : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0 Φ tr -
            fieldMean s β₀ (cube4 M') ψ))) ≤ M₁) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * M₁ + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  have h4 := expMoment_abs_ballCondExpect_origin_le_ladder_pyrMeanOfPair G hs aSeq β₀ h hρ hψ
    hχ hχ0 hχ_ext hΦ hΦtop a (fieldMean s β₀ (cube4 M') ψ)
  have hsingle : ymExpect4D G s β₀ (cube4 M')
      (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β₀ M' R 0 (ψ 0) U -
        fieldMean s β₀ (cube4 M') ψ|)) ≤ 2 * M₁ :=
    (h4.trans (add_le_add hpyr_pos hpyr_neg)).trans (le_of_eq (two_mul M₁).symm)
  exact ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall G hs β₀ hR
    (0 : Site4D (cube4 M')) hψ ha hB hχ hχ0 hχ1 hsingle

end

end Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D
