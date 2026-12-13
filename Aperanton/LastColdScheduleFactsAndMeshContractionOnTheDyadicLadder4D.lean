/-
  Aperanton.LastColdScheduleFactsAndMeshContractionOnTheDyadicLadder4D
  The last cold schedule is a schedule: its spacing, its physical side, its sign, its cold
  boxes, its divergence under S1 with S2 and under S1★; and the mesh contraction at the rate
  log (20 / 17) / ℓ on the dyadic ladder at the last cold schedule, in one declaration.
-/
import Aperanton.MultiChannelMeshContraction4D
import Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D

set_option linter.style.header false

/-!
# The last cold schedule is a schedule, and its mesh contraction on the dyadic ladder

## What it binds
The last cold schedule `dyadicLastColdSchedule G L M₀` at the sides `dyadicConfBase M₀ m`,
the spacing `twoLoopSpacing ℓ M₀ m`, the tori `twoLoopTorusSide M₀ K m`, the box test
`swapDefect4D`, the mesh contraction `mc_meshContraction_twoLoop` of a multi-channel family
from one cold box at every level, the flow theorem
`hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich` and the four clauses of the
matching form `LastColdMatchingFourClauses`.

## What it proves
* `LCF1` (`lastColdSchedule_facts`). With no hypothesis beyond `ℓ > 0`, `M₀ > 0` and
  `K → ∞`: the spacing is positive and tends to `0`; the cold box of every level has the
  physical side `ℓ`; the physical side of the torus tends to infinity; the last cold coupling
  is positive; the box of side `dyadicConfBase M₀ m` is cold at it.
* `LCF2` (`mc_meshContraction_dyadicLastCold`). THE MESH CONTRACTION ON THE DYADIC LADDER AT
  THE LAST COLD SCHEDULE, IN ONE DECLARATION: for tori with `K → ∞` and `m ≤ K m`, and a family
  of fields with the properties of the multi-channel rung, local at radii that vanish in
  physical units and bounded sub-exponentially in the inverse spacing, the connected form at
  the time `n ℓ / M₁` is at most the positive part of the variance times
  `exp (-(log (20 / 17) / ℓ) n ℓ / M₁)` plus an error that tends to `0`. No cold box is a
  hypothesis: the boxes of the last cold schedule are cold.
* `LCF3` (`lastColdSchedule_facts_and_tendsto_of_uv_sandwich`). Under S1 (the sandwich above
  `β_uv`) with the anchor of S2: the facts of `LCF1`, the last cold coupling tends to infinity,
  and the scale of the two-loop law is unique.
* `LCF4` (`lastColdSchedule_facts_and_tendsto_of_fourClauses`). Under S1★ (the four clauses):
  the facts of `LCF1` and the last cold coupling tends to infinity.

## How it meets the other roots
The mesh contraction of the library is stated for any couplings with a cold box at every level
of the dyadic ladder. `LCF2` is that statement at the last cold schedule, where the cold boxes
are a theorem; `LCF3` and `LCF4` add the divergence of the coupling from the two forms of the
first statement. Together they are the statement that the last cold schedule is a schedule on
which the clustering input holds at the rate `log (20 / 17) / ℓ`.

## Its strength
`LCF1` and `LCF2` take no named hypothesis. `LCF3` takes the sandwich of S1 and the anchor of
S2; `LCF4` takes the four clauses; neither is derived here. The count read from the finish line
of the named statements stays seven.

## The domain of the theorems
`LCF1`, `LCF2`: every compact connected simple Lie group in the library's sense, `ℓ > 0`, base
side `M₀ ≠ 0`. `LCF3`: the same with a faithful carrier. `LCF4`: the same with a faithful
carrier of the dimension of the group's carrier.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.LastColdScheduleFactsAndMeshContractionOnTheDyadicLadder4D

open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
open Aperanton.LastColdOneStepSignFromTheWindow4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.CorrelatorFormOfTheMatchingFinishLine4D
open Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
open Aperanton.LastColdStepRemainderFromASecondOrderBound4D
open Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D
open Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D
open Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D
open Aperanton.LogSumOfLevelsCurvaturePlusSpread4D
open Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CubeMeshContraction4D (rate_le_exp cube4_eq_cons4)
open Aperanton.LatticeChainForm4D (exists_bounds_finset)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D

noncomputable section

/-! ## Section 1 (`LCF1`). The facts of the last cold schedule -/

/-- **`LCF1` (`lastColdSchedule_facts`).** The last cold schedule is a schedule: the spacing
    is positive and tends to `0`, the cold box of every level has the physical side `ℓ`, the
    physical side of the torus tends to infinity, the last cold coupling is positive and the
    box of side `dyadicConfBase M₀ m` is cold at it. -/
theorem lastColdSchedule_facts
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    (∀ m : ℕ, 0 < twoLoopSpacing ℓ M₀ m) ∧
    Tendsto (twoLoopSpacing ℓ M₀) atTop (𝓝 0) ∧
    (∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ M₀ m = ℓ) ∧
    Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ M₀ m)
      atTop atTop ∧
    (∀ m : ℕ, 0 < dyadicLastColdSchedule G L M₀ m) ∧
    (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
      (dyadicConfBase M₀ m) ≤ 1 / 80) :=
  ⟨(twoLoopSpacing_properties hℓ hM₀).1, (twoLoopSpacing_properties hℓ hM₀).2.2.2,
    (twoLoopSpacing_properties hℓ hM₀).2.1, (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2,
    fun m ↦ dyadicLastColdSchedule_pos G L hM₀ m,
    fun m ↦ dyadicLastColdSchedule_cold G L hM₀ m⟩

/-! ## Section 2 (`LCF2`). The mesh contraction on the dyadic ladder -/

section Mesh

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {ι : Type*}

/-- **`LCF2` (`mc_meshContraction_dyadicLastCold`).** THE MESH CONTRACTION ON THE DYADIC LADDER
    AT THE LAST COLD SCHEDULE: the mesh contraction of a multi-channel family at the mesh
    `ℓ / M₁` and the rate `log (20 / 17) / ℓ`, on tori of side `twoLoopTorusSide M₁ K m` with
    `K → ∞` and `m ≤ K m`, at the couplings `β = dyadicLastColdSchedule G L M₁`. -/
theorem mc_meshContraction_dyadicLastCold (L : IsCompactConnectedSimpleLieGroup G) {ℓ : ℝ}
    (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hKm : ∀ m : ℕ, m ≤ K m) (β : ℕ → ℝ) (hβ : β = dyadicLastColdSchedule G L M₁)
    (φ : ι → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (hcont : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (φ α m σ))
    (hgauge : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m σ (gaugeTransform4D γ U) = φ α m σ U)
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (cellRefl0 σ) U = θ α * φ α m σ (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (m : ℕ) (j : ℤ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (shift0Site j σ) U = φ α m σ (shift0Conf j U))
    (r : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r m : ℝ) * twoLoopSpacing ℓ M₁ m) atTop (𝓝 0))
    (hloc : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r m) σ e.1 → U e = V e) →
        φ α m σ U = φ α m σ V)
    (B : ι → ℕ → ℝ) (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    (hBsub : ∀ (α : ι) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c / twoLoopSpacing ℓ M₁ m))
    (hB : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), |φ α m σ U| ≤ B α m)
    (x : MCPChain ι →₀ ℝ) (n : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
      |mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G L.carrier.rep) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (mcShiftLin ((n : ℝ) * (ℓ / (M₁ : ℝ))) x) -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G L.carrier.rep) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
        max (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G L.carrier.rep) (β m)
              (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x x -
            (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G L.carrier.rep) (β m)
              (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
              (Finsupp.single (mcVac ι) 1)) ^ 2) 0 *
            Real.exp (-(Real.log (20 / 17) / ℓ) * ((n : ℝ) * (ℓ / (M₁ : ℝ)))) + e m := by
  subst hβ
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  exact mc_meshContraction_twoLoop L.carrier.rep hℓ M₁ K hK_top hKm _
    (fun m ↦ (dyadicLastColdSchedule_pos G L hM₁ m).le)
    (fun m ↦ dyadicLastColdSchedule_cold G L hM₁ m) φ hcont hgauge θ hθ hcell hshift r hr_zero
    hloc B hB0 hBsub hB x n

end Mesh

/-! ## Section 3 (`LCF3`, `LCF4`). The divergence of the last cold coupling -/

/-- **`LCF3` (`lastColdSchedule_facts_and_tendsto_of_uv_sandwich`).** Under S1 (the sandwich
    above `β_uv`) with the anchor of S2: the facts of the last cold schedule, the divergence of
    the last cold coupling, and the unique scale of its two-loop law. -/
theorem lastColdSchedule_facts_and_tendsto_of_uv_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem) :
    ((∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ m) ∧
      Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝 0) ∧
      (∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m = ℓ_conf) ∧
      Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m)
        atTop atTop ∧
      (∀ m : ℕ, 0 < dyadicLastColdSchedule G L M₀ m) ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  obtain ⟨-, -, htend, hΛ⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  exact ⟨lastColdSchedule_facts L hℓ (NeZero.pos M₀) hK_top, htend, hΛ⟩

/-- **`LCF4` (`lastColdSchedule_facts_and_tendsto_of_fourClauses`).** Under S1★ (the four
    clauses of the matching form): the facts of the last cold schedule and the divergence of
    the last cold coupling. -/
theorem lastColdSchedule_facts_and_tendsto_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (h4 : LastColdMatchingFourClauses L F_sc M₀) :
    ((∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ m) ∧
      Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝 0) ∧
      (∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m = ℓ_conf) ∧
      Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m)
        atTop atTop ∧
      (∀ m : ℕ, 0 < dyadicLastColdSchedule G L M₀ m) ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop :=
  ⟨lastColdSchedule_facts L hℓ (NeZero.pos M₀) hK_top,
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L (NeZero.pos M₀)).mp
      (unboundedCold_of_fourClauses L F_sc h4)⟩

end

end Aperanton.LastColdScheduleFactsAndMeshContractionOnTheDyadicLadder4D
