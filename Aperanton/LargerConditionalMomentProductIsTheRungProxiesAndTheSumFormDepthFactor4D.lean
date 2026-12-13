/-
  Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
  The third statement as one expectation with no factor of the depth: the product over the
  rungs of the LARGER of the two conditional moments of the rung term is the form of the rung
  proxies; the product of their SUMS carries the factor 2 per rung; the two products of one
  sign each give the two ladder bounds.
-/
import Aperanton.FinishLineOnTheStepLawOfTheLastColdCouplingAndTheNamedStatements4D

set_option linter.style.header false

/-!
# The product of the larger conditional moments is the form of the rung proxies

## What it binds
The conditional mean `trajCondExpect` over a set of the ladder's links, the ladder's
expectation `iterTowerExpect4D`, Wilson's expectation `ymExpect4D`, the cutoff
`bottleneckSpanBump4D`, the statements `RungProxiesUVWindowHyp` (the rung proxies),
`RungMomentProductUVWindowHyp` (the product of the sums of the two conditional moments),
`RungTermsUVWindowHyp` (S3′), and the three welds of the finish line on the two ladder bounds.

## What it proves
* `LCM1` (`two_le_trajCondExpect_exp_add_exp`). For a continuous function `g` and parameters
  `t' = -t`, the conditional means of `exp (t g)` and of `exp (t' g)` sum to at least `2`.
* `LCM2` (`two_pow_mul_iterTowerExpect4D_le_of_prod_sum`,
  `two_pow_mul_bumpMean_le_of_rungMomentProduct`). THE FACTOR OF THE DEPTH IN THE FORM OF THE
  PRODUCT OF THE SUMS. On a ladder with `J` rung terms, `2 ^ J` times the ladder's expectation
  of a continuous weight `χ ≥ 0` is at most the ladder's expectation of `χ` times the product
  over the rungs of the sum of the two conditional moments. So under
  `RungMomentProductUVWindowHyp` the ladder chosen at the radius `R` has
  `2 ^ (r + 1) * ⟨cutoff⟩ ≤ M_W`, with `⟨cutoff⟩` Wilson's mean of the cutoff on the torus of
  the schedule: with one number `M_W` for all radii, that form is a statement about ladders of
  bounded depth.
* `LCM3` (`RungMomentMaxProductUVWindowHyp`, `rungProxiesUVWindow_of_rungMomentMaxProduct`,
  `rungMomentMaxProductUVWindow_of_rungProxies`, `rungMomentMaxProductUVWindow_iff_rungProxies`,
  `rungMomentMaxProductUVWindow_of_rungMomentProduct`,
  `rungMomentMaxProductUVWindow_of_rungTerms`). THE THIRD STATEMENT AS THE PRODUCT OF THE
  LARGER CONDITIONAL MOMENTS: one number `M_W` that bounds the ladder's expectation of the
  cutoff times the product over the rungs `j` of
  `max (E[exp (2 a d j) | off Q (j+1)]) (E[exp (−2 a d j) | off Q (j+1)])`,
  `a = (c_R C_ann₀)⁻¹ R ^ 4`. IT IS THE FORM OF THE RUNG PROXIES, with the same constants: the
  least proxy of a rung is the logarithm of the larger moment. The form of the product of the
  sums gives it, and S3′ with the constant `C_ann₀` gives it with the constant `2 C_ann₀`.
* `LCM4` (`RungMomentSignProductsUVWindowHyp`,
  `rungMomentSignProductsUVWindow_of_rungMomentMaxProduct`,
  `largeRadius_pyramid_bounds_of_rungMomentSignProducts`). THE TWO PRODUCTS OF ONE SIGN: the
  ladder's expectations of the cutoff times the product over the rungs of the conditional
  moment at `+2 a`, and of the same at `−2 a`, each at most `M_W`. The product of the larger
  moments gives them, and THEY GIVE THE TWO LADDER BOUNDS with `M₁_pyr = (1 + M_W) / 2`.
* `LCM5` (`RungMomentMaxProductAlongReadSchedulesHyp`,
  `RungMomentSignProductsAlongReadSchedulesHyp`,
  `rungMomentMaxProductAlongReadSchedules_iff_rungProxies`,
  `rungMomentMaxProductAlongReadSchedules_of_rungTerms`,
  `rungMomentMaxProductAlongReadSchedules_of_rungMomentProduct`,
  `rungMomentSignProductsAlongReadSchedules_of_rungMomentMaxProduct`). The same along the read
  schedules.
* `LCM6` (`clayComplete4D_of_rungMomentSignProducts_and_named_statements`,
  `clayComplete4D_of_fourClauses_and_rungMomentSignProducts_and_named_statements`,
  `clayComplete4D_of_summableTwoLoopSteps_and_rungMomentSignProducts_and_named_statements`).
  The three welds of the four structures with the third statement as the two products of one
  sign: on the sandwich of the first statement with its anchor, on the four clauses of the
  matching form, and on the step law of the last cold schedule.

## How it meets the other roots
The halving inequality of the rung proxies asks, for each sign, a proxy that bounds the
logarithm of the conditional moment of that sign at the doubled parameter. One family of
proxies for both signs is at least the logarithm of the larger moment, and the logarithm of
the larger moment is such a family: that is `LCM3`. The sum of the two moments is such a
family too, at the price of `log 2` per rung, which `LCM2` reads on the bound itself. With a
family for each sign the telescope takes the two products of `LCM4`.

## Its strength
`LCM1` to `LCM4` take no named hypothesis beyond the statements they relate. The welds of
`LCM6` take every hypothesis of the weld they restate, with the third statement in the form
of `LCM4`: FROM the first two statements in the form named, the two products of one sign at
every read schedule, S4, S5, S6 and S7. No bound of the two products is derived here. The
count read from the finish line of the named statements stays seven.

## The domain of the theorems
`LCM1`, `LCM2`: every compact second-countable Hausdorff group, every ladder, every nested
family of link sets. `LCM3` to `LCM5`: every faithful carrier, every schedule. `LCM6`: a
simply connected compact connected simple Lie group whose carrier is faithful.
-/

set_option autoImplicit false

namespace Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D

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

noncomputable section

/-! ## Section 1 (`LCM1`). The two conditional moments of one function sum to at least 2 -/

/-- **`LCM1` (`two_le_trajCondExpect_exp_add_exp`).** For a continuous function `g` and
    parameters `t' = -t`, the conditional means over a set of the ladder's links of
    `exp (t g)` and of `exp (t' g)` sum to at least `2`. -/
theorem two_le_trajCondExpect_exp_add_exp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {g : (TrajLink4D Nc r → G) → ℝ} (hg : Continuous g) {t t' : ℝ} (htt : t' = -t)
    (ω : TrajLink4D Nc r → G) :
    2 ≤ trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (t * g ω')) V ω +
      trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (t' * g ω')) V ω := by
  subst htt
  have h1 : Continuous fun ω' : TrajLink4D Nc r → G ↦ Real.exp (t * g ω') :=
    Real.continuous_exp.comp (continuous_const.mul hg)
  have h2 : Continuous fun ω' : TrajLink4D Nc r → G ↦ Real.exp (-t * g ω') :=
    Real.continuous_exp.comp (continuous_const.mul hg)
  have hadd := trajCondExpect_add G hs aSeq β₀ Nc r P V h1 h2 ω
  have hle := trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r P V
    (Ψ₁ := fun _ ↦ (2 : ℝ))
    (Ψ₂ := fun ω' ↦ Real.exp (t * g ω') + Real.exp (-t * g ω')) continuous_const
    (h1.add h2) ω (fun u_in ↦ by
      have e1 := Real.add_one_le_exp (t * g (patchTraj P u_in ω))
      have e2 := Real.add_one_le_exp (-t * g (patchTraj P u_in ω))
      have e3 : -t * g (patchTraj P u_in ω) = -(t * g (patchTraj P u_in ω)) := by ring
      linarith)
  rw [trajCondExpect_const G hs aSeq β₀ Nc r P V ω 2] at hle
  linarith

/-! ## Section 2 (`LCM2`). The factor of the depth in the form of the product of the sums -/

/-- **`LCM2` (`two_pow_mul_iterTowerExpect4D_le_of_prod_sum`).** THE FACTOR OF THE DEPTH: on a
    ladder with `J` rung terms `d j`, for parameters `t' = -t` and a continuous weight
    `χ ≥ 0`, `2 ^ J` times the ladder's expectation of `χ` is at most the ladder's expectation
    of `χ` times the product over the rungs of the sum of the two conditional moments of
    `d j` at the parameters `t` and `t'`. -/
theorem two_pow_mul_iterTowerExpect4D_le_of_prod_sum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (Q j)]
    (J : ℕ) {t t' : ℝ} (htt : t' = -t)
    (d : ℕ → (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ)
    (hd_cont : ∀ j < J, Continuous (d j))
    {χ : ScaleTower4D G Nc r → ℝ} (hχ : Continuous χ) (hχ0 : ∀ tr, 0 ≤ χ tr) :
    2 ^ J * iterTowerExpect4D G s aSeq β₀ Nc r χ ≤
      iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ χ tr *
        ∏ j ∈ Finset.range J,
          (trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
              (fun ω' ↦ Real.exp (t * d j ((towerToTrajHomeomorph G Nc r tr).1, ω')))
              (towerToTrajHomeomorph G Nc r tr).1 (towerToTrajHomeomorph G Nc r tr).2 +
            trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
              (fun ω' ↦ Real.exp (t' * d j ((towerToTrajHomeomorph G Nc r tr).1, ω')))
              (towerToTrajHomeomorph G Nc r tr).1 (towerToTrajHomeomorph G Nc r tr).2)) := by
  have hθ : Continuous (towerToTrajHomeomorph G Nc r) :=
    (towerToTrajHomeomorph G Nc r).continuous
  have hmom_c : ∀ u : ℝ, ∀ j < J,
      Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
          (fun ω' ↦ Real.exp (u * d j (p.1, ω'))) p.1 p.2) := fun u j hj ↦
    continuous_trajCondExpect_joint G hs aSeq β₀ Nc r (Q (j + 1))
      (Real.continuous_exp.comp (continuous_const.mul (hd_cont j hj)))
  have hlin := iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r
    (F₁ := fun _ ↦ (0 : ℝ)) (F₂ := χ) continuous_const hχ (2 ^ J)
  rw [iterTowerExpect4D_const G hs aSeq β₀ Nc r 0, zero_add] at hlin
  rw [← hlin]
  refine iterTowerExpect4D_mono G hs aSeq β₀ Nc r ?_ ?_ ?_
  · exact continuous_const.add (continuous_const.mul hχ)
  · refine hχ.mul (continuous_finsetProd _ fun j hj ↦ Continuous.add ?_ ?_)
    · exact (hmom_c t j (Finset.mem_range.mp hj)).comp hθ
    · exact (hmom_c t' j (Finset.mem_range.mp hj)).comp hθ
  · intro tr
    have h2 : (2 : ℝ) ^ J = ∏ _j ∈ Finset.range J, (2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    have h0 : (0 : ℝ) + 2 ^ J * χ tr = χ tr * ∏ _j ∈ Finset.range J, (2 : ℝ) := by
      rw [← h2]
      ring
    refine le_of_eq_of_le h0 ?_
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦ ?_) (hχ0 tr)
    exact two_le_trajCondExpect_exp_add_exp G hs aSeq β₀ Nc r (Q (j + 1))
      (towerToTrajHomeomorph G Nc r tr).1
      (g := fun ω' ↦ d j ((towerToTrajHomeomorph G Nc r tr).1, ω'))
      ((hd_cont j (Finset.mem_range.mp hj)).comp
        (Continuous.prodMk continuous_const continuous_id)) htt
      (towerToTrajHomeomorph G Nc r tr).2

/-- **`LCM2` (`two_pow_mul_bumpMean_le_of_rungMomentProduct`).** THE FORM OF THE PRODUCT OF THE
    SUMS BINDS THE DEPTH: under `RungMomentProductUVWindowHyp`, eventually along the schedule
    and at every radius `R` of the window above `R_small`, the ladder the statement chooses
    has `2 ^ (r + 1) * (R' + 1) ≤ R + 1` and `2 ^ (r + 1)` times Wilson's mean of the cutoff on
    the torus of the schedule is at most the one number `M_W`. -/
theorem two_pow_mul_bumpMean_le_of_rungMomentProduct
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungMomentProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (M_W δ_uv ε₀ : ℝ) (R_small : ℕ),
      0 ≤ M_W ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∃ r R' : ℕ, 2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
          (2 : ℝ) ^ (r + 1) * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R) ≤ M_W := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨M_W, δ_uv, ε₀, R_small, hMW, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  obtain ⟨hχ_c, hχ_bd, -, -, -⟩ :=
    bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
  refine ⟨r, R', hρ_lo, ?_⟩
  have htop_c : Continuous (towerTopConfig (G := G_sc) (Nc := cube4 M_c) (r + 1)) :=
    continuous_snd
  have hχtop : Continuous fun tr : ScaleTower4D G_sc (cube4 M_c) (r + 1) ↦
      bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
        (castCfg hsc (towerTopConfig (r + 1) tr)) :=
    hχ_c.comp ((continuous_castCfg hsc).comp htop_c)
  have hdepth := two_pow_mul_iterTowerExpect4D_le_of_prod_sum G_sc hs aSeq (β_sc m)
    (cube4 M_c) (r + 1) Q (r + 1)
    (t := 2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4))
    (t' := 2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) (by ring) d hd_cont hχtop
    (fun tr ↦ (hχ_bd _).1)
  have htopeq := iterTowerExpect4D_topConfig_eq_ymExpect4D G_sc hs aSeq (β_sc m)
    (cube4 M_c) (r + 1)
    (F := fun U ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R (castCfg hsc U))
    (hχ_c.comp (continuous_castCfg hsc))
  rw [ymExpect4D_castCfg G_sc F_sc.wilsonPlaq (β_sc m) hsc
    (bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)] at htopeq
  rw [← htopeq]
  exact hdepth.trans hW

/-! ## Section 3 (`LCM3`). The third statement as the product of the larger moments -/

/-- **`LCM3` (`RungMomentMaxProductUVWindowHyp`).** THE THIRD STATEMENT AS THE PRODUCT OF THE
    LARGER CONDITIONAL MOMENTS, AT ONE SCHEDULE: a ladder, nested link sets, rung terms that
    telescope the pyramid's centred mean of the cell field, and a bound `M_W` of the ladder's
    expectation of the cutoff times the product over the rungs of the larger of the two
    conditional moments of the rung term at the parameters `± 2 a`,
    `a = (c_R C_ann₀)⁻¹ R ^ 4`. -/
def RungMomentMaxProductUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_W δ_uv ε₀ : ℝ) (R_small : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ M_W ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
        (Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : ∀ k, DecidablePred (Q k))
        (d : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        (∀ k : ℕ, ∀ q : TrajLink4D (cube4 M_c) (r + 1), Q k q → Q (k + 1) q) ∧
        (∀ j < r + 1, Continuous (d j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
          d j (V, ω₁) = d j (V, ω₂)) ∧
        (∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₁)))) =
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₂))))) ∧
        (∀ p : (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U)) p.1 p.2 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq) =
          ∑ j ∈ Finset.range (r + 1), d j p) ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (castCfg h (towerTopConfig (r + 1) tr)) *
            ∏ j ∈ Finset.range (r + 1),
              max (trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
                  (Q (j + 1))
                  (fun ω' ↦ Real.exp ((2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
                    d j ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1, ω')))
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2)
                (trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
                  (Q (j + 1))
                  (fun ω' ↦ Real.exp ((2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
                    d j ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1, ω')))
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2)) ≤ M_W

/-- **`LCM3` (`rungProxiesUVWindow_of_rungMomentMaxProduct`).** The form of the product of the
    larger conditional moments gives the form of the rung proxies, with the same constants:
    the proxy of a rung is the logarithm of the larger of its two conditional moments. -/
theorem rungProxiesUVWindow_of_rungMomentMaxProduct
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  let mom : ℝ → ℕ →
      (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ :=
    fun t j p ↦ trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) (fun ω' ↦ Real.exp (t * d j (p.1, ω'))) p.1 p.2
  have hmom_c : ∀ t : ℝ, ∀ j < r + 1, Continuous (mom t j) := fun t j hj ↦
    continuous_trajCondExpect_joint G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
      (Real.continuous_exp.comp (continuous_const.mul (hd_cont j hj)))
  have hmom_pos : ∀ t : ℝ, ∀ j < r + 1, ∀ p, 0 < mom t j p := fun t j hj p ↦
    trajCondExpect_exp_pos G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1)) p.1
      (g := fun ω' ↦ t * d j (p.1, ω'))
      (continuous_const.mul
        ((hd_cont j hj).comp (Continuous.prodMk continuous_const continuous_id))) p.2
  have hmom_off : ∀ (t : ℝ) (j : ℕ) (V : Link4D (cube4 M_c) → G_sc)
      (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
      (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
      mom t j (V, ω₁) = mom t j (V, ω₂) := fun t j V ω₁ ω₂ hoff ↦
    trajCondExpect_congr_off G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) _ V hoff
  refine ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d,
    fun j p ↦ Real.log (max (mom (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j p)
      (mom (2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j p)),
    hρ_lo, hQ, hd_cont, hd_off, ?_, ?_, hχ_off, htel, ?_, ?_, ?_⟩
  · intro j hj
    exact ((hmom_c _ j hj).max (hmom_c _ j hj)).log fun p ↦
      (lt_max_of_lt_left (hmom_pos _ j hj p)).ne'
  · intro j hj V ω₁ ω₂ hoff
    beta_reduce
    rw [hmom_off _ j V ω₁ ω₂ hoff, hmom_off _ j V ω₁ ω₂ hoff]
  · intro j hj V ω
    rw [Real.exp_log (lt_max_of_lt_left (hmom_pos _ j hj (V, ω)))]
    exact le_max_left _ _
  · intro j hj V ω
    rw [Real.exp_log (lt_max_of_lt_left (hmom_pos _ j hj (V, ω)))]
    exact le_max_right _ _
  · refine le_of_eq_of_le ?_ hW
    congr 1
    funext tr
    congr 1
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact Real.exp_log (lt_max_of_lt_left (hmom_pos _ j (Finset.mem_range.mp hj) _))

/-- **`LCM3` (`rungMomentMaxProductUVWindow_of_rungProxies`).** The form of the rung proxies
    gives the form of the product of the larger conditional moments, with the same constants:
    a proxy that bounds the logarithms of both conditional moments of a rung bounds the
    logarithm of the larger. -/
theorem rungMomentMaxProductUVWindow_of_rungProxies
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, w, hρ_lo, hQ, hd_cont, hd_off, hw_cont,
    hw_off, hχ_off, htel, hstep_pos, hstep_neg, hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  obtain ⟨hχ_c, hχ_bd, -, -, -⟩ :=
    bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
  let mom : ℝ → ℕ →
      (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ :=
    fun t j p ↦ trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) (fun ω' ↦ Real.exp (t * d j (p.1, ω'))) p.1 p.2
  have hmom_c : ∀ t : ℝ, ∀ j < r + 1, Continuous (mom t j) := fun t j hj ↦
    continuous_trajCondExpect_joint G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
      (Real.continuous_exp.comp (continuous_const.mul (hd_cont j hj)))
  have hmom_pos : ∀ t : ℝ, ∀ j < r + 1, ∀ p, 0 < mom t j p := fun t j hj p ↦
    trajCondExpect_exp_pos G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1)) p.1
      (g := fun ω' ↦ t * d j (p.1, ω'))
      (continuous_const.mul
        ((hd_cont j hj).comp (Continuous.prodMk continuous_const continuous_id))) p.2
  have hθ : Continuous (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)) :=
    (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).continuous
  have htop_c : Continuous (towerTopConfig (G := G_sc) (Nc := cube4 M_c) (r + 1)) :=
    continuous_snd
  have hχtop : Continuous fun tr : ScaleTower4D G_sc (cube4 M_c) (r + 1) ↦
      bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
        (castCfg hsc (towerTopConfig (r + 1) tr)) :=
    hχ_c.comp ((continuous_castCfg hsc).comp htop_c)
  refine ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    ?_⟩
  refine le_trans (iterTowerExpect4D_mono G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1)
    ?_ ?_ ?_) hW
  · refine hχtop.mul (continuous_finsetProd _ fun j hj ↦ Continuous.max ?_ ?_)
    · exact (hmom_c (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j
        (Finset.mem_range.mp hj)).comp hθ
    · exact (hmom_c (2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j
        (Finset.mem_range.mp hj)).comp hθ
  · exact hχtop.mul (Real.continuous_exp.comp (continuous_finsetSum _ fun j hj ↦
      (hw_cont j (Finset.mem_range.mp hj)).comp hθ))
  · intro tr
    refine mul_le_mul_of_nonneg_left ?_ (hχ_bd _).1
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun j hj ↦ le_max_of_le_left
        (hmom_pos (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j (Finset.mem_range.mp hj)
          (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr)).le)
      (fun j hj ↦ max_le (hstep_pos j (Finset.mem_range.mp hj) _ _)
        (hstep_neg j (Finset.mem_range.mp hj) _ _))

/-- **`LCM3` (`rungMomentMaxProductUVWindow_iff_rungProxies`).** THE PRODUCT OF THE LARGER
    CONDITIONAL MOMENTS IS THE FORM OF THE RUNG PROXIES. -/
theorem rungMomentMaxProductUVWindow_iff_rungProxies
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ} :
    RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc ↔
      RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc :=
  ⟨rungProxiesUVWindow_of_rungMomentMaxProduct F_sc,
    rungMomentMaxProductUVWindow_of_rungProxies F_sc⟩

/-- **`LCM3` (`rungMomentMaxProductUVWindow_of_rungMomentProduct`).** The form of the product
    of the sums of the two conditional moments gives the form of the product of the larger,
    with the same constants. -/
theorem rungMomentMaxProductUVWindow_of_rungMomentProduct
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungMomentProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc :=
  rungMomentMaxProductUVWindow_of_rungProxies F_sc
    (rungProxiesUVWindow_of_rungMomentProduct F_sc hrung)

/-- **`LCM3` (`rungMomentMaxProductUVWindow_of_rungTerms`).** S3′ GIVES THE PRODUCT OF THE
    LARGER CONDITIONAL MOMENTS: the statement `RungTermsUVWindowHyp` with the constant
    `C_ann₀` gives `RungMomentMaxProductUVWindowHyp` with the constant `2 C_ann₀` and
    `M_W = exp (C_step (2 M_base + 3) ^ 4 / (c_R C_ann₀))`, on the ladders of S3′. -/
theorem rungMomentMaxProductUVWindow_of_rungTerms
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc :=
  rungMomentMaxProductUVWindow_of_rungProxies F_sc (rungProxiesUVWindow_of_rungTerms F_sc hrung)

/-! ## Section 4 (`LCM4`). The two products of one sign -/

/-- **`LCM4` (`RungMomentSignProductsUVWindowHyp`).** THE THIRD STATEMENT AS THE TWO PRODUCTS OF
    ONE SIGN, AT ONE SCHEDULE: a ladder, nested link sets, rung terms that telescope the
    pyramid's centred mean of the cell field, and a bound `M_W` of the ladder's expectation of
    the cutoff times the product over the rungs of the conditional moment of the rung term at
    the parameter `2 a`, and of the same at the parameter `−2 a`,
    `a = (c_R C_ann₀)⁻¹ R ^ 4`. -/
def RungMomentSignProductsUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_W δ_uv ε₀ : ℝ) (R_small : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ M_W ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
        (Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : ∀ k, DecidablePred (Q k))
        (d : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        (∀ k : ℕ, ∀ q : TrajLink4D (cube4 M_c) (r + 1), Q k q → Q (k + 1) q) ∧
        (∀ j < r + 1, Continuous (d j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
          d j (V, ω₁) = d j (V, ω₂)) ∧
        (∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₁)))) =
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₂))))) ∧
        (∀ p : (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U)) p.1 p.2 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq) =
          ∑ j ∈ Finset.range (r + 1), d j p) ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (castCfg h (towerTopConfig (r + 1) tr)) *
            ∏ j ∈ Finset.range (r + 1),
              trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
                (Q (j + 1))
                (fun ω' ↦ Real.exp ((2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
                  d j ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1, ω')))
                (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1
                (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2) ≤ M_W ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (castCfg h (towerTopConfig (r + 1) tr)) *
            ∏ j ∈ Finset.range (r + 1),
              trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
                (Q (j + 1))
                (fun ω' ↦ Real.exp ((2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
                  d j ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1, ω')))
                (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1
                (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2) ≤ M_W

/-- **`LCM4` (`rungMomentSignProductsUVWindow_of_rungMomentMaxProduct`).** The form of the
    product of the larger conditional moments gives the two products of one sign, with the
    same constants. -/
theorem rungMomentSignProductsUVWindow_of_rungMomentMaxProduct
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungMomentSignProductsUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  obtain ⟨hχ_c, hχ_bd, -, -, -⟩ :=
    bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
  let mom : ℝ → ℕ →
      (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ :=
    fun t j p ↦ trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) (fun ω' ↦ Real.exp (t * d j (p.1, ω'))) p.1 p.2
  have hmom_c : ∀ t : ℝ, ∀ j < r + 1, Continuous (mom t j) := fun t j hj ↦
    continuous_trajCondExpect_joint G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
      (Real.continuous_exp.comp (continuous_const.mul (hd_cont j hj)))
  have hmom_pos : ∀ t : ℝ, ∀ j < r + 1, ∀ p, 0 < mom t j p := fun t j hj p ↦
    trajCondExpect_exp_pos G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1)) p.1
      (g := fun ω' ↦ t * d j (p.1, ω'))
      (continuous_const.mul
        ((hd_cont j hj).comp (Continuous.prodMk continuous_const continuous_id))) p.2
  have hθ : Continuous (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)) :=
    (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).continuous
  have htop_c : Continuous (towerTopConfig (G := G_sc) (Nc := cube4 M_c) (r + 1)) :=
    continuous_snd
  have hχtop : Continuous fun tr : ScaleTower4D G_sc (cube4 M_c) (r + 1) ↦
      bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
        (castCfg hsc (towerTopConfig (r + 1) tr)) :=
    hχ_c.comp ((continuous_castCfg hsc).comp htop_c)
  have hmax_c : Continuous fun tr : ScaleTower4D G_sc (cube4 M_c) (r + 1) ↦
      bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
          (castCfg hsc (towerTopConfig (r + 1) tr)) *
        ∏ j ∈ Finset.range (r + 1),
          max (mom (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j
              (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr))
            (mom (2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j
              (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr)) := by
    refine hχtop.mul (continuous_finsetProd _ fun j hj ↦ Continuous.max ?_ ?_)
    · exact (hmom_c _ j (Finset.mem_range.mp hj)).comp hθ
    · exact (hmom_c _ j (Finset.mem_range.mp hj)).comp hθ
  have hsign : ∀ u : ℝ,
      (∀ j < r + 1, ∀ p, mom u j p ≤
        max (mom (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j p)
          (mom (2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j p)) →
      iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
        (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg hsc (towerTopConfig (r + 1) tr)) *
          ∏ j ∈ Finset.range (r + 1),
            mom u j (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr)) ≤ M_W := by
    intro u hu
    refine le_trans (iterTowerExpect4D_mono G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1)
      ?_ hmax_c ?_) hW
    · exact hχtop.mul (continuous_finsetProd _ fun j hj ↦
        (hmom_c u j (Finset.mem_range.mp hj)).comp hθ)
    · intro tr
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀
          (fun j hj ↦ (hmom_pos u j (Finset.mem_range.mp hj) _).le)
          (fun j hj ↦ hu j (Finset.mem_range.mp hj) _)) (hχ_bd _).1
  exact ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    hsign (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) (fun j hj p ↦ le_max_left _ _),
    hsign (2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) (fun j hj p ↦ le_max_right _ _)⟩

/-- **`LCM4` (`largeRadius_pyramid_bounds_of_rungMomentSignProducts`).** THE TWO LADDER BOUNDS
    FROM THE TWO PRODUCTS OF ONE SIGN: `RungMomentSignProductsUVWindowHyp` gives the hypothesis
    `hpyr_large` of the weld on the two ladder bounds, with `M₁_pyr = (1 + M_W) / 2`; the
    proxies of each sign are the logarithms of the conditional moments of that sign. -/
theorem largeRadius_pyramid_bounds_of_rungMomentSignProducts
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungMomentSignProductsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
      1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
      0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
          (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
          2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
          iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
                (castCfg h (towerTopConfig (r + 1) tr)) *
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
          iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
                (castCfg h (towerTopConfig (r + 1) tr)) *
              Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, (1 + M_W) / 2, δ_uv, ε₀, R_small, hC₀, hC_small, by positivity, huv_pos,
    huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    hWp, hWn⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  obtain ⟨hχ_c, hχ_bd, -, -, -⟩ :=
    bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
  let mom : ℝ → ℕ →
      (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ :=
    fun t j p ↦ trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) (fun ω' ↦ Real.exp (t * d j (p.1, ω'))) p.1 p.2
  have hmom_c : ∀ t : ℝ, ∀ j < r + 1, Continuous (mom t j) := fun t j hj ↦
    continuous_trajCondExpect_joint G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
      (Real.continuous_exp.comp (continuous_const.mul (hd_cont j hj)))
  have hmom_pos : ∀ t : ℝ, ∀ j < r + 1, ∀ p, 0 < mom t j p := fun t j hj p ↦
    trajCondExpect_exp_pos G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1)) p.1
      (g := fun ω' ↦ t * d j (p.1, ω'))
      (continuous_const.mul
        ((hd_cont j hj).comp (Continuous.prodMk continuous_const continuous_id))) p.2
  have hmom_off : ∀ (t : ℝ) (j : ℕ) (V : Link4D (cube4 M_c) → G_sc)
      (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
      (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
      mom t j (V, ω₁) = mom t j (V, ω₂) := fun t j V ω₁ ω₂ hoff ↦
    trajCondExpect_congr_off G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) _ V hoff
  have key : ∀ sgn : ℝ,
      iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
        (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg hsc (towerTopConfig (r + 1) tr)) *
          ∏ j ∈ Finset.range (r + 1),
            mom (2 * sgn) j (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr)) ≤ M_W →
      iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
        (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg hsc (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn *
            (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg hsc U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ (1 + M_W) / 2 := by
    intro sgn hWs
    refine iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies G_sc hs aSeq (β_sc m) hsc
      (ψ := plaqCubeCellField F_sc.wilsonPlaq) hχ_c (fun U ↦ (hχ_bd U).1)
      (fun U ↦ (hχ_bd U).2) Q hQ d (fun j p ↦ Real.log (mom (2 * sgn) j p)) hd_cont hd_off
      ?_ ?_ hχ_off htel sgn ?_ ?_
    · intro j hj
      exact (hmom_c _ j hj).log fun p ↦ (hmom_pos _ j hj p).ne'
    · intro j hj V ω₁ ω₂ hoff
      rw [hmom_off _ j V ω₁ ω₂ hoff]
    · intro j hj V ω
      exact (Real.exp_log (hmom_pos (2 * sgn) j hj (V, ω))).ge
    · refine le_of_eq_of_le ?_ hWs
      congr 1
      funext tr
      congr 1
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j hj ↦
        Real.exp_log (hmom_pos _ j (Finset.mem_range.mp hj) _)
  exact ⟨M_c, r, R', hMc_nz, aSeq, hsc, hρ_lo,
    key ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) hWp,
    key (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) hWn⟩

/-! ## Section 5 (`LCM5`). Along the read schedules -/

/-- **`LCM5` (`RungMomentMaxProductAlongReadSchedulesHyp`).** The third statement as the
    product of the larger conditional moments at every read schedule, for every torus exponent
    that tends to infinity. -/
def RungMomentMaxProductAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    RungMomentMaxProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc

/-- **`LCM5` (`RungMomentSignProductsAlongReadSchedulesHyp`).** The third statement as the two
    products of one sign at every read schedule, for every torus exponent that tends to
    infinity. -/
def RungMomentSignProductsAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    RungMomentSignProductsUVWindowHyp F_sc ℓ_conf M₁ K β_sc

/-- **`LCM5` (`rungMomentMaxProductAlongReadSchedules_iff_rungProxies`).** At every read
    schedule the product of the larger conditional moments is the form of the rung proxies. -/
theorem rungMomentMaxProductAlongReadSchedules_iff_rungProxies
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ} :
    RungMomentMaxProductAlongReadSchedulesHyp L F_sc ℓ_conf M₀ ↔
      RungProxiesAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  constructor
  · intro hrung M₁ _ K β_sc hK_top hread
    exact rungProxiesUVWindow_of_rungMomentMaxProduct F_sc
      (hrung (M₁ := M₁) K β_sc hK_top hread)
  · intro hrung M₁ _ K β_sc hK_top hread
    exact rungMomentMaxProductUVWindow_of_rungProxies F_sc
      (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`LCM5` (`rungMomentMaxProductAlongReadSchedules_of_rungTerms`).** S3′ at every read
    schedule gives the product of the larger conditional moments at every read schedule. -/
theorem rungMomentMaxProductAlongReadSchedules_of_rungTerms
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ}
    (hrung : RungTermsAlongReadSchedulesHyp L F_sc ℓ_conf M₀) :
    RungMomentMaxProductAlongReadSchedulesHyp L F_sc ℓ_conf M₀ :=
  (rungMomentMaxProductAlongReadSchedules_iff_rungProxies L F_sc).mpr
    (rungProxiesAlongReadSchedules_of_rungTerms L F_sc hrung)

/-- **`LCM5` (`rungMomentMaxProductAlongReadSchedules_of_rungMomentProduct`).** The form of the
    product of the sums at every read schedule gives the product of the larger conditional
    moments at every read schedule. -/
theorem rungMomentMaxProductAlongReadSchedules_of_rungMomentProduct
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ}
    (hrung : RungMomentProductAlongReadSchedulesHyp L F_sc ℓ_conf M₀) :
    RungMomentMaxProductAlongReadSchedulesHyp L F_sc ℓ_conf M₀ :=
  (rungMomentMaxProductAlongReadSchedules_iff_rungProxies L F_sc).mpr
    (rungProxiesAlongReadSchedules_of_rungMomentProduct L F_sc hrung)

/-- **`LCM5` (`rungMomentSignProductsAlongReadSchedules_of_rungMomentMaxProduct`).** The
    product of the larger conditional moments at every read schedule gives the two products of
    one sign at every read schedule. -/
theorem rungMomentSignProductsAlongReadSchedules_of_rungMomentMaxProduct
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ}
    (hrung : RungMomentMaxProductAlongReadSchedulesHyp L F_sc ℓ_conf M₀) :
    RungMomentSignProductsAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  intro M₁ _ K β_sc hK_top hread
  exact rungMomentSignProductsUVWindow_of_rungMomentMaxProduct F_sc
    (hrung (M₁ := M₁) K β_sc hK_top hread)

/-! ## Section 6 (`LCM6`). The welds on the two products of one sign -/

/-- **`LCM6`.** The weld
    `clayComplete4D_of_rungProxies_and_named_statements`
    with the third statement as the two products of one sign, through the weld on the
    two ladder bounds. -/
theorem clayComplete4D_of_rungMomentSignProducts_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hrung :
      RungMomentSignProductsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  refine clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules L hfaith hℓ
    hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl
    hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungMomentSignProducts _
    (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`LCM6`.** The weld
    `clayComplete4D_of_fourClauses_and_rungProxies_and_named_statements`
    with the third statement as the two products of one sign, through the weld on the
    two ladder bounds. -/
theorem clayComplete4D_of_fourClauses_and_rungMomentSignProducts_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀)
    (hrung :
      RungMomentSignProductsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  refine clayCompleteFourStructures_of_fourClauses_and_hpyr_large_along_read_schedules L hfaith
    hℓ h4 ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungMomentSignProducts _
    (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`LCM6`.** The weld
    `clayComplete4D_of_summableTwoLoopSteps_and_rungProxies_and_named_statements`
    with the third statement as the two products of one sign, through the weld on the
    two ladder bounds. -/
theorem clayComplete4D_of_summableTwoLoopSteps_and_rungMomentSignProducts_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hsteps : LastColdSummableTwoLoopSteps L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀)
    (hrung :
      RungMomentSignProductsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  refine clayCompleteFourStructures_of_summableTwoLoopSteps_and_hpyr_large_along_read_schedules
    L hfaith hℓ hsteps ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungMomentSignProducts _
    (hrung (M₁ := M₁) K β_sc hK_top hread)

end

end Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
