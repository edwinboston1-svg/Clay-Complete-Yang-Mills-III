/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D
import Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D

/-!
# The limits of the reflected pairings of the smeared cube fields of SU(2), from the steps of
its two-point function

Namespace
`Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The reflected pairing `rungPairing` of the smeared rescaled cube fields of two symbols at a
rung (root 2441), the two-point function `torusPair` of a rung (root 2391), the lattice
Schwinger distribution at a product test function (`latticeSchwinger_prod_eq_expect`,
`latticeSchwinger_apply_siteCorr`), the carry at every size and the limit along the rungs from
the steps beyond the reach (roots 2460, 2462), and the six limits `StressThreePointLimits` of
the second premise of SU(2) (root 2452).

## What it proves

* `rungPairing_eq_integral`: for every carrier and every rung, the reflected pairing of two
  symbols supported in a ball is the integral of the test function of the reflected pair,
  `reflPairTest`, against the two-point function of the rung.
* `tendsto_integral_mul_of_bounded_on_support`: the integrals of a test function against
  measurable functions that are bounded by one number on its support from an index on, and
  have a limit at every point of it, have a limit.
* `window_of_reflected_pair`: a first point at a time at most `-t₀` and a second at a time at
  least `t₀`, with coordinates at most `R` in size, have cells between `T` and `8 T - 1` apart
  at a spacing `a` with `(T + 1) a ≤ 2 t₀` and `2 R + 2 a ≤ 8 T a`.
* `su2_rungPairing_tendsto_of_steps_beyond_reach`: THE LIMITS. For SU(2) in the fundamental
  representation, along couplings with the relation of one loop, under
  `TwoPointStepsBeyondReach`: there is `τ > 0` such that for every two symbols supported in a
  ball of a radius `R ≤ 2 t₀` at times at least `t₀`, `0 < t₀ < τ`, the reflected pairing of
  their smeared cube fields has a limit along the rungs.
* `su2_stressThreePointLimits_of_steps_beyond_reach`,
  `su2_stressThreePointLimits_of_steps_and_small_supports`,
  `su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop`: the six limits
  `StressThreePointLimits` from the steps and `StressTwoLimitsAtSmallSupports`: the two limits
  of the stress field and the inequality `e (a b + c c') < k²` at all limits of the four
  pairings, at symbols of small support. The four limits of the pairings are not asked.

## The row

Root 2452 takes the four limits of the reflected pairings of the two smeared cube fields as
hypotheses, beside the carry of the two-point function. Here the four limits are consequences
of the step of the two-point function over one rung beyond the reach of its law: the pairing is
an integral against the two-point function, the support of the test function lies in the
window of one level, the two-point function has a limit at every pair of that window (root
2462) and is bounded there at all later rungs by twice its bound at the level (root 2460), and
the integrals converge by dominated convergence.

## From which hypotheses

`TwoPointStepsBeyondReach` and the relation of one loop of the couplings, for the limits of
the pairings. For `StressThreePointLimits`: also the two limits of the stress field and the
inequality, `StressTwoLimitsAtSmallSupports`. No theorem of the library concludes
`TwoPointStepsBeyondReach` or `StressTwoLimitsAtSmallSupports`.

## The constant at the values the hypotheses force

The threshold `τ` is half the spacing of a level `J` from which the carry at the size one, the
limit and `t j ≥ 2` hold: it is not computed, and it is small. The level of a pair of symbols
is one at which `4 t₀` is between `2 t j + 2` and `4 t j + 4` spacings; the condition
`R ≤ 2 t₀` puts every pair of the supports in the window of that level. The bound of the
integrand is twice the bound of the two-point function of that level; it is finite and grows
with the level.

## The controls

A test function of the pair that vanishes everywhere has pairings zero at every rung: the
statement gives the limit zero. The supports are asked at positive times: without it the pair
of a point and its reflection has cells zero apart, and no window holds it.

## The field it works towards

The four-point conjunct of the premise `h2A` of the end theorem of root 1594 at SU(2), through
`StressThreePointLimits` of root 2452: four of its six limits follow from the step of the
two-point function.
-/

set_option autoImplicit false

namespace Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D

open Filter Topology MeasureTheory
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
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le sq_infNorm_le_normSq)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law)
open Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
  (clause_form_bound tail_le)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D (pairWindow_dist_sandwich)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (natAbs_le_infNorm)
open Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
open Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D (gronwall_steps)
open Aperanton.LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPoint_tendsto_of_steps_beyond_reach)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (exists_coord_eq_infNorm abs_coord_eq_infNorm)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
  (rungSmeared continuous_faithfulRescaledCubeField faithfulRescaledCubeField_cellRefl0)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits)
open scoped Real

noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The integral of a test function against a sequence with limits on its support -/

/-- DOMINATED CONVERGENCE ON THE SUPPORT OF A TEST FUNCTION. Let `Φ` be a test function of two
points and `S m` measurable functions of a pair. If from an index on the `S m` are bounded by
one number where `Φ` is not zero, and at every such pair `S m` has a limit, the integrals of
`Φ` against `S m` have a limit. -/
theorem tendsto_integral_mul_of_bounded_on_support (Φ : SchwartzMap (SpacetimeN 2) ℂ)
    {S : ℕ → SpacetimeN 2 → ℝ} (hmeas : ∀ m, Measurable (S m)) {B : ℝ} {j : ℕ}
    (hB : ∀ m, j ≤ m → ∀ z : SpacetimeN 2, Φ z ≠ 0 → |S m z| ≤ B)
    (hlim : ∀ z : SpacetimeN 2, Φ z ≠ 0 →
      ∃ g : ℝ, Tendsto (fun m => S m z) atTop (𝓝 g)) :
    ∃ L : ℂ, Tendsto (fun m => ∫ z : SpacetimeN 2, Φ z * ((S m z : ℝ) : ℂ)) atTop
      (𝓝 L) := by
  have hpt : ∀ z : SpacetimeN 2, ∃ l : ℂ,
      Tendsto (fun m => Φ z * ((S m z : ℝ) : ℂ)) atTop (𝓝 l) := by
    intro z
    by_cases hz : Φ z = 0
    · refine ⟨0, ?_⟩
      have e : (fun m => Φ z * ((S m z : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
        funext m
        rw [hz, zero_mul]
      rw [e]
      exact tendsto_const_nhds
    · obtain ⟨g, hg⟩ := hlim z hz
      have h1 : Tendsto (fun m => ((S m z : ℝ) : ℂ)) atTop (𝓝 ((g : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto g).comp hg
      exact ⟨Φ z * ((g : ℝ) : ℂ), h1.const_mul (Φ z)⟩
  choose l hl using hpt
  refine ⟨∫ z : SpacetimeN 2, l z, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖Φ z‖ * B) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun m => ?_
    have h1 : AEStronglyMeasurable (fun z : SpacetimeN 2 => ((S m z : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp (hmeas m)).aestronglyMeasurable
    exact Φ.continuous.aestronglyMeasurable.mul h1
  · refine Filter.eventually_atTop.mpr ⟨j, fun m hm => Eventually.of_forall fun z => ?_⟩
    change ‖Φ z * ((S m z : ℝ) : ℂ)‖ ≤ ‖Φ z‖ * B
    by_cases hz : Φ z = 0
    · simp [hz]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB m hm z hz) (norm_nonneg _)
  · exact (Φ.integrable (μ := volume)).norm.mul_const B
  · exact Eventually.of_forall hl

/-! ## The test function of a reflected pair of symbols -/

/-- The pair of the reflected first symbol and the second symbol. -/
def reflPairFam (x y : Sym) : Fin 2 → SchwartzMap Spacetime4 ℂ := ![reflFn x.1, y.1]

theorem reflPairFam_zero (x y : Sym) : reflPairFam x y 0 = reflFn x.1 := rfl

theorem reflPairFam_one (x y : Sym) : reflPairFam x y 1 = y.1 := rfl

/-- Both members of the pair are supported in the ball of the two symbols. -/
theorem reflPairFam_bdd {x y : Sym} {R : ℝ}
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hy : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∀ k : Fin 2, ∀ v : Spacetime4, reflPairFam x y k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
  have h0 : ∀ v : Spacetime4, reflPairFam x y 0 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    rw [reflPairFam_zero]
    exact reflFn_bdd hx
  have h1 : ∀ v : Spacetime4, reflPairFam x y 1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    rw [reflPairFam_one]
    exact hy
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

/-- Both members of the pair are real. -/
theorem reflPairFam_real (x y : Sym) :
    ∀ (k : Fin 2) (v : Spacetime4), (reflPairFam x y k v).im = 0 := by
  have h0 : ∀ v : Spacetime4, (reflPairFam x y 0 v).im = 0 := by
    rw [reflPairFam_zero]
    exact fun v => x.2.1 (timeReflEquiv4 v)
  have h1 : ∀ v : Spacetime4, (reflPairFam x y 1 v).im = 0 := by
    rw [reflPairFam_one]
    exact fun v => y.2.1 v
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

/-- The test function of the reflected pair: the product of the reflected first symbol at the
first point and the second symbol at the second point. -/
def reflPairTest (x y : Sym) {R : ℝ} (hR : 0 < R)
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hy : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    SchwartzMap (SpacetimeN 2) ℂ :=
  schwartzProdOfCpt 2 R (reflPairFam x y) hR (reflPairFam_bdd hx hy)

theorem reflPairTest_apply (x y : Sym) {R : ℝ} (hR : 0 < R)
    (hx : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hy : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (z : SpacetimeN 2) :
    reflPairTest x y hR hx hy z = x.1 (timeReflEquiv4 (z 0)) * y.1 (z 1) := by
  have h : reflPairTest x y hR hx hy z = ∏ k : Fin 2, reflPairFam x y k (z k) := rfl
  rw [h, Fin.prod_univ_two, reflPairFam_zero, reflPairFam_one, reflFn_apply]

/-- Where the test function of the pair is not zero, the reflected first point is in the
support of the first symbol and the second point in the support of the second. -/
theorem reflPairTest_ne_zero {x y : Sym} {R : ℝ} {hR : 0 < R}
    {hx : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2}
    {hy : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2} {z : SpacetimeN 2}
    (h : reflPairTest x y hR hx hy z ≠ 0) :
    x.1 (timeReflEquiv4 (z 0)) ≠ 0 ∧ y.1 (z 1) ≠ 0 := by
  rw [reflPairTest_apply] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

/-! ## The reflected pairing of a rung as an integral against its two-point function -/

/-- The smeared cube field of a rung at the reflected symbol is the smeared cube field of the
rung at the reflected configuration. -/
theorem rungSmeared_refl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) (x : Sym)
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x.1) U =
      rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U) :=
  smeared_timeRefl
    ((twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 m)
    (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
    (fun σ V => faithfulRescaledCubeField_cellRefl0 F _ _ _ σ V) x.1 U

/-- THE REFLECTED PAIRING OF A RUNG AS AN INTEGRAL. For every carrier and every rung, the
reflected pairing of the smeared cube fields of two symbols supported in a ball is the integral
of the test function of the reflected pair against the two-point function of the rung. -/
theorem rungPairing_eq_integral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x y : Sym) {R : ℝ}
    (hR : 0 < R) (hx : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hy : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (m : ℕ) :
    ((rungPairing F ℓ_conf M₁ K β_sc x y m : ℝ) : ℂ) =
      ∫ z : SpacetimeN 2, reflPairTest x y hR hx hy z *
        ((torusPair F ℓ_conf M₁ K β_sc m z : ℝ) : ℂ) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have h1 := latticeSchwinger_prod_eq_expect hs (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
    (fun σ => continuous_faithfulRescaledCubeField F _ _ _ σ) 2 R hR (reflPairFam x y)
    (reflPairFam_bdd hx hy) (reflPairFam_real x y)
  have h2 := latticeSchwinger_apply_siteCorr F.wilsonPlaq (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2
    (schwartzProdOfCpt 2 R (reflPairFam x y) hR (reflPairFam_bdd hx hy))
  have hfun : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G =>
        ∏ k : Fin 2, smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) (reflPairFam x y k) U) =
      fun U => rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U) *
        rungSmeared F ℓ_conf M₁ K β_sc m y U := by
    funext U
    rw [Fin.prod_univ_two, reflPairFam_zero, reflPairFam_one,
      rungSmeared_refl F hℓ M₁ K β_sc m x U]
    rfl
  have hpair : rungPairing F ℓ_conf M₁ K β_sc x y m =
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U => ∏ k : Fin 2, smeared (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) (reflPairFam x y k) U) :=
    (congrArg (ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      hfun).symm
  rw [hpair]
  exact h1.symm.trans h2

/-! ## The window of a reflected pair -/

/-- THE WINDOW OF A REFLECTED PAIR. Let the first point of a pair be at a time at most `-t₀`
and the second at a time at least `t₀`, with every coordinate of both at most `R` in size. If
`(T + 1) a ≤ 2 t₀` and `2 R + 2 a ≤ 8 T a`, the cells of the two points at the spacing `a` are
between `T` and `8 T - 1` apart. -/
theorem window_of_reflected_pair {a R t₀ : ℝ} {T : ℕ} (ha : 0 < a)
    (hlow : ((T : ℝ) + 1) * a ≤ 2 * t₀) (hup : 2 * R + 2 * a ≤ 8 * (T : ℝ) * a)
    {z : SpacetimeN 2} (hu : t₀ ≤ -(z 0 0)) (hv : t₀ ≤ z 1 0)
    (hcu : ∀ μ : Fin 4, |z 0 μ| ≤ R) (hcv : ∀ μ : Fin 4, |z 1 μ| ≤ R) :
    T ≤ infNormZ4 (cellGap a z) ∧ infNormZ4 (cellGap a z) + 1 ≤ 8 * T := by
  have hfl : ∀ μ : Fin 4, |((cellGap a z μ : ℤ) : ℝ) - (z 1 μ / a - z 0 μ / a)| < 1 := fun μ =>
    abs_floor_sub_floor_sub_lt (z 1 μ / a) (z 0 μ / a)
  have hupper : ∀ μ : Fin 4, |((cellGap a z μ : ℤ) : ℝ)| < 8 * (T : ℝ) - 1 := fun μ => by
    have h1 := hfl μ
    have h0 := abs_le.mp (hcu μ)
    have h0' := abs_le.mp (hcv μ)
    have h2 : |z 1 μ / a - z 0 μ / a| ≤ 2 * R / a := by
      rw [← sub_div, abs_div, abs_of_pos ha]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) ha.le
      · linarith [h0.2, h0'.1]
      · linarith [h0.1, h0'.2]
    have h3 := abs_sub_abs_le_abs_sub ((cellGap a z μ : ℤ) : ℝ) (z 1 μ / a - z 0 μ / a)
    have h4 : 2 * R / a ≤ 8 * (T : ℝ) - 2 := by
      rw [div_le_iff₀ ha]
      have e : (8 * (T : ℝ) - 2) * a = 8 * (T : ℝ) * a - 2 * a := by ring
      rw [e]
      linarith
    linarith
  have hn0 : (T : ℝ) < ((cellGap a z 0 : ℤ) : ℝ) := by
    have h1 := (abs_lt.mp (hfl 0)).1
    have h2 : 2 * t₀ / a ≤ z 1 0 / a - z 0 0 / a := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    have h3 : (T : ℝ) + 1 ≤ 2 * t₀ / a := by
      rw [le_div_iff₀ ha]
      exact hlow
    linarith
  have hn0' : (T : ℤ) < cellGap a z 0 := by exact_mod_cast hn0
  have hle0 := natAbs_le_infNorm (cellGap a z) 0
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm (cellGap a z)
  have hμu := hupper μ
  rw [abs_coord_eq_infNorm hμ] at hμu
  have hinf : (infNormZ4 (cellGap a z) : ℝ) + 1 < 8 * (T : ℝ) := by linarith
  have hinf' : infNormZ4 (cellGap a z) + 1 < 8 * T := by exact_mod_cast hinf
  constructor <;> omega

/-! ## The two-point function of a rung: its bound and its measurability -/

/-- The two-point function of a rung is at most one number in size at every pair. -/
theorem abs_torusPair_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ) (z : SpacetimeN 2) :
    |torusPair F ℓ_conf M₁ K β_sc j z| ≤
      siteCorrBound F.wilsonPlaq (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))
        (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j)
          (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))) 2 :=
  abs_siteCorr_le F.wilsonPlaq (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))
    (twoLoopSpacing ℓ_conf M₁ j)
    (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j)
      (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))) 2 z

/-- The two-point function of a rung is a measurable function of the pair. -/
theorem measurable_torusPair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) :
    Measurable (torusPair F ℓ_conf M₁ K β_sc m) :=
  measurable_siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2

/-! ## The limits of the reflected pairings of SU(2) -/

/-- THE LIMITS OF THE REFLECTED PAIRINGS, FROM THE STEPS BEYOND THE REACH. For SU(2) in the
fundamental representation, along couplings with the relation of one loop, under
`TwoPointStepsBeyondReach`: there is `τ > 0` such that for every two symbols supported in a
ball of a radius `R ≤ 2 t₀` at times at least `t₀`, `0 < t₀ < τ`, the reflected pairing of
their smeared cube fields has a limit along the rungs. -/
theorem su2_rungPairing_tendsto_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (x y : Sym) (R t₀ : ℝ), 0 < t₀ → t₀ < τ → 0 < R → R ≤ 2 * t₀ →
      (∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) →
      (∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) →
      (∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0) →
      (∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0) →
      ∃ L : ℝ, Tendsto (rungPairing F_sc ℓ_conf M₁ K β_sc x y) atTop (𝓝 L) := by
  obtain ⟨t, e, σ, htmono, httop, hβ8, hσ0, hstep⟩ := h
  obtain ⟨hapos, _, hahalf, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  have hβ300 : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j := by
    filter_upwards [hβ8] with j hb
    have ht0 : (0 : ℝ) ≤ (t j : ℝ) := Nat.cast_nonneg _
    have h8 : (t j : ℝ) ≤ ((8 * t j : ℕ) : ℝ) := by
      push_cast
      linarith only [ht0]
    exact (pow_le_pow_left₀ ht0 h8 300).trans hb
  have hta : Tendsto (fun j => (t j : ℝ) * twoLoopSpacing ℓ_conf M₁ j) atTop (𝓝 0) :=
    tendsto_window_mul_spacing hapos ha0
      (eventually_coupling_spacing hc₁ hapos hAF hβ300 httop)
  have hcarry := su2_carry_at_every_size_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8
    hσ0 hstep 1 one_pos
  have hlimit := su2_twoPoint_tendsto_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8
    hσ0 hstep 1 one_pos
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    ((hcarry.and hlimit).and (httop.eventually_ge_atTop 2))
  refine ⟨twoLoopSpacing ℓ_conf M₁ J / 2, half_pos (hapos J), ?_⟩
  intro x y R t₀ ht₀ hτ hR hRt hx hy hxt hyt
  obtain ⟨j, hjJ, hlow, hup⟩ := exists_level hapos hahalf htmono hta ha0 J
    (by linarith : (0 : ℝ) < 4 * t₀)
    (by linarith : 4 * t₀ < 2 * twoLoopSpacing ℓ_conf M₁ J)
  obtain ⟨⟨hcj, hlj⟩, ht2⟩ := hJ j hjJ
  have haj := hapos j
  have hlow' : (2 * (t j : ℝ) + 2) * twoLoopSpacing ℓ_conf M₁ j ≤ 4 * t₀ :=
    (le_div_iff₀ haj).mp hlow
  have hup' : 4 * t₀ < (4 * (t j : ℝ) + 4) * twoLoopSpacing ℓ_conf M₁ j :=
    (div_lt_iff₀ haj).mp hup
  have ht2' : (2 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast ht2
  have h4 : 2 * twoLoopSpacing ℓ_conf M₁ j ≤ (t j : ℝ) * twoLoopSpacing ℓ_conf M₁ j :=
    mul_le_mul_of_nonneg_right ht2' haj.le
  have hlowj : ((t j : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j ≤ 2 * t₀ := by
    have e : (2 * (t j : ℝ) + 2) * twoLoopSpacing ℓ_conf M₁ j =
        2 * (((t j : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j) := by ring
    rw [e] at hlow'
    linarith
  have hupj : 2 * R + 2 * twoLoopSpacing ℓ_conf M₁ j ≤
      8 * (t j : ℝ) * twoLoopSpacing ℓ_conf M₁ j := by
    have e2 : (4 * (t j : ℝ) + 4) * twoLoopSpacing ℓ_conf M₁ j =
        4 * ((t j : ℝ) * twoLoopSpacing ℓ_conf M₁ j) + 4 * twoLoopSpacing ℓ_conf M₁ j := by
      ring
    have e3 : 8 * (t j : ℝ) * twoLoopSpacing ℓ_conf M₁ j =
        8 * ((t j : ℝ) * twoLoopSpacing ℓ_conf M₁ j) := by ring
    rw [e2] at hup'
    rw [e3]
    linarith
  have hwin : ∀ z : SpacetimeN 2, reflPairTest x y hR hx hy z ≠ 0 →
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) z) ∧
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) z) + 1 ≤ 8 * t j := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := reflPairTest_ne_zero hz
    have hn0 : euclidNormSq4 (z 0) ≤ R ^ 2 := reflFn_bdd hx (z 0) hz0
    have hn1 : euclidNormSq4 (z 1) ≤ R ^ 2 := hy (z 1) hz1
    have hu : t₀ ≤ (timeReflEquiv4 (z 0)) 0 := hxt _ hz0
    have e0 : (timeReflEquiv4 (z 0)) 0 = -(z 0 0) := by simp
    rw [e0] at hu
    have hv : t₀ ≤ z 1 0 := hyt _ hz1
    exact window_of_reflected_pair haj hlowj hupj hu hv
      (fun μ => abs_coord_le_of_euclidNormSq4_le hR.le hn0 μ)
      (fun μ => abs_coord_le_of_euclidNormSq4_le hR.le hn1 μ)
  have hB : ∀ m, j ≤ m → ∀ z : SpacetimeN 2, reflPairTest x y hR hx hy z ≠ 0 →
      |torusPair F_sc ℓ_conf M₁ K β_sc m z| ≤
        2 * siteCorrBound F_sc.wilsonPlaq (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) j) (β_sc j)
            (cube4 (twoLoopTorusSide M₁ K j))) 2 := by
    intro m hm z hz
    obtain ⟨hw1, hw2⟩ := hwin z hz
    have h1 := hcj m hm z hw1 hw2
    have h2 := abs_torusPair_le F_sc ℓ_conf M₁ K β_sc j z
    have h3 := abs_sub_abs_le_abs_sub (torusPair F_sc ℓ_conf M₁ K β_sc m z)
      (torusPair F_sc ℓ_conf M₁ K β_sc j z)
    linarith
  have hlim' : ∀ z : SpacetimeN 2, reflPairTest x y hR hx hy z ≠ 0 →
      ∃ g : ℝ, Tendsto (fun m => torusPair F_sc ℓ_conf M₁ K β_sc m z) atTop (𝓝 g) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hwin z hz
    obtain ⟨g, hg, _⟩ := hlj z hw1 hw2
    exact ⟨g, hg⟩
  obtain ⟨L, hL⟩ := tendsto_integral_mul_of_bounded_on_support (reflPairTest x y hR hx hy)
    (fun m => measurable_torusPair F_sc ℓ_conf M₁ K β_sc m) hB hlim'
  have hfun : rungPairing F_sc ℓ_conf M₁ K β_sc x y = fun m =>
      (∫ z : SpacetimeN 2, reflPairTest x y hR hx hy z *
        ((torusPair F_sc ℓ_conf M₁ K β_sc m z : ℝ) : ℂ)).re := by
    funext m
    exact (Complex.ofReal_re (rungPairing F_sc ℓ_conf M₁ K β_sc x y m)).symm.trans
      (congrArg Complex.re (rungPairing_eq_integral F_sc hℓ M₁ K β_sc x y hR hx hy m))
  refine ⟨L.re, ?_⟩
  rw [hfun]
  exact (Complex.continuous_re.tendsto L).comp hL

/-! ## The six limits from the two limits of the stress field -/

/-- THE SIX LIMITS FROM THE STEPS AND TWO LIMITS. For SU(2) in the fundamental representation,
along couplings with the relation of one loop, under `TwoPointStepsBeyondReach`: there is
`τ > 0` such that for three symbols supported in a ball of a radius `R ≤ 2 t₀`, `R < ℓ_conf`,
at times at least `t₀`, `0 < t₀ < τ`, the first two at a positive distance from each other: if
the reflected pairing of the smeared stress field of the third symbol tends to `e > 0`, the
third cumulant of the reflected pair with that stress field tends to `k`, and
`e (a b + c c') < k²` for all limits `a`, `b`, `c`, `c'` of the four reflected pairings of the
two smeared cube fields, then `StressThreePointLimits` holds. The four limits of the pairings
are not asked: they exist. -/
theorem su2_stressThreePointLimits_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (x₀ x₁ x₂ : Sym) (R t₀ δ₀₁ e k : ℝ),
      0 < R → 0 < t₀ → t₀ < τ → R ≤ 2 * t₀ → 0 < δ₀₁ → R < ℓ_conf →
      (∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) →
      (∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) →
      (∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) →
      (∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0) →
      (∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0) →
      (∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0) →
      (∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) →
      Tendsto (rungStressPairing F_sc ℓ_conf M₁ K β_sc x₂) atTop (𝓝 e) →
      Tendsto (rungStressThird F_sc ℓ_conf M₁ K β_sc x₀ x₁ x₂) atTop (𝓝 k) →
      0 < e →
      (∀ a b c c' : ℝ,
        Tendsto (rungPairing F_sc ℓ_conf M₁ K β_sc x₀ x₀) atTop (𝓝 a) →
        Tendsto (rungPairing F_sc ℓ_conf M₁ K β_sc x₁ x₁) atTop (𝓝 b) →
        Tendsto (rungPairing F_sc ℓ_conf M₁ K β_sc x₀ x₁) atTop (𝓝 c) →
        Tendsto (rungPairing F_sc ℓ_conf M₁ K β_sc x₁ x₀) atTop (𝓝 c') →
        e * (a * b + c * c') < k ^ 2) →
      StressThreePointLimits F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨τ, hτ, hlim⟩ :=
    su2_rungPairing_tendsto_of_steps_beyond_reach F_sc hplaq hℓ K hAF h
  refine ⟨τ, hτ, ?_⟩
  intro x₀ x₁ x₂ R t₀ δ₀₁ e k hR ht₀ hτ' hRt hδ hRℓ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ hsep hDD h3 he
    hineq
  obtain ⟨a, hla⟩ := hlim x₀ x₀ R t₀ ht₀ hτ' hR hRt hb₀ hb₀ hp₀ hp₀
  obtain ⟨b, hlb⟩ := hlim x₁ x₁ R t₀ ht₀ hτ' hR hRt hb₁ hb₁ hp₁ hp₁
  obtain ⟨c, hlc⟩ := hlim x₀ x₁ R t₀ ht₀ hτ' hR hRt hb₀ hb₁ hp₀ hp₁
  obtain ⟨c', hlc'⟩ := hlim x₁ x₀ R t₀ ht₀ hτ' hR hRt hb₁ hb₀ hp₁ hp₀
  exact ⟨x₀, x₁, x₂, R, t₀, δ₀₁, a, b, c, c', e, k, hR, ht₀, hδ, hRℓ, hb₀, hb₁, hb₂, hp₀, hp₁,
    hp₂, hsep, hla, hlb, hlc, hlc', hDD, h3, he, hineq a b c c' hla hlb hlc hlc'⟩

/-- The two limits of the stress field at symbols of small support. For every `τ > 0`: three
symbols supported in a ball of a radius `R ≤ 2 t₀`, `R < ℓ_conf`, at times at least `t₀`,
`0 < t₀ < τ`, the first two at a positive distance from each other; along the rungs the
reflected pairing of the smeared stress field of the third symbol tends to `e > 0`, the third
cumulant of the reflected pair with that stress field tends to `k`, and `e (a b + c c') < k²`
for all limits `a`, `b`, `c`, `c'` of the four reflected pairings of the two smeared cube
fields. -/
def StressTwoLimitsAtSmallSupports
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ (x₀ x₁ x₂ : Sym) (R t₀ δ₀₁ e k : ℝ),
    0 < R ∧ 0 < t₀ ∧ t₀ < τ ∧ R ≤ 2 * t₀ ∧ 0 < δ₀₁ ∧ R < ℓ_conf ∧
    (∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) ∧
    Tendsto (rungStressPairing F ℓ_conf M₁ K β_sc x₂) atTop (𝓝 e) ∧
    Tendsto (rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂) atTop (𝓝 k) ∧
    0 < e ∧
    ∀ a b c c' : ℝ,
      Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₀) atTop (𝓝 a) →
      Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₁) atTop (𝓝 b) →
      Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₁) atTop (𝓝 c) →
      Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₀) atTop (𝓝 c') →
      e * (a * b + c * c') < k ^ 2

/-- THE SIX LIMITS FROM THE STEPS AND THE TWO LIMITS AT SMALL SUPPORTS. For SU(2) in the
fundamental representation, along couplings with the relation of one loop:
`TwoPointStepsBeyondReach` and `StressTwoLimitsAtSmallSupports` give
`StressThreePointLimits`. -/
theorem su2_stressThreePointLimits_of_steps_and_small_supports
    (F_sc : FaithfulGaugeCarrier G₂ 2) (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h2 : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (h3 : StressTwoLimitsAtSmallSupports F_sc ℓ_conf M₁ K β_sc) :
    StressThreePointLimits F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨τ, hτ, hall⟩ :=
    su2_stressThreePointLimits_of_steps_beyond_reach F_sc hplaq hℓ K hAF h2
  obtain ⟨x₀, x₁, x₂, R, t₀, δ₀₁, e, k, hR, ht₀, hτ', hRt, hδ, hRℓ, hb₀, hb₁, hb₂, hp₀, hp₁,
    hp₂, hsep, hDD, hk, he, hineq⟩ := h3 τ hτ
  exact hall x₀ x₁ x₂ R t₀ δ₀₁ e k hR ht₀ hτ' hRt hδ hRℓ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ hsep hDD hk
    he hineq

/-- THE SIX LIMITS ALONG A SCHEDULE OF TWO LOOPS. For SU(2) in the fundamental representation
with `c_R = 4`, along every faithful schedule of two loops with first coupling at least twice
the slope of one loop and corrections at least minus that slope tending to zero:
`TwoPointStepsBeyondReach` and `StressTwoLimitsAtSmallSupports` give
`StressThreePointLimits`. -/
theorem su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop
    (F_sc : FaithfulGaugeCarrier G₂ 2) (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h2 : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ))
    (h3 : StressTwoLimitsAtSmallSupports F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    StressThreePointLimits F_sc ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / (11 / (24 * π ^ 2) * 4) := by
    rw [hcR, one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact su2_stressThreePointLimits_of_steps_and_small_supports F_sc hplaq hℓ K h1 h2 h3

end

end Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
