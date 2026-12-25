/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClassWithTheTwoRowsTheCarriesRead4D

/-!
# Floors of the reflected pairs on every base tower with a free off-diagonal stress factor

Namespace `Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The floors of the pair of the pseudoscalar field and of the pair of the component `(0, 1)` of
the stress field of SU(2) from their carries (root 2530), the weld of the floors of the tuned
tower with a free off-diagonal stress factor and a lower bound of it (root 846 and the module
`Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D`), the raw fields of the two tags on a
base tower and the four-kind rows on it (roots 2566 and 2576).

## What it holds

1. `su2_tunedTower_floors_of_carries_offDiag`: conjuncts 41 and 42 for the tuned tower of
   root 846 with ANY off-diagonal stress factor `z_off` that has a positive lower bound
   `z_lo`, from the two carries of root 2530. Root 2530 holds this at the factor `1`. The
   floor of the stress pair is `z_lo²` times the floor at the factor `1`.
2. `offDiagTunedTower`: the reference tower, the tuned tower with the diagonal stress factor
   `1`, the off-diagonal stress factor `z_off`, the trace mixing `0` and no word subtraction.
3. `su2_fourKindRows_floors_of_carries_on_base_offDiag`: conjuncts 41 and 42 for the
   four-kind rows on EVERY base tower `T` with the pseudoscalar multiplier `a_m⁻⁴` and the
   off-diagonal stress multiplier `z_off m * β_m * a_m⁻⁴`. Root 2576 holds this at the factor
   `1`. No other row of `T` is read.

## Why the factor is free

Member 6 of conjunct 43 of the tower statement is an identity with no free constant between
the component `(0, ν)` of the stress channel and the generator of the translations: it fixes
the size of the off-diagonal multiplier. By a count on Wilson's weight (`β = 2 / g²`, the
generator `(β / 2) Θ`, the off-diagonal component of the lattice field `(a⁴ / 4d) Θ` to the
second order) that size is `2d` times `β_m a_m⁻⁴` to the leading order, which is `4` for
SU(2), and not `1` (`hand_20261210b/proofplan_1219/hb/tower_1224/CLAUSES.md` section 24,
point 7; a count, not a statement of the kernel). The floors need only a lower bound of the
factor.

## What it does not hold

No end theorem and no statement of the tower beyond conjuncts 41 and 42. The carries are
hypotheses; no statement of the library holds them. The statements of the tower that read a
diagonal and an off-diagonal stress component together are not touched here (section 24 of
the same page).

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems): its conjuncts 41 and 42 at a tower whose off-diagonal stress multiplier is not
fixed at one size.
-/

set_option autoImplicit false

namespace Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D

noncomputable section

section TunedTower

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D (cubeBump_integral_re_pos)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D (TimePositiveSchwartz4D)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField plaqDualPseudoscalarField_shift
    plaqStressTensorField_shift)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq natAbs_le_infNorm normSq_le)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (exists_coord_eq_infNorm abs_coord_eq_infNorm)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq abs_floor_sub_floor_sub_lt)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
  (su2_pseudoscalar_pair_neg su2_offdiag_pair_cone)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
  (canonicalReflWired_threeFloor_obs_and_zero_mean)
open Aperanton.ClayCompleteJaffeWittenTarget4D
  (latticeMixedSchwinger DisplacedPlaqMonomial4D ClosedLoopPoly4D)
open Aperanton.MultiChannelWightmanAndEMT4D (embedTag4D)
open Aperanton.RescaledOffDiagShellBound4D (centredShiftScale)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D (kroneckerThetaSign)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
  (freeBaseRenorm4D tunedHypercubicReflWiredTower4D)
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
  (tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D)
open scoped Real
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The tuned tower with a free off-diagonal stress factor -/

/-- **CONJUNCTS 41 AND 42 FOR THE TUNED TOWER WITH A FREE OFF-DIAGONAL STRESS FACTOR, FROM THE
TWO CARRIES, SU(2).** Along a two-loop schedule with positive couplings, for every
off-diagonal stress factor `z_off` with a positive lower bound `z_lo`: if the pair of the
pseudoscalar field and the pair of the component `(0, 1)` of the stress field have the carry
`PairCarry` with positive factors (the second at the gaps in the cone), there are two
time-positive test functions and two positive numbers with which the floors of the reflected
two-point functions of the two centred fields hold at all large rungs, for the tuned tower
with the stress multiplier `z_off m * β_m * a_m⁻⁴`, the exponents `canonicalReflWiredPUV` and
the signs `kroneckerThetaSign higherEmbed`. The floor of the stress pair is `z_lo²` times
the floor of the pair `β_m² a_m⁻⁸ ⟨T₀₁ T₀₁⟩`. -/
theorem su2_tunedTower_floors_of_carries_offDiag (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (F_faith : FaithfulGaugeCarrier G₂ d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ z_diag z_off z_tr : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G₂ L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    {Higher : Type} (higherEmbed : (Σ h : Higher, Fin (4 ^ (fun _ : Higher ↦ 0) h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule G₂ L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G₂ L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule G₂ L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G₂ L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (B_0mp B_st : TimePositiveSchwartz4D) (c_0mp c_st : ℝ),
      let a_lat := twoLoopSpacing ℓ_conf M₁
      let β_G := twoLoopBetaSchedule G₂ L β_cross δβ
      let b_tuned := tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos
        (fun m ↦ lt_of_lt_of_le hz_lo (hzo_lo m))
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_tuned
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
      let θ_sign := kroneckerThetaSign higherEmbed
      0 < c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ∧
      0 < c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
        c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ≤
          θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
                B_0mp.hf_bdd B_0mp.hf_pos).1).re) ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
        c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ≤
          θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
                B_st.hf_bdd B_st.hf_pos).1).re) := by
  obtain ⟨B0, c0, hc0, hf0⟩ := su2_pseudoscalar_floor_of_carry L F_sc hplaq hchi hℓ M₁ K
    (twoLoopBetaSchedule G₂ L β_cross δβ) hθ₀ h0
  obtain ⟨B1, c1, hc1, hf1⟩ := su2_offdiag_floor_of_carry L F_sc hplaq hchi hℓ M₁ K
    (twoLoopBetaSchedule G₂ L β_cross δβ) hθ₁ h1
  refine ⟨B0, B1, c0, z_lo ^ 2 * c1, ?_⟩
  refine tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D F_sc L F_faith hplaq
    hℓ hz_lo hc0 (mul_pos (pow_pos hz_lo 2) hc1) M₁ β_cross δβ
    (twoLoopBetaSchedule G₂ L β_cross δβ) z_diag z_off z_tr K polySub hβ_pos hzd_pos hzo_lo
    higherEmbed B0 B1 ?_ ?_
  · filter_upwards [hf0] with m hm x hx
    have h := hm x hx
    rw [hplaq, hchi, mul_neg]
    exact h
  · filter_upwards [hf1] with m hm x hx
    have h := hm x hx
    rw [hplaq, hchi, mul_assoc (z_lo ^ 2), mul_assoc (z_lo ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hz_lo 2).le
    rw [mul_neg]
    exact h

end TunedTower

section BaseTower

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (idcRawField_pseudoscalar_congr idcRawField_stress_offDiag_congr)

/-! ## Section 2. Conjuncts 41 and 42 on every base tower with a free off-diagonal factor -/

/-- **The reference tower with a free off-diagonal factor**: the tuned tower of root 846 on the
spacing and the couplings of a two-loop schedule with the diagonal stress factor `1`, the
off-diagonal stress factor `z_off`, the trace mixing `0` and no word subtraction. Its
pseudoscalar multiplier is `a_m⁻⁴` and its off-diagonal stress multiplier is
`z_off m * β_m * a_m⁻⁴`. -/
abbrev offDiagTunedTower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ z_off : ℕ → ℝ)
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m) :
    CurvatureRenormTower4D :=
  tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
    (twoLoopBetaSchedule G L β_cross δβ) (fun _ ↦ 1) z_off (fun _ ↦ 0) (fun _ _ ↦ [])
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos (fun _ ↦ one_pos)
    (fun m ↦ lt_of_lt_of_le hz_lo (hzo_lo m))

/-- **CONJUNCTS 41 AND 42 FOR THE FOUR-KIND ROWS ON EVERY BASE TOWER WITH A FREE OFF-DIAGONAL
STRESS FACTOR, FROM THE TWO CARRIES, SU(2).** Along a two-loop schedule with positive
couplings, for every off-diagonal stress factor `z_off` with a positive lower bound `z_lo`
and EVERY tower `T` with the pseudoscalar multiplier `a_m⁻⁴` and the off-diagonal stress
multiplier `z_off m * β_m * a_m⁻⁴`,
and every exponents `p'` with the value `4` at the pseudoscalar tag and at the stress tag
`(0, 1)`: if the pair of the pseudoscalar field and the pair of the component `(0, 1)` of the
stress field have the carry `PairCarry` with positive factors (the second at the gaps in the
cone), there are two time-positive test functions and two positive numbers with which the
floors of the reflected two-point functions of the two centred fields hold at all large
rungs, for the tower with four-kind rows on `T`, the exponents `p'` and the signs
`kroneckerThetaSign nonTagBijectiveEmbed`. No other row of `T` is read. -/
theorem su2_fourKindRows_floors_of_carries_on_base_offDiag
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ ζs ζp ζT ζW z_off : ℕ → ℝ) (K : ℕ → ℕ) (T : CurvatureRenormTower4D)
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hW : ∀ m : ℕ, 0 < ζW m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hT0 : ∀ m : ℕ, T.Z_0mp m = (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (hT1 : ∀ m : ℕ, T.Z_2pp_off m =
      z_off m * twoLoopBetaSchedule SU2Group L β_cross δβ m *
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (p' : FullChannelIdx4D → ℕ)
    (hp0 : p' (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p' (embedTag4D (.stress2pp 0 1)) = 4)
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (B_0mp B_st : TimePositiveSchwartz4D) (c_0mp c_st : ℝ),
      let a_lat := twoLoopSpacing ℓ_conf M₁
      let β_G := twoLoopBetaSchedule SU2Group L β_cross δβ
      let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
      let b_fk := withFourKindRows T a_lat ζs ζp ζT ζW ha_pos hW
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_fk
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p'
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
      0 < c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ∧
      0 < c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (p' (embedTag4D .pseudoscalar0mp)))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
        c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ≤
          θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
                B_0mp.hf_bdd B_0mp.hf_pos).1).re) ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (p' (embedTag4D (.stress2pp 0 1))))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
        c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ≤
          θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
                B_st.hf_bdd B_st.hf_pos).1).re) := by
  obtain ⟨B0, B1, c0, c1, h⟩ := su2_tunedTower_floors_of_carries_offDiag L F_sc F_faith hplaq
    hchi hℓ M₁ β_cross δβ (fun _ ↦ 1) z_off (fun _ ↦ 0) K (fun _ _ ↦ []) hβ_pos
    (fun _ ↦ one_pos) hz_lo hzo_lo nonTagBijectiveEmbed hθ₀ hθ₁ h0 h1
  refine ⟨B0, B1, c0, c1, ?_⟩
  intro a_lat β_G ha_pos b_fk base_rl ψ_sc θ_sign
  obtain ⟨hq0, hq1, hf0, hf1⟩ := h
  have hfk : ∀ (α : FullChannelIdx4D), (∀ i j k l : Fin 4, α ≠ Sum.inl (.curvQuad i j k l)) →
      ∀ m : ℕ, ψ_sc α m = idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p' α m :=
    fun α hα m ↦ idcRawField_withCurvatureRows L F_faith ℓ_conf M₁ β_cross δβ K T
      (fourKindZ a_lat ζW) (fun i j k l m ↦ fourKindZ_pos ha_pos hW i j k l m)
      (fourKindMix a_lat ζs ζp ζT ζW) p' p' α hα rfl m
  refine ⟨hq0, hq1, ?_, ?_⟩
  · filter_upwards [hf0,
      Filter.eventually_ge_atTop (idcSwitchLevel T (embedTag4D .pseudoscalar0mp)),
      Filter.eventually_ge_atTop
        (idcSwitchLevel (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo)
          (embedTag4D .pseudoscalar0mp))] with m hm hs1 hs2
    intro M_m a_m φ_m
    have hc : canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) = 4 := rfl
    have hψ : ψ_sc (embedTag4D .pseudoscalar0mp) m =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo))
          canonicalReflWiredPUV
          (embedTag4D .pseudoscalar0mp) m :=
      (hfk (embedTag4D .pseudoscalar0mp) (fun i j k l h ↦ by cases Sum.inl.inj h) m).trans
        (idcRawField_pseudoscalar_congr L F_faith ℓ_conf M₁ β_cross δβ K T
          (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo) p'
          canonicalReflWiredPUV hs1 hs2
          (hp0.trans hc.symm) (hT0 m))
    have hφ : φ_m = centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
        (β_G m) (cube4 M_m)
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo))
          canonicalReflWiredPUV
          (embedTag4D .pseudoscalar0mp) m) := by
      change centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (p' (embedTag4D .pseudoscalar0mp)))
        (β_G m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m) = _
      rw [hψ, hp0, hc]
    rw [hφ]
    exact hm
  · filter_upwards [hf1,
      Filter.eventually_ge_atTop (idcSwitchLevel T (embedTag4D (.stress2pp 0 1))),
      Filter.eventually_ge_atTop
        (idcSwitchLevel (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo)
          (embedTag4D (.stress2pp 0 1)))] with m hm hs1 hs2
    intro M_m a_m φ_m
    have hc : canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) = 4 := rfl
    have hZ : T.Z_2pp_off m =
        (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo).Z_2pp_off m :=
      hT1 m
    have hψ : ψ_sc (embedTag4D (.stress2pp 0 1)) m =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo))
          canonicalReflWiredPUV
          (embedTag4D (.stress2pp 0 1)) m :=
      (hfk (embedTag4D (.stress2pp 0 1)) (fun i j k l h ↦ by cases Sum.inl.inj h) m).trans
        (idcRawField_stress_offDiag_congr L F_faith ℓ_conf M₁ β_cross δβ K T
          (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo) p'
          canonicalReflWiredPUV 0 1
          (by decide) hs1 hs2 (hp1.trans hc.symm) hZ)
    have hφ : φ_m = centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        (β_G m) (cube4 M_m)
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (offDiagTunedTower L hℓ M₁ β_cross δβ z_off hβ_pos hz_lo hzo_lo))
          canonicalReflWiredPUV
          (embedTag4D (.stress2pp 0 1)) m) := by
      change centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (p' (embedTag4D (.stress2pp 0 1))))
        (β_G m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m) = _
      rw [hψ, hp1, hc]
    rw [hφ]
    exact hm

end BaseTower

end

end Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
