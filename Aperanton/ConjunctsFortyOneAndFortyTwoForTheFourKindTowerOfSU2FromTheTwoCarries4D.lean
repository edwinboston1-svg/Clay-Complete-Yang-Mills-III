/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LawsOfTheTowerWithFourKindsAtTheClassWithGrowthAtABaseExponent4D
import Aperanton.FloorsOfTheReflectedPairsOfThePseudoscalarAndStressFieldsOfSU2FromACarry4D

/-!
# Conjuncts 41 and 42 for the four-kind tower of SU(2) from the two carries

Namespace `Aperanton.FourKindTowerPseudoscalarAndStressFloors4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The raw fields `idcRawField` of the centred tower `freeBaseRenorm4D`, the tower with replaced
curvature rows `withCurvatureRows` and the tower with four kinds `withFourKindRows` (root
2553), the exponents `withCurvExponent` (the set 1224wv), and the floors of conjuncts 41 and
42 of the tower statement for the tuned tower from two carries (root 2530).

## What it proves

* `idcRawField_withCurvatureRows`: THE RAW FIELD OF A CHANNEL THAT IS NOT A CURVATURE TAG DOES
  NOT READ THE CURVATURE ROWS: at such a channel the raw field of the centred tower with
  replaced curvature rows, at exponents that agree at the channel, is the raw field of the
  centred tower itself, at every level.
* `su2_fourKindTower_floors_of_carries`: CONJUNCTS 41 AND 42 FOR THE TOWER WITH FOUR KINDS OF
  SU(2). Along a two-loop schedule with positive couplings, for the tower with four-kind rows
  on the tuned tower with the stress multiplier `β_m a_m⁻⁴`, at the exponents
  `withCurvExponent canonicalReflWiredPUV q` for any `q` and the signs
  `kroneckerThetaSign nonTagBijectiveEmbed`: IF the pair of the pseudoscalar field and the pair
  of the component `(0, 1)` of the stress field have the carry `PairCarry` with positive
  factors (the second at the gaps in the cone), THEN there are two time-positive test
  functions and two positive numbers with which the floors of the reflected two-point
  functions of the two centred fields hold at all large rungs.

## Why

Root 2530 gives these floors for the tuned tower at the exponents `canonicalReflWiredPUV`. The
tower statement at a base exponent (root 2561) is to be read at the tower with four kinds
with its curvature tags at another exponent; the two channels of conjuncts 41 and 42 are not
curvature tags, so their fields are the fields of the tuned tower.

## The controls

`idcRawField_withCurvatureRows` takes the hypothesis that the channel is not a curvature tag;
at a curvature tag the raw fields differ by the rows (root 2554). The factors `ζs`, `ζp`,
`ζT`, `ζW` and the exponent `q` do not enter the two floors.

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems, retyped): its conjuncts 41 and 42 for the tower with four kinds, FROM the two
carries of root 2530. The carries are held by no statement of the library. It concludes no
clause of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.FourKindTowerPseudoscalarAndStressFloors4D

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

noncomputable section

/-! ## Section 1: the raw field of a channel that is not a curvature tag -/

/-- **THE RAW FIELD OF A CHANNEL THAT IS NOT A CURVATURE TAG DOES NOT READ THE CURVATURE ROWS.**
At a channel `α` that is not a curvature tag, the raw field of the centred tower on the tower
with replaced curvature rows, at exponents `p'` with `p' α = p α`, is the raw field of the
centred tower on the tower itself at the exponents `p`, at every level. -/
theorem idcRawField_withCurvatureRows
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D)
    (Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ)
    (hZ : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z i j k l m)
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (p p' : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D)
    (hα : ∀ i j k l : Fin 4, α ≠ Sum.inl (.curvQuad i j k l)) (hp : p' α = p α) (m : ℕ) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withCurvatureRows T Z hZ M)) p' α m =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p α m := by
  have hrlA := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) (withCurvatureRows T Z hZ M)
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hrlB := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) T
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hsw : idcSwitchLevel
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withCurvatureRows T Z hZ M)) α =
      idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) α := by
    have e1 : idcSwitchLevel
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withCurvatureRows T Z hZ M)) α =
        idcSwitchLevel (withCurvatureRows T Z hZ M) α := hrlA.2.2.1 α
    have e2 : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) α =
        idcSwitchLevel T α := hrlB.2.2.1 α
    have e3 : idcSwitchLevel (withCurvatureRows T Z hZ M) α = idcSwitchLevel T α := rfl
    exact e1.trans (e3.trans e2.symm)
  have hmA : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ)
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withCurvatureRows T Z hZ M)) =
      freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withCurvatureRows T Z hZ M) := hrlA.1
  have hmB : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) =
      freeBaseRenorm4D L F_faith M₁ β_cross δβ K T := hrlB.1
  funext x U
  have hobs : latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K (withCurvatureRows T Z hZ M)) α m x U =
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) α m x U :=
    latticeChannelObs4D_freeBase_withCurvatureRows L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) _ T Z hZ M α hα m x U
  unfold idcRawField
  rw [hsw, hp, hmA, hmB, hobs]

/-! ## Section 2: conjuncts 41 and 42 for the tower with four-kind rows -/

/-- **CONJUNCTS 41 AND 42 FOR THE TOWER WITH FOUR KINDS FROM THE TWO CARRIES, SU(2).** Along a
two-loop schedule with positive couplings: if the pair of the pseudoscalar field and the pair
of the component `(0, 1)` of the stress field have the carry `PairCarry` with positive factors
(the second at the gaps in the cone), there are two time-positive test functions and two
positive numbers with which the floors of the reflected two-point functions of the two
centred fields hold at all large rungs, for the tower with four-kind rows on the tuned tower
with the stress multiplier `β_m a_m⁻⁴`, the exponents `canonicalReflWiredPUV` with the
curvature tags set to `q`, and the signs `kroneckerThetaSign nonTagBijectiveEmbed`. -/
theorem su2_fourKindTower_floors_of_carries (L : IsCompactConnectedSimpleLieGroup SU2Group)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ z_diag z_tr ζs ζp ζT ζW : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hW : ∀ m : ℕ, 0 < ζW m) (q : ℕ)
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
      let b_tuned := tunedHypercubicReflWiredTower4D a_lat β_G z_diag (fun _ ↦ 1) z_tr polySub
        ha_pos hβ_pos hzd_pos (fun _ ↦ one_pos)
      let b_fk := withFourKindRows b_tuned a_lat ζs ζp ζT ζW ha_pos hW
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_fk
      let p' := withCurvExponent canonicalReflWiredPUV q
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
  obtain ⟨B0, B1, c0, c1, h⟩ := su2_tunedTower_floors_of_carries L F_sc F_faith hplaq hchi hℓ
    M₁ β_cross δβ z_diag z_tr K polySub hβ_pos hzd_pos nonTagBijectiveEmbed hθ₀ hθ₁ h0 h1
  refine ⟨B0, B1, c0, c1, ?_⟩
  intro a_lat β_G ha_pos b_tuned b_fk base_rl p' ψ_sc θ_sign
  obtain ⟨hp0, hp1, hf0, hf1⟩ := h
  have hraw : ∀ (α : FullChannelIdx4D), (∀ i j k l : Fin 4, α ≠ Sum.inl (.curvQuad i j k l)) →
      p' α = canonicalReflWiredPUV α → ∀ m : ℕ,
      ψ_sc α m = idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_tuned) canonicalReflWiredPUV α m :=
    fun α hα hp m ↦ idcRawField_withCurvatureRows L F_faith ℓ_conf M₁ β_cross δβ K b_tuned
      (fourKindZ a_lat ζW) (fun i j k l m ↦ fourKindZ_pos ha_pos hW i j k l m)
      (fourKindMix a_lat ζs ζp ζT ζW) canonicalReflWiredPUV p' α hα hp m
  refine ⟨hp0, hp1, ?_, ?_⟩
  · filter_upwards [hf0] with m hm
    intro M_m a_m φ_m
    have hφ : φ_m = centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
        (β_G m) (cube4 M_m)
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_tuned) canonicalReflWiredPUV
          (embedTag4D .pseudoscalar0mp) m) :=
      congrArg (fun ψ ↦ centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
        (β_G m) (cube4 M_m) ψ)
        (hraw (embedTag4D .pseudoscalar0mp) (fun i j k l h ↦ by cases Sum.inl.inj h) rfl m)
    rw [hφ]
    exact hm
  · filter_upwards [hf1] with m hm
    intro M_m a_m φ_m
    have hφ : φ_m = centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        (β_G m) (cube4 M_m)
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_tuned) canonicalReflWiredPUV
          (embedTag4D (.stress2pp 0 1)) m) :=
      congrArg (fun ψ ↦ centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        (β_G m) (cube4 M_m) ψ)
        (hraw (embedTag4D (.stress2pp 0 1)) (fun i j k l h ↦ by cases Sum.inl.inj h) rfl m)
    rw [hφ]
    exact hm

end

end Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
