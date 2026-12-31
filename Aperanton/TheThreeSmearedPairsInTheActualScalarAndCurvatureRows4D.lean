/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D

/-!
# The three smeared pairings in the scalar and curvature rows

After each actual switch, centering removes the power used to encode
the field. At the two difference tags it also cancels the additive
means. Preserve the off-diagonal factor outside the integral.
-/

namespace Aperanton.TheThreeSmearedPairsInTheActualScalarAndCurvatureRows4D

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
open scoped InnerProductSpace
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.RowsOfTheFourKindTowerAtTheDifferenceTags4D
open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.ScalarLoopRows4D
open Aperanton.SimpleLieKillingCasimir4D (killingRatio)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (diffPair su2_curvDiff_eq su2_curvDiff_mean_zero)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (pseudoPair stressPair)
open Aperanton.OneFixedSmearingOfTheThreeWilsonContractions4D (smear test weight test_laws)
open Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D (persistent)
open Aperanton.FiniteHaarTestsBeyondTheNewWilsonWindow4D (expect_bound)
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D (field)
open Aperanton.WilsonPairRetentionAtEveryCoveredEndpoint4D (pair factor)
open Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D (physical)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful
local notation "Lcarrier" => su2IsCompactConnectedSimpleLieGroup.carrier
local notation "bs" => twoLoopBetaSchedule SU2Group L₂

/-- The integral computation for the scaled pair from the third-floor
module, with no pointwise hypothesis on the sign. -/
theorem reflected_integral
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (a S : ℝ)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hF_im : ∀ x : SpacetimeN 2, (F x).im = 0) :
    (-1 : ℝ) * (latticeMixedSchwinger s β (cube4 M) a 2
        ![fun y W ↦ S * ψ y W, fun y W ↦ S * ψ y W] F).re =
      (∫ x : SpacetimeN 2,
        (S ^ 2 * (-ymExpect4D G s β (cube4 M)
          (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
            ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U))) * (F x).re) := by
  let φs : Fin 2 → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ :=
    ![fun y W ↦ S * ψ y W, fun y W ↦ S * ψ y W]
  have hcorr : ∀ x : SpacetimeN 2,
      -(latticeMixedSiteCorr s β (cube4 M) a 2 φs x) =
      S ^ 2 * (-ymExpect4D G s β (cube4 M)
        (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
          ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U)) := fun x ↦ by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hφ0 : φs 0 = fun y W ↦ S * ψ y W := rfl
    have hφ1 : φs 1 = fun y W ↦ S * ψ y W := rfl
    have hfn : (fun U ↦ ∏ i : Fin 2, φs i (idxSite (cube4 M) (cellIdx a 2 x i)) U) =
        fun U ↦ S ^ 2 *
          (ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
            ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U) := funext fun _ ↦ by
      rw [Fin.prod_univ_two, hφ0, hφ1]; ring
    rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    ring
  change (-1 : ℝ) * (latticeMixedSchwinger s β (cube4 M) a 2 φs F).re = _
  rw [latticeMixedSchwinger_apply_siteCorr]
  have hfn : (fun x : SpacetimeN 2 ↦
        F x * ((latticeMixedSiteCorr s β (cube4 M) a 2 φs x : ℝ) : ℂ)) =
      fun x : SpacetimeN 2 ↦
        (((latticeMixedSiteCorr s β (cube4 M) a 2 φs x * (F x).re : ℝ)) : ℂ) := by
    funext x
    apply Complex.ext
    · simp [mul_comm]
    · simp [hF_im x]
  rw [hfn, integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hneg_eq : (-1 : ℝ) * (latticeMixedSiteCorr s β (cube4 M) a 2 φs x * (F x).re) =
      (-(latticeMixedSiteCorr s β (cube4 M) a 2 φs x)) * (F x).re := by ring
  rw [hneg_eq, hcorr x]

variable {ℓ : ℝ} {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}

def measured (o : Option Channel) (ζ z : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (m : ℕ) (y : Site4D (cube4 (twoLoopTorusSide M K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M K m)) → G₂) :=
  z m * factor o ζ β m * (twoLoopSpacing ℓ M m)⁻¹^4 * field o y U

theorem measured_smear (o : Option Channel) (ζ z : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (B : TimePositiveSchwartz4D) (m : ℕ) :
    let F := measured o ζ z ℓ M K β m
    (-1:ℝ) * (latticeMixedSchwinger (FaithfulGaugeCarrier.wilsonPlaq F₂) (β m)
      (cube4 (twoLoopTorusSide M K m)) (twoLoopSpacing ℓ M m) 2 ![F,F] (test B)).re =
        z m ^ 2 * smear B (pair o ζ ℓ M K β) m := by
  intro F
  have he : FaithfulGaugeCarrier.wilsonPlaq F₂ = χ :=
    su2_carrier_wilsonPlaq su2_carrier_faithful
  rw [he]
  unfold F measured
  rw [reflected_integral _ _ _ _ _ _ (test_laws B).2.1,smear,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rcases o with _|(_|_) <;>
    simp only [factor,field,mark,pair,physical,pseudoPair,stressPair,diffPair,weight] <;> ring

def direct (ℓ : ℝ) (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (α : FullChannelIdx4D) (m : ℕ) :=
  latticeChannelObs4D Lcarrier (FaithfulGaugeCarrier.rep F₂) (twoLoopTorusSide M K)
    (fun j ↦ rescaledCubeField Lcarrier
      (canonicalCubeScale (killingRatio L₂) (twoLoopSpacing ℓ M) j)
      (bs b e j) (cube4 (twoLoopTorusSide M K j)))
    (riemLoopCenteredRenormTower4D Lcarrier (FaithfulGaugeCarrier.rep F₂)
      (twoLoopTorusSide M K) (bs b e) T) α m

/- After the switch, the channel is the original observable minus its
actual Wilson expectation. Both the switch and the mean are retained. -/
set_option maxHeartbeats 1100000 in
-- Compare the expanded tower fields after both switch levels.
theorem centered (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D) :
    ∀ᶠ m in atTop, Continuous (direct ℓ M b e K T α m 0) ∧
      scaledChannel L₂ F₂ F₂ ℓ M b e K T p α m =
        fun y U ↦ direct ℓ M b e K T α m y U -
          ymExpect4D G₂ χ (bs b e m) (cube4 (twoLoopTorusSide M K m))
            (direct ℓ M b e K T α m 0) := by
  let base := freeBaseRenorm4D L₂ F₂ M b e K T
  have hrl := riemLoopCenteredRenormTower4D_laws Lcarrier (FaithfulGaugeCarrier.rep F₂)
    (twoLoopTorusSide M K) (bs b e) T
    (fun j ↦ rescaledCubeField Lcarrier
      (canonicalCubeScale (killingRatio L₂) (twoLoopSpacing ℓ M) j)
      (bs b e j) (cube4 (twoLoopTorusSide M K j)))
    (fun _ x ↦ (rescaledCubeField_cont_and_mean_zero Lcarrier _ _ _ x).1)
    (fun _ x ↦ (rescaledCubeField_cont_and_mean_zero Lcarrier _ _ _ x).2)
  filter_upwards [eventually_ge_atTop (idcSwitchLevel base α)] with m hm
  have hraw : idcRawField L₂ F₂ ℓ M b e K base (fun _ ↦ 0) α m = direct ℓ M b e K T α m := by
    funext y U
    unfold idcRawField
    rw [ite_eq_left hm,pow_zero,one_mul]
    dsimp only [base,freeBaseRenorm4D]
    rw [hrl.1]
    rfl
  constructor
  · rw [← hraw]
    exact (idcRawField_laws L₂ F₂ ℓ M b e K base (fun _ ↦ 0) α m).1 0
  have he : FaithfulGaugeCarrier.wilsonPlaq F₂ = χ :=
    su2_carrier_wilsonPlaq su2_carrier_faithful
  unfold scaledChannel
  rw [centredShiftScale_idcRawField_exponent_congr L₂ F₂ hℓ M b e K base p (fun _ ↦ 0)
    _ _ hm,hraw,he,pow_zero,one_mul]
  funext y U
  unfold centredShiftScale aff fieldMean
  simp only [one_mul]

theorem center_difference {N : ℕ} [NeZero N] (β A c : ℝ)
    (U V : Site4D (cube4 N) → (Link4D (cube4 N) → G₂) → ℝ)
    (hu : Continuous (U 0)) (hv : Continuous (V 0))
    (he : ∀ y W, U y W - V y W = A * (ivfsWeylCurvDiff su2FundRep y W - c)) :
    ∀ y W, (U y W - ymExpect4D G₂ χ β (cube4 N) (U 0)) -
      (V y W - ymExpect4D G₂ χ β (cube4 N) (V 0)) =
        A * ivfsWeylCurvDiff su2FundRep y W := by
  intro y W
  have hc := continuous_charPlaq G₂ su2FundRep
  have hD := Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D.continuous_diff
    (0 : Site4D (cube4 N))
  have hz := su2_curvDiff_mean_zero L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) β (0 : Site4D (cube4 N))
  have hm : ymExpect4D G₂ χ β (cube4 N) (U 0) - ymExpect4D G₂ χ β (cube4 N) (V 0) =
      A * (0-c) := by
    have h : (fun W ↦ U 0 W - V 0 W) =
        (fun W ↦ A * (ivfsWeylCurvDiff su2FundRep 0 W - c)) := funext (he 0)
    rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G₂ hc β (cube4 N) hu hv,
      h,Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G₂ hc β (cube4 N) hD continuous_const,
      hz,Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G₂ hc β (cube4 N) c]
  linear_combination he y W - hm

set_option maxHeartbeats 2400000 in
-- Evaluate all four tags and subtract the two curvature means before testing.
theorem read_rows (hℓ : 0 < ℓ) (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ)
    (zd zo zt : ℕ → ℝ) (R : RowData) (hd : ∀ m, 0 < zd m) (ho : ∀ m, 0 < zo m)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m, 0 < ζW m) (p : FullChannelIdx4D → ℕ) :
    let T := fourKindRowsOn (su2ScalarTower hℓ hcs zd zo zt R hd ho) hℓ M ζs ζp ζT ζW hW
    let F := scaledChannel L₂ F₂ F₂ ℓ M b e K T p
    ∀ᶠ m in atTop, F (embedTag4D .pseudoscalar0mp) m =
        measured (some .pseudo) ζW (fun _ ↦ 1) ℓ M K (bs b e) m ∧
      F (embedTag4D (.stress2pp 0 1)) m = measured (some .stress) ζW zo ℓ M K (bs b e) m ∧
      (fun y W ↦ F (embedTag4D (.curvQuad 0 1 2 3)) m y W -
        F (embedTag4D (.curvQuad 0 2 3 1)) m y W) =
          measured none ζW (fun _ ↦ 1) ℓ M K (bs b e) m := by
  intro T F
  have h := centered hℓ M b e K T p
  filter_upwards [h (embedTag4D .pseudoscalar0mp),h (embedTag4D (.stress2pp 0 1)),
    h (embedTag4D (.curvQuad 0 1 2 3)),h (embedTag4D (.curvQuad 0 2 3 1))] with m hp ht hu hv
  let N := twoLoopTorusSide M K m
  let a := twoLoopSpacing ℓ M m
  let β := bs b e m
  let D := direct ℓ M b e K T
  have h₀ : D (embedTag4D .pseudoscalar0mp) m =
      fun y W ↦ a⁻¹^4 * plaqDualPseudoscalarField χ y W := by
    rfl
  have h₁ : D (embedTag4D (.stress2pp 0 1)) m =
      fun y W ↦ zo m * β * a⁻¹^4 * plaqStressTensorField χ 0 1 y W := by
    funext y W
    have h01 : (0:Fin 4) ≠ 1 := by decide
    simp only [D,direct,latticeChannelObs4D,embedTag4D,Function.Embedding.inl_apply,
      h01,↓reduceIte,add_zero]
    rw [Aperanton.LatticeStressFieldDiagonalSignChanged4D.plaqStressTensorFieldCov_of_ne _ h01]
    rfl
  have h₂ : ∃ c, ∀ y W, D (embedTag4D (.curvQuad 0 1 2 3)) m y W -
      D (embedTag4D (.curvQuad 0 2 3 1)) m y W =
      a⁻¹^4 * ζW m * (ivfsWeylCurvDiff su2FundRep y W - c) := by
    refine ⟨fieldMean χ β (cube4 N) (latticeCurvQuadRaw su2FundRep 0 1 2 3) -
      fieldMean χ β (cube4 N) (latticeCurvQuadRaw su2FundRep 0 2 3 1),?_⟩
    intro y W
    have hh := curvQuad_channel_diff_withFourKindRows Lcarrier (FaithfulGaugeCarrier.rep F₂)
      (twoLoopTorusSide M K) (bs b e)
      (fun j ↦ rescaledCubeField Lcarrier
        (canonicalCubeScale (killingRatio L₂) (twoLoopSpacing ℓ M) j)
        (bs b e j) (cube4 (twoLoopTorusSide M K j)))
      (su2ScalarTower hℓ hcs zd zo zt R hd ho) (twoLoopSpacing ℓ M) ζs ζp ζT ζW
      (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 hW m y W
    refine hh.trans ?_
    change a⁻¹^4 * ζW m * ((latticeCurvQuadRaw su2FundRep 0 1 2 3 y W -
      fieldMean χ β (cube4 N) (latticeCurvQuadRaw su2FundRep 0 1 2 3)) -
      (latticeCurvQuadRaw su2FundRep 0 2 3 1 y W -
        fieldMean χ β (cube4 N) (latticeCurvQuadRaw su2FundRep 0 2 3 1))) = _
    unfold ivfsWeylCurvDiff
    ring
  unfold F
  refine ⟨?_,?_,?_⟩
  · rw [hp.2]
    change (fun y W ↦ D (embedTag4D .pseudoscalar0mp) m y W -
      ymExpect4D G₂ χ β (cube4 N) (D (embedTag4D .pseudoscalar0mp) m 0)) = _
    rw [h₀]
    funext y W
    have he : ymExpect4D G₂ χ β (cube4 N) (plaqDualPseudoscalarField χ 0) = 0 :=
      ymExpect4D_pseudoscalar_eq_zero su2GaugeCarrier β N 0
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,he,mul_zero,sub_zero]
    simp only [measured,factor,field,mark,one_mul]
    rfl
  · rw [ht.2]
    change (fun y W ↦ D (embedTag4D (.stress2pp 0 1)) m y W -
      ymExpect4D G₂ χ β (cube4 N) (D (embedTag4D (.stress2pp 0 1)) m 0)) = _
    rw [h₁]
    funext y W
    have he : ymExpect4D G₂ χ β (cube4 N) (plaqStressTensorField χ 0 1 0) = 0 :=
      ymExpect4D_stress_eq_zero su2GaugeCarrier β N 0 0 1
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,he,mul_zero,sub_zero]
    rfl
  · rw [hu.2,hv.2]
    obtain ⟨c,hc⟩ := h₂
    funext y W
    refine (center_difference β (a⁻¹^4 * ζW m) c _ _ hu.1 hv.1 hc y W).trans ?_
    simp only [measured,field,factor,one_mul]
    unfold a
    ring

theorem measured_floor (o : Option Channel) (ζ z : ℕ → ℝ) {l : ℝ}
    (hl : 0 < l) (hz : ∀ m, l ≤ z m)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ) (K : ℕ → ℕ)
    (B : TimePositiveSchwartz4D)
    (F : ∀ m, Site4D (cube4 (twoLoopTorusSide M K m)) →
      (Link4D (cube4 (twoLoopTorusSide M K m)) → G₂) → ℝ)
    (he : ∀ᶠ m in atTop, F m = measured o ζ z ℓ M K (bs b e) m)
    (hp : persistent B (pair o ζ ℓ M K (bs b e))) :
    ReflectedPairFloorHyp L₂ F₂ ℓ M b e K (-1) F := by
  obtain ⟨c,hc,hs⟩ := hp
  refine ⟨B.R,B.t₀,l^2*c,B.f,B.hR,B.ht₀,by positivity,B.hf_bdd,B.hf_pos,?_⟩
  filter_upwards [he,hs] with m hm hsm
  rw [hm]
  refine le_trans ?_ (measured_smear o ζ z ℓ M K _ B m).symm.le
  exact mul_le_mul (pow_le_pow_left₀ hl.le (hz m) 2) hsm hc.le (sq_nonneg _)

end
end Aperanton.TheThreeSmearedPairsInTheActualScalarAndCurvatureRows4D
