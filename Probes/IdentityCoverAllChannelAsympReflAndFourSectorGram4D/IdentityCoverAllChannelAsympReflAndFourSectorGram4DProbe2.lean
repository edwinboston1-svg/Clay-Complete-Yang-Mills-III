import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DProbe2

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D Aperanton.OffDiagOSWightmanWeld4D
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
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

noncomputable section

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder (the four of the landing and the five written this day), with the four rows that
-- carry hypotheses on the measure kept WHOLE at the kernel's SU(2) (`SU2Group` with
-- `su2IsCompactConnectedSimpleLieGroup`).

-- The unbent copy of `Forged1`. The control hands `0 = 0` for `hk : k ≠ 0` at `k = 0`; the
-- unbent copy is a statement with the FALSE hypothesis `0 ≠ 0`, and its conclusion (the loop
-- displacement of the lollipop walk is zero) holds for every pair of directions.
theorem unbent_forged1 (hk : (0 : Fin 4) ≠ 0) :
    netLoopDisp4D (lollipopSteps 0 1) = 0 :=
  (latticeCurvQuadRaw_electricMagnetic_cellRefl0 (N := cube4 4) su2FundRep
    (j := 1) (k := 0) (l := 1) one_ne_zero hk one_ne_zero).1

-- The unbent copy of `Forged2`. At the control's point (`a = 1`, `r_loc = 1`, `δ_supp = 1/2`)
-- the row's own margin `2 ≤ 1/2` is FALSE; the field and the test function are zero, so the
-- conclusion holds there whatever the margin.
theorem unbent_forged2 (h_low : ((1 + 1 : ℕ) : ℝ) * 1 ≤ 1 / 2) :
    0 ≤ (∑ σ : Site4D (cube4 8), ∑ τ : Site4D (cube4 8),
          ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 8)
            (fun _ ↦ (0 : ℝ) * 0) *
            ((cellCoeff (cube4 8) 1 0 σ).re * (cellCoeff (cube4 8) 1 0 τ).re)) +
        (∑ σ : Site4D (cube4 8), ∑ τ : Site4D (cube4 8),
          ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 8)
            (fun _ ↦ (0 : ℝ) * 0) *
            ((cellCoeff (cube4 8) 1 0 σ).im * (cellCoeff (cube4 8) 1 0 τ).im)) :=
  (bare_positiveHalf_reflection_positivity_and_lip_shift_bound (G := SU2Group)).2.1
    8 4 rfl (Nat.succ_pos 3)
    su2GaugeCarrier.continuous_wilsonPlaq
    su2GaugeCarrier.wilsonPlaq_conj
    su2GaugeCarrier.wilsonPlaq_inv
    0 1 zero_lt_one
    (fun _ _ ↦ 0) 1
    (fun _ ↦ continuous_const)
    (fun _ _ _ _ ↦ rfl)
    1 (1 / 2) zero_lt_one one_half_pos
    0
    (fun _ h ↦ False.elim (h rfl))
    (fun _ h ↦ False.elim (h rfl))
    h_low
    (by norm_num)

-- The unbent copy of `Forged3` (the rank `2 ≤ n` as the row asks it). The conclusion kept by
-- the control, invariance of the quadrupole under complex conjugation, holds at every rank.
theorem unbent_forged3 (n : ℕ) (hn : 2 ≤ n) :
    ∀ U : Link4D (cube4 2) → SUNGroup n,
      sunCurvQuadQuadrupoleObs n 2 (fun e ↦ sunChargeConj (U e)) =
        sunCurvQuadQuadrupoleObs n 2 U :=
  (sun_allCoupling_fourSector_strict_gram_dominance n hn 2 (le_refl 2) 0).1

-- The unbent copy of `Forged4` (the remainder bound tends to zero, as the row asks it). At the
-- control's point the bound is the constant 1, so this hypothesis is FALSE there.
theorem unbent_forged4
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hM_shell : ∀ (n : ℕ) (_αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) n
          (fun _ _ _ ↦ (1 : ℝ)) y| ≤ 1)
    (hrem_shell : ∀ (n : ℕ) (_αs : Fin n → FullChannelIdx4D) (k : Fin n) {δ : ℝ}, 0 < δ →
      ¬ (∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (-1) 0 (fun _ : Site4D (cube4 (N_lat m)) ↦
          fun _ : Link4D (cube4 (N_lat m)) → SU2Group ↦ (1 : ℝ)) = 0) →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) n
          (hybridReflRemSlot (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin n ↦ (0 : Fin 4 → ℤ))
            (fun _ : Fin n ↦ fun _ _ ↦ (1 : ℝ)) k) y| ≤ 1)
    (αs : Fin 1 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 1)
    (h_zero : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) 1
          (fun _ ↦ cellRefl0SymPartner (-1) (fun _ _ ↦ (1 : ℝ))) F_s.1 -
        latticeMixedSchwinger su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) 1
          (fun _ _ _ ↦ (1 : ℝ)) F_s.1)
      atTop (𝓝 0) :=
  hrefl_sc_asymp_of_shift_and_rem_shell_decay N_lat a_lat (fun _ ↦ 0) ha_pos ha_zero hIR
    su2GaugeCarrier.continuous_wilsonPlaq
    (fun _ _ _ _ ↦ 1) (fun _ _ _ ↦ continuous_const)
    (fun _ ↦ -1) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1) hM_shell
    (fun _ _ _ _ _ ↦ 1)
    (fun _ _ _ {_} _ _ ↦ h_zero)
    hrem_shell 1 αs F_s

-- The unbent copy of `Forged5` and of `Forged6`: `IC-R1d` kept WHOLE at the kernel's SU(2).
-- Its hypotheses on the measure are the shell bound `hM_shell` of the mixed correlations and
-- the shell bound `hrem_shell` of the hybrid remainders by a sequence that tends to zero.
theorem unbent_forged5_6
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : SU2Group → ℝ} (hs : Continuous s)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ)
    (hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ α m x))
    (θ_sign : FullChannelIdx4D → ℝ)
    (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (ε_rem : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → Fin n → ℝ → ℕ → ℝ)
    (hrem_zero : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) {δ : ℝ}, 0 < δ →
      ¬ (∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (θ_sign (αs k)) (v_refl (αs k)) (φ (αs k) m) = 0) →
      Tendsto (ε_rem n αs k δ) atTop (𝓝 0))
    (hrem_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) {δ : ℝ}, 0 < δ →
      ¬ (∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (θ_sign (αs k)) (v_refl (αs k)) (φ (αs k) m) = 0) →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (hybridReflRemSlot (fun i ↦ θ_sign (αs i)) (fun i ↦ v_refl (αs i))
            (fun i ↦ φ (αs i) m) k) y| ≤ ε_rem n αs k δ m)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) F_s.1)
      atTop (𝓝 0) :=
  hrefl_sc_asymp_of_shift_and_rem_shell_decay N_lat a_lat β_lat ha_pos ha_zero hIR hs φ hφ_cont
    θ_sign v_refl M_shell hM_shell ε_rem hrem_zero hrem_shell n αs F_s

-- The unbent copy of `Forged7`: `IC-R2d` kept WHOLE at the kernel's SU(2): the module's
-- "minimal" bundle gives the "unified minimal" bundle of its import. The bundle is not proved.
theorem unbent_forged7
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hall : Layer3BIdentityCoverAllChanReflMinimalHyp F_sc su2IsCompactConnectedSimpleLieGroup
      F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverUnifiedMinimalHyp F_sc su2IsCompactConnectedSimpleLieGroup F_faith
      ℓ_conf M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal :=
  unifiedMinimal_of_allChanReflMinimal F_sc su2IsCompactConnectedSimpleLieGroup F_faith hplaq hℓ
    M₁ β_cross δβ β_sc K ν₀ hK_top hC₀ S hlaws ho4 hreal hall

-- The unbent copy of `Forged8`: `IC-R4b`, the module's row that ends at
-- `GroundedYangMills4D` and at a Clay-complete structure with three further conclusions, kept
-- WHOLE at the kernel's SU(2). Its three hypotheses on the measure are the cold boxes of the
-- schedule, the Layer-2A bundle and the module's "minimal" bundle at the lattice limit; none
-- of them is proved.
theorem unbent_forged8
    (F_sc : FaithfulGaugeCarrier SU2Group su2IsCompactConnectedSimpleLieGroup.repDim)
    (hplaq : F_sc.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU2Group F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hall : Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp
      su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith)) ∧
    ∃ Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup,
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) :=
  clayComplete4D_of_simplyConnected_allChanReflMinimal su2IsCompactConnectedSimpleLieGroup F_sc
    hplaq hcR hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span @hall

-- The unbent copy of `Forged9`: `IC-R4a`, the row that ends at the Clay-complete structures
-- from the module's "cluster-free" bundle, kept WHOLE at the kernel's SU(2).
theorem unbent_forged9
    (F_sc : FaithfulGaugeCarrier SU2Group su2IsCompactConnectedSimpleLieGroup.repDim)
    (hplaq : F_sc.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU2Group F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hall : Layer3BIdentityCoverAllChanReflClusterFreeAtLatticeLimitHyp
      su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith) :=
  j2_fourLayer_clayComplete4D_of_simplyConnected_allChanReflClusterFree (M₀ := M₀)
    su2IsCompactConnectedSimpleLieGroup F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span @hall

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_6
#print axioms unbent_forged7
#print axioms unbent_forged8
#print axioms unbent_forged9

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DProbe2
