/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
import Aperanton.UVBrillingerCumulantAndGoodEventAF4D

/-!
# A single growing torus sequence and a single faithful carrier

The finite-size factor for K(m) = m already wins against every fixed power of the
cube-field normalization. The assembly below specializes ERF24–ERF27, retaining their
Wilson measures, matched couplings, scalar hypotheses, mixed limits and final target.
Only one chosen torus sequence and one chosen auxiliary faithful representation are used.
The longer proofs are adapted from the corresponding ERF declarations in the imported file.
-/

set_option autoImplicit false

namespace Aperanton.OnePhysicalTorusSequence4D

open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

noncomputable section
/-- Explicit control of the finite-size error at the diagonal exponent. -/
theorem diagonal_decay {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} [NeZero M] {c : ℝ} (hc : 0 < c)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
      (1 + |canonicalCubeScale c (twoLoopSpacing ℓ M) m|) ^ p) atTop (𝓝 0) := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let γ := -Real.log (17 / 20) / (M : ℝ)
  have hγ : 0 < γ := div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) hM
  let Z := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ M)
  let W := canonicalCubeScale c (twoLoopSpacing ℓ M)
  let a : ℝ := killingRatio L / c
  have ha : 0 < a := div_pos (killingRatio_pos L) hc
  have heq (m : ℕ) : W m = a * Z m := by
    unfold W a Z canonicalCubeScale
    field_simp [hc.ne', (killingRatio_pos L).ne']
  have hpow (m : ℕ) : Real.exp (-(γ * (M : ℝ) * (2 : ℝ) ^ m)) =
      (17 / 20 : ℝ) ^ (2 ^ m : ℕ) := by
    have harg : -(γ * (M : ℝ) * (2 : ℝ) ^ m) =
        ((2 ^ m : ℕ) : ℝ) * Real.log (17 / 20) := by
      unfold γ
      rw [div_mul_cancel₀ _ hM.ne']
      push_cast
      ring
    rw [harg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 17 / 20)]
  have hz (k : ℕ) : Tendsto (fun m : ℕ ↦ |Z m| ^ k * (17 / 20 : ℝ) ^ (2 ^ m : ℕ))
      atTop (𝓝 0) := by
    refine (exp_dyadic_beats_canonicalCubeScale_pow L hℓ hγ (M₀ := M) k).congr fun m ↦ ?_
    rw [hpow]
  have hw (k : ℕ) : Tendsto (fun m : ℕ ↦ |W m| ^ k * (17 / 20 : ℝ) ^ (2 ^ m : ℕ))
      atTop (𝓝 0) := by
    have ht := (hz k).const_mul (a ^ k)
    rw [mul_zero] at ht
    refine ht.congr fun m ↦ ?_
    rw [heq, abs_mul, abs_of_pos ha, mul_pow, mul_assoc]
  have hupper := ((hw 0).add (hw p)).const_mul ((2 : ℝ) ^ p)
  rw [zero_add, mul_zero] at hupper
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) hupper
  change (17 / 20 : ℝ) ^ (2 ^ K m : ℕ) * (1 + |W m|) ^ p ≤
    2 ^ p * (|W m| ^ 0 * (17 / 20 : ℝ) ^ (2 ^ m : ℕ) +
      |W m| ^ p * (17 / 20 : ℝ) ^ (2 ^ m : ℕ))
  rw [pow_zero, ← add_mul, ← mul_assoc, mul_comm _ ((1 + |W m|) ^ p)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rcases le_total |W m| 1 with h | h
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |W m| ≤ 2) p)
        (le_mul_of_one_le_right (by positivity) (by simp))
    · have hx := pow_le_pow_left₀ (by positivity) (by linarith : 1 + |W m| ≤ 2 * |W m|) p
      rw [mul_pow] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (hK m))

/-- The four unchanged scalar estimates evaluated on one sequence of tori. -/
def FourScalarBounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
    RungMomentSignProductsUVWindowHyp F ℓ_conf M₁ K β_sc ∧
    CubeFieldFourPointFloorHyp F ℓ_conf M₁ K β_sc ∧
    TestFreeOffDiagMidpointHyp F ℓ_conf M₁ K β_sc ∧
    WilsonTwoLoopTwoPointMatch L ℓ_conf M₁ K β_sc

section CompleteTheoryAtOneSchedule

open Filter Topology MeasureTheory Finset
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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D

/-- ERF24 with the auxiliary representation supplied once. -/
def MixedBoundsForCarrier
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (Δβ_1loop : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ_G β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BSubExpMGFWardOPEHyp F_sc π_G L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf)

/-- One torus sequence with K(m) ≥ m and one faithful auxiliary carrier suffice
    for the full cover-to-quotient construction. -/
theorem complete_on_one_torus_sequence
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ}
    (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ_G : ℕ → ℝ} (hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
    (hδG_zero : Tendsto δβ_G atTop (𝓝 0))
    {Δβ_1loop : ℝ}
    (hβ_match : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
    (K : ℕ → ℕ) (hK_level : ∀ m : ℕ, m ≤ K m)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hlayer2A_at :
      CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3A_at :
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B_at :
      MixedBoundsForCarrier (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
        Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K
        F_faith) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  have hK_top : Tendsto K atTop atTop := tendsto_atTop_mono hK_level tendsto_id
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) :=
    diagonal_decay L_sc hℓ F_sc.hc_R_pos K hK_level
  obtain ⟨C_ann₀, M_mgf, C_lf, δ_uv, aSeq, s₁, G_good, T₀, δ4, hC₀_ann, hM_mgf, hClf_nn,
    huv_pos, huv_le1, hδ4, hG_meas, hmgf_branch, hlf_sc, hmid_tendsto, hcoarse_af, hUrs_F⟩ :=
    hlayer2A_at
  have h2A_unified :
      ∃ (C_lin : ℝ), 1 ≤ C_lin ∧
        0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) ∧
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
              C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
                twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
                  (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (Z_F m) ^ 2 *
              latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
    rcases hmgf_branch with hmgf_rigid | ⟨stopCentred, hstop_meas, hstop_bdd, hstop_shift,
        hstop_tower, hmgf_stop⟩
    · obtain ⟨_hCann, hClin_ge1, hcAF_sc_pos, _hann, hoffB_lin, _hiso, hrot_F, hLat_af_F,
        ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
        faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc hℓ
          hC₀_ann hM_mgf huv_pos huv_le1 hK_top β_sc aSeq s₁ G_good hG_meas
          hmgf_rigid hlf_sc hmid_tendsto hcoarse_af
      refine ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
        hcAF_sc_pos, ?_, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
      intro k δ hδ
      refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
      have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
        nlinarith
      have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
        pow_nonneg (le_trans zero_le_one hClin_ge1) k
      have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
      exact (hm y hy_sh hy_bl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)
    · obtain ⟨hCstop_ge1, hcAF_sc_pos, hoffB_sq, _hiso, hrot_F, hLat_af_F,
        ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
        faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc hℓ
          hC₀_ann hM_mgf hClf_nn huv_pos huv_le1 hK_top β_sc aSeq s₁ stopCentred
          hstop_meas hstop_bdd hstop_shift hstop_tower G_good hG_meas
          hmgf_stop hlf_sc hmid_tendsto hcoarse_af
      exact ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-4 : ℤ)), hCstop_ge1,
        hcAF_sc_pos, hoffB_sq, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
  obtain ⟨C_lin, hClin_ge1, hcAF_sc_pos, hoffB_F, hrot_F, hLat_af_F,
      ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩ :=
    h2A_unified
  have hNg_pos : 0 < simpleLieDim L_sc := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.1
  have hcAF_eq :
      ρ ^ 2 * cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) =
        cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.2.2.2.1
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc Z_F K hρ_pos
  let Z_sc : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hdecay_sc := hscale.2.2.2.1 hdecay_F
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  obtain ⟨hv₀_sc, hv_floor_sc⟩ := hscale.2.2.2.2.1 B.R B.hR B.t₀ B.ht₀ B.f
    B.hf_bdd B.hf_pos hv₀ hv_floor_F
  obtain ⟨hC₀_sc, hoffB_sc⟩ := hscale.2.2.2.2.2.1 hClin_ge1 hoffB_F
  have hrot_sc := hscale.2.2.2.2.2.2.1 hrot_F
  obtain ⟨hδ4_sc, hUrs_sc⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_F
  obtain ⟨r_UV_3A, hr_uv_3A, hdiff_raw⟩ := hlayer3A_at
  have hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    set δ_eff : ℝ := min δ r_UV_3A
    have hδ_eff_pos : 0 < δ_eff := lt_min hδ hr_uv_3A
    have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ r_UV_3A
    have hδ_eff_le_uv : δ_eff ≤ r_UV_3A := min_le_right δ r_UV_3A
    obtain ⟨ε_seq, hε_zero, hev⟩ := hdiff_raw hk hδ_eff_pos hδ_eff_le_uv
    refine ⟨ε_seq, hε_zero, hev.mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    have hy_eff : y ∈ offDiagShell4D k δ_eff := fun i j hij ↦
      le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
    have hm' := hm y hy_eff hy_bl
    dsimp only at hm'
    rw [hβ_match m] at hm'
    exact hm'
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m := fun m ↦
    faithfulTwoLoopBetaSchedule_pos_of_floor F_sc hβ_sc₁ hδ_sc₁_lo m
  obtain ⟨_hΛ_pos, ν₀, hν₀, _hN'_pos, _ha'_pos, _ha'_0, _hIR', _hβ'_pos, _hβ'_top,
    _hgi, _hsh, _hr0, _hloc, _hcont, _h2l, _h1l,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hgrounded⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδG_lo hδG_zero K hK_top β_sc hβ_sc_pos Z_sc hcold₁ hdecay_sc
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀_sc hv_floor_sc
      (max 1 ρ * C_lin) hC₀_sc hoffB_sc hrot_sc T₀ hδ4_sc hUrs_sc hsite_diff_ge2
  have hLat_af_sc_ρ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad :
        twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) =
          ρ ^ 2 * twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) := by
      rw [← hcAF_eq]
      unfold twoPointRadialAF
      ring
    rw [hscale.1 m 2 x, hrad, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
    have hmul :
        ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))|) ≤ ρ ^ 2 * (ε / ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ :=
    quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
      (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc)))
      K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf_mc, r_UV_mc, L_weib, p_uv, c_amp, c_weib,
    B_raw, ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign, Δ_full, δ_mesh, K_mesh,
    S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf_mc, hr_uv_mc,
    hc_weib, hB_nn, hB_sub,
    hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint, hδ_Z,
    hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hΔ_full_pos, hΔ_full_le, hδ_mesh, hS_seq_diff, hgapE_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ :=
    hlayer3B_at hC₀_ge1 S hlaws ho4 hreal ν₀
      hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀ hconv_G hEuclid hgap
      hSchw1_zero hUrs
      hLat_af_ν₀
  obtain ⟨hcc, hccf⟩ :=
    layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope (iFinKerG := hπG_ker_fin.fintype)
      F_sc π_G L F_faith hℓ hβc hδG_lo
      hδG_zero K hK_top hν₀ hC₀_ge1 S hlaws hconv_G ho4 hEuclid hgap hUrs
      hcAF_G_pos hLat_af_ν₀ base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm hMix_symm β_sc r_max_sc
      hr_sc_zero
      hγ_lf hM_mgf_mc hr_uv_mc L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
      hψ_shift hψ_bdd hψ_loc hweib_joint hδ_Z L_box q_ord C_mon φ_tamed
      hbridge1_loc hbridge2 θ_sign hθ_tag hθ_dichot hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hΔ_full_le hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
      SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar
      secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress
      secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_lat_eq
      D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta
      M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4
      hrot_sc_mc hward_G hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos hrefl_0mp
      hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos hrefl_st q_norm hSpec_witnesses
      r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound C_ope hsite_ope_sc
  exact ⟨hgrounded, hcc, hccf⟩

end CompleteTheoryAtOneSchedule

section TowerStatementAtOneSchedule

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D

/-- At the identity cover the free tower is needed only for the chosen representation. -/
theorem mixed_of_one_free_tower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross
      δβ_G K) :
    MixedBoundsForCarrier (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0 M₁ β_cross δβ_G β_sc K F_faith := by
  intro C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch_β hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hcf : Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ_G β_sc
      K ν₀
      hC₀ S hlaws ho4 hreal := by
    have hkL : 0 < killingRatio L := killingRatio_pos L
    have hrat1 : killingCouplingRatio F_sc L = 1 := by
      unfold killingCouplingRatio; rw [hcR]; exact div_self hkL.ne'
    have hβ_eq : β_sc = twoLoopBetaSchedule G L β_cross δβ_G := by
      funext m
      have hm := hmatch_β m
      rw [hrat1, one_mul, add_zero] at hm
      exact hm.symm
    subst hβ_eq
    have hc_AF : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := by
      unfold cAFCube
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
      have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
      positivity
    have hsched :
        FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ_G
          K :=
      hfb
    obtain ⟨b, z_tr, p_uv, γ_lf, M_mgf, r_UV, L_weib, c_weib,
      R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
      opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
      hz_ne, hZ_tr, hpoly, hwired,
      h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
      hsched hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    refine layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses F_sc L F_faith
      hplaq hℓ hz_ne M₁ β_cross δβ_G (twoLoopBetaSchedule G L β_cross δβ_G) K hK_top ν₀
      hC₀ S
      hlaws ho4 hreal b hZ_tr hpoly p_uv hwired γ_lf M_mgf r_UV L_weib c_weib
      R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
      offScalarIdentityC wilsonC logPower ampBound C_ope
      ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, ?_⟩
    intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    obtain ⟨ε_ope, hε0, hev⟩ :=
      h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
    have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a' b') z) =
        (if a' = .scalar0pp ∧ b' = .scalar0pp then
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
        else offScalarIdentityC a' b' z) := by
      by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
    rw [hcid]
    exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7
  exact layer3B_bundle_of_identityCover_reduced L F_sc hplaq hcR hℓ F_faith β_cross δβ_G β_sc
    K ν₀ hC₀ S hlaws ho4 hreal _ hmatch_β
    (reduced_of_clusterFree L F_sc hcR hℓ F_faith β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4
      hreal
      hβc hδ_lo hK_top hKm hmatch_β hcold hcf)

end TowerStatementAtOneSchedule

/-- In particular take K(m) = m and use the same carrier for all channels. The
    four scalar estimates and the mixed estimates remain genuine Wilson hypotheses. -/
theorem complete_on_diagonal
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β₁ : ℝ}
    (hβ₁ : 2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁)
    {δβ : ℕ → ℝ}
    (hδlo : ∀ m : ℕ,
      -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m)
    (hδ0 : Tendsto δβ atTop (𝓝 0))
    (hcold : ∀ m : ℕ,
      swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hforms : FourScalarBounds L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ (fun m ↦ m)
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      ℓ_conf M₁ β₁ δβ (fun m ↦ m)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  have hβ_top := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) (NeZero.pos M₁) hβ₁ hδlo).1
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith β₁ δβ
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β₁ := by
    rw [← hslope]
    exact hβ₁
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m := fun m ↦ by
    rw [← hslope]
    exact hδlo m
  exact complete_on_one_torus_sequence L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hβ₁ hδlo hcold hβc hδG hδ0
    (fun m ↦ (hid m).1) (fun m ↦ m) (fun _ ↦ le_rfl)
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
    (coverSubExpMGFLayer2A_of_reduced_forms L hfaith hℓ M₁ (fun m ↦ m) hβ_top
      hforms.1 hforms.2.1 hforms.2.2.1 hforms.2.2.2)
    (layer3A_transfer_of_same_plaq_and_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf hβc hδG hδ0
      (fun m ↦ m) tendsto_id fun m ↦ by
        rw [(hid m).1]
        exact hcold m)
    (mixed_of_one_free_tower L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ β₁ δβ _ (fun m ↦ m)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hfb)


end
end Aperanton.OnePhysicalTorusSequence4D

