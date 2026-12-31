/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

/-!
# Probe for `Aperanton.IdentityCoverSpecSO4AndReflDischarge4D`

Exercises:
- `P1` (`probe1_su2_primary18_and_curvQuad_reflection`): concrete `SU2Group` (`cube4 4` / `cube4 2`)
  verification of `IC-S1b` (`idcRawField_and_schwinger_refl_exact_on_primary18`), `IC-S1c`
  (`latticeCurvQuadRaw_electric_and_magnetic_cellRefl0`), and `IC-S1e`
  (`cellRefl0SymPartner_wrong_parity_kills_plaq01`).
- `P2` (`probe2_kronecker_auxLoop_sector_laws`): concrete instantiation of `IC-S2c`
  (`kroneckerSectorPackage_laws`) with a rank-`3` center-sensitive `embedAuxLoopPoly4D` block,
  verifying `SO(4)` group law, `mcRot01SO4`/`so4BlockSO3` parity identities, `ComplexSO4`
  holomorphy, and Wick-phase intertwining.
- `P3` (`probe3_nonstrict_gram_countermodel`): zero-open-hypothesis countermodel refuting the
  non-strict `≤` variant of `IC-S3d` (`dim_filtration_unbounded_of_strictly_diag_dominant_gram`),
  paired with Forged3.
- `P4` (`probe4_simplyConnected_specSO4Reduced_implies_clayComplete`): verifies that `IC-C5`
  (`spanningCutSet_clayComplete4D_of_simplyConnected_specSO4Reduced`) inhabits
  `GroundedYangMills4D`, `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`, global
  2-point `HasTubePolyBound 1`, and CFT / trace-anomaly exclusions.

## What this file does not prove

- Does not prove `(UNB)` (`swapDefect4D ≤ 1 / 80`), Layer-2A inputs, or open Layer-3B dynamical
  inputs (`hweib_joint`, `hrot_sc_mc`, `hward_G`, reflection-pair floors, OPE).
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverSpecSO4AndReflDischarge4DProbe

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
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

noncomputable section

private def su2CarrierProbe : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- `P1`: Concrete `SU(2)` instantiation of `IC-S1b`, `IC-S1c`, and `IC-S1e`. -/
theorem probe1_su2_primary18_and_curvQuad_reflection
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (F_s : OffDiagSchwartzSubmodule 2) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let F2 : FaithfulGaugeCarrier SU2Group 2 := su2CarrierProbe
    (∀ m : ℕ,
      have : NeZero (twoLoopTorusSide 2 (fun k ↦ k) m) :=
        ⟨(twoLoopTorusSide_pos (by norm_num) (fun k ↦ k) m).ne'⟩
      let M_m := twoLoopTorusSide 2 (fun k ↦ k) m
      let a_m := twoLoopSpacing 1 2 m
      let ψ_sc := idcRawField L2 F2 1 2 4 (fun _ ↦ 0) (fun k ↦ k) base_renorm p_uv
      let ts : Fin 2 → CurvatureChannelTag4D := ![.scalar0pp, .pseudoscalar0mp]
      latticeMixedSchwinger F2.wilsonPlaq (twoLoopBetaSchedule SU2Group L2 4 (fun _ ↦ 0) m)
          (cube4 M_m) a_m 2
          (fun i ↦ cellRefl0SymPartner (tagThetaSign4D (ts i))
            (centredShiftScale F2.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (embedTag4D (ts i))))
              (twoLoopBetaSchedule SU2Group L2 4 (fun _ ↦ 0) m) (cube4 M_m)
              (ψ_sc (embedTag4D (ts i)) m))) F_s.1 -
        latticeMixedSchwinger F2.wilsonPlaq (twoLoopBetaSchedule SU2Group L2 4 (fun _ ↦ 0) m)
          (cube4 M_m) a_m 2
          (fun i ↦ centredShiftScale F2.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (embedTag4D (ts i))))
            (twoLoopBetaSchedule SU2Group L2 4 (fun _ ↦ 0) m) (cube4 M_m)
            (ψ_sc (embedTag4D (ts i)) m)) F_s.1 = 0) ∧
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU2Group),
      latticeCurvQuadRaw L2.carrier.rep 0 1 0 2 (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw L2.carrier.rep 0 1 0 2 x U ∧
      latticeCurvQuadRaw L2.carrier.rep 1 2 2 3 (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw L2.carrier.rep 1 2 2 3 (shiftSite4D x 0) U) ∧
    (let w₀ : DisplacedPlaqMonomial4D := [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))]
     displacedPlaqMonomial L2.carrier.wilsonPlaq w₀ (0 : Site4D (cube4 2)) (fun _ ↦ 1) ≠ 0 ∧
     cellRefl0SymPartner (-1 : ℝ) (displacedPlaqMonomial L2.carrier.wilsonPlaq w₀)
       (0 : Site4D (cube4 2)) (fun _ ↦ 1) = 0) := by
  intro L2 F2
  refine ⟨fun m ↦ ?_, fun x U ↦ ⟨?_, ?_⟩, cellRefl0SymPartner_wrong_parity_kills_plaq01.2⟩
  · exact (idcRawField_and_schwinger_refl_exact_on_primary18 L2 F2 F2 rfl 1 2 4 (fun _ ↦ 0)
      (twoLoopBetaSchedule SU2Group L2 4 (fun _ ↦ 0)) (fun k ↦ k) base_renorm p_uv
      (Sum.elim tagThetaSign4D (fun _ ↦ 1)) (fun _ ↦ rfl)).2.2 2
      ![.scalar0pp, .pseudoscalar0mp]
      (fun i ↦ by fin_cases i <;> trivial) F_s m
  · exact (latticeCurvQuadRaw_electric_and_magnetic_cellRefl0 L2.carrier.rep x U).1
      (j := 1) (l := 2) (by decide) (by decide)
  · exact (latticeCurvQuadRaw_electric_and_magnetic_cellRefl0 L2.carrier.rep x U).2
      (i := 1) (j := 2) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide)

private def rank3AuxEmbed :
    (Σ _ : Unit, Fin (4 ^ 3)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) where
  toFun u := Sum.inr (Sum.inr
    (List.replicate (u.2.1 + 1)
      ((0 : Fin 4 → ℤ), [(0, true), (1, true), (0, false), (1, false)], false)))
  inj' := by
    rintro ⟨⟨⟩, i₁⟩ ⟨⟨⟩, i₂⟩ h
    have hlen := congrArg List.length (Sum.inr.inj (Sum.inr.inj h))
    simp only [List.length_replicate] at hlen
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_right_cancel hlen)))

/-- `P2`: Concrete rank-`3` `embedAuxLoopPoly4D` instantiation of `kroneckerSectorPackage_laws`. -/
theorem probe2_kronecker_auxLoop_sector_laws :
    let basisChan := kroneckerBasisEmbed (higherRank := fun _ : Unit ↦ 3) rank3AuxEmbed
    let θ_sign := kroneckerThetaSign (higherRank := fun _ : Unit ↦ 3) rank3AuxEmbed
    let D_so4 := kroneckerD_so4 (fun _ : Unit ↦ 3)
    let M_cso4 := kroneckerM_cso4 (fun _ : Unit ↦ 3)
    (∀ idx : Fin 64, ∃ p : ClosedLoopPoly4D, basisChan ⟨.higher (), idx⟩ = embedAuxLoopPoly4D p) ∧
    (∀ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i j : Fin 64),
      D_so4 (.higher ()) (R₁ * R₂) i j =
        ∑ m : Fin 64, D_so4 (.higher ()) R₁ i m * D_so4 (.higher ()) R₂ m j) ∧
    (∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (j i : Fin 64),
      M_cso4 (.higher ()) (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨.higher (), j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨.higher (), i⟩) *
          (D_so4 (.higher ()) R j i : ℂ)) := by
  have hpkg := kroneckerSectorPackage_laws (fun _ : Unit ↦ 3) rank3AuxEmbed
  refine ⟨fun idx ↦ ⟨List.replicate (idx.1 + 1)
    ((0 : Fin 4 → ℤ), [(0, true), (1, true), (0, false), (1, false)], false), rfl⟩,
    fun R₁ R₂ i j ↦ hpkg.2.2.2.2.2.2.2.2.2.1 (.higher ()) R₁ R₂ i j,
    fun R j i ↦ hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.higher ()) R j i⟩

/-- `P3`: Zero-open-hypothesis countermodel refuting the non-strict `≤` variant of
    `dim_filtration_unbounded_of_strictly_diag_dominant_gram` (paired with `Forged3`). -/
theorem probe3_nonstrict_gram_countermodel :
    let ch0 : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ := fun _ ↦ 0
    (∀ D : ℕ, ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ),
      (∀ i : Fin D,
        ⟪(0 : ℂ), ch0 (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀⟫_ℂ = 0) ∧
      (∀ i : Fin D,
        ∑ j ∈ Finset.univ.erase i,
          ‖⟪ch0 (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
            ch0 (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤
          ‖ch0 (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
      (∀ i : Fin D,
        ∑ j ∈ Finset.univ.erase i,
          ‖⟪ch0 (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
            ch0 (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤
          ‖ch0 (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) ∧
    ¬ (∃ (w : Fin 1 → DisplacedPlaqMonomial4D),
        LinearIndependent ℂ (fun i : Fin 1 ↦ ch0 (embedPoly4D (w i)))) := by
  intro ch0
  refine ⟨fun D ↦ ⟨0, 0, fun _ ↦ by simp [ch0], fun _ ↦ by simp [ch0], fun _ ↦ by simp [ch0]⟩, ?_⟩
  rintro ⟨w, hli⟩
  exact hli.ne_zero ⟨0, Nat.zero_lt_one⟩ rfl

/-- `P4`: Route `IC-C5` inhabits `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and
    `ClayCompleteFaithfulYangMills4D` alongside global 2-point `HasTubePolyBound 1`. -/
theorem probe4_simplyConnected_specSO4Reduced_implies_clayComplete
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_spec : Layer3BIdentityCoverSpecSO4ReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨hg, hf, ⟨Q, _⟩⟩ := spanningCutSet_clayComplete4D_of_simplyConnected_specSO4Reduced
    L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_spec
  exact ⟨hg, ⟨Q⟩, hf⟩

end

end Aperanton.IdentityCoverSpecSO4AndReflDischarge4DProbe
