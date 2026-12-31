import Aperanton.IdentityCoverLayer3BBridgeDischarge4D

/-!
# Control 1 of round R8: the expectation-zero conjunct asked of the tags only

IB5 asks, in the reduced bundle, that every channel observable of the quotient has expectation
zero at every level. Here the conjunct is asked of the 274 tags only (the three polynomial
families are left out). It is the hypothesis on ymExpect4D that the module adds.

Round R8 (the Clay-synthesis page, sections 9R and its landing record). 2026-11-28.
Written by the script s3/repair/r8/gen_r8.mjs from the text of the library.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3BBridgeDischarge4DForged1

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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D

noncomputable section

/-- The reduced bundle with its first conjunct asked of the tags only. -/
def Layer3BIdentityCoverReducedTagsOnlyHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (Δ : ℝ) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (Δ_full δ_mesh : ℝ) (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
    let ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    (∀ (t : CurvatureChannelTag4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (embedTag4D t) m 0) = 0) ∧
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d') ∧
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
            (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 M_m)) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    0 < Δ_full ∧ Δ_full ≤ Δ ∧ 0 < δ_mesh ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0)) ∧
    (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun r ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                (twoLoopBetaSchedule G L β_cross δβ r)
                (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun r ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                (twoLoopBetaSchedule G L β_cross δβ r)
                (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D .pseudoscalar0mp) *
              a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.stress2pp 0 1)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      let ms := mcGNSState W_sys hpos_sys
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        Tendsto (fun R_idx : ℕ ↦
          ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
          atTop
          (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
    0 < r_base ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
      0 < δ_spec → 0 < R_pkt →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
        let cid_m : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ∀ x : SpacetimeN (n + 2),
          x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
          x ∈ ballN (n + 2) R_pkt →
          x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
          euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
          (∀ i j : Fin n, i ≠ j →
            δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
          ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                  (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                x : ℝ) : ℂ) -
            (cid_m z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                  (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
              ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                  (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i))
                  (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                    (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
            max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
              |ε_ope m_idx|)

theorem forged_ib5_expectation_zero_of_tags_only
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (Δ : ℝ)
    (hmatch : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0 = β_sc m)
    (hred_bad : Layer3BIdentityCoverReducedTagsOnlyHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal Δ) :
    Layer3BSubExpMGFWardOPEHyp (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      F_sc (MonoidHom.id G) L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal
      Δ :=
  layer3B_bundle_of_identityCover_reduced L F_sc hplaq hcR hℓ F_faith β_cross δβ β_sc K ν₀
    hC₀ S hlaws ho4 hreal Δ hmatch hred_bad

end

end Aperanton.IdentityCoverLayer3BBridgeDischarge4DForged1
