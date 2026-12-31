/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D

/-! # THE END THEOREM WITH THE ROWS OF THE TARGET IN SIGHT

A system of the target of root 391 is made from a tower: the lists of its words and of its loop
monomials are the lists of the tower along a sequence of levels, and the sides of its tori are the
sides of the schedule along that sequence. The statements of roots 693 and 2631 give the system as
"there is one"; here the same proofs give it with its lists, so that a property of the lists of the
tower is a property of the lists of the target.

1. THE BUNDLE AT ONE TOWER (`ReducedAt`, `reducedHyp_iff_exists_tower`): the reduced bundle of root
   693 is an existence statement over towers; `ReducedAt` is its body at a tower in sight.
2. THE ROWS (`RowsOfTheTower`): the sides, the lists of the words and the lists of the loop
   monomials of a system are those of a tower along a sequence of levels.
3. THE ASSEMBLY (`complete_with_rows_of_reducedAt`): the bundle at a tower gives a system with the
   rows of that tower along one strictly increasing sequence of levels, and a faithful system over
   it, whose loop lists are the auxiliary lists of the tower along the same sequence.
4. ONE SCHEDULE (`ReducedTowerBoundsOfTower`, `reducedTowerBoundsAtSchedule_of_tower`,
   `complete_with_rows_on_one_torus_sequence`): the hypothesis of root 2631 with one tower for all
   subsequences and all limit families.
5. THE END THEOREM (`complete_with_rows_of_cold_schedule`): the end theorem of root 2631 for a
   simply connected compact simple group with a faithful carrier, with the rows of the tower.

The proofs of 3 to 5 are those of roots 693 and 2631; the private statements of root 693 that the
assembly calls are opened from its module.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D

noncomputable section

section Assembly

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
open private fullLoopRescale_ics cprodRescale_ics cprodRescale_ics_pos cprodRescale_ics_tag
  renormLoopRescale_ics schwingerLoopRescale_ics tubeLoopRescale_ics
  rescaled_schwinger_and_tube_ics rescaled_wightman_and_gns_ics rescaled_ope_bounds_ics
  toBasis_schwinger_of_lat_eq_ics so3_scalar_pseudo_of_tensor_sys_ics
  euclid_ward_of_lat_symDiv_ics from Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

/-! ## Section 1. The tower of the reduced bundle in sight, and the rows of a system -/

/-- The body of an existence statement at a given witness. -/
def bodyAt {α : Type*} {p : α → Prop} {P : Prop} (_h : P = ∃ a, p a) (a : α) : Prop := p a

/-- **THE REDUCED BUNDLE OF THE SPECTRAL LINE AT A GIVEN TOWER.** The bundle of root 693 begins with
"there is a tower"; this is the rest of it, letter for letter, at the tower `T`. -/
def ReducedAt
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (T : CurvatureRenormTower4D) : Prop :=
  bodyAt (α := CurvatureRenormTower4D)
    (P := Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) rfl T

/-- **THE BUNDLE OF ROOT 693 IS THE BUNDLE AT SOME TOWER.** -/
theorem reducedHyp_iff_exists_tower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
        hC₀ S hlaws ho4 hreal ↔
      ∃ T : CurvatureRenormTower4D,
        ReducedAt F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal T :=
  Iff.rfl

/-- **THE ROWS OF A SYSTEM ARE THE ROWS OF A TOWER ALONG A SEQUENCE OF LEVELS**: the sides of its
tori, the lists of its words and the lists of its loop monomials at the level `k` are those of the
tower `T` at the level `ν k`, entry for entry. -/
structure RowsOfTheTower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} (Q : ClayCompleteYangMills4D G L)
    (T : CurvatureRenormTower4D) (N ν : ℕ → ℕ) : Prop where
  /-- The sides of the tori. -/
  side : ∀ k : ℕ, Q.N_lat k = N (ν k)
  /-- The lists of the words. -/
  words : ∀ (w : DisplacedPlaqMonomial4D) (k : ℕ),
    Q.jw1_local_poly.polyMix w k = T.polyMix w (ν k)
  /-- The lists of the loop monomials. -/
  loops : ∀ (p : ClosedLoopPoly4D) (k : ℕ),
    Q.jw1_local_poly.loopPolyMix p k = T.loopPolyMix p (ν k)

/-! ## Section 2. The assembly of the target, with its rows in the conclusion -/

set_option maxHeartbeats 1000000 in
-- One term assembles all clauses of the target and reads its sides and lists off the same term.
/-- **THE ASSEMBLY OF THE TARGET FROM ONE FAMILY OF LIMITS, WITH ITS ROWS.** The theorem
`buildRescaledClayComplete_ics` of root 693 with the sides and the lists of the system in its
conclusion; the proof is the proof there. -/
private theorem buildComplete_with_rows
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ k : ℕ, renorm.c_trace_sub k = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.Z_curvQuad j i k l k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad i j l k k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad k l i j k_idx = renorm.Z_curvQuad i j k l k_idx)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      renorm.curvQuadMix j i k l m b a c d' = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix i j l k m a b d' c = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix k l i j m c d' a b = renorm.curvQuadMix i j k l m a b c d')
    (hTr_zero : ∀ i j k l k_idx, renorm.c_curvQuad_trace i j k l k_idx = 0)
    (hSub_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.c_curvQuad_sub j i k l k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub i j l k k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub k l i j k_idx = renorm.c_curvQuad_sub i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ twoLoopTorusSide M₀ K (ν j))
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
              (twoLoopBetaSchedule G L β_cross δβ (ν j))
              (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (hExcited_curvQuad_weyl :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (hExcited_pseudoscalar0mp :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ) (α_loop : ClosedLoopPoly4D → ℝ)
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (hLoopPoly_norm_upper :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f -
            ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hLocal_noether_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
        ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
              (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
                (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G)
              (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    ∃ Q : ClayCompleteYangMills4D G L,
      ((∀ k : ℕ, Q.N_lat k = twoLoopTorusSide M₀ K (ν k)) ∧
        (∀ (w : DisplacedPlaqMonomial4D) (k : ℕ),
          Q.jw1_local_poly.polyMix w k = renorm.polyMix w k) ∧
        (∀ (p : ClosedLoopPoly4D) (k : ℕ),
          Q.jw1_local_poly.loopPolyMix p k = renorm.loopPolyMix p k)) ∧
      ∃ QF : ClayCompleteFaithfulYangMills4D G F_faith, QF.L = L ∧ HEq QF.clay Q ∧
        ∀ (p : ClosedLoopPoly4D) (k : ℕ), QF.faithfulLoopMix p k = renorm.auxLoopMix p k := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ twoLoopTorusSide_pos hM₀ K (ν k)
  have : ∀ k : ℕ, NeZero (N_sub k) := fun k ↦ ⟨(hN_pos k).ne'⟩
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ (twoLoopSpacing_properties hℓ hM₀).1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₀).2.2.2.comp hν.tendsto_atTop
  have hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2.comp hν.tendsto_atTop
  have hβ_pos : ∀ k : ℕ, 0 < β_sub k :=
    fun k ↦ (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 (ν k)
  have hβ_top : Tendsto β_sub atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2.comp hν.tendsto_atTop
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun _ _ _ _ ↦ by unfold φ_sub rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun _ x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hΛ_pos := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hTwoLoop := (twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν).1
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_af := shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hTwoLoop hLat_af
  let wickPhase_inr := canonicalWickPhaseInr θ_sign
  have hWick_norm := canonicalWickPhaseInr_norm θ_sign
  let tubeFn := mcSystemTubeKernel sys hTimeRefl
  have hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
  have hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
  have hScalar := mcSystemTubeKernel_scalar_eq sys hTimeRefl hC₀ hlaws ho4 hreal
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hLoc := mc_boundaryDist_locality sys hHolo hPoly hBridge
  obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys hHolo hBridge
  have hpos_W := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let W_sys := boundaryDistOfTubeMixed tubeFn hHolo hPoly
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn hHolo hPoly
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  let resc : FullChannelIdx4D → ℝ := fullLoopRescale_ics α_loop
  have hresc_tag : ∀ t : CurvatureChannelTag4D, resc (embedTag4D t) = 1 := fun _ ↦ rfl
  have hresc_poly : ∀ w : DisplacedPlaqMonomial4D, resc (embedPoly4D w) = 1 := fun _ ↦ rfl
  have hresc_loop : ∀ p : ClosedLoopPoly4D, resc (embedLoopPoly4D p) = α_loop p := fun _ ↦ rfl
  obtain ⟨hLat_mix_sc, hBridge_sc, hHolo_sc, hPoly_sc, hEuclid_ward_sc⟩ :=
    rescaled_schwinger_and_tube_ics L F_faith N_sub a_sub β_sub φ_sub renorm α_loop hα_pos
      wickPhase_inr S_mix hLat_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  obtain ⟨hW_sc_eq, hDense_sc, hInner_sc⟩ :=
    rescaled_wightman_and_gns_ics α_loop hα_pos tubeFn hHolo hPoly hHolo_sc hPoly_sc hpos_W
  let W_sc := boundaryDistOfTubeMixed (tubeLoopRescale_ics α_loop tubeFn) hHolo_sc hPoly_sc
  have hW_scal : ∀ n : ℕ, W_sys n (fun _ ↦ embedTag4D .scalar0pp) = core.wightman n := fun n ↦ by
    ext F
    cases n with
    | zero => exact (hbdry.1 _ F).trans (core.hWightman_zero F).symm
    | succ m =>
      have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
        timeAxisEta_mem_forwardCone4D F
      have hk : tubeFn m (fun _ ↦ embedTag4D CurvatureChannelTag4D.scalar0pp) =
          tubeKernel hC₀ hlaws ho4 hreal m := hScalar m
      rw [hk] at h1
      exact tendsto_nhds_unique h1
        (core.hTube_wightman_boundary m timeAxisEta timeAxisEta_mem_forwardCone4D F)
  let H_full : SeparableComplexHilbert := mcSeparableHilbert W_sys hpos_W
  let Ω_full : H_full := mcGNSVacuum W_sys hpos_W
  have hΩ_norm : ‖Ω_full‖ = 1 := mcGNSVacuum_norm W_sys hpos_W hbdry.1
  have hex_iota := exists_mcGNSIotaCore W_sys hpos_W (embedTag4D .scalar0pp)
    hW_scal core.hWightman_shift core.hWightman_lorentz
    core.Ω core.wightmanState core.hState_zero core.hState_dense
    (fun r s F G_fn ↦ wightmanGNSState_inner_general
      (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r s F G_fn)
  let iotaCore : core.H →ₗᵢ[ℂ] H_full := Classical.choose hex_iota
  have hiota_spec := Classical.choose_spec hex_iota
  let U_full := mcGNSPoincare W_sys hpos_W hbdry.2.2 L_alg hL_form
  have hU_laws := mcGNSPoincare_laws W_sys hpos_W hbdry.2.2 L_alg
    hL_one hL_mul hL_vac hL_shift hL_form
  have hU_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
      U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ) := by
    intro g
    let M_L : core.H →L[ℂ] H_full := (U_full g).comp iotaCore.toContinuousLinearMap
    let M_R : core.H →L[ℂ] H_full := iotaCore.toContinuousLinearMap.comp (core.U_poincare g)
    have hgen_eq : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
        M_L (core.wightmanState r F) = M_R (core.wightmanState r F) := fun r F ↦ by
      change U_full g (iotaCore (core.wightmanState r F)) =
        iotaCore (core.U_poincare g (core.wightmanState r F))
      rw [← hiota_spec.2 r F, core.hState_poincare r g.a g.Λ F, ← hiota_spec.2 r _]
      change U_full g (mcGNSEmbed W_sys hpos_W
          (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩ F)) =
        mcGNSEmbed W_sys hpos_W (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩
          (schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)))
      rw [mcGNSPoincare_embed, hL_scalar g.Λ r F, mcBorchersShift_single]
    have hspan : ∀ x ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (core.wightmanState r)),
        M_L x = M_R x := fun x hx ↦
      Submodule.span_induction (p := fun y _ ↦ M_L y = M_R y)
        (fun v hv ↦ by rcases Set.mem_iUnion.mp hv with ⟨r, F, rfl⟩; exact hgen_eq r F)
        (by rw [map_zero, map_zero])
        (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hx
    intro ψ
    exact (isClosed_eq M_L.continuous M_R.continuous).closure_subset_iff.mpr hspan
      (core.hState_dense ψ)
  have hboch := bochnerMomMeasure_cone_and_shell_of_osIsometry
    (mcOSData sys.hmc_os) (mcOS_hcont sys.hmc_os) hgap_mc Ω_full hΩ_norm
    U_full hU_laws.1 hU_laws.2.1 hU_laws.2.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    J_os hJ_vac hJ_time
  let U_tube_full := poincareTubeOp U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
  have htube_laws := poincareTubeOp_laws_and_cp10 Ω_full U_full
    hU_laws.1 hU_laws.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    hΔ_full_pos (fun v ↦ (hboch.1 v).1) hboch.2.1
  have htube_iota : ∀ (x y : Spacetime4) (ψ : core.H),
      U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ) := fun x y ψ ↦
    poincareTubeOp_intertwines_isometry core.U_poincare core.hU_unitary core.hU_trans_cont
      U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2 iotaCore (fun a v ↦ hU_iota ⟨a, 1⟩ v) x y ψ
  have hlor_tags := pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn hHolo hPoly hPseudo hStress hCurv_so4
  have hCurv := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_symm hTr_zero hSub_symm wickPhase_inr hWick_norm
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm wickPhase_inr S_mix hLat_mix hSO3_sp tubeFn hHolo hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_mix tubeFn
    hHolo hPoly hBridge hpos_W
  let I_mc : MultiChannelContinuumInput4D L core F_faith.rep :=
    { renorm := renormLoopRescale_ics renorm α_loop hα_pos
      wickPhase_inr := wickPhase_inr
      hWickPhase_inr_norm := hWick_norm
      H_full := H_full
      Ω_full := Ω_full
      hΩ_full_norm := hΩ_norm
      iotaCore := iotaCore
      hΩ_full_eq := hiota_spec.1
      U_full := U_full
      hU_full_one := hU_laws.1
      hU_full_mul := hU_laws.2.1
      hU_full_vacuum := hU_laws.2.2.1
      hU_full_unitary := hU_laws.2.2.2.1
      hU_full_trans_cont := hU_laws.2.2.2.2.2.2
      hU_full_iota := hU_iota
      Δ_full := Δ_full
      hΔ_full_pos := hΔ_full_pos
      hΔ_full_le_core := hΔ_full_le
      hFourier_spec_all_full := hboch.2.2.1
      hFourier_spec_perp_full := hboch.2.2.2
      U_tube_full := U_tube_full
      hTube_full_real := htube_laws.1
      hTube_full_semigroup := htube_laws.2.1
      hTube_full_lorentz := fun Λ x y _ ↦ htube_laws.2.2.1 Λ x y
      hTube_full_massGap := htube_laws.2.2.2.1
      hTube_full_iota := htube_iota
      schwinger_mixed := schwingerLoopRescale_ics α_loop S_mix
      hSchwinger_scalar_eq := fun n ↦ by
        dsimp [schwingerLoopRescale_ics]
        rw [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), one_smul]
        exact sys.hScalar_eq n
      hSchwinger_mixed_shift := fun n αs a F_s ↦ by
        simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul, sys.hmc_os.2.2.1]
      hLattice_origin_mixed := hLat_mix_sc
      tubeFn_mixed := tubeLoopRescale_ics α_loop tubeFn
      hTube_mixed_holo_on := hHolo_sc
      hTube_mixed_poly := hPoly_sc
      hTube_scalar_eq := fun m ↦ by
        funext ζ
        change ((cprodRescale_ics α_loop (fun _ : Fin (m + 1) ↦ embedTag4D .scalar0pp) : ℝ) : ℂ) *
            tubeFn m (fun _ ↦ embedTag4D .scalar0pp) ζ = core.tubeFn m ζ
        rw [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_mul]
        exact congrFun (hScalar m) ζ
      hTube_mixed_schwinger_bridge := hBridge_sc
      hLocality_mixed := fun n αs i hi F hF ↦ by
        have hcp : cprodRescale_ics α_loop (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩) =
            cprodRescale_ics α_loop αs :=
          Equiv.prod_comp (Equiv.swap i ⟨i.1 + 1, hi⟩) (fun k ↦ resc (αs k))
        rw [hW_sc_eq, hW_sc_eq, hcp, hLoc n αs i hi F hF]
      hPseudoscalar_lorentz := fun n Λ F ↦ by
        rw [hW_sc_eq, hW_sc_eq, cprodRescale_ics_tag α_loop (fun _ ↦ .pseudoscalar0mp),
          Complex.ofReal_one, one_mul, one_mul]
        exact hlor_tags.1 n Λ F
      hStress1_lorentz := fun n γs hγs μ ν_idx Λ F ↦ by
        have hcp : ∀ a b : Fin 4,
            cprodRescale_ics α_loop (Fin.cons (embedTag4D (.stress2pp a b)) γs) = 1 :=
          fun a b ↦ by
            dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun i _ ↦ ?_
            rw [Fin.cons_succ]; rcases hγs i with hi | hi <;> rw [hi] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν_idx)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ α : Fin 4, ∑ β : Fin 4, (Λ.mat α μ : ℂ) * (Λ.mat β ν_idx : ℂ) *
            W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp α β)) γs) F
        dsimp only [W_sc]
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.1 n γs hγs μ ν_idx Λ F
      hCurvQuad1_lorentz := fun n γs hγs i j k l Λ F ↦ by
        have hcp : ∀ a b c d' : Fin 4,
            cprodRescale_ics α_loop (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) = 1 :=
          fun a b c d' ↦ by
            dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun r _ ↦ ?_
            rw [Fin.cons_succ]; rcases hγs r with hr | hr <;> rw [hr] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d' l : ℂ) *
              W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) F
        dsimp only [W_sc]
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.2 n γs hγs i j k l Λ F
      channelState := fun α ↦ ((resc α : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W α
      hState_scalar0pp := fun R hR f hf ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        rw [← mcGNSState_one_eq_channelState W_sys hpos_W (embedTag4D .scalar0pp) R hR f hf]
        have h1 : (![embedTag4D .scalar0pp] : Fin 1 → FullChannelIdx4D) =
            fun _ ↦ embedTag4D .scalar0pp := by funext i; fin_cases i; rfl
        rw [h1]; exact hiota_spec.2 1 _
      hState_chan_trans := fun α a f ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((resc α : ℝ) : ℂ) • v) (hU_laws.2.2.2.2.2.1 α a f)
      hState_chan_vacuum_inner := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_right, mcGNSChannelState_vacuum_inner W_sys hpos_W α R hR f hf, hW_sc_eq]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_one]; rfl
      hState_chan_inner := fun α β R hR f g hf hg ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          mcGNSChannelState_inner W_sys hpos_W α β R hR f g hf hg, hW_sc_eq, ← mul_assoc]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_two, Complex.ofReal_mul]; rfl
      mixedState := fun n αs ↦
        ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs
      hMixedState_zero := fun αs F ↦ by
        simp only [cprodRescale_ics, Fin.prod_univ_zero, Complex.ofReal_one, one_smul]
        exact mcGNSState_zero W_sys hpos_W αs F
      hMixedState_scalar := fun n F ↦ by
        simp only [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_smul]
        exact hiota_spec.2 n F
      hMixedState_one := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [mcGNSState_one_eq_channelState W_sys hpos_W α R hR f hf]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_one]; rfl
      hMixedState_dense := hDense_sc
      hMixedState_trans := fun n αs a F ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • v)
          (hU_laws.2.2.2.2.1 n αs a F)
      hMixedState_inner := hInner_sc
      hCurvQuad_antisymm_left := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.1 i j k l
      hCurvQuad_antisymm_right := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.2.1 i j k l
      hCurvQuad_pair_symm := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.2.2 i j k l
      hExcited_curvQuad_weyl := by
        obtain ⟨i, j, k, l, R, hR, f, hf, hvac, hne⟩ := hExcited_curvQuad_weyl
        refine ⟨i, j, k, l, R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · intro c₀ c₁ c₂
          simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne c₀ c₁ c₂
      hParity_orthog := fun f g ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hPar f g
      hExcited_scalar0pp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExc0pp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hExcited_pseudoscalar0mp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_pseudoscalar0mp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hExcited_stress01 := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_stress01
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hPoly_excited := fun w hw ↦ by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hPoly_excited w hw
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hne
      q_norm := q_norm
      hLoopPoly_norm_upper := fun p hp f hf ↦ by
        simp only [_root_.smul_apply, hresc_loop p]; exact hLoopPoly_norm_upper p hp f hf
      hLoopPoly_norm_lower := fun p hp ↦ by
        obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hLoopPoly_norm_lower p hp
        refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
        · simp only [_root_.smul_apply, hresc_loop p]; exact hvac
        · simp only [_root_.smul_apply, hresc_loop p]; exact hnorm
      hDim_filtration_unbounded := fun D ↦ by
        obtain ⟨w, p, f, hw, hp, hdim, hvac, hli_w, hli_p, hli_wf⟩ := hDim_filtration_unbounded D
        refine ⟨w, p, f, hw, hp, hdim, ?_, ?_, ?_, ?_⟩
        · intro i; simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hvac i
        · have heq : (fun i : Fin D ↦ ((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_w
        · let u_l : Fin D → ℂˣ := fun i ↦
            Units.mk0 ((α_loop (p i) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (hα_pos (p i)).ne')
          have heq : (fun i : Fin D ↦ ((resc (embedLoopPoly4D (p i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i))) =
              fun i ↦ u_l i • mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i)) :=
            funext fun _ ↦ rfl
          rw [heq]; exact hli_p.units_smul u_l
        · have heq : (fun i : Fin D ↦ (((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) (f i)) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) (f i) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_wf }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap jw1 htube_laws.2.2.2.2.1 htube_laws.2.2.2.2.2
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    wickPhase_inr (schwingerLoopRescale_ics α_loop S_mix) (tubeLoopRescale_ics α_loop tubeFn)
    hHolo_sc hPoly_sc hBridge_sc hEuclid_ward_sc
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub (renormLoopRescale_ics renorm α_loop hα_pos) wickPhase_inr
    (schwingerLoopRescale_ics α_loop S_mix) hLat_mix_sc (tubeLoopRescale_ics α_loop tubeFn)
    hHolo_sc hPoly_sc hBridge_sc
  have hAnom_sc : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        ((-z_tr : ℝ) : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f := fun f ↦ by
    have hch : ∀ t : CurvatureChannelTag4D, jw1.channelState (jw1.embedTag t) =
        mcGNSChannelState W_sys hpos_W (embedTag4D t) := fun t ↦ by
      change ((resc (embedTag4D t) : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W (embedTag4D t) = _
      rw [hresc_tag, Complex.ofReal_one, one_smul]
    simp only [hch]
    exact hAnom.2 f
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly jw1 hAnom.1 hAnom_sc
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hCons_state : ∀ (ν_dir : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν_dir))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0 :=
    (stressMatrixElem_and_state_conserved_of_borchers jw1
      (stressBorchersOp_conserved_of_wightman jw1 hW_div)).1
  have hNoether_pair := (local_noether_vacuum_edges_discharged jw1 hSchw1_core hCons_state
    hAnom_sc).2.2.2 (fun r s hr hs αs βs _ hR₀ f g hf hg ν_dir ↦ by
      dsimp only
      simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
      have hcp_cons : cprodRescale_ics α_loop
          (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) = cprodRescale_ics α_loop βs :=
        (Fin.prod_univ_succ (fun i : Fin (s + 1) ↦
          resc ((Fin.cons (embedTag4D (CurvatureChannelTag4D.stress2pp 0 ν_dir)) βs :
            Fin (s + 1) → FullChannelIdx4D) i))).trans (one_mul _)
      have ht := (hLocal_noether_excited r s hr hs αs βs hR₀ f g hf hg ν_dir).const_mul
        (((cprodRescale_ics α_loop αs : ℝ) : ℂ) * ((cprodRescale_ics α_loop βs : ℝ) : ℂ))
      have hR_eq : (((cprodRescale_ics α_loop αs : ℝ) : ℂ) *
            ((cprodRescale_ics α_loop βs : ℝ) : ℂ)) *
          ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • mcGNSState W_sys hpos_W s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ⟪jw1.mixedState r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • jw1.mixedState s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ := by
        have h2 : ⟪((cprodRescale_ics α_loop αs : ℝ) : ℂ) •
                mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              Complex.I • (((cprodRescale_ics α_loop βs : ℝ) : ℂ) • mcGNSState W_sys hpos_W s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                  (schwartzProdOfCpt s _ g hR₀ hg)))⟫_ℂ =
            ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * (((cprodRescale_ics α_loop βs : ℝ) : ℂ) *
              ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
                Complex.I • mcGNSState W_sys hpos_W s βs
                  (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                    (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
          rw [smul_comm, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        exact (mul_assoc _ _ _).trans h2.symm
      rw [hR_eq] at ht
      refine ht.congr fun R_idx ↦ ?_
      have hR2 : ⟪((cprodRescale_ics α_loop αs : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            ((cprodRescale_ics α_loop (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * (((cprodRescale_ics α_loop βs : ℝ) : ℂ) *
            ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
        rw [hcp_cons, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact (mul_assoc _ _ _).trans hR2.symm)
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder jw1 cp10 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom_sc hStress00_nonzero hNoether_pair
  obtain ⟨hWilsonC_sc, hOPE_rem_sc⟩ :=
    rescaled_ope_bounds_ics α_loop hα_pos S_mix r_base opeBasis
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound remConst hOPE_remainder
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := jw1) (jw2 := jw2_af)
    r_base hr_base_pos opeBasis offScalarIdentityC
    (fun a b K_ord k z ↦ (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z)
    logPower (fun a b K_ord k ↦ (resc (opeBasis a b K_ord k))⁻¹ * ampBound a b K_ord k)
    hWilsonC_sc
    (fun a b K_ord n γs x₀ δ_spec g ↦
      cprodRescale_ics α_loop γs * remConst a b K_ord n γs x₀ δ_spec g)
    hOPE_rem_sc
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := jw1
      jw2_asymptotic_freedom := jw2_af
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := cp10 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  let renorm_sc := renormLoopRescale_ics renorm α_loop hα_pos
  exact ⟨Q, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm_sc.Z_auxLoop
       hZ_faithfulLoop_pos := renorm_sc.hZ_auxLoop_pos
       faithfulLoopMix := renorm_sc.auxLoopMix
       c_faithfulLoop := renorm_sc.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }, rfl, HEq.rfl, fun _ _ ↦ rfl⟩⟩

/-- **THE TARGET FROM THE REDUCED BUNDLE AT A TOWER, WITH THE ROWS OF THE TOWER.** The theorem
`layer3B_clayComplete_of_identityCover_specSO4Reduced` of root 693 at a tower in sight: the lists
of the system are the lists of the tower along one strictly increasing sequence of levels. The proof
is the proof there. -/
theorem complete_with_rows_of_reducedAt
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hmatch : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0 = β_sc m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₁ K (ν₀ k)) :=
          ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K (ν₀ k)).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (hΔ_ge : Real.log (20 / 17) / ℓ_conf ≤ Δ)
    {base_renorm : CurvatureRenormTower4D}
    (hspec : ReducedAt F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal
      base_renorm) :
    ∃ (Q : ClayCompleteYangMills4D G L) (ν : ℕ → ℕ), StrictMono ν ∧
      RowsOfTheTower Q base_renorm (twoLoopTorusSide M₁ K) ν ∧
      ∃ QF : ClayCompleteFaithfulYangMills4D G F_faith, QF.L = L ∧ HEq QF.clay Q ∧
        ∀ (p : ClosedLoopPoly4D) (k : ℕ),
          QF.faithfulLoopMix p k = base_renorm.auxLoopMix p (ν k) := by
  obtain ⟨z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, B_raw, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hp_loop_le, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    ⟨hR_w, ht_w, hv_w, hf_w_bdd, hf_w_pos, hrefl_weyl⟩,
    hSpec_red, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ := hspec
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  have : Fintype ↥(MonoidHom.id G).ker := (monoidHom_id_ker_finite G).fintype
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  have hc : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hβ_eq : ∀ m : ℕ, β_sc m = β_G m := fun m ↦ by
    rw [← hmatch m, hc, one_mul, add_zero]
  have hβ0 : ∀ m : ℕ, 0 ≤ β_sc m := fun m ↦ by
    rw [hβ_eq m]; exact ((twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 m).le
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hP := fun α m ↦ idcPartnerField_laws L F_sc F_faith hℓ M₁ β_cross δβ β_sc K
    base_renorm p_uv θ_sign hθ_sq B_raw hψ_bdd α m
  have hBnd0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m := fun α m ↦ by
    have := ha_props.1 m; have := hB_nn α m; positivity
  have hBndsub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m ≤ Real.exp (c / a_lat m) := by
    intro α c hc0
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) 2 (p_uv α)
      (half_pos hc0)
    have h2 := hB_sub α (half_pos hc0)
    filter_upwards [h1, h2] with m hm1 hm2
    have hsplit : Real.exp (c / a_lat m) =
        Real.exp (c / 2 / a_lat m) * Real.exp (c / 2 / a_lat m) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m
        = 2 * (a_lat m)⁻¹ ^ (p_uv α) * B_raw α m := by ring
      _ ≤ Real.exp (c / 2 / a_lat m) * Real.exp (c / 2 / a_lat m) :=
          mul_le_mul hm1 hm2 (hB_nn α m) (Real.exp_pos _).le
  have hr_zero_mesh : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add ha_props.2.2.2
    rw [add_zero] at h
    exact h.congr fun m ↦ by push_cast; ring
  let Δ_full : ℝ := Real.log (20 / 17) / ℓ_conf
  have hΔ_full_pos : 0 < Δ_full := div_pos (Real.log_pos (by norm_num)) hℓ
  let δ_mesh : ℝ := ℓ_conf / (M₁ : ℝ)
  have hδ_mesh : 0 < δ_mesh := div_pos hℓ (Nat.cast_pos.mpr hM₁)
  let K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ := fun _ ↦ 0
  let S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun m ↦ latMixS (cube4 (N_lat m)) (charPlaq G F_sc.rep) (β_sc m) (a_lat m)
      (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv
        θ_sign α m)
  have hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      (∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) := by
    intro x n
    obtain ⟨e, he, hev⟩ := mc_meshContraction_twoLoop F_sc.rep hℓ M₁ K hK_top hKm β_sc hβ0 hcold
      (idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign)
      (fun α m σ ↦ (hP α m).1 σ) (fun α m σ γ U ↦ (hP α m).2.1 σ γ U) θ_sign hθ_sq
      (fun α m σ U ↦ (hP α m).2.2.1 σ U) (fun α m j σ U ↦ (hP α m).2.2.2.1 j σ U)
      (fun m ↦ m + 1) hr_zero_mesh (fun α m σ U V h ↦ (hP α m).2.2.2.2.1 σ U V h)
      (fun α m ↦ 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m) hBnd0 hBndsub
      (fun α m σ U ↦ (hP α m).2.2.2.2.2 σ U) x n
    have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by simpa using he.abs
    refine ⟨fun m ↦ max
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0,
      fun m ↦ |e m|, he', Eventually.of_forall fun m ↦ ?_, ?_⟩
    · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
    · filter_upwards [hev] with m hm
      exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m
  have hev_sw : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
      ∀ᶠ m : ℕ in atTop, ∀ i : Fin n, idcSwitchLevel base_renorm (αs i) ≤ m :=
    fun _ αs ↦ Filter.eventually_all.mpr fun i ↦ Filter.eventually_ge_atTop _
  let φ_tamed : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    latticeChannelObs4D L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr α m
  have hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m)
                (freeAlphaSchedule 1 a_lat 0 m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y| ≤
            ε_loc₁ m + |(0 : ℝ)| * (a_lat m) ^ (-(0 : ℤ)) *
              (6 * ((0 : ℕ) : ℝ) ^ 4 * (Fintype.card (MonoidHom.id G).ker : ℝ) *
                Real.exp (-(freeAlphaSchedule 1 a_lat 0 m * (1 / 2)))) := by
    intro n αs _ _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
    rw [sheetTamedCoverPlaq_monoidHom_id]; simp
  have hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m)
                (freeAlphaSchedule 1 a_lat 0 m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m))
                (ψ_sc (αs i) m)) y| ≤ ε₂ m := by
    intro n αs _ _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    filter_upwards [hev_sw n αs] with m hm y _ _
    have hfam : (fun i : Fin n ↦ centredShiftScale F_sc.wilsonPlaq
          (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m)) =
        fun i ↦ φ_tamed (αs i) m :=
      funext fun i ↦ by
        rw [hplaq, hβ_eq m]
        exact centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K base_renorm p_uv
          (hm i) (hmean0 (αs i) m)
    rw [sheetTamedCoverPlaq_monoidHom_id, hfam, hplaq, hβ_eq m, sub_self, abs_zero]
  have hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_tamed (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m))
                (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_sw n αs] with m hm
    have hfam : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i))
          (centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m)
            (cube4 (N_lat m)) (ψ_sc (αs i) m))) =
        fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_tamed (αs i) m) :=
      funext fun i ↦ by
        rw [hplaq, hβ_eq m, centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K
          base_renorm p_uv (hm i) (hmean0 (αs i) m)]
    rw [hfam, hplaq, hβ_eq m, sub_self]
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    subExpMGF_cover_to_quotient_schwinger_and_shell_growth F_sc (MonoidHom.id G) L F_faith hℓ
      hβc hδ_lo hδ_zero K hK_top hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs
      hc_AF hLat_af_ν₀ P_ctr β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
      hγ_lf hM_mgf hr_uv L_weib p_uv (fun _ ↦ 1) c_weib B_raw hc_weib hB_nn hB_sub ψ_sc
      (fun α m z ↦ (hraw_laws α m).1 z) (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
      (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hweib_joint
      one_pos 0 (fun _ ↦ 0) (fun _ ↦ 0) φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq
      hdiff_refl hrefl_sc_asymp hΔ_full_pos hδ_mesh K_mesh S_seq_full
      (fun n αs F_s ↦ hrefl_sc_asymp n αs F_s) hgapE_full
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k
  let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (1 * (a'_lat k)⁻¹ ^ (p_uv α)) (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = φ_tamed α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun _ _ _ _ ↦ by unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun _ x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_G_laws := fun β k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k
  have hToBasis_eq' : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U := by
    intro k α z U; rw [hobs_eq_ν α k]; simp_rw [hobs_eq_ν _ k]; exact hToBasis_lat_eq (ν k) α z U
  have hToBasis_schwinger := toBasis_schwinger_of_lat_eq_ics L N'_lat a'_lat β'_G φ'_G
    (fun β k ↦ (hφ_G_laws β k).2.2.2) S_mix hLat_mix SectorIdx secDim basisChan toBasis
    hToBasis_eq'
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 p_uv hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4
    (fun n us R F ↦ (hrot_sc_mc n us R F).comp hν.tendsto_atTop)
  have hSO3_sp := so3_scalar_pseudo_of_tensor_sys_ics sys
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k := fun k ↦ ha_props.1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) := ha_props.2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hward_ν : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s
    refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]; congr 2; funext j
    by_cases hj : j = i₀
    · subst hj; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne hj]; exact (hobs_eq_ν (ξ₀ j) k).symm
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 :=
    fun m_ord ξ₀ i₀ ν_dir G_s _ ↦
      euclid_ward_of_lat_symDiv_ics F_sc L F_faith N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k))
        ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _ hM_shell_ν hward_ν
        m_ord ξ₀ i₀ ν_dir G_s
  have hmean0_all : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G α k 0)) atTop (𝓝 0) := fun α ↦
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hmean0 α (ν k)).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp)
    (hmean0_all (embedTag4D .pseudoscalar0mp)) hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos
    (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1))
    (hmean0_all (embedTag4D (.stress2pp 0 1))) hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos
    (hν.tendsto_atTop.eventually hrefl_st)).2
  have hExc_weyl := identityCover_weyl_excited_of_reflPair_diff_pos L F_sc F_faith hplaq hℓ M₁
    β_cross δβ β_sc K ν₀ hν₀ hβ_eq base_renorm p_uv hZ_curv_symm hMix_symm θ_sign
    hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos hrefl_weyl S μ hμ S_mix hLat_mix sys hTimeRefl
  have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
    hν₀ base_renorm hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
  obtain ⟨hPoly_ne, hLoop_exc, hDim_unb, hLoc_noether_exc⟩ :=
    hSpec_red μ hμ S_mix hLat_mix sys hTimeRefl
  have hPoly_exc :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0 :=
    fun w hw ↦
      let ⟨R, hR, f, hf, hne⟩ := hPoly_ne w hw
      ⟨R, hR, f, hf, hvac_orth (embedPoly4D w) f, hne⟩
  obtain ⟨q_norm, α_loop, hα_pos, hLoop_up, hLoop_lo⟩ :=
    mcLoopPoly_rescaling_discharges_norm_bounds_of_p_uv_linear L.carrier.rep sys c_p_uv
      hp_loop_le hTimeRefl (fun p f ↦ hvac_orth (embedLoopPoly4D p) f) hLoop_exc
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope (fun a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow ↦ by
      obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
        hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
      exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩)
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  obtain ⟨Q, hrows, hQF⟩ := buildComplete_with_rows
    L F_faith hℓ hβc hδ_lo hδ_zero K hK_top hν hC₀ S hlaws
    (fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop) ho4 hEuclid hgap
    hUrs hc_AF
    (fun ε hε ↦ by
      obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
      exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
        hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩)
    renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_ge hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm α_loop hα_pos
    hLoop_up hLoop_lo hDim_unb hLoc_noether_exc r_base hr_base_pos opeBasis offScalarIdentityC
    wilsonC logPower ampBound hWilsonC_power_log_bound _ hOPE_rem
  exact ⟨Q, ν, hν, ⟨hrows.1, hrows.2.1, hrows.2.2⟩, hQF⟩

end Assembly

section OneTorusSequence

open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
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
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D

/-! ## Section 3. One schedule -/

/-- **THE REDUCED BUNDLE ALONG ONE SCHEDULE, AT ONE TOWER.** `ReducedTowerBoundsAtSchedule` of root
2631 with the tower in sight: one tower `T` for every subsequence and every limit family. -/
def ReducedTowerBoundsOfTower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_c : ℕ} (F_sc : FaithfulGaugeCarrier G d_c)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (T : CurvatureRenormTower4D) : Prop :=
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
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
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
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ReducedAt F_sc L F_faith ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal T

/-- The hypothesis at one tower gives the hypothesis of root 2631. -/
theorem reducedTowerBoundsAtSchedule_of_tower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_c : ℕ} (F_sc : FaithfulGaugeCarrier G d_c)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {T : CurvatureRenormTower4D}
    (h : ReducedTowerBoundsOfTower L F_sc ℓ_conf M₁ β_cross δβ_G β_sc K F_faith T) :
    ReducedTowerBoundsAtSchedule L F_sc ℓ_conf M₁ β_cross δβ_G β_sc K F_faith := by
  intro C₀ hC₀ S hlaws ho4 hreal ν₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨T, h hC₀ S hlaws ho4 hreal ν₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14⟩

/-- **ONE TORUS SEQUENCE, WITH THE ROWS OF THE TOWER.** The theorem
`complete_on_one_torus_sequence_of_annulus_orders_and_reduced_tower` of root 2631 at a tower in
sight. The proof is the proof there. -/
theorem complete_with_rows_on_one_torus_sequence
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ}
    (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ_G : ℕ → ℝ} (hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
    (hδG_zero : Tendsto δβ_G atTop (𝓝 0))
    (hβ_match : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
    (K : ℕ → ℕ) (hK_level : ∀ m : ℕ, m ≤ K m)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hlayer2A_at :
      CoverAnnulusOrdersLayer2AHyp L F_sc ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    {T : CurvatureRenormTower4D}
    (hred :
      ReducedTowerBoundsOfTower L F_sc ℓ_conf M₁ β_cross δβ_G
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K F_faith T) :
    Nonempty (GroundedYangMills4D G L) ∧
    ∃ (Q : ClayCompleteYangMills4D G L) (ν : ℕ → ℕ), StrictMono ν ∧
      RowsOfTheTower Q T (twoLoopTorusSide M₁ K) ν ∧
      ∃ QF : ClayCompleteFaithfulYangMills4D G F_faith, QF.L = L ∧ HEq QF.clay Q ∧
        ∀ (p : ClosedLoopPoly4D) (k : ℕ),
          QF.faithfulLoopMix p k = T.auxLoopMix p (ν k) := by
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  have hK_top : Tendsto K atTop atTop := tendsto_atTop_mono hK_level tendsto_id
  have hlayer3A_at :=
    layer3A_transfer_of_same_plaq_and_killing L F_sc hplaq hcR ℓ_conf (M₁ := M₁) hβc hδG_lo
      hδG_zero K hK_top fun m ↦ by
        rw [hβ_match m]
        exact hcold₁ m
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) :=
    diagonal_decay L hℓ F_sc.hc_R_pos K hK_level
  obtain ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, hC_ann, huv_pos, huv_le1, hδ4, hann_uv,
    hmid_tendsto, hcoarse_af, hUrs_F⟩ :=
    hlayer2A_at
  have h2A_unified :
      ∃ (C_lin : ℝ), 1 ≤ C_lin ∧
        0 < cAFCube L.repDim F_sc.c_R (simpleLieDim L) ∧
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
                twoPointRadialAF (cAFCube L.repDim F_sc.c_R (simpleLieDim L))
                  (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (Z_F m) ^ 2 *
              latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
    obtain ⟨_hCann, hClin_ge1, hcAF_sc_pos, _hann, hoffB_lin, _hiso, hrot_F, hLat_af_F,
      ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
      faithful_layer2A_of_annulus_orders_midpointTendsto_and_coarseAF L F_sc hℓ
        hC_ann huv_pos huv_le1 hK_top β_sc aSeq s₁ hann_uv hmid_tendsto hcoarse_af
    refine ⟨2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
      hcAF_sc_pos, ?_, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
    intro k δ hδ
    refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
    have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
      nlinarith
    have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
      pow_nonneg (le_trans zero_le_one hClin_ge1) k
    have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
    exact (hm y hy_sh hy_bl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)
  obtain ⟨C_lin, hClin_ge1, hcAF_sc_pos, hoffB_F, hrot_F, hLat_af_F,
      ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩ :=
    h2A_unified
  have hNg_pos : 0 < simpleLieDim L := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := hklaws.2.2.1
  have hcAF_eq :
      ρ ^ 2 * cAFCube L.repDim F_sc.c_R (simpleLieDim L) =
        cAFCube L.repDim (killingRatio L) (simpleLieDim L) := hklaws.2.2.2.2.2.1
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
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad :
        twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
            (euclidNorm4 (x 0 - x 1)) =
          ρ ^ 2 * twoPointRadialAF (cAFCube L.repDim F_sc.c_R (simpleLieDim L))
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
            twoPointRadialAF (cAFCube L.repDim F_sc.c_R (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))|) ≤ ρ ^ 2 * (ε / ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ :=
    quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
      (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L)))
      K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  have hspec :=
    hred hC₀_ge1 S hlaws ho4 hreal ν₀ hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀
      hconv_G hEuclid hgap hSchw1_zero hUrs hLat_af_ν₀
  have hQ :=
    complete_with_rows_of_reducedAt L F_sc hplaq hcR hℓ F_faith hβc hδG_lo
      hδG_zero β_sc K hK_top hK_level hβ_match hcold₁ hν₀ hC₀_ge1 S hlaws hconv_G ho4 hreal
      hEuclid hgap hSchw1_zero hUrs hcAF_G_pos hLat_af_ν₀ le_rfl hspec
  exact ⟨hgrounded, hQ⟩

end OneTorusSequence

section EndTheorem

open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Filter Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.MultiChannelWightmanAndEMT4D

/-! ## Section 4. The end theorem with its rows -/

/-- **THE END THEOREM AT THE REDUCED SURFACE, WITH THE ROWS OF THE TOWER.** For a simply connected
compact simple group with a faithful carrier: from one cold schedule, the moment bounds of the
centred annulus mean with the three other clauses of the second premise, and the reduced bundle
along the schedule at the tower `T`, the target exists, and its rows are the rows of `T` along
one strictly increasing sequence of levels; so are the rows of the faithful system over it. -/
theorem complete_with_rows_of_cold_schedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {T : CurvatureRenormTower4D}
    (hred : ReducedTowerBoundsOfTower L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e) K
      F_faith T) :
    Nonempty (GroundedYangMills4D G L) ∧
    ∃ (Q : ClayCompleteYangMills4D G L) (ν : ℕ → ℕ), StrictMono ν ∧
      RowsOfTheTower Q T (twoLoopTorusSide M K) ν ∧
      ∃ QF : ClayCompleteFaithfulYangMills4D G F_faith, QF.L = L ∧ HEq QF.clay Q ∧
        ∀ (p : ClosedLoopPoly4D) (k : ℕ),
          QF.faithfulLoopMix p k = T.auxLoopMix p (ν k) := by
  obtain ⟨hb, hlo, h0, hcold⟩ := hcs
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith b e
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ b := by
    rw [← hslope]
    exact hb
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ e m := fun m ↦ by
    rw [← hslope]
    exact hlo m
  exact complete_with_rows_on_one_torus_sequence L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ hb hlo hcold hβc hδG h0
    (fun m ↦ (hid m).1) K hK F_faith h2A hred

end EndTheorem

end

end Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D
