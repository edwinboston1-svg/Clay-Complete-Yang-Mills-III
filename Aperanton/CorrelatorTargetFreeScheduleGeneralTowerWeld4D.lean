import Aperanton.CorrelatorTargetFreeScheduleWeld4D

/-!
# The free-schedule route to the Clay target on the correlators, for a GENERAL renormalisation tower
  (`Aperanton.CorrelatorTargetFreeScheduleGeneralTowerWeld4D`)

Staked before any library text of this file in section 13.19 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, row `GTW1`.
2026-12-03.

## What this file proves

`GTW1` (`clayCompleteCorrelator_of_freeSchedule_generalTower_and_ward_ope`): the row `FSW2` of
`Aperanton.CorrelatorTargetFreeScheduleWeld4D` with the fully centred tower
`mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm` replaced by an ARBITRARY tower
`renorm : CurvatureRenormTower4D` with the four clauses the library's general-tower weld
`layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope` asks of it: `hc_sub_zero` (no trace
subtraction), `hMix_symm` (the symmetries of the curvature mixing), `hTr_zero` (no trace part of
the curvature subtraction) and `hSub_symm` (the antisymmetries of the curvature subtraction),
beside `hz_tr_ne`, `hZ_tr_lim` and `hZ_curv_symm`. The sides, spacings, couplings and field scales
are arbitrary sequences, as in `FSW2`; the conclusion is
`Nonempty (ClayCompleteCorrelatorYangMills4D G L)`.

The statement is the statement of `FSW2` with the tower block cut from the library's general-tower
weld; the proof is the proof of `FSW2` with three steps changed: the curvature symmetries are
`curvQuad_channelState_symmetries_with_sub`, the trace anomaly takes `hc_sub_zero`, and the
mean-zero step of the centred tower is not needed.

## Why

The library's consumer of its primitive Layer-3B bundle
(`layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope`) ends at the general-tower weld, with a
subsequence of the mix-centred tower. `GTW1` is that end on a free schedule and for the target on
the correlators.

## The hypotheses it takes

Those of `FSW2` (the lattice limit with its laws, its gap, its vanishing one-point function, its
non-zero fourth cumulant, the leading and the two-loop matching of the site two-point functions,
and the Layer-3B data: the mixed limits with their shell bounds, the tensor system, the time
reflection, the gap of the mixed system, the Ward clause, the excitation and spectral clauses, the
Noether clause, the operator-product data), typed on the tower `renorm`, and the four tower
clauses above.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.CorrelatorTargetFreeScheduleGeneralTowerWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.QuotientCoverAndUVEquiv4D (faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange)
open SynthesisCrownCenteredRenormWeld
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D

noncomputable section

/-- **`GTW1`.** The free-schedule route to the Clay-complete target on the correlators for an
    arbitrary renormalisation tower with the four clauses of the library's general-tower weld. -/
theorem clayCompleteCorrelator_of_freeSchedule_generalTower_and_ward_ope
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_sub k)
    (ha_zero : Tendsto a_sub atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop)
    (β_sub : ℕ → ℝ) (hβ_pos : ∀ k : ℕ, 0 < β_sub k)
    (hβ_top : Tendsto β_sub atTop atTop)
    (Z_sub : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (β_sub k)
          (cube4 (N_sub k))
          (a_sub k)
          (rescaledCubeField L.carrier
            (Z_sub k)
            (β_sub k)
            (cube4 (N_sub k))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (β_sub k)
            (cube4 (N_sub k))
            (a_sub k)
            (rescaledCubeField L.carrier
              (Z_sub k)
              (β_sub k)
              (cube4 (N_sub k))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L N_sub
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_sub k))) a_sub β_sub
      (fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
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
    (hLat_mix :
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
            (a_sub k) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
              (fun j ↦ rescaledCubeField L.carrier
                (Z_sub j)
                (β_sub j) (cube4 (N_sub j))) renorm (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell :
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_sub k : ℝ) * a_sub k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
              (a_sub k) n
              (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
                (fun j ↦ rescaledCubeField L.carrier
                  (Z_sub j)
                  (β_sub j) (cube4 (N_sub j))) renorm (αs r) k) y| ≤
              M_shell n αs δ)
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
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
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
    (q_norm : ℕ)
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
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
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
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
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
    (hLocal_noether :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_sub k))
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun k x g U ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun k x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  let tubeFn := mcSystemTubeKernel sys hTimeRefl
  have hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
  have hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
  have hScalar := mcSystemTubeKernel_scalar_eq sys hTimeRefl hC₀ hlaws ho4 hreal
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hLoc := mc_boundaryDist_locality sys hHolo hPoly hBridge
  obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys hHolo hBridge
  have hpos_W := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    (canonicalWickPhaseInr θ_sign) S_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_c := correlatorAFClause_of_offDiag_lattice_twoLoopMatch L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hLat_af
    mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2
  have hCurv := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_symm hTr_zero hSub_symm (canonicalWickPhaseInr θ_sign)
    (canonicalWickPhaseInr_norm θ_sign) S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix hSO3_sp tubeFn hHolo
    hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim (canonicalWickPhaseInr θ_sign) S_mix hLat_mix
    tubeFn hHolo hPoly hBridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
    S_mix hLat_mix M_shell hM_shell tubeFn hHolo hPoly
    hScalar hBridge hLoc hPseudo hStress hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    sys.hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix tubeFn hHolo hPoly hBridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hAnom.1 hAnom.2
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hNoether_pair :
      ∀ (r s : ℕ) (αs : Fin r → pair.1.ChannelIdx) (βs : Fin s → pair.1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let φ_g := pair.1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := pair.1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp pair.1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ)
          atTop
          (𝓝 ⟪φ_g, P_borchers pair.1 ν_dir
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ) := by
    intro r s αs βs R₀ hR₀ f g hf hg ν_dir
    dsimp only
    simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
    exact hLocal_noether r s αs βs hR₀ f g hf hg ν_dir
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder pair.1 pair.2 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom.2 hStress00_nonzero hNoether_pair
  let jw4 := reconstructWilsonOPEClauseAt4D (base := base) (jw1 := pair.1) (c_AF := c_AF)
    (tp := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) hc_AF jw2_c.hShortDistance_af_limit
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder
  let Q : ClayCompleteCorrelatorYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := pair.1
      jw2_asymptotic_freedom := jw2_c
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := pair.2 }
  exact ⟨Q⟩

end

end Aperanton.CorrelatorTargetFreeScheduleGeneralTowerWeld4D
