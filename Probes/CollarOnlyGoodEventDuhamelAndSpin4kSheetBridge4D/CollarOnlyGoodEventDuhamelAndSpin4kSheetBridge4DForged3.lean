/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

/-!
# Forged Control 3 for `CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D`

Weakens `hγ_pos : 0 < γ_ct` to `hγ_pos : 0 ≤ γ_ct` in `M_L2`-free
`growingNearRadiusCollar_of_combesThomas` (`COGS2d`). Must fail with
`errors = 1, warnings = 0, mvars = 0` (paired with verbatim `unbent_forged3` and refuted in
`Probe` `K5` at `γ_ct = 0`).
-/

set_option autoImplicit false

namespace Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged3

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D Aperanton.PlaquetteChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

theorem forged3_growingNearRadiusCollar_of_nonneg_gamma
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    {ℓ_conf ε₀ C_ct γ_ct : ℝ} (hℓ : 0 < ℓ_conf)
    (hε₀ : 0 < ε₀) (hCct : 0 < C_ct) (hγ_pos : 0 ≤ γ_ct)
    (hct_ball : ∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : G_sc → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : G_sc, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) →
          f_in U₁ = f_in U₂) →
      (∀ U : Link4D (cube4 M) → G_sc, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ))))
    (hct_sched : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (ε_near ε_cent : ℕ → ℝ),
          (∀ m : ℕ, 0 ≤ ε_near m) ∧ (∀ m : ℕ, 0 ≤ ε_cent m) ∧
          Tendsto ε_near atTop (𝓝 0) ∧ Tendsto ε_cent atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
              twoLoopSpacing ℓ_conf M₁ m / 4) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < cogsDyadicRadius m →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤
                ε_near m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6) ∧
            |siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
              siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε_cent m) :
    GrowingNearRadiusCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf :=
  growingNearRadiusCollar_of_combesThomas F_sc L π_G π hπG_cont hπG_cent hπ_cont hπ_surj
    hπG_ker_fin hπ_ker_fin (ℓ_conf := ℓ_conf) hℓ
    ⟨ε₀, C_ct, γ_ct, hε₀, hCct, hγ_pos, hct_ball, hct_sched⟩

end Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged3
