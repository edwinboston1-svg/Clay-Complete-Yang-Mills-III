/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

/-!
# Probe, Verbatim Unbent Controls, & Compiled Countermodels for
# `CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D`
-/

set_option autoImplicit false

namespace Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DProbe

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

noncomputable section

/-- Verbatim unbent positive copy of `Forged1` (`hβG : β_G ≠ 0`). -/
theorem unbent_forged1
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    [Fintype π_G.ker]
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {β_G : ℝ} (hβG : β_G ≠ 0) (α Δβ : ℝ) (u : G_sc) :
    bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
        (killingCouplingRatio F_sc L * β_G + Δβ) u -
      (β_G * (L.repDim : ℝ) - (killingCouplingRatio F_sc L * β_G + Δβ) * (d_sc : ℝ)) =
    β_G * (L.repDim : ℝ) * killingRatio L * singlePlaqQuarticDefect F_sc L π_G 1 u +
      Δβ * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
      Real.log (sheetWeight F_sc π_G α u) := by
  obtain ⟨hdecomp, _⟩ := bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
    F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat
  exact hdecomp (β_G := β_G) hβG α Δβ u

/-- Verbatim unbent positive copy of `Forged2` (`hα : 0 < α`). -/
theorem unbent_forged2
    {β_G α : ℝ} (hβG : 0 < β_G) (hα : 0 < α) :
    ∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧ semiSpin4kCover 2 z_minus = 1 ∧
      @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kCover_ker_finite le_rfl).fintype
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
        β_G α z_minus <
      @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kCover_ker_finite le_rfl).fintype
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
        β_G α 1 := by
  obtain ⟨z_m, hne, hker, _, hlt⟩ :=
    spin8_semiSpin8_sheetTamed_and_separatedShell_weld.2.2.2.2.2.1
  exact ⟨z_m, hne, hker, hlt (β_G := β_G) (α := α) hβG hα⟩

/-- Verbatim unbent positive copy of `Forged3` (`hγ_pos : 0 < γ_ct`). -/
theorem unbent_forged3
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
    (hε₀ : 0 < ε₀) (hCct : 0 < C_ct) (hγ_pos : 0 < γ_ct)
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

/-- Verbatim unbent positive copy of `Forged4` (`centralKernelPlaqGap F_sc π_G / 4`). -/
theorem unbent_forged4
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ) :
    ∃ c_coerc : ℝ, 0 < c_coerc ∧ c_coerc ≤ killingCouplingRatio F_sc L ∧
      ∀ (u : G_sc), (d_sc : ℝ) - F_sc.wilsonPlaq u ≤
          @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype / 4 →
        c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  obtain ⟨c_coerc, hc_pos, hc_le, hcoerc⟩ :=
    (bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
      F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat).2.2.1 hfaith_G
  exact ⟨c_coerc, hc_pos, hc_le, fun u hu ↦ (hcoerc u hu).1⟩

/-- **K1:** Concrete `Spin(8) → SemiSpin(8)` (`k = 2`) verification of `COGS1a`, `COGS1b`,
    `COGS2c` (`SeparatedShellSpin4kCollarHyp` → `SheetTamedSpin4kCollarOnlyHyp`), and `COGS4a`. -/
theorem k1_spin8_semiSpin8_invariants_and_separatedShell_transfer :
    killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) =
      killingRatio (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ∧
    oneLoopBetaSlope4D (SemiSpin4kGroup 2) (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) =
      oneLoopBetaSlope4D (Spin4kGroup 2) (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ∧
    hasenfratzOneLoopShift (spin4kDiracFaithfulCarrier 2 le_rfl)
      (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (semiSpin4kCarrierHom 2 le_rfl)
      (semiSpin4kCarrierHom_props 2 le_rfl).1
      (semiSpin4kCarrierHom_props 2 le_rfl).2.1
      (semiSpin4kCarrierHom_props 2 le_rfl).2.2.1 =
      identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ∧
    (∀ (β Z a : ℝ) (y : SpacetimeN 2),
      siteCorr (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β (cube4 4) a
        (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier Z β (cube4 4))
        2 y =
      siteCorr (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β (cube4 4)
        a (rescaledCubeField (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier Z β
          (cube4 4)) 2 y) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      SeparatedShellSpin4kCollarHyp 2 le_rfl ℓ_conf →
      GrowingNearRadiusCollarBridgeIIHyp
        (spin4kDiracFaithfulCarrier 2 le_rfl)
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
        (semiSpin4kCover 2) (semiSpin4kCarrierHom 2 le_rfl)
        (continuous_semiSpin4kCover 2)
        (semiSpin4kCarrierHom_props 2 le_rfl).1
        (semiSpin4kCarrierHom_props 2 le_rfl).2.1
        (semiSpin4kCover_ker_finite le_rfl)
        (semiSpin4kCarrierHom_props 2 le_rfl).2.2.1 ℓ_conf) := by
  have hinv := spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq 2 le_rfl
  have hw := spin8_semiSpin8_sheetTamed_and_separatedShell_weld
  exact ⟨hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hw.2.2.2.1,
    fun β Z a y ↦ hinv.2.2.2.2.2.2.2.2.2.2.2.2 β Z 4 a 2 y,
    fun hℓ hsep ↦ growingNearRadiusCollar_of_separatedShell
      (spin4kDiracFaithfulCarrier 2 le_rfl)
      (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (semiSpin4kCover 2) (semiSpin4kCarrierHom 2 le_rfl)
      (continuous_semiSpin4kCover 2)
      (surjective_semiSpin4kCover 2)
      hinv.2.2.1
      (semiSpin4kCarrierHom_props 2 le_rfl).1
      (semiSpin4kCarrierHom_props 2 le_rfl).2.1
      (semiSpin4kCover_ker_finite le_rfl)
      (semiSpin4kCarrierHom_props 2 le_rfl).2.2.1
      hinv.2.1 hℓ hsep⟩

/-- **K2:** Concrete `SU(2) → SO(3)` & `SU(3)` verification of `COGS2b`,
    `twoPoint_siteCorr_centering_shift_eq_sq`, and `COGS4b`. -/
theorem k2_su2_so3_schedule_var_centering_and_su3_duhamel_var_check
    (hcentG : sun2ToSO3Group.ker ≤ Subgroup.center (SUNGroup 2))
    (hfaith3 : Function.Injective so3IsCompactConnectedSimpleLieGroup.carrier.rep.ρ) :
    faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl)
      (0 : Link4D (cube4 4) → (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) ∈
      globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) 1 4 ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 4 ∧
    (∀ (Z β₀ β₁ a : ℝ) (y : SpacetimeN 2),
      siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β₀ (cube4 4) a
          (aff Z
            (fieldMean
              (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) β₁
              (cube4 4)
              (plaqCubeCellField
                (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group)))
            (plaqCubeCellField
              (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group))) 2 y -
        siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β₀ (cube4 4) a
          (aff Z
            (fieldMean (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β₀ (cube4 4)
              (plaqCubeCellField
                (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group)))
            (plaqCubeCellField
              (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group))) 2 y =
        (Z *
          (fieldMean (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β₀ (cube4 4)
              (plaqCubeCellField
                (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group)) -
            fieldMean
              (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) β₁
              (cube4 4)
              (plaqCubeCellField
                (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘
                  sun2ToSO3Group)))) ^ 2) ∧
    (∃ ε_diffVar : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
      Tendsto (fun m : ℕ ↦ ((cogsNearRadius m : ℝ) ^ 6) ^ 2 * ε_diffVar m)
        atTop (𝓝 0)) ∧
    ∃ (C_var B_min δ_0 : ℝ), 0 < C_var ∧ 2 ≤ B_min ∧ 0 < δ_0 ∧
      ∀ {β_G : ℝ}, B_min ≤ β_G → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        duhamelActionExpect (linkHaar4D (SUNGroup 3) (cube4 4))
          (wilsonAction4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_G)
          (wilsonAction4D
            (@sheetTamedCoverPlaq (SUNGroup 3) (SUNGroup 3) _ _ _ 3
              (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
              (identityKerFin (SUNGroup 3)).fintype
              (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G 0)
            β_G)
          (fun U ↦
            (@bridgeIIPlaqActionDiff (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                (identityKerFin (SUNGroup 3)).fintype
                (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G 0
                β_G (plaquetteHolonomy4D U (originPlaq4D 4)) -
              duhamelActionExpect (linkHaar4D (SUNGroup 3) (cube4 4))
                (wilsonAction4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_G)
                (wilsonAction4D
                  (@sheetTamedCoverPlaq (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                    (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                    (identityKerFin (SUNGroup 3)).fintype
                    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G 0)
                  β_G)
                (fun V ↦ @bridgeIIPlaqActionDiff (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                  (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                  (identityKerFin (SUNGroup 3)).fintype
                  (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G 0
                  β_G (plaquetteHolonomy4D V (originPlaq4D 4))) t) ^ 2) t ≤
          C_var * ((Real.log β_G) ^ 4 / β_G ^ 2 +
            1 +
            (β_G ^ 2 + 0 ^ 2 + 1) *
              β_G ^ (8 * Module.finrank ℝ (sunFaithfulGaugeCarrier 3 (by decide)).lieAlg) *
              Real.exp (-((1 / 2 : ℝ) * min (β_G * δ_0) 0))) := by
  have hc := su2_so3_su3_e6Ad_separatedShell_and_actionDiffVar_checks
  have hsched := (bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Group sun2ToSO3Group_continuous_surjective_compat.1
    sun2ToSO3Group_continuous_surjective_compat.2.1 hcentG sun2ToSO3GroupKerFin
    sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2
    sun2ToSO3Group_continuous_surjective_compat.2.2 hfaith3 0).2
    one_pos (M₁ := 1) le_rfl
    (δβ := fun _ ↦ 0)
    (fun _ ↦ neg_nonpos.mpr
      (oneLoopSlope_and_dyadicStep_pos (SONGroup 3) so3IsCompactConnectedSimpleLieGroup).1.le)
    tendsto_const_nhds id
  obtain ⟨ε_dv, hdv_nn, _, hdv_12, _, _⟩ := hsched
  obtain ⟨C_v, B_m, δ_0, hCv, hBm, hδ0, hbd⟩ := hc.2.1.2.2
  have hsF2 := (faithful_wilsonPlaq_laws (sunFaithfulGaugeCarrier 2 le_rfl)).2.1
  have hsP3 := so3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq.comp
    sun2ToSO3Group_continuous_surjective_compat.1
  refine ⟨hc.1.2.2.2.1, hc.1.1,
    fun Z β₀ β₁ a y ↦
      twoPoint_siteCorr_centering_shift_eq_sq hsF2 hsP3 Z β₀ β₁ (M := 4) a y,
    ⟨ε_dv, hdv_nn, hdv_12⟩,
    ⟨C_v, B_m, δ_0, hCv, hBm, hδ0, fun {β_G} hβ t ht ↦ ?_⟩⟩
  have h0 := hbd (M := 4) (n := 2) rfl hβ le_rfl t ht (originPlaq4D 4)
  simpa only [zero_mul, neg_zero, Real.exp_zero] using h0

/-- **K3 (Compiled Countermodel to `Forged1`):**
    At `β_G = 0` (`0 ≤ (0 : ℝ)`, satisfying `Forged1`'s weakened hypothesis) on
    `SU(2) → SO(3)` with `α = 1, Δβ = 0, u = 1`, LHS `= 0` whereas
    `RHS = Real.log (sheetWeight F₂ π_G 1 1) < 0` (`LHS ≠ RHS`), refuting `Forged1`! -/
theorem k3_forged1_countermodel_at_zero_beta :
    (0 : ℝ) ≤ 0 ∧
    @bridgeIIPlaqActionDiff (SUNGroup 2) (SONGroup 3) _ _ _ 2
        (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype
        so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 1
        (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup * 0 + 0) 1 -
      (0 * (so3IsCompactConnectedSimpleLieGroup.repDim : ℝ) -
        (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup * 0 + 0) * 2) ≠
    0 * (so3IsCompactConnectedSimpleLieGroup.repDim : ℝ) *
        killingRatio so3IsCompactConnectedSimpleLieGroup *
        singlePlaqQuarticDefect (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 1 +
      0 * (2 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 1) +
      Real.log (@sheetWeight (SUNGroup 2) (SONGroup 3) _ _ _ 2
        (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype 1 1) := by
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  let _ : Fintype sun2ToSO3Group.ker := sun2ToSO3GroupKerFin.fintype
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  refine ⟨le_rfl, ?_⟩
  obtain ⟨z_sub, hz_ne⟩ :=
    (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0}
      so3_not_simplyConnectedSpace_and_guard_refusal.1 sun2ToSO3Group hpG.1 hpG.2.1).1
  have hlhs0 : bridgeIIPlaqActionDiff F₂ sun2ToSO3Group L₃.carrier.wilsonPlaq 0 1
        (killingCouplingRatio F₂ L₃ * 0 + 0) 1 -
      (0 * (L₃.repDim : ℝ) - (killingCouplingRatio F₂ L₃ * 0 + 0) * 2) = 0 := by
    unfold bridgeIIPlaqActionDiff; ring
  have hrhs_eq : 0 * (L₃.repDim : ℝ) * killingRatio L₃ *
        singlePlaqQuarticDefect F₂ L₃ sun2ToSO3Group 1 1 +
      0 * (2 - F₂.wilsonPlaq 1) + Real.log (sheetWeight F₂ sun2ToSO3Group 1 1) =
      Real.log (sheetWeight F₂ sun2ToSO3Group 1 1) := by ring
  have hsw_pos_lt1 : 0 < sheetWeight F₂ sun2ToSO3Group 1 1 ∧
      sheetWeight F₂ sun2ToSO3Group 1 1 < 1 := by
    unfold sheetWeight
    let f : sun2ToSO3Group.ker → ℝ := fun w ↦ Real.exp (1 * F₂.wilsonPlaq (w.1⁻¹ * 1))
    have hf1 : f 1 = Real.exp (1 * F₂.wilsonPlaq 1) := by dsimp only [f]; simp
    have hfz_pos : 0 < f z_sub := Real.exp_pos _
    have hpair : f 1 + f z_sub ≤ ∑ w : sun2ToSO3Group.ker, f w := by
      have hsub : ({1, z_sub} : Finset sun2ToSO3Group.ker) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub fun w _ _ ↦
        (Real.exp_pos (1 * F₂.wilsonPlaq (w.1⁻¹ * 1))).le
      rwa [Finset.sum_pair hz_ne.symm] at hsum
    have hden_gt : Real.exp (1 * F₂.wilsonPlaq 1) < ∑ w : sun2ToSO3Group.ker, f w := by
      linarith only [hf1, hfz_pos, hpair]
    have hden_pos : 0 < ∑ w : sun2ToSO3Group.ker, f w :=
      lt_trans (Real.exp_pos _) hden_gt
    exact ⟨div_pos (Real.exp_pos _) hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩
  have hlog_neg : Real.log (sheetWeight F₂ sun2ToSO3Group 1 1) < 0 :=
    Real.log_neg hsw_pos_lt1.1 hsw_pos_lt1.2
  rw [hlhs0, hrhs_eq]
  exact hlog_neg.ne'

/-- **K4 (Compiled Countermodel to `Forged2`):**
    At `β_G = 1 > 0` and `α = 0 ≥ 0`, `sheetTamedCoverPlaq` agrees on `z_minus` and `1`,
    refuting `Forged2`'s strict `<` conclusion! -/
theorem k4_forged2_countermodel_spin8_semiSpin8_zero_alpha_not_strict :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧
    ¬ (∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧ semiSpin4kCover 2 z_minus = 1 ∧
      @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kCover_ker_finite le_rfl).fintype
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
        1 0 z_minus <
      @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kCover_ker_finite le_rfl).fintype
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
        1 0 1) := by
  let _ : Fintype (semiSpin4kCover 2).ker := (semiSpin4kCover_ker_finite le_rfl).fintype
  refine ⟨one_pos, le_rfl, ?_⟩
  rintro ⟨z_m, _, hker, hlt⟩
  have hsw_eq : sheetWeight (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2) 0 z_m =
      sheetWeight (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2) 0 1 := by
    unfold sheetWeight
    simp only [zero_mul, Real.exp_zero]
  have heq : sheetTamedCoverPlaq (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq 1 0 z_m =
      sheetTamedCoverPlaq (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq 1 0 1 := by
    unfold sheetTamedCoverPlaq
    rw [hker, map_one, hsw_eq]
  exact (lt_irrefl _) (heq ▸ hlt)

/-- **K5 (Compiled Countermodel to `Forged3`):**
    At `γ_ct = 0` (`0 ≤ (0 : ℝ)`),
    `Real.exp (-((0 : ℝ) * ((cogsDyadicRadius m / 2 : ℕ) : ℝ))) = 1` does NOT decay to `0`
    (`¬ Tendsto ... (𝓝 0)`). -/
theorem k5_forged3_countermodel_zero_gamma_dyadic :
    (0 : ℝ) ≤ 0 ∧
    (∀ m : ℕ, Real.exp (-((0 : ℝ) * ((cogsDyadicRadius m / 2 : ℕ) : ℝ))) = 1) ∧
    ¬ Tendsto (fun m : ℕ ↦ Real.exp (-((0 : ℝ) * ((cogsDyadicRadius m / 2 : ℕ) : ℝ))))
        atTop (𝓝 0) := by
  have heq1 : ∀ m : ℕ, Real.exp (-((0 : ℝ) * ((cogsDyadicRadius m / 2 : ℕ) : ℝ))) = 1 :=
    fun m ↦ by rw [zero_mul, neg_zero, Real.exp_zero]
  refine ⟨le_rfl, heq1, fun h0 ↦ ?_⟩
  simp_rw [heq1] at h0
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at h10

/-- **K6 (Compiled Countermodel to `Forged4`):**
    On `SU(2) → SO(3)`, `z ∈ sun2ToSO3Group.ker \ {1}` satisfies `Forged4`'s weakened hypothesis
    `(2 : ℝ) - F₂.wilsonPlaq z ≤ 2 * 2` while
    `3 - L₃.carrier.wilsonPlaq (sun2ToSO3Group z) = 0`, refuting
    `c_coerc * ((2 : ℝ) - F₂.wilsonPlaq z) ≤ 3 - L₃.carrier.wilsonPlaq (π_G z)` for all
    `0 < c_coerc`! -/
theorem k6_forged4_countermodel_nontrivial_ker :
    ∃ z : SUNGroup 2, z ≠ 1 ∧ sun2ToSO3Group z = 1 ∧
      (2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq z ≤ 2 * (2 : ℝ) ∧
      0 < (2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq z ∧
      (so3IsCompactConnectedSimpleLieGroup.repDim : ℝ) -
        so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (sun2ToSO3Group z) = 0 ∧
      ∀ {c_coerc : ℝ}, 0 < c_coerc →
        ¬ (c_coerc * ((2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq z) ≤
          (so3IsCompactConnectedSimpleLieGroup.repDim : ℝ) -
            so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (sun2ToSO3Group z)) := by
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  let _ : Fintype sun2ToSO3Group.ker := sun2ToSO3GroupKerFin.fintype
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  obtain ⟨z_sub, hz_ne⟩ :=
    (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0}
      so3_not_simplyConnectedSpace_and_guard_refusal.1 sun2ToSO3Group hpG.1 hpG.2.1).1
  have hz_val_ne : (z_sub.1 : SUNGroup 2) ≠ 1 := fun h ↦ hz_ne (Subtype.ext h)
  have hlaws := faithful_wilsonPlaq_laws F₂
  have hhi : (2 : ℝ) - F₂.wilsonPlaq z_sub.1 ≤ 2 * (2 : ℝ) := by
    have hlo : -(2 : ℝ) ≤ F₂.wilsonPlaq z_sub.1 :=
      neg_le_of_abs_le (hlaws.2.2.2.2.2.1 z_sub.1)
    linarith only [hlo]
  have hdef_pos : 0 < (2 : ℝ) - F₂.wilsonPlaq z_sub.1 := by
    have hle : F₂.wilsonPlaq z_sub.1 ≤ (2 : ℕ) := le_of_abs_le (hlaws.2.2.2.2.2.1 z_sub.1)
    have hlt : F₂.wilsonPlaq z_sub.1 < (2 : ℕ) :=
      lt_of_le_of_ne hle fun heq ↦ hz_val_ne ((hlaws.2.2.2.2.2.2.2 z_sub.1).mp heq)
    have hlt2 : F₂.wilsonPlaq z_sub.1 < (2 : ℝ) := by simpa only [Nat.cast_ofNat] using hlt
    linarith
  have hw_z : (L₃.repDim : ℝ) - L₃.carrier.wilsonPlaq (sun2ToSO3Group z_sub.1) = 0 := by
    rw [z_sub.2, Aperanton.Peristrophe.wilsonPlaq_one L₃.carrier, sub_self]
  refine ⟨z_sub.1, hz_val_ne, z_sub.2, hhi, hdef_pos, hw_z, fun {c_coerc} hc hle ↦ ?_⟩
  rw [hw_z] at hle
  linarith [mul_pos hc hdef_pos]

/-- **K7:** Concrete verification of `cogsNearRadius 0 = 4`, `cogsDyadicRadius 0 = 5`,
    `5 ≤ cogsDyadicRadius m`, and `all20_separatedShell_and_sheetTamed_layer3A_master_weld` on
    `CompactSimpleGaugeFamily.e6Ad`. -/
theorem k7_cogsRadii_and_e6Ad_master_weld :
    cogsNearRadius 0 = 4 ∧
    cogsDyadicRadius 0 = 5 ∧
    (∀ m : ℕ, 5 ≤ cogsDyadicRadius m) ∧
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F),
      L_F.quotientDatum = CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum ∧
      ¬ SimplyConnectedSpace G_F ∧
      Function.Injective L_F.carrier.rep.ρ := by
  have hc0 : cogsNearRadius 0 = 4 := by unfold cogsNearRadius; simp
  have hd0 : cogsDyadicRadius 0 = 5 := by unfold cogsDyadicRadius; decide
  have hd_ge : ∀ m : ℕ, 5 ≤ cogsDyadicRadius m := fun m ↦
    Nat.add_le_add_right Nat.one_le_two_pow 4
  refine ⟨hc0, hd0, hd_ge, ?_⟩
  rcases all20_separatedShell_and_combesThomas_layer3A_master_weld .e6Ad with
    ⟨hcyc, _⟩ | ⟨_, _, hsp, _⟩ | ⟨_, hex⟩
  · cases hcyc
  · cases hsp
  · obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hq, hnot_sc, hfaith, _, _, _, _⟩ := hex
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hq, hnot_sc, hfaith⟩

end

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms k1_spin8_semiSpin8_invariants_and_separatedShell_transfer
#print axioms k2_su2_so3_schedule_var_centering_and_su3_duhamel_var_check
#print axioms k3_forged1_countermodel_at_zero_beta
#print axioms k4_forged2_countermodel_spin8_semiSpin8_zero_alpha_not_strict
#print axioms k5_forged3_countermodel_zero_gamma_dyadic
#print axioms k6_forged4_countermodel_nontrivial_ker
#print axioms k7_cogsRadii_and_e6Ad_master_weld

end Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DProbe
