import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DProbe2

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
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

-- A second positive text (written 2026-12-02). It holds the unbent copy of each control of
-- this folder: the same statement and the same call, with the hypothesis as the library row
-- asks it. `unbent_forged1` to `unbent_forged4` are the copies of the four landing controls.
-- `unbent_forged5` to `unbent_forged9` keep whole, at the kernel's SU(2) (`SU2Group` with
-- `su2IsCompactConnectedSimpleLieGroup`), five rows that carry a hypothesis on the measure
-- and that no landing control sat on; they are the copies of the controls `Forged5` to
-- `Forged9` written the same day. Nothing here is a new statement.

noncomputable section

/-- The unbent copy of `Forged1`: `B2DC1a` with the trivial kernel as the row asks it. -/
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
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    [Fintype π_G.ker] (htriv : ∀ z : π_G.ker, z = 1) :
    Fintype.card π_G.ker = 1 ∧
    (¬ ∃ z : π_G.ker, z ≠ 1) ∧
    (∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π_G α u = 1) ∧
    (∀ (s : G → ℝ) (β_G α : ℝ), sheetTamedCoverPlaq F_sc π_G s β_G α = s ∘ π_G) ∧
    (∀ (β_G α β_sc : ℝ) (u : G_sc),
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u =
        pureRepChangePlaqDiff F_sc π_G L.carrier.wilsonPlaq β_G β_sc u) ∧
    (∀ (β_G α β_sc : ℝ) (u : G_sc),
      |pureRepChangePlaqDiff F_sc π_G L.carrier.wilsonPlaq β_G β_sc u| ≤
        pureRepChangeSupBound d_sc L.repDim β_G β_sc ∧
      pureRepChangeSupBound d_sc L.repDim β_G β_sc ≤
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_G α β_sc) ∧
    (∀ (β_G α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      |siteCorr L.carrier.wilsonPlaq β_G (cube4 M) a
          (rescaledCubeField L.carrier Z_G β_G (cube4 M)) n y -
        siteCorr (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M) a
          (aff Z_G
            (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M)
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| = 0) :=
  trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff F_sc L π_G hπG_cont hπG_haar htriv

/-- The unbent copy of `Forged2`: the plaquette at the centre of a ball of radius at least one. -/
theorem unbent_forged2
    {G : Type} [Group G] {M R : ℕ} [NeZero M] (hr : 1 ≤ R)
    (p : Plaquette4D (cube4 M)) :
    (∀ i : Fin 4, ballLinkPred M R p.1 (plaqEdgeLink4D p i)) ∧
    ∀ (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p :=
  plaq_holonomy_local_in_ballLinkPred (G := G) (M := M) (R := R) hr p

/-- The unbent copy of `Forged3`: `B2DC3b` with the cold boxes at the one-loop shift. -/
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
    (hπG_cont : Continuous π_G) (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hcol_hyp : CollarDuhamelLayer3AHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_collarDuhamel F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat (ℓ_conf := ℓ_conf) hℓ hcol_hyp
    (M₁ := M₁) (β_cross := β_cross) hβc (δβ := δβ) hδ_lo hδ_zero K hK_top hcold_sc

/-- The unbent copy of `Forged4`: the `Spin(8)` row with the cold boxes at the coupling ratio
    of the row. -/
theorem unbent_forged4
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hpure : PureRepChangeBridgeIIHyp (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}
    (hβc : 2 * oneLoopBetaSlope4D (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
          twoLoopBetaSchedule (Spin4kGroup 2)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
          identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
              (twoLoopBetaSchedule (Spin4kGroup 2)
                (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier
                (canonicalCubeScale
                  (killingRatio (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                  (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule (Spin4kGroup 2)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) n y -
            siteCorr (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                twoLoopBetaSchedule (Spin4kGroup 2)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier 2 le_rfl)
                (killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                  canonicalCubeScale (spin4kDiracFaithfulCarrier 2 le_rfl).c_R
                    (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                  twoLoopBetaSchedule (Spin4kGroup 2)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m :=
  (spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl).2.2.2.2.2
    (ℓ_conf := ℓ_conf) hℓ hpure (M₁ := M₁) (β_cross := β_cross) hβc
    (δβ := δβ) hδ_lo hδ_zero K hK_top hcold_sc

/-- The unbent copy of `Forged5`: `B2DC1b-2` kept whole at the kernel's SU(2). -/
theorem unbent_forged5
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hpure : PureRepChangeBridgeIIHyp F_sc su2IsCompactConnectedSimpleLieGroup ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}
    (hβc : 2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ,
      -oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (killingCouplingRatio F_sc su2IsCompactConnectedSimpleLieGroup *
            twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m +
          identityHasenfratzShift F_sc su2IsCompactConnectedSimpleLieGroup)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                  twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross
                    δβ m +
                identityHasenfratzShift F_sc su2IsCompactConnectedSimpleLieGroup)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                    twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross
                      δβ m +
                  identityHasenfratzShift F_sc su2IsCompactConnectedSimpleLieGroup)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_pureRepChangeBridgeII F_sc su2IsCompactConnectedSimpleLieGroup
    hℓ @hpure (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold_sc

/-- The unbent copy of `Forged6`: the second conclusion of `B2DC2c` at the kernel's SU(2), with
    the collar covariance bound over the whole interval `[0, 1]`. -/
theorem unbent_forged6
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {M R : ℕ} [NeZero M] (hr : 1 ≤ R) (z : Site4D (cube4 M))
    {Y : (Link4D (cube4 M) → SU2Group) → ℝ} (hY_cont : Continuous Y)
    (hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    (W₀ W₁ : Link4D (cube4 M) → SU2Group)
    {η_col : ℝ} (hη_nn : 0 ≤ η_col)
    (hη_b : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R z,
      |duhamelActionCovPair (ballLinkHaar SU2Group M R z)
          (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₀ u_in)
          (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₁ u_in)
          (fun u_in ↦ Y (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q) -
            s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q))) τ| ≤ η_col) :
    |ballCondExpect SU2Group s β M R z Y W₁ - ballCondExpect SU2Group s β M R z Y W₀| ≤
      (768 * ((R + 2 : ℕ) : ℝ) ^ 3) * η_col :=
  (ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le hs β hr z hY_cont hY_loc
    W₀ W₁).2 hη_nn hη_b

/-- The unbent copy of `Forged7`: the third conclusion of `B2DC2d` at the kernel's SU(2), with
    the collar bound at every exterior of the good event. -/
theorem unbent_forged7
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc) (ε₀ : ℝ) {M : ℕ} [NeZero M]
    {s_F s_T : SU2Group → ℝ} (hsF : Continuous s_F) (hsT : Continuous s_T)
    (β_sc β_G t : ℝ) {R : ℕ} (hR1 : 1 ≤ R)
    (p : Plaquette4D (cube4 M))
    {Ψ Y : (Link4D (cube4 M) → SU2Group) → ℝ}
    (hΨ_c : Continuous Ψ) (hY_c : Continuous Y)
    (hΨ_ext : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R p.1 e → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂)
    (hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    {B_Ψ B_Y : ℝ} (hBΨ : 0 ≤ B_Ψ) (hBY : 0 ≤ B_Y)
    (hΨ_b : ∀ U, |Ψ U| ≤ B_Ψ) (hY_b : ∀ U, |Y U| ≤ B_Y)
    {η_col : (Link4D (cube4 M) → SU2Group) → ℝ}
    (hη_c : Continuous η_col) (hη_nn : ∀ W, 0 ≤ η_col W)
    (hcol_b : ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R p.1,
        |duhamelActionCovPair (ballLinkHaar SU2Group M R p.1)
            (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
              ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 (fun _ ↦ 1) u_in)
            (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
              ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 W u_in)
            (fun u_in ↦ Y (patchBallLinks M R p.1 u_in (fun _ ↦ 1)))
            (fun u_in ↦ 1 *
              (duhamelBridgePlaq s_F s_T β_sc β_G t
                (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in W) q) -
              duhamelBridgePlaq s_F s_T β_sc β_G t
                (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in (fun _ ↦ 1)) q))) τ| ≤
          η_col W) :
    |duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1).indicator (fun U ↦
          (Ψ U - duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) *
          (Y U - duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Y t))) t| ≤
      2 * Real.sqrt (duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          (fun U ↦ (Ψ U - duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) ^ 2) t) *
        (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
          Real.sqrt (duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1).indicator
              (fun W ↦ (η_col W) ^ 2)) t)) +
      4 * B_Ψ * B_Y * duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1)ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) t :=
  (shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀ (M := M)).2.2
    hsF hsT β_sc β_G t hR1 p hΨ_c hY_c hΨ_ext hY_loc hBΨ hBY hΨ_b hY_b hη_c hη_nn hcol_b

/-- The unbent copy of `Forged8`: `B2DC3a` kept whole at the identity cover of the kernel's
    SU(2). -/
theorem unbent_forged8
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc) (ℓ_conf : ℝ)
    (hcol_hyp : CollarDuhamelLayer3AHyp F_sc su2IsCompactConnectedSimpleLieGroup
      (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
      continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
      (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
      (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
      ℓ_conf) :
    MinimalLayer3AGoodEventHyp F_sc su2IsCompactConnectedSimpleLieGroup
      (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
      continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
      (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
      (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
      ℓ_conf :=
  (minimalLayer3A_of_collarDuhamel F_sc su2IsCompactConnectedSimpleLieGroup
    (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
    continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
    (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
    (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
    ℓ_conf :
      CollarDuhamelLayer3AHyp F_sc su2IsCompactConnectedSimpleLieGroup
        (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
        ℓ_conf →
      MinimalLayer3AGoodEventHyp F_sc su2IsCompactConnectedSimpleLieGroup
        (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
        ℓ_conf)
    hcol_hyp

/-- The unbent copy of `Forged9`: the Clay row `B2DC3d` kept whole at the identity cover of the
    kernel's SU(2), with the cold boxes at the level `1 / 80`. -/
theorem unbent_forged9
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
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
    (hcol_3A : CollarDuhamelLayer3AHyp F_sc su2IsCompactConnectedSimpleLieGroup
      (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
      continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
      (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
      (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
      ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := (identityKerFin SU2Group).fintype)
      su2IsCompactConnectedSimpleLieGroup F_sc (MonoidHom.id SU2Group)
      su2IsCompactConnectedSimpleLieGroup ℓ_conf
      (hasenfratzOneLoopShift F_sc su2IsCompactConnectedSimpleLieGroup
        (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup))) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith) :=
  centralCover_clusterFree_clayComplete4D_of_collarDuhamel (M₀ := M₀)
    su2IsCompactConnectedSimpleLieGroup F_sc su2IsCompactConnectedSimpleLieGroup
    (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
    continuous_id Measure.map_id
    (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
    (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
    (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
    (fun _ ↦ rfl) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hcol_3A @hlayer3B_cf

end

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5
#print axioms unbent_forged6
#print axioms unbent_forged7
#print axioms unbent_forged8
#print axioms unbent_forged9

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DProbe2
