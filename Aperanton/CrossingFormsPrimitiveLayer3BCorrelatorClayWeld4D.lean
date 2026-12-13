import Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
import Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
import Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# The Clay-complete target on the correlators from four forms of the crossing statement, with
  the cluster-free form or the spectral form of the Layer-3B hypothesis
  (`Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D`)

Staked before any library text of this file in section 13.26 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`CFP0` to `CFP6`. 2026-12-04.

## What this file proves

The row `LLC5` of `Aperanton.LatticeLimitTargetCorrelatorRoutes4D` takes `(UNB)` for the carrier of
record, the bundle `SAF4a` along the last cold couplings and the target at every lattice limit of
those couplings (`LLC1`). The library gives `LLC1` from two bundles of lattice statements at the
identity cover (the cluster-free line, row `PLR2`; the spectral line, row `ISL6`), and it
gives `(UNB)` under four hypotheses of different kinds. The rows below join them.

- `CFP0` (`latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit`): for a positive divergent
  schedule that is cold at the dyadic sides, the cluster-free form OR the spectral form of the
  Layer-3B hypothesis at its lattice limits gives `LLC1`.
- `CFP1`
  (`clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B`):
  `LLC5` with `CFP0`: from `(UNB)`, `SAF4a` and, for each `K`, one of the two forms.
- `CFP2`
  (`clayCompleteCorrelator_of_profileStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B`):
  `CFP1` with `(UNB)` from the profile step `StepSP` at the sides `M_x ≥ 3 r₀ + 1`, for monotone
  profiles with the smallness inequality at the top of the window (row `GDX8`). No exit is taken.
- `CFP3`
  (`clayCompleteCorrelator_of_windowRecords_farGeometry_twoLoop_and_primitive_or_spectral_layer3B`):
  `CFP1` with `(UNB)` from records of the window at bare couplings as large as asked, at sides
  from the side `M_min` of the row `GDX9c` on. No step is taken.
- `CFP4`
  (`clayCompleteCorrelator_of_traceShift_farGeometry_twoLoop_and_primitive_or_spectral_layer3B`):
  `CFP1` with `(UNB)` from the bound `C_B / (96 N ^ 4)` of the shift of the plaquette mean between
  the half box and the full box of the side `N = 2 ^ k * M`, for infinitely many `k`, on the
  couplings between the last cold coupling of that side and a ceiling `B` where the defect is at
  most `1 / 75` (row `VTAC3b`). This hypothesis names expectations of one plaquette and one
  defect only.
- `CFP5`
  (`clayCompleteCorrelator_of_defectStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B`):
  `CFP1` with `(UNB)` from a step of the defect: for every ceiling `B` a step `δ > 0` such that
  for infinitely many `k` either `B ≤ lastColdOf G L (2 ^ k * M)` or the defect of the side
  `2 ^ k * M` at the coupling `lastColdOf G L (2 ^ k * M) + δ` is at most `1 / 75` (row
  `FCWN1d`). This hypothesis names the defect of one box at one coupling, and no derivative.

- `CFP6` (`primitive_or_spectral_of_kernel_or_spectralAtLatticeLimit`): the hypothesis of the rows
  of `Aperanton.CrossingFormsCorrelatorClayWeld4D` (the kernel form or the spectral form) gives
  the hypothesis of the rows above (`PLR1e`).

## The cluster-free form and the kernel form

Both forms speak of the raw field of a channel at the origin and of the links at the lattice
radius `R` of a physical radius `δ` (`R = uvAnnulusRadius δ a_m`, of the order `δ / a_m`). The
kernel form asks: on a set of configurations whose complement has probability at most
`C * exp (-(γ * R))`, the covariance of the raw field with ONE plaquette of the collar at the
radius `R + j` is at most `C_CT * exp (-(m_CT * (R + j + 2)))`, with one `m_CT > 0` for every
level. The cluster-free form asks: the shift of the conditional mean of the raw field by the
configuration outside the radius `R`, multiplied by `R ^ p_uv / c_weib` and taken to the power
`1 / L_weib`, has an exponential moment of at most `M_mgf` on such a set, for every exterior
configuration. The first is a rate in lattice units that does not depend on the level; the
second is a power of the lattice radius with a tail. The rows of this file take the second.

## The hypotheses its rows take

`CFP1` to `CFP5` take the bundle `SAF4a` (`CoverFarGeometryTwoLoopLayer2AHyp` at the constant
`A_G` of the row) along `dyadicLastColdSchedule G L M₀` for every `K` with
`Tendsto K atTop atTop` and `m ≤ K m`, and for every such `K` one of
`PrimitiveLayer3BAtLatticeLimitHyp`, `SpectralLayer3BAtLatticeLimitHyp` along the same couplings;
`G` is simply connected and the carrier of record is faithful (`hfaith`). `CFP2` takes
`hS : StepSP` and `hsmall`; `CFP3` takes `hsmall` and the records `hrec`; `CFP4` takes `hfreq`;
`CFP5` takes `hstep`. `CFP6` takes the divergence of `K`.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

noncomputable section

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
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-- **`CFP0`.** For a positive divergent schedule that is cold at the dyadic sides, the
    cluster-free form or the spectral form of the Layer-3B hypothesis at its lattice limits
    gives the target at every lattice limit (`PLR2`; `ISL6`). -/
theorem latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_lat : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (h : PrimitiveLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat ∨
      SpectralLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat) :
    LatticeLimitTargetHyp L ℓ_conf M₁ K β_lat := by
  rcases h with hk | hs
  · exact latticeLimitTarget_of_primitiveAtLatticeLimit L F_sc hplaq hcR F_faith hℓ hβ_pos
      hβ_top hK_top hKm hcold hk
  · exact latticeLimitTarget_of_spectralAtLatticeLimit L F_sc hplaq hcR F_faith hℓ hβ_pos
      hβ_top hK_top hKm hcold hs

/-- **`CFP1`.** From `(UNB)`, with the bundle `SAF4a` and, for each `K`, the cluster-free form or
    the spectral form of the Layer-3B hypothesis along the last cold couplings: `LLC5` with
    `CFP0`. -/
theorem
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀],
        UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          PrimitiveLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
              (dyadicLastColdSchedule G L M₀) ∨
            SpectralLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
              (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_latticeLimitTarget L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact h hℓ hU hfg (fun K hK_top hKm ↦
    latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L _ rfl rfl F_faith hℓ
      (dyadicLastColdSchedule_pos G L hM₀)
      ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU) hK_top hKm
      (dyadicLastColdSchedule_cold G L hM₀) (h3B K hK_top hKm))

/-- **`CFP2`.** `CFP1` with `(UNB)` from the profile step in a tube whose graded Dobrushin
    constant at the top of the window is at most `1 - γ₀` (row `GDX8`). -/
theorem clayCompleteCorrelator_of_profileStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {β_floor β_target c_lo ρ γ₀ : ℝ} {Bfun Cfun : ℝ → ℝ},
        Monotone Bfun → Monotone Cfun → 0 ≤ Bfun β_target → 0 ≤ Cfun β_target →
        0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        0 < ρ → ρ < 1 → 0 < γ₀ → γ₀ ≤ 1 →
        gradedKPDobrushinAlpha (d : ℝ) β_target (Cfun β_target)
          (Bfun β_target / ρ ^ r₀) ρ ≤ 1 - γ₀ →
        (∀ (M_x : ℕ) [NeZero M_x], 3 * r₀ + 1 ≤ M_x →
          StepSP G F r₀ (Bfun β_target) β_floor β_target c_lo Bfun Cfun M_x) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          PrimitiveLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
              (dyadicLastColdSchedule G L M₀) ∨
            SpectralLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
              (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {β_floor β_target c_lo ρ γ₀ Bfun Cfun} hBmono hCmono hBwin hCwin hfloor_nn hc_lo hfl_t
    hρ0 hρ1 hγ₀ hγ₀_1 hsmall hS hfg h3B ↦ ?_⟩
  have hU := (unboundedCold_of_profileStep_and_gradedDobrushinWindow G F r₀ hr₀ hBmono hCmono
    hBwin hCwin hfloor_nn hc_lo hfl_t hρ0 hρ1 hγ₀ hγ₀_1 hsmall hS).2
  rw [hplaq] at hU
  exact h F_faith hℓ hU hfg h3B

/-- **`CFP3`.** `CFP1` with `(UNB)` from records of the window at bare couplings as large as
    asked (row `GDX9c`). The side `M_min` depends on the constants of the tube only. -/
theorem
    clayCompleteCorrelator_of_windowRecords_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → β_floor ≤ β_target →
        0 < ρ → ρ < 1 → 0 < γ₀ → γ₀ ≤ 1 →
        gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀ →
        ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
          ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
            {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀],
            (∀ B : ℝ, ∃ M_x : ℕ, ∃ _ : NeZero M_x, M_min ≤ M_x ∧
              ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M_x,
                B ≤ T.β_bare ∧
                InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T) →
            (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
              CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
                ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
            (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
              PrimitiveLayer3BAtLatticeLimitHyp L
                  (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
                  (dyadicLastColdSchedule G L M₀) ∨
                SpectralLayer3BAtLatticeLimitHyp L
                  (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
                  (dyadicLastColdSchedule G L M₀)) →
            Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d} F hplaq r₀ hr₀ {B_Φ C_rect β_floor β_target ρ γ₀} hBΦ hC_rect
    hfloor_nn hfl_t hρ0 hρ1 hγ₀ hγ₀_1 hsmall ↦ ?_⟩
  obtain ⟨M_min, h8, h3, hunb⟩ :=
    unboundedCold_of_windowRecords G F r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hρ0 hρ1 hγ₀ hγ₀_1
      hsmall
  refine ⟨M_min, h8, h3, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ hrec hfg h3B ↦ ?_⟩
  have hU := hunb hrec
  rw [hplaq] at hU
  exact h F_faith hℓ hU hfg h3B

/-- **`CFP4`.** `CFP1` with `(UNB)` from the bound of the shift of the plaquette mean between the
    half box and the full box on the bands of couplings (row `VTAC3b`). -/
theorem clayCompleteCorrelator_of_traceShift_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        (∀ {B : ℝ}, 0 < B →
          ∃ (J_B : Set ℕ) (C_B : ℝ), J_B.Infinite ∧ 0 < C_B ∧
            ∀ k ∈ J_B, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
              swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
              virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤
                C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          PrimitiveLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
              (dyadicLastColdSchedule G L M₀) ∨
            SpectralLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
              (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hfreq hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    (unboundedCold_of_compact_ceiling_frequent_virialTraceShift G L hM hfreq) hfg h3B

/-- **`CFP5`.** `CFP1` with `(UNB)` from a step of the defect beyond the last cold coupling at
    infinitely many dyadic sides (row `FCWN1d`, from right to left). -/
theorem clayCompleteCorrelator_of_defectStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        (∀ {B : ℝ}, 0 < B →
          ∃ δ : ℝ, 0 < δ ∧
            ∃ᶠ k : ℕ in atTop,
              B ≤ lastColdOf G L (2 ^ k * M) ∨
                swapDefect4D G L.carrier.wilsonPlaq
                  (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          PrimitiveLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
              (dyadicLastColdSchedule G L M₀) ∨
            SpectralLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
              (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hstep hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    ((unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep) hfg h3B

/-- **`CFP6`.** The kernel form or the spectral form at the lattice limits of a schedule gives the
    cluster-free form or the spectral form there (`PLR1e`): the hypothesis of the rows of
    `Aperanton.CrossingFormsCorrelatorClayWeld4D` gives the hypothesis of the rows above. -/
theorem primitive_or_spectral_of_kernel_or_spectralAtLatticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) {β_lat : ℕ → ℝ}
    (h : KernelLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat ∨
      SpectralLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat) :
    PrimitiveLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat ∨
      SpectralLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat :=
  h.imp (primitiveAtLatticeLimit_of_kernelAtLatticeLimit L F_sc F_faith hℓ hK_top) id

end

end Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
